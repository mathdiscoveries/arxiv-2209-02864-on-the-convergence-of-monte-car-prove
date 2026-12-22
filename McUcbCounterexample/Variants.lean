/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import McUcbCounterexample.EpisodeRun
public import McUcbCounterexample.PolicyOpt

set_option autoImplicit false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace McUcbCounterexample

/-! ### Variant 1: Single-branch cyclic MDP starting directly at `x₁` -/

/-- Coin space for the single-branch cyclic MDP starting at `x₁`:
- `ω.1 k` is the `k`-th good-action coin at `y₁` (`true` = `h₁`, `false` = `w`);
- `ω.2 (t, step)` is the termination coin at `w` in episode `t` at step `step`. -/
abbrev SingleBranchCoinSpace : Type :=
  (ℕ → Bool) × (ℕ → ℕ → Bool)

/-- Product probability measure on `SingleBranchCoinSpace`. -/
noncomputable def singleBranchCoinMeasure : Measure SingleBranchCoinSpace :=
  fairCoinSeq.prod (Measure.infinitePi (fun _ : ℕ => fairCoinSeq))

instance instIsProbabilityMeasureSingleBranchCoinMeasure :
    IsProbabilityMeasure singleBranchCoinMeasure := by
  unfold singleBranchCoinMeasure
  infer_instance

/-- Execute one episode starting directly at `x₁` with optional cutoff `M`
(`none` = uncapped absorption, `some m` with `4 ≤ m` = fixed cutoff `m`) and optional
per-step repeat-visit action substitution `repeatAct`. -/
noncomputable def runSingleBranchEpisode (rule : UpdateRule) (M : Option ℕ) (b : ℝ)
    (init tie : CyclicState → Bool) (repeatAct : Option (CyclicState → ℕ → Bool))
    (tbl : EpisodeTable) (goodCoin1 wCoin : ℕ → Bool) :
    List (CyclicState × Bool × ℝ) × EpisodeTable :=
  let tr := generateTraceAux b init tie repeatAct tbl false goodCoin1 (fun _ => false) wCoin
    (episodeBudget M wCoin) [] .x1 0
  (tr, applyMcUpdates rule tr tbl)

/-- Multi-episode MC-UCB run on the single-branch cyclic MDP starting at `x₁`. -/
noncomputable def singleBranchRun (rule : UpdateRule) (M : Option ℕ) (b : ℝ)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) (ω : SingleBranchCoinSpace) (t : ℕ) :
    EpisodeTable :=
  Nat.rec EpisodeTable.init
    (fun k tbl => (runSingleBranchEpisode rule M b init (tie k) (repeatAct k) tbl ω.1 (ω.2 k)).2) t

private lemma generateTraceAux_branch1_congr (b : ℝ) (init tie : CyclicState → Bool)
    (repeatAct : Option (CyclicState → ℕ → Bool)) (tbl₁ tbl₂ : EpisodeTable)
    (goodCoin1 wCoin : ℕ → Bool)
    (hagree : ∀ st, isBranch1State st → ∀ a, tbl₁.N st a = tbl₂.N st a ∧ tbl₁.sumRet st a = tbl₂.sumRet st a) :
    ∀ k visited₁ visited₂ st wStep, isBranch1State st →
      (∀ s, isBranch1State s → (s ∈ visited₁ ↔ s ∈ visited₂)) →
      generateTraceAux b init tie repeatAct tbl₁ false goodCoin1 (fun _ => false) wCoin k visited₁ st wStep =
      generateTraceAux b init tie repeatAct tbl₂ false goodCoin1 (fun _ => false) wCoin k visited₂ st wStep := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _; rfl
  | succ k ih =>
    intro visited₁ visited₂ st wStep hst hvis
    have hcont : visited₁.contains st = visited₂.contains st := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
      exact hvis st hst
    have hpick : pickUcbAction b init tie tbl₁ st = pickUcbAction b init tie tbl₂ st := by
      have hN : ∀ a, tbl₁.N st a = tbl₂.N st a := fun a => (hagree st hst a).1
      have hS : ∀ a, tbl₁.sumRet st a = tbl₂.sumRet st a := fun a => (hagree st hst a).2
      dsimp only [pickUcbAction, EpisodeTable.mean, EpisodeTable.Ntot]
      simp only [hN, hS]
    have hy1 : tbl₁.N .y1 false = tbl₂.N .y1 false := (hagree .y1 trivial false).1
    have hstep : nextCyclicStep b init tie repeatAct tbl₁ false goodCoin1 (fun _ => false) wCoin st (visited₁.contains st) wStep =
        nextCyclicStep b init tie repeatAct tbl₂ false goodCoin1 (fun _ => false) wCoin st (visited₂.contains st) wStep := by
      unfold nextCyclicStep
      rw [hcont, hpick, hy1]
    simp only [generateTraceAux]
    rw [hstep]
    cases hn : (nextCyclicStep b init tie repeatAct tbl₂ false goodCoin1 (fun _ => false) wCoin st (visited₂.contains st) wStep).2 with
    | none => rfl
    | some p =>
      rcases p with ⟨st', wStep'⟩
      have hst' : isBranch1State st' := by
        cases st <;> simp [isBranch1State] at hst
        all_goals
          unfold nextCyclicStep at hn
          simp only at hn
          first | (cases hn; trivial) | (split_ifs at hn <;> cases hn <;> trivial)
      have hvis' : ∀ s, isBranch1State s → (s ∈ st :: visited₁ ↔ s ∈ st :: visited₂) := by
        intro s hs; simp [hvis s hs]
      dsimp only
      rw [ih (st :: visited₁) (st :: visited₂) st' wStep' hst' hvis']

private lemma generateTraceAux_w_eq_of_ge (b : ℝ) (init tie : CyclicState → Bool)
    (repeatAct : Option (CyclicState → ℕ → Bool)) (tbl : EpisodeTable)
    (goodCoin1 wCoin : ℕ → Bool) :
    ∀ k₁ k₂ visited wStep, (∃ j, j < k₁ ∧ j < k₂ ∧ wCoin (wStep + j) = true) →
      generateTraceAux b init tie repeatAct tbl false goodCoin1 (fun _ => false) wCoin k₁ visited .w wStep =
      generateTraceAux b init tie repeatAct tbl false goodCoin1 (fun _ => false) wCoin k₂ visited .w wStep := by
  intro k₁
  induction k₁ with
  | zero => rintro _ _ _ ⟨j, hj, _⟩; omega
  | succ k₁ ih =>
    intro k₂ visited wStep ⟨j, hj1, hj2, hw⟩
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      simp only [generateTraceAux, nextCyclicStep]
      cases h0 : wCoin wStep
      · have hjpos : 0 < j := by
          by_contra h
          have : j = 0 := by omega
          subst this; simp [h0] at hw
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1
        refine ih k₂ (.w :: visited) (wStep + 1) ⟨j - 1, by omega, by omega, ?_⟩
        have : wStep + 1 + (j - 1) = wStep + j := by omega
        rwa [this]
      · simp

private lemma singleBranch_eq_cyclic_trace_of_term (b : ℝ) (init tie : CyclicState → Bool)
    (repeatAct : Option (CyclicState → ℕ → Bool)) (tbl₁ tbl₂ : EpisodeTable)
    (goodCoin1 wCoin : ℕ → Bool) {M : Option ℕ} (_hM : ∀ m, M = some m → 4 ≤ m)
    (hterm : ∃ step, wCoin step = true)
    (hagree : ∀ st, isBranch1State st → ∀ a, tbl₁.N st a = tbl₂.N st a ∧ tbl₁.sumRet st a = tbl₂.sumRet st a) :
    generateTraceAux b init tie repeatAct tbl₁ false goodCoin1 (fun _ => false) wCoin
      (episodeBudget M wCoin) [] .x1 0 =
    (generateTraceAux b init tie repeatAct tbl₂ false goodCoin1 (fun _ => false) wCoin
      (episodeBudget (M.map (· + 1)) wCoin) [] .s 0).tail := by
  cases M with
  | some m =>
    simp only [Option.map_some, episodeBudget, generateTraceAux, List.contains_nil, nextCyclicStep,
      Bool.false_eq_true, ↓reduceIte, List.tail_cons]
    exact generateTraceAux_branch1_congr b init tie repeatAct tbl₁ tbl₂ goodCoin1 wCoin hagree
      m [] [.s] .x1 0 trivial (fun s hs => by cases s <;> simp [isBranch1State] at hs ⊢)
  | none =>
    simp only [Option.map_none, episodeBudget, uncappedBudget, hterm, ↓reduceDIte]
    have hstep_s :
        (generateTraceAux b init tie repeatAct tbl₂ false goodCoin1 (fun _ => false) wCoin
          (Nat.find hterm + 6) [] .s 0).tail =
        generateTraceAux b init tie repeatAct tbl₂ false goodCoin1 (fun _ => false) wCoin
          (Nat.find hterm + 5) [.s] .x1 0 := by
      simp [generateTraceAux, nextCyclicStep]
    rw [hstep_s]
    rw [generateTraceAux_branch1_congr b init tie repeatAct tbl₁ tbl₂ goodCoin1 wCoin hagree
      (Nat.find hterm + 6) [] [.s] .x1 0 trivial (fun s hs => by cases s <;> simp [isBranch1State] at hs ⊢)]
    set k := Nat.find hterm
    have hk : wCoin k = true := Nat.find_spec hterm
    have hw_eq : ∀ n₁ n₂ v, k < n₁ → k < n₂ →
        generateTraceAux b init tie repeatAct tbl₂ false goodCoin1 (fun _ => false) wCoin n₁ v .w 0 =
        generateTraceAux b init tie repeatAct tbl₂ false goodCoin1 (fun _ => false) wCoin n₂ v .w 0 :=
      fun n₁ n₂ v h1 h2 => generateTraceAux_w_eq_of_ge b init tie repeatAct tbl₂ goodCoin1 wCoin n₁ n₂ v 0 ⟨k, h1, h2, by simpa using hk⟩
    have hh1_eq : ∀ n₁ n₂ v, k + 1 < n₁ → k + 1 < n₂ →
        generateTraceAux b init tie repeatAct tbl₂ false goodCoin1 (fun _ => false) wCoin n₁ v .h1 0 =
        generateTraceAux b init tie repeatAct tbl₂ false goodCoin1 (fun _ => false) wCoin n₂ v .h1 0 := by
      intro n₁ n₂ v h1 h2
      obtain ⟨m₁, rfl⟩ : ∃ m₁, n₁ = m₁ + 1 := ⟨n₁ - 1, by omega⟩
      obtain ⟨m₂, rfl⟩ : ∃ m₂, n₂ = m₂ + 1 := ⟨n₂ - 1, by omega⟩
      rw [generateTraceAux, generateTraceAux]
      simp only [nextCyclicStep]
      exact congrArg _ (hw_eq m₁ m₂ (.h1 :: v) (by omega) (by omega))
    have hy1_eq : ∀ n₁ n₂ v, k + 2 < n₁ → k + 2 < n₂ →
        generateTraceAux b init tie repeatAct tbl₂ false goodCoin1 (fun _ => false) wCoin n₁ v .y1 0 =
        generateTraceAux b init tie repeatAct tbl₂ false goodCoin1 (fun _ => false) wCoin n₂ v .y1 0 := by
      intro n₁ n₂ v h1 h2
      obtain ⟨m₁, rfl⟩ : ∃ m₁, n₁ = m₁ + 1 := ⟨n₁ - 1, by omega⟩
      obtain ⟨m₂, rfl⟩ : ∃ m₂, n₂ = m₂ + 1 := ⟨n₂ - 1, by omega⟩
      rw [generateTraceAux, generateTraceAux]
      simp only [nextCyclicStep]
      split_ifs
      · exact congrArg _ (hw_eq m₁ m₂ (.y1 :: v) (by omega) (by omega))
      · exact congrArg _ (hh1_eq m₁ m₂ (.y1 :: v) (by omega) (by omega))
      · exact congrArg _ (hw_eq m₁ m₂ (.y1 :: v) (by omega) (by omega))
    have hz1_eq : ∀ n₁ n₂ v, k + 3 < n₁ → k + 3 < n₂ →
        generateTraceAux b init tie repeatAct tbl₂ false goodCoin1 (fun _ => false) wCoin n₁ v .z1 0 =
        generateTraceAux b init tie repeatAct tbl₂ false goodCoin1 (fun _ => false) wCoin n₂ v .z1 0 := by
      intro n₁ n₂ v h1 h2
      obtain ⟨m₁, rfl⟩ : ∃ m₁, n₁ = m₁ + 1 := ⟨n₁ - 1, by omega⟩
      obtain ⟨m₂, rfl⟩ : ∃ m₂, n₂ = m₂ + 1 := ⟨n₂ - 1, by omega⟩
      rw [generateTraceAux, generateTraceAux]
      simp only [nextCyclicStep]
      exact congrArg _ (hy1_eq m₁ m₂ (.z1 :: v) (by omega) (by omega))
    rw [generateTraceAux, generateTraceAux]
    simp only [nextCyclicStep]
    split_ifs
    · exact congrArg _ (hz1_eq (k + 5) (k + 4) [.x1, .s] (by omega) (by omega))
    · exact congrArg _ (hy1_eq (k + 5) (k + 4) [.x1, .s] (by omega) (by omega))

private lemma applyMcUpdatesAux_congr_branch1 (rule : UpdateRule) :
    ∀ (tr : List (CyclicState × Bool × ℝ)) (seen₁ seen₂ : List (CyclicState × Bool)) (tbl₁ tbl₂ : EpisodeTable),
      (∀ p ∈ tr, isBranch1State p.1) →
      (∀ st a, isBranch1State st → ((st, a) ∈ seen₁ ↔ (st, a) ∈ seen₂)) →
      (∀ st, isBranch1State st → ∀ a, tbl₁.N st a = tbl₂.N st a ∧ tbl₁.sumRet st a = tbl₂.sumRet st a) →
      ∀ st, isBranch1State st → ∀ a,
        (applyMcUpdatesAux rule seen₁ tr tbl₁).N st a = (applyMcUpdatesAux rule seen₂ tr tbl₂).N st a ∧
        (applyMcUpdatesAux rule seen₁ tr tbl₁).sumRet st a = (applyMcUpdatesAux rule seen₂ tr tbl₂).sumRet st a := by
  intro tr
  induction tr with
  | nil =>
    intro seen₁ seen₂ tbl₁ tbl₂ _ _ htbl st hst a
    exact htbl st hst a
  | cons hd rest ih =>
    rcases hd with ⟨s0, a0, r0⟩
    intro seen₁ seen₂ tbl₁ tbl₂ htr hseen htbl st hst a
    have hs0 : isBranch1State s0 := htr (s0, a0, r0) (List.mem_cons_self ..)
    have hcont : seen₁.contains (s0, a0) = seen₂.contains (s0, a0) := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
      exact hseen s0 a0 hs0
    simp only [applyMcUpdatesAux, hcont]
    refine ih ((s0, a0) :: seen₁) ((s0, a0) :: seen₂) _ _
      (fun p hp => htr p (List.mem_cons_of_mem _ hp))
      (fun s act hs => by simp [hseen s act hs]) ?_ st hst a
    intro s hs act
    split_ifs
    · simp only [addSample]
      split_ifs
      · exact ⟨congrArg (· + 1) (htbl s hs act).1, congrArg (· + _) (htbl s hs act).2⟩
      · exact htbl s hs act
    · exact htbl s hs act

private lemma generateTraceAux_branch1_mem (b : ℝ) (init tie : CyclicState → Bool)
    (repeatAct : Option (CyclicState → ℕ → Bool)) (tbl : EpisodeTable)
    (goodCoin1 wCoin : ℕ → Bool) :
    ∀ k visited st wStep, isBranch1State st →
      ∀ p ∈ generateTraceAux b init tie repeatAct tbl false goodCoin1 (fun _ => false) wCoin k visited st wStep,
        isBranch1State p.1 := by
  intro k
  induction k with
  | zero => intro _ _ _ _ p hp; simp [generateTraceAux] at hp
  | succ k ih =>
    intro visited st wStep hst p hp
    simp only [generateTraceAux] at hp
    cases hn : (nextCyclicStep b init tie repeatAct tbl false goodCoin1 (fun _ => false) wCoin st (visited.contains st) wStep).2 with
    | none =>
      rw [hn] at hp; simp only [List.mem_singleton] at hp
      subst hp; exact hst
    | some q =>
      rcases q with ⟨st', wStep'⟩
      rw [hn] at hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact hst
      · have hst' : isBranch1State st' := by
          cases st <;> simp [isBranch1State] at hst
          all_goals
            unfold nextCyclicStep at hn
            simp only at hn
            first | (cases hn; trivial) | (split_ifs at hn <;> cases hn <;> trivial)
        exact ih (st :: visited) st' wStep' hst' p hrest

private lemma applyMcUpdatesAux_not_branch1_eq (rule : UpdateRule) :
    ∀ (tr : List (CyclicState × Bool × ℝ)) (seen : List (CyclicState × Bool)) (tbl : EpisodeTable),
      (∀ p ∈ tr, isBranch1State p.1) →
      ∀ st, ¬ isBranch1State st → ∀ a,
        (applyMcUpdatesAux rule seen tr tbl).N st a = tbl.N st a := by
  intro tr
  induction tr with
  | nil => intro _ _ _ _ _ _; rfl
  | cons hd rest ih =>
    rcases hd with ⟨s0, a0, r0⟩
    intro seen tbl htr st hnst a
    have hs0 : isBranch1State s0 := htr (s0, a0, r0) (List.mem_cons_self ..)
    have hne : st ≠ s0 := fun h => hnst (h ▸ hs0)
    simp only [applyMcUpdatesAux]
    rw [ih ((s0, a0) :: seen) _ (fun p hp => htr p (List.mem_cons_of_mem _ hp)) st hnst a]
    split_ifs
    · simp [addSample, hne]
    · rfl

private lemma singleBranchRun_not_branch1_zero (rule : UpdateRule) (M : Option ℕ) (b : ℝ)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) (ω : SingleBranchCoinSpace)
    (st : CyclicState) (hnst : ¬ isBranch1State st) (t : ℕ) (a : Bool) :
    (singleBranchRun rule M b init tie repeatAct ω t).N st a = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (runSingleBranchEpisode rule M b init (tie t) (repeatAct t)
      (singleBranchRun rule M b init tie repeatAct ω t) ω.1 (ω.2 t)).2.N st a = 0
    unfold runSingleBranchEpisode applyMcUpdates
    dsimp only
    have hmem := generateTraceAux_branch1_mem b init (tie t) (repeatAct t)
      (singleBranchRun rule M b init tie repeatAct ω t) ω.1 (ω.2 t)
      (episodeBudget M (ω.2 t)) [] .x1 0 trivial
    rw [applyMcUpdatesAux_not_branch1_eq rule _ [] _ hmem st hnst a]
    exact ih

private lemma singleBranchRun_eq_cyclicRun_on_branch1 (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 4 ≤ m) (b : ℝ)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) (ω : SingleBranchCoinSpace)
    (hterm : ∀ t, ∃ step, ω.2 t step = true) :
    ∀ t st, isBranch1State st → ∀ a,
      (singleBranchRun rule M b init tie repeatAct ω t).N st a =
        (cyclicRun rule (M.map (· + 1)) b init tie repeatAct
          (fun _ => false, ω.1, fun _ => false, ω.2) t).N st a ∧
      (singleBranchRun rule M b init tie repeatAct ω t).sumRet st a =
        (cyclicRun rule (M.map (· + 1)) b init tie repeatAct
          (fun _ => false, ω.1, fun _ => false, ω.2) t).sumRet st a := by
  intro t
  induction t with
  | zero => intro _ _ _; exact ⟨rfl, rfl⟩
  | succ t ih =>
    intro st hst a
    simp only [singleBranchRun, cyclicRun, runSingleBranchEpisode, runCyclicEpisode, applyMcUpdates]
    set tbl₁ := singleBranchRun rule M b init tie repeatAct ω t
    set tbl₂ := cyclicRun rule (M.map (· + 1)) b init tie repeatAct
      (fun _ => false, ω.1, fun _ => false, ω.2) t
    have htr_eq := singleBranch_eq_cyclic_trace_of_term b init (tie t) (repeatAct t) tbl₁ tbl₂ ω.1 (ω.2 t) hM (hterm t) ih
    have hbud_pos : 0 < episodeBudget (M.map (· + 1)) (ω.2 t) := by
      cases M with
      | some m => simp [episodeBudget]
      | none => simp [episodeBudget, uncappedBudget]; split_ifs <;> omega
    obtain ⟨k, hk⟩ : ∃ k, episodeBudget (M.map (· + 1)) (ω.2 t) = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hbud_pos).symm⟩
    have hcyc_cons :
        generateTraceAux b init (tie t) (repeatAct t) tbl₂ false ω.1 (fun _ => false) (ω.2 t)
          (episodeBudget (M.map (· + 1)) (ω.2 t)) [] .s 0 =
        (.s, pickUcbAction b init (tie t) tbl₂ .s, 0) ::
          generateTraceAux b init (tie t) (repeatAct t) tbl₁ false ω.1 (fun _ => false) (ω.2 t)
            (episodeBudget M (ω.2 t)) [] .x1 0 := by
      rw [htr_eq, hk]
      simp [generateTraceAux, nextCyclicStep, cyclicReward]
    rw [hcyc_cons]
    have hmem : ∀ p ∈ generateTraceAux b init (tie t) (repeatAct t) tbl₁ false ω.1 (fun _ => false) (ω.2 t)
        (episodeBudget M (ω.2 t)) [] .x1 0, isBranch1State p.1 :=
      generateTraceAux_branch1_mem b init (tie t) (repeatAct t) tbl₁ ω.1 (ω.2 t) _ [] .x1 0 trivial
    cases rule <;>
    · simp only [applyMcUpdatesAux, List.contains_nil, Bool.not_false, ↓reduceIte]
      refine applyMcUpdatesAux_congr_branch1 _ _ [] [(.s, pickUcbAction b init (tie t) tbl₂ .s)] tbl₁
        (addSample tbl₂ .s _ _) hmem ?_ ?_ st hst a
      · intro s act hs; cases s <;> simp [isBranch1State] at hs ⊢
      · intro s hs act
        have hne : s ≠ .s := by cases s <;> simp [isBranch1State] at hs ⊢
        simpa [addSample, hne] using ih s hs act

/-- Legacy fixed-schedule single-branch non-convergence theorem. -/
theorem singleBranchRun_ae_nonconvergence (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 4 ≤ m) {b : ℝ} (hb : 0 < b) (hbalg : IsAlgebraic ℚ b)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) :
    ∀ᵐ ω ∂singleBranchCoinMeasure,
      HermiteLindemann →
      ∃ a : Bool,
        cyclicQStar .x1 a = (5 / 2 : ℝ) ∧
        (∀ t : ℕ, 0 < (singleBranchRun rule M b init tie repeatAct ω t).N .x1 a →
          (singleBranchRun rule M b init tie repeatAct ω t).mean .x1 a = 1) ∧
        Tendsto
          (fun t => ((singleBranchRun rule M b init tie repeatAct ω t).N .x1 a : ℝ) /
            ((b / (3 / 2 : ℝ)) ^ 2 *
              Real.log ((singleBranchRun rule M b init tie repeatAct ω t).Ntot .x1 : ℝ)))
          atTop (nhds 1) := by
  have hslln : ∀ᵐ ω ∂singleBranchCoinMeasure,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, coinIndicator k ω.1) / (n : ℝ))
        atTop (nhds (1 / 2 : ℝ)) :=
    Measure.quasiMeasurePreserving_fst.ae fairCoinSeq_slln
  have hterm : ∀ᵐ ω ∂singleBranchCoinMeasure, ∀ t : ℕ, ∃ step : ℕ, ω.2 t step = true := by
    rw [ae_all_iff]
    intro t
    have hmp : MeasurePreserving (Function.eval t)
        (Measure.infinitePi (fun _ : ℕ => fairCoinSeq)) fairCoinSeq :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => fairCoinSeq) t
    have hqmp : QuasiMeasurePreserving (fun ω : SingleBranchCoinSpace => ω.2 t)
        singleBranchCoinMeasure fairCoinSeq :=
      hmp.quasiMeasurePreserving.comp Measure.quasiMeasurePreserving_snd
    have hsome : ∀ᵐ s ∂fairCoinSeq, ∃ step : ℕ, s step = true := by
      filter_upwards [fairCoinSeq_ae_infinitely_often] with s hs
      rcases hs.2 0 with ⟨step, _, hstep⟩
      exact ⟨step, hstep⟩
    exact hqmp.ae hsome
  filter_upwards [hslln, hterm] with ω hω_slln hω_term hHL
  have hM' : ∀ m, M.map (· + 1) = some m → 5 ≤ m := by
    intro m hm
    cases M with
    | none => cases hm
    | some k =>
      simp only [Option.map_some, Option.some.injEq] at hm
      have := hM k rfl
      omega
  have heq := singleBranchRun_eq_cyclicRun_on_branch1 rule hM b init tie repeatAct ω hω_term
  rcases cyclicRun_pathwise_branch1_algebraic rule hM' hb hbalg init tie repeatAct
      (fun _ => false, ω.1, fun _ => false, ω.2) (fun N => ⟨N, le_rfl, rfl⟩) hω_slln hHL with
    ⟨a, hq, hconst, hasymp⟩
  refine ⟨a, hq, ?_, ?_⟩
  · intro t hpos
    have hN := (heq t .x1 trivial a).1
    have hS := (heq t .x1 trivial a).2
    unfold EpisodeTable.mean
    rw [hN, hS]
    exact hconst t (by omega)
  · refine hasymp.congr (fun t => ?_)
    have hN := (heq t .x1 trivial a).1
    have hNf := (heq t .x1 trivial false).1
    have hNt := (heq t .x1 trivial true).1
    unfold EpisodeTable.Ntot
    rw [hN, hNf, hNt]

/-- Execute one episode of an admissible stored-policy MC-UCB implementation starting directly
at `x₁` (single-branch cyclic variant). -/
noncomputable def runStoredSingleBranchEpisode (rule : UpdateRule) (M : Option ℕ) (b : ℝ)
    (tieRule : List (List (CyclicState × Bool × ℝ)) → EpisodeTable → CyclicState → Bool)
    (repeatRule : Option (List (List (CyclicState × Bool × ℝ)) → EpisodeTable →
      List (CyclicState × Bool) → CyclicState → Bool))
    (stState : McUcbState) (goodCoin1 wCoin : ℕ → Bool) : McUcbState :=
  let repOpt := repeatRule.map (fun f => f stState.hist stState.tbl)
  let tr := generateStoredTraceAux stState.pol repOpt stState.tbl false goodCoin1 (fun _ => false) wCoin
    (episodeBudget M wCoin) [] .x1 0
  let tbl' := applyMcUpdates rule tr stState.tbl
  let hist' := tr :: stState.hist
  let pol' : CyclicState → Bool := fun st =>
    if tr.any (fun p => p.1 == st) then
      updateVisitedPolicy b tbl' (tieRule hist' tbl' st) st
    else stState.pol st
  ⟨tbl', pol', hist'⟩

/-- Multi-episode stored-policy MC-UCB run starting directly at `x₁`. -/
noncomputable def storedSingleBranchRun (rule : UpdateRule) (M : Option ℕ) (b : ℝ)
    (init : CyclicState → Bool)
    (tieRule : List (List (CyclicState × Bool × ℝ)) → EpisodeTable → CyclicState → Bool)
    (repeatRule : Option (List (List (CyclicState × Bool × ℝ)) → EpisodeTable →
      List (CyclicState × Bool) → CyclicState → Bool))
    (ω : SingleBranchCoinSpace) (t : ℕ) : McUcbState :=
  Nat.rec (McUcbState.init init)
    (fun k S => runStoredSingleBranchEpisode rule M b tieRule repeatRule S ω.1 (ω.2 k))
    t

private lemma applyMcUpdatesAux_N_mono_any' (rule : UpdateRule)
    (seen : List (CyclicState × Bool)) (tr : List (CyclicState × Bool × ℝ))
    (tbl : EpisodeTable) (st : CyclicState) (a : Bool) :
    tbl.N st a ≤ (applyMcUpdatesAux rule seen tr tbl).N st a := by
  induction tr generalizing seen tbl with
  | nil => exact le_rfl
  | cons hd rest ih =>
    rcases hd with ⟨s0, a0, r0⟩
    simp only [applyMcUpdatesAux]
    refine le_trans ?_ (ih ((s0, a0) :: seen) _)
    split_ifs
    · simp only [addSample]; split_ifs <;> omega
    · exact le_rfl

private lemma applyMcUpdatesAux_unvisited_eq' (rule : UpdateRule)
    (seen : List (CyclicState × Bool)) (tr : List (CyclicState × Bool × ℝ))
    (tbl : EpisodeTable) (st : CyclicState)
    (hunvis : ∀ p ∈ tr, p.1 ≠ st) (a : Bool) :
    (applyMcUpdatesAux rule seen tr tbl).N st a = tbl.N st a ∧
    (applyMcUpdatesAux rule seen tr tbl).sumRet st a = tbl.sumRet st a := by
  induction tr generalizing seen tbl with
  | nil => exact ⟨rfl, rfl⟩
  | cons hd rest ih =>
    rcases hd with ⟨s0, a0, r0⟩
    have hne : s0 ≠ st := hunvis (s0, a0, r0) (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, p.1 ≠ st := fun p hp => hunvis p (List.mem_cons_of_mem _ hp)
    simp only [applyMcUpdatesAux]
    split_ifs
    · have hih := ih ((s0, a0) :: seen) (addSample tbl s0 a0 (r0 + traceTotalReward rest)) hrest
      rw [hih.1, hih.2]
      simp [addSample, Ne.symm hne]
    · exact ih ((s0, a0) :: seen) tbl hrest

private lemma generateStoredTraceAux_succ' (pol : CyclicState → Bool)
    (repeatChoice : Option (List (CyclicState × Bool) → CyclicState → Bool))
    (tbl : EpisodeTable) (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool)
    (k : ℕ) (visitedPairs : List (CyclicState × Bool)) (st : CyclicState) (wStep : ℕ) :
    generateStoredTraceAux pol repeatChoice tbl brCoin goodCoin1 goodCoin2 wCoin (k + 1) visitedPairs st wStep =
      let res := nextStoredStep pol repeatChoice tbl brCoin goodCoin1 goodCoin2 wCoin visitedPairs st wStep
      Option.rec [res.1]
        (fun q => res.1 :: generateStoredTraceAux pol repeatChoice tbl brCoin goodCoin1 goodCoin2 wCoin
          k ((res.1.1, res.1.2.1) :: visitedPairs) q.1 q.2)
        res.2 := rfl

private lemma generateStoredTraceAux_first_visit_action' (pol : CyclicState → Bool)
    (repOpt : Option (List (CyclicState × Bool) → CyclicState → Bool))
    (tbl : EpisodeTable) (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool)
    (st : CyclicState) :
    ∀ k visitedPairs cur wStep,
      (∀ a, (st, a) ∉ visitedPairs) →
      (∃ p ∈ generateStoredTraceAux pol repOpt tbl brCoin goodCoin1 goodCoin2 wCoin k visitedPairs cur wStep,
        p.1 = st) →
      ∃ p ∈ generateStoredTraceAux pol repOpt tbl brCoin goodCoin1 goodCoin2 wCoin k visitedPairs cur wStep,
        p.1 = st ∧ p.2.1 = pol st := by
  intro k
  induction k with
  | zero => intro _ _ _ _ ⟨p, hp, _⟩; simp [generateStoredTraceAux] at hp
  | succ k ih =>
    intro visitedPairs cur wStep hnotvis ⟨p, hp, hpst⟩
    rw [generateStoredTraceAux_succ'] at hp ⊢
    dsimp only at hp ⊢
    by_cases hcur : cur = st
    · subst hcur
      have hnc : visitedPairs.contains (cur, pol cur) = false := by
        cases h : visitedPairs.contains (cur, pol cur)
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) (hnotvis (pol cur))
      have hact : (nextStoredStep pol repOpt tbl brCoin goodCoin1 goodCoin2 wCoin visitedPairs cur wStep).1.2.1 =
          pol cur := by
        unfold nextStoredStep; dsimp only; rw [hnc]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases hn : (nextStoredStep pol repOpt tbl brCoin goodCoin1 goodCoin2 wCoin visitedPairs cur wStep).2 with
      | none => exact ⟨_, List.mem_singleton.mpr rfl, rfl, hact⟩
      | some _ => exact ⟨_, List.mem_cons_self .., rfl, hact⟩
    · cases hn : (nextStoredStep pol repOpt tbl brCoin goodCoin1 goodCoin2 wCoin visitedPairs cur wStep).2 with
      | none =>
        rw [hn] at hp; dsimp only at hp; simp only [List.mem_singleton] at hp; subst hp
        exact absurd rfl (hpst ▸ hcur)
      | some q =>
        rcases q with ⟨st', wStep'⟩
        rw [hn] at hp; dsimp only at hp
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact absurd hpst hcur
        · have hnv' : ∀ a, (st, a) ∉ ((nextStoredStep pol repOpt tbl brCoin goodCoin1 goodCoin2 wCoin visitedPairs cur wStep).1.1,
              (nextStoredStep pol repOpt tbl brCoin goodCoin1 goodCoin2 wCoin visitedPairs cur wStep).1.2.1) :: visitedPairs := by
            intro a hmem
            rcases List.mem_cons.mp hmem with heq | hmem'
            · exact hcur (Prod.mk.inj heq).1.symm
            · exact hnotvis a hmem'
          rcases ih _ st' wStep' hnv' ⟨p, hrest, hpst⟩ with ⟨q', hq'mem, hq'1, hq'2⟩
          exact ⟨q', List.mem_cons_of_mem _ hq'mem, hq'1, hq'2⟩

private lemma applyMcUpdatesAux_pos_of_mem' (rule : UpdateRule)
    (seen : List (CyclicState × Bool)) (tr : List (CyclicState × Bool × ℝ))
    (tbl : EpisodeTable) (st : CyclicState) (a : Bool)
    (hnotseen : (st, a) ∉ seen)
    (hmem : ∃ p ∈ tr, p.1 = st ∧ p.2.1 = a) :
    tbl.N st a + 1 ≤ (applyMcUpdatesAux rule seen tr tbl).N st a := by
  induction tr generalizing seen tbl with
  | nil => rcases hmem with ⟨_, hp, _⟩; simp at hp
  | cons hd rest ih =>
    rcases hd with ⟨s0, a0, r0⟩
    by_cases hhit : s0 = st ∧ a0 = a
    · rcases hhit with ⟨rfl, rfl⟩
      have hnc : seen.contains (s0, a0) = false := by
        cases h : seen.contains (s0, a0)
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) hnotseen
      have hge := applyMcUpdatesAux_N_mono_any' rule ((s0, a0) :: seen) rest
        (addSample tbl s0 a0 (r0 + traceTotalReward rest)) s0 a0
      have h1 : (addSample tbl s0 a0 (r0 + traceTotalReward rest)).N s0 a0 = tbl.N s0 a0 + 1 := by
        simp [addSample]
      rw [h1] at hge
      cases rule <;> simp only [applyMcUpdatesAux, hnc, Bool.not_false, ↓reduceIte] <;> exact hge
    · rcases hmem with ⟨p, hp, hp1, hp2⟩
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact absurd ⟨hp1, hp2⟩ hhit
      · simp only [applyMcUpdatesAux]
        have hns' : (st, a) ∉ (s0, a0) :: seen := by
          intro hm; rcases List.mem_cons.mp hm with heq | hm'
          · exact hhit ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
          · exact hnotseen hm'
        split_ifs
        · have hstep := ih ((s0, a0) :: seen) (addSample tbl s0 a0 (r0 + traceTotalReward rest)) hns' ⟨p, hrest, hp1, hp2⟩
          have hne : ¬ (st = s0 ∧ a = a0) := fun h => hhit ⟨h.1.symm, h.2.symm⟩
          have h1 : (addSample tbl s0 a0 (r0 + traceTotalReward rest)).N st a = tbl.N st a := by
            simp [addSample, hne]
          rw [h1] at hstep
          exact hstep
        · exact ih ((s0, a0) :: seen) tbl hns' ⟨p, hrest, hp1, hp2⟩

private lemma PolicyInv_singleBranch_step (rule : UpdateRule) (M : Option ℕ) (b : ℝ)
    (init : CyclicState → Bool)
    (tieRule : List (List (CyclicState × Bool × ℝ)) → EpisodeTable → CyclicState → Bool)
    (repeatRule : Option (List (List (CyclicState × Bool × ℝ)) → EpisodeTable →
      List (CyclicState × Bool) → CyclicState → Bool))
    (S : McUcbState) (goodCoin1 wCoin : ℕ → Bool)
    (hinv : PolicyInv b init S) :
    PolicyInv b init (runStoredSingleBranchEpisode rule M b tieRule repeatRule S goodCoin1 wCoin) := by
  unfold runStoredSingleBranchEpisode
  dsimp only
  set repOpt := repeatRule.map (fun f => f S.hist S.tbl)
  set tr := generateStoredTraceAux S.pol repOpt S.tbl false goodCoin1 (fun _ => false) wCoin
    (episodeBudget M wCoin) [] .x1 0
  set tbl' := applyMcUpdates rule tr S.tbl
  intro st
  by_cases hvis : tr.any (fun p => p.1 == st) = true
  · simp only [hvis, ↓reduceIte]
    have hex_st : ∃ p ∈ tr, p.1 = st := by
      rcases List.any_eq_true.mp hvis with ⟨p, hp, hpeq⟩
      exact ⟨p, hp, beq_iff_eq.mp hpeq⟩
    have hpos_init : 0 < tbl'.N st (init st) := by
      by_cases h0 : S.tbl.N st (init st) = 0
      · have hpol : S.pol st = init st := ((hinv st).1 h0).2
        rcases generateStoredTraceAux_first_visit_action' S.pol repOpt S.tbl false goodCoin1 (fun _ => false) wCoin
            st _ [] .x1 0 (fun _ h => by simp at h) hex_st with ⟨p, hpmem, hp1, hp2⟩
        rw [hpol] at hp2
        have hge := applyMcUpdatesAux_pos_of_mem' rule [] tr S.tbl st (init st) (by simp) ⟨p, hpmem, hp1, hp2⟩
        change S.tbl.N st (init st) + 1 ≤ tbl'.N st (init st) at hge
        omega
      · have hge := applyMcUpdatesAux_N_mono_any' rule [] tr S.tbl st (init st)
        change S.tbl.N st (init st) ≤ tbl'.N st (init st) at hge
        omega
    refine ⟨fun h => absurd h (Nat.ne_of_gt hpos_init), ?_, ?_⟩
    · intro _ hzero
      unfold updateVisitedPolicy
      cases hi : init st
      · rw [hi] at hpos_init hzero; simp only [Bool.not_false] at hzero ⊢
        rw [if_neg (Nat.ne_of_gt hpos_init), if_pos hzero]
      · rw [hi] at hpos_init hzero; simp only [Bool.not_true] at hzero ⊢
        rw [if_pos hzero]
    · intro hf ht
      unfold updateVisitedPolicy
      rw [if_neg (Nat.ne_of_gt hf), if_neg (Nat.ne_of_gt ht)]
      dsimp only
      split_ifs with hlt1 hlt2
      · simp only [Bool.not_true]; exact le_of_lt hlt1
      · simp only [Bool.not_false]; exact le_of_lt hlt2
      · have heq : ucbScore b (tbl'.mean st false) (tbl'.Ntot st) (tbl'.N st false) =
            ucbScore b (tbl'.mean st true) (tbl'.Ntot st) (tbl'.N st true) :=
          le_antisymm (not_lt.mp hlt2) (not_lt.mp hlt1)
        cases tieRule (tr :: S.hist) tbl' st <;> simp [heq]
  · have hvis' : tr.any (fun p => p.1 == st) = false := by
      cases h : tr.any (fun p => p.1 == st) <;> simp_all
    simp only [hvis', Bool.false_eq_true, ↓reduceIte]
    have hunvis : ∀ p ∈ tr, p.1 ≠ st := fun p hp hpeq =>
      hvis (List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr hpeq⟩)
    have hN : ∀ a, tbl'.N st a = S.tbl.N st a := fun a =>
      (applyMcUpdatesAux_unvisited_eq' rule [] tr S.tbl st hunvis a).1
    have hS : ∀ a, tbl'.sumRet st a = S.tbl.sumRet st a := fun a =>
      (applyMcUpdatesAux_unvisited_eq' rule [] tr S.tbl st hunvis a).2
    have hmean : ∀ a, tbl'.mean st a = S.tbl.mean st a := fun a => by
      unfold EpisodeTable.mean; rw [hN, hS]
    have hNtot : tbl'.Ntot st = S.tbl.Ntot st := by
      unfold EpisodeTable.Ntot; rw [hN, hN]
    refine ⟨fun h => ?_, fun h1 h2 => ?_, fun hf ht => ?_⟩
    · rw [hN] at h ⊢; exact (hinv st).1 h
    · rw [hN] at h1 h2; exact (hinv st).2.1 h1 h2
    · rw [hN] at hf ht; rw [hN, hN, hmean, hmean, hNtot]; exact (hinv st).2.2 hf ht

/-- Exact pathwise transfer from `storedSingleBranchRun` to `singleBranchRun`. -/
theorem storedSingleBranchRun_eq_singleBranchRun (rule : UpdateRule) (M : Option ℕ) (b : ℝ)
    (init : CyclicState → Bool)
    (tieRule : List (List (CyclicState × Bool × ℝ)) → EpisodeTable → CyclicState → Bool)
    (repeatRule : Option (List (List (CyclicState × Bool × ℝ)) → EpisodeTable →
      List (CyclicState × Bool) → CyclicState → Bool))
    (ω : SingleBranchCoinSpace) :
    ∃ (tieSched : ℕ → CyclicState → Bool) (repSched : ℕ → Option (CyclicState → ℕ → Bool)),
      ∀ t : ℕ,
        (storedSingleBranchRun rule M b init tieRule repeatRule ω t).tbl =
          singleBranchRun rule M b init tieSched repSched ω t := by
  let S : ℕ → McUcbState := storedSingleBranchRun rule M b init tieRule repeatRule ω
  have hinv : ∀ t, PolicyInv b init (S t) := by
    intro t
    induction t with
    | zero =>
      intro st
      refine ⟨fun _ => ⟨rfl, rfl⟩,
        fun h => by simp [S, storedSingleBranchRun, McUcbState.init, EpisodeTable.init] at h,
        fun h => by simp [S, storedSingleBranchRun, McUcbState.init, EpisodeTable.init] at h⟩
    | succ t ih =>
      exact PolicyInv_singleBranch_step rule M b init tieRule repeatRule (S t) ω.1 (ω.2 t) ih
  let tieSched : ℕ → CyclicState → Bool := fun t => (S t).pol
  let repSched : ℕ → Option (CyclicState → ℕ → Bool) := fun t =>
    let repOpt := repeatRule.map (fun f => f (S t).hist (S t).tbl)
    let tr := generateStoredTraceAux (S t).pol repOpt (S t).tbl false ω.1 (fun _ => false) (ω.2 t)
      (episodeBudget M (ω.2 t)) [] .x1 0
    repOpt.map (fun _ (_ : CyclicState) ws => (extractWActs tr).getD ws false)
  refine ⟨tieSched, repSched, fun t => ?_⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    change (runStoredSingleBranchEpisode rule M b tieRule repeatRule (S t) ω.1 (ω.2 t)).tbl =
      (runSingleBranchEpisode rule M b init (tieSched t) (repSched t)
        (singleBranchRun rule M b init tieSched repSched ω t) ω.1 (ω.2 t)).2
    rw [← ih]
    unfold runStoredSingleBranchEpisode runSingleBranchEpisode
    dsimp only [tieSched, repSched]
    have htr := generateStoredTraceAux_eq_generateTraceAux b init (S t) (hinv t)
      (repeatRule.map (fun f => f (S t).hist (S t).tbl)) false ω.1 (fun _ => false) (ω.2 t)
      (episodeBudget M (ω.2 t)) [] [] .x1 (fun _ h => by simp at h) (fun _ h => by simp at h)
    dsimp only at htr
    rw [← htr]

/-- Full Variant 1 (direct start at `x₁`, omitting branch 2 and `s`): almost surely under
`singleBranchCoinMeasure`, simultaneously for EVERY initialization `init`, EVERY
history-dependent nonanticipating tie-breaking rule `tieRule`, and EVERY optional per-occurrence
repeat-pair override `repeatRule`:
1. all 10 reachable state-action pairs `(st, a)` (`st ∈ {x₁, z₁, y₁, h₁, w}`) are sampled
   infinitely often;
2. all omitted states (`s, x₂, z₂, y₂, h₂`) are never visited (`N st a = 0` for all `t, a`); and
3. for algebraic `b > 0` assuming `HermiteLindemann`, there exists an optimal action `a` at `x₁`
   with `Q*(x₁, a) = 5 / 2`, permanent estimate `1` after every sample (absolute error `3 / 2`),
   and asymptotic count `N_t(x₁, a) / ((b / (3 / 2))^2 * log (Ntot_t(x₁))) → 1`. -/
theorem storedSingleBranchRun_ae_full (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 4 ≤ m) {b : ℝ} (hb : 0 < b) (hbalg : IsAlgebraic ℚ b) :
    ∀ᵐ ω ∂singleBranchCoinMeasure,
      ∀ (init : CyclicState → Bool)
        (tieRule : List (List (CyclicState × Bool × ℝ)) → EpisodeTable → CyclicState → Bool)
        (repeatRule : Option (List (List (CyclicState × Bool × ℝ)) → EpisodeTable →
          List (CyclicState × Bool) → CyclicState → Bool)),
      (∀ st : CyclicState, isBranch1State st → ∀ a : Bool,
        Tendsto (fun t => (storedSingleBranchRun rule M b init tieRule repeatRule ω t).tbl.N st a)
          atTop atTop) ∧
      (∀ st : CyclicState, ¬ isBranch1State st → ∀ t a,
        (storedSingleBranchRun rule M b init tieRule repeatRule ω t).tbl.N st a = 0) ∧
      (HermiteLindemann →
        ∃ a : Bool,
          cyclicQStar .x1 a = (5 / 2 : ℝ) ∧
          (∀ t : ℕ, 0 < (storedSingleBranchRun rule M b init tieRule repeatRule ω t).tbl.N .x1 a →
            (storedSingleBranchRun rule M b init tieRule repeatRule ω t).tbl.mean .x1 a = 1) ∧
          Tendsto
            (fun t => ((storedSingleBranchRun rule M b init tieRule repeatRule ω t).tbl.N .x1 a : ℝ) /
              ((b / (3 / 2 : ℝ)) ^ 2 *
                Real.log ((storedSingleBranchRun rule M b init tieRule repeatRule ω t).tbl.Ntot .x1 : ℝ)))
            atTop (nhds 1)) := by
  have hslln : ∀ᵐ ω ∂singleBranchCoinMeasure,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, coinIndicator k ω.1) / (n : ℝ))
        atTop (nhds (1 / 2 : ℝ)) :=
    Measure.quasiMeasurePreserving_fst.ae fairCoinSeq_slln
  have hio : ∀ᵐ ω ∂singleBranchCoinMeasure, ∀ N, ∃ k ≥ N, ω.1 k = true := by
    have h : ∀ᵐ ω ∂singleBranchCoinMeasure,
        (∀ N : ℕ, ∃ n ≥ N, ω.1 n = false) ∧ (∀ N : ℕ, ∃ n ≥ N, ω.1 n = true) :=
      Measure.quasiMeasurePreserving_fst.ae fairCoinSeq_ae_infinitely_often
    filter_upwards [h] with ω hω; exact hω.2
  have hterm : ∀ᵐ ω ∂singleBranchCoinMeasure, ∀ t : ℕ, ∃ step : ℕ, ω.2 t step = true := by
    rw [ae_all_iff]
    intro t
    have hmp : MeasurePreserving (Function.eval t)
        (Measure.infinitePi (fun _ : ℕ => fairCoinSeq)) fairCoinSeq :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => fairCoinSeq) t
    have hqmp : QuasiMeasurePreserving (fun ω : SingleBranchCoinSpace => ω.2 t)
        singleBranchCoinMeasure fairCoinSeq :=
      hmp.quasiMeasurePreserving.comp Measure.quasiMeasurePreserving_snd
    have hsome : ∀ᵐ s ∂fairCoinSeq, ∃ step : ℕ, s step = true := by
      filter_upwards [fairCoinSeq_ae_infinitely_often] with s hs
      rcases hs.2 0 with ⟨step, _, hstep⟩
      exact ⟨step, hstep⟩
    exact hqmp.ae hsome
  have hM' : ∀ m, M.map (· + 1) = some m → 5 ≤ m := by
    intro m hm
    cases M with
    | none => cases hm
    | some k =>
      simp only [Option.map_some, Option.some.injEq] at hm
      have := hM k rfl; omega
  filter_upwards [hslln, hio, hterm] with ω hω_slln hω_io hω_term init tieRule repeatRule
  rcases storedSingleBranchRun_eq_singleBranchRun rule M b init tieRule repeatRule ω with
    ⟨tieSched, repSched, hst⟩
  have heq := singleBranchRun_eq_cyclicRun_on_branch1 rule hM b init tieSched repSched ω hω_term
  refine ⟨?_, ?_, ?_⟩
  · intro st hst1 a
    have hdiv := cyclicRun_pathwise_branch1_pairs_diverge rule hM' hb init tieSched repSched
      (fun _ => false, ω.1, fun _ => false, ω.2) (fun N => ⟨N, le_rfl, rfl⟩) hω_io st hst1 a
    refine hdiv.congr (fun t => ?_)
    rw [hst t, (heq t st hst1 a).1]
  · intro st hnst t a
    rw [hst t]
    exact singleBranchRun_not_branch1_zero rule M b init tieSched repSched ω st hnst t a
  · intro hHL
    rcases cyclicRun_pathwise_branch1_algebraic rule hM' hb hbalg init tieSched repSched
        (fun _ => false, ω.1, fun _ => false, ω.2) (fun N => ⟨N, le_rfl, rfl⟩) hω_slln hHL with
      ⟨a, hq, hconst, hasymp⟩
    refine ⟨a, hq, ?_, ?_⟩
    · intro t hpos
      rw [hst t] at hpos ⊢
      have hN := (heq t .x1 trivial a).1
      have hS := (heq t .x1 trivial a).2
      unfold EpisodeTable.mean
      rw [hN, hS]
      exact hconst t (by omega)
    · refine hasymp.congr (fun t => ?_)
      rw [hst t]
      have hN := (heq t .x1 trivial a).1
      have hNf := (heq t .x1 trivial false).1
      have hNt := (heq t .x1 trivial true).1
      unfold EpisodeTable.Ntot
      rw [hN, hNf, hNt]

/-! ### Variant 2: Certain-exit at `w` (bounded-length OPFF MDP, `M ≥ 6`) -/

/-- Explicit transition kernel for the bounded-length OPFF variant: identical to `cyclicTrans`
except that state `w` terminates deterministically (`none` with probability `1`). -/
noncomputable def certainExitTrans (st : CyclicState) (a : Bool) (next : Option CyclicState) : ℝ :=
  match st with
  | .w => if next = none then 1 else 0
  | _ => cyclicTrans st a next

/-- Expected value of a state function `f` under `certainExitTrans st a`. -/
noncomputable def certainExitExpected (f : CyclicState → ℝ) (st : CyclicState) (a : Bool) : ℝ :=
  certainExitTrans st a (some .s) * f .s + certainExitTrans st a (some .x1) * f .x1 +
  certainExitTrans st a (some .x2) * f .x2 + certainExitTrans st a (some .z1) * f .z1 +
  certainExitTrans st a (some .z2) * f .z2 + certainExitTrans st a (some .y1) * f .y1 +
  certainExitTrans st a (some .y2) * f .y2 + certainExitTrans st a (some .h1) * f .h1 +
  certainExitTrans st a (some .h2) * f .h2 + certainExitTrans st a (some .w) * f .w

/-- Finite-horizon (`k`-step) expected cumulative reward of `π` in the certain-exit MDP. -/
noncomputable def certainExitPolicyValFin (π : HistRandPolicy) (k : ℕ) :
    List (CyclicState × Bool) → CyclicState → ℝ :=
  Nat.rec (fun _ _ => 0)
    (fun _ rec h st =>
      let p := π.probFalse h st
      p * (cyclicReward st false + certainExitExpected (rec ((st, false) :: h)) st false) +
        (1 - p) * (cyclicReward st true + certainExitExpected (rec ((st, true) :: h)) st true))
    k

/-- Finite-horizon (`k`-step) expected episode duration of `π` in the certain-exit MDP. -/
noncomputable def certainExitPolicyLenFin (π : HistRandPolicy) (k : ℕ) :
    List (CyclicState × Bool) → CyclicState → ℝ :=
  Nat.rec (fun _ _ => 0)
    (fun _ rec h st =>
      let p := π.probFalse h st
      1 + p * certainExitExpected (rec ((st, false) :: h)) st false +
        (1 - p) * certainExitExpected (rec ((st, true) :: h)) st true)
    k

/-- Uncapped expected cumulative reward of `π` in the certain-exit MDP. -/
noncomputable def certainExitPolicyVal (π : HistRandPolicy) (st : CyclicState) : ℝ :=
  ⨆ k : ℕ, certainExitPolicyValFin π k [] st

/-- Uncapped expected episode duration of `π` in the certain-exit MDP. -/
noncomputable def certainExitPolicyLen (π : HistRandPolicy) (st : CyclicState) : ℝ :=
  ⨆ k : ℕ, certainExitPolicyLenFin π k [] st

/-- Survival probability `P^π(T > k)` in the certain-exit MDP. -/
noncomputable def certainExitPolicySurviveProb (π : HistRandPolicy) (k : ℕ) :
    List (CyclicState × Bool) → CyclicState → ℝ :=
  Nat.rec (fun _ _ => 1)
    (fun _ rec h st =>
      let p := π.probFalse h st
      p * certainExitExpected (rec ((st, false) :: h)) st false +
        (1 - p) * certainExitExpected (rec ((st, true) :: h)) st true)
    k

private lemma certainExitPolicyValFin_succ (π : HistRandPolicy) (k : ℕ)
    (h : List (CyclicState × Bool)) (st : CyclicState) :
    certainExitPolicyValFin π (k + 1) h st =
      let p := π.probFalse h st
      p * (cyclicReward st false + certainExitExpected (certainExitPolicyValFin π k ((st, false) :: h)) st false) +
        (1 - p) * (cyclicReward st true + certainExitExpected (certainExitPolicyValFin π k ((st, true) :: h)) st true) :=
  rfl

private lemma certainExitPolicyLenFin_succ (π : HistRandPolicy) (k : ℕ)
    (h : List (CyclicState × Bool)) (st : CyclicState) :
    certainExitPolicyLenFin π (k + 1) h st =
      let p := π.probFalse h st
      1 + p * certainExitExpected (certainExitPolicyLenFin π k ((st, false) :: h)) st false +
        (1 - p) * certainExitExpected (certainExitPolicyLenFin π k ((st, true) :: h)) st true :=
  rfl

private lemma certainExitPolicySurviveProb_succ (π : HistRandPolicy) (k : ℕ)
    (h : List (CyclicState × Bool)) (st : CyclicState) :
    certainExitPolicySurviveProb π (k + 1) h st =
      let p := π.probFalse h st
      p * certainExitExpected (certainExitPolicySurviveProb π k ((st, false) :: h)) st false +
        (1 - p) * certainExitExpected (certainExitPolicySurviveProb π k ((st, true) :: h)) st true :=
  rfl

private lemma certainExitTrans_nonneg (st : CyclicState) (a : Bool) (next : Option CyclicState) :
    0 ≤ certainExitTrans st a next := by
  by_cases hw : st = .w
  · subst hw; cases next <;> simp [certainExitTrans]
  · have heq : certainExitTrans st a next = cyclicTrans st a next := by
      cases st <;> first | exact absurd rfl hw | rfl
    rw [heq]; exact cyclicTrans_nonneg st a next

private lemma certainExitTrans_sum_one (st : CyclicState) (a : Bool) :
    certainExitTrans st a none +
      (certainExitTrans st a (some .s) + certainExitTrans st a (some .x1) +
       certainExitTrans st a (some .x2) + certainExitTrans st a (some .z1) +
       certainExitTrans st a (some .z2) + certainExitTrans st a (some .y1) +
       certainExitTrans st a (some .y2) + certainExitTrans st a (some .h1) +
       certainExitTrans st a (some .h2) + certainExitTrans st a (some .w)) = 1 := by
  cases st <;> cases a <;> simp [certainExitTrans, cyclicTrans] <;> norm_num

private lemma certainExitExpected_mono {f g : CyclicState → ℝ} (hfg : ∀ x, f x ≤ g x)
    (st : CyclicState) (a : Bool) :
    certainExitExpected f st a ≤ certainExitExpected g st a := by
  unfold certainExitExpected
  have hnn := certainExitTrans_nonneg st a
  gcongr <;> first | exact hnn _ | exact hfg _

lemma certainExitPolicyValFin_eq_cyclic (π : HistRandPolicy) :
    ∀ k h st, certainExitPolicyValFin π k h st = policyValFin π k h st := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro h st
    by_cases hw : st = .w
    · subst hw
      have hzw : ∀ m h', policyValFin π m h' .w = 0 := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm => intro h'; simp [policyValFin, cyclicReward, cyclicExpected, cyclicTrans, ihm]
      simp [certainExitPolicyValFin, policyValFin, cyclicReward, certainExitExpected,
        certainExitTrans, cyclicExpected, cyclicTrans, hzw]
    · have htr : ∀ a next, certainExitTrans st a next = cyclicTrans st a next := fun a next => by
        cases st <;> first | exact absurd rfl hw | rfl
      rw [certainExitPolicyValFin_succ, policyValFin]
      dsimp only
      have h0 : certainExitExpected (certainExitPolicyValFin π k ((st, false) :: h)) st false =
          cyclicExpected (policyValFin π k ((st, false) :: h)) st false := by
        unfold certainExitExpected cyclicExpected
        simp only [htr, ih]
      have h1 : certainExitExpected (certainExitPolicyValFin π k ((st, true) :: h)) st true =
          cyclicExpected (policyValFin π k ((st, true) :: h)) st true := by
        unfold certainExitExpected cyclicExpected
        simp only [htr, ih]
      rw [h0, h1]

private lemma certainExitPolicySurviveProb_six (π : HistRandPolicy) (k : ℕ)
    (h : List (CyclicState × Bool)) (st : CyclicState) :
    certainExitPolicySurviveProb π (k + 6) h st = 0 := by
  have hew : ∀ f a, certainExitExpected f .w a = 0 := fun f a => by cases a <;> simp [certainExitExpected, certainExitTrans]
  have heh1 : ∀ f a, certainExitExpected f .h1 a = f .w := fun f a => by cases a <;> simp [certainExitExpected, certainExitTrans, cyclicTrans]
  have heh2 : ∀ f a, certainExitExpected f .h2 a = f .w := fun f a => by cases a <;> simp [certainExitExpected, certainExitTrans, cyclicTrans]
  have hey1f : ∀ f, certainExitExpected f .y1 false = (1 / 2 : ℝ) * f .h1 + (1 / 2 : ℝ) * f .w := fun f => by simp [certainExitExpected, certainExitTrans, cyclicTrans]
  have hey1t : ∀ f, certainExitExpected f .y1 true = f .w := fun f => by simp [certainExitExpected, certainExitTrans, cyclicTrans]
  have hey2f : ∀ f, certainExitExpected f .y2 false = (1 / 2 : ℝ) * f .h2 + (1 / 2 : ℝ) * f .w := fun f => by simp [certainExitExpected, certainExitTrans, cyclicTrans]
  have hey2t : ∀ f, certainExitExpected f .y2 true = f .w := fun f => by simp [certainExitExpected, certainExitTrans, cyclicTrans]
  have hez1 : ∀ f a, certainExitExpected f .z1 a = f .y1 := fun f a => by cases a <;> simp [certainExitExpected, certainExitTrans, cyclicTrans]
  have hez2 : ∀ f a, certainExitExpected f .z2 a = f .y2 := fun f a => by cases a <;> simp [certainExitExpected, certainExitTrans, cyclicTrans]
  have hex1f : ∀ f, certainExitExpected f .x1 false = f .y1 := fun f => by simp [certainExitExpected, certainExitTrans, cyclicTrans]
  have hex1t : ∀ f, certainExitExpected f .x1 true = f .z1 := fun f => by simp [certainExitExpected, certainExitTrans, cyclicTrans]
  have hex2f : ∀ f, certainExitExpected f .x2 false = f .y2 := fun f => by simp [certainExitExpected, certainExitTrans, cyclicTrans]
  have hex2t : ∀ f, certainExitExpected f .x2 true = f .z2 := fun f => by simp [certainExitExpected, certainExitTrans, cyclicTrans]
  have hes : ∀ f a, certainExitExpected f .s a = (1 / 2 : ℝ) * f .x1 + (1 / 2 : ℝ) * f .x2 := fun f a => by cases a <;> simp [certainExitExpected, certainExitTrans, cyclicTrans]
  have hw : ∀ m h', certainExitPolicySurviveProb π (m + 1) h' .w = 0 := fun m h' => by
    rw [certainExitPolicySurviveProb_succ]; dsimp only; rw [hew, hew]; ring
  have hh1 : ∀ m h', certainExitPolicySurviveProb π (m + 2) h' .h1 = 0 := fun m h' => by
    rw [certainExitPolicySurviveProb_succ]; dsimp only; rw [heh1, heh1, hw, hw]; ring
  have hh2 : ∀ m h', certainExitPolicySurviveProb π (m + 2) h' .h2 = 0 := fun m h' => by
    rw [certainExitPolicySurviveProb_succ]; dsimp only; rw [heh2, heh2, hw, hw]; ring
  have hy1 : ∀ m h', certainExitPolicySurviveProb π (m + 3) h' .y1 = 0 := fun m h' => by
    rw [certainExitPolicySurviveProb_succ]; dsimp only; rw [hey1f, hey1t, hh1, hw (m + 1), hw (m + 1)]; ring
  have hy2 : ∀ m h', certainExitPolicySurviveProb π (m + 3) h' .y2 = 0 := fun m h' => by
    rw [certainExitPolicySurviveProb_succ]; dsimp only; rw [hey2f, hey2t, hh2, hw (m + 1), hw (m + 1)]; ring
  have hz1 : ∀ m h', certainExitPolicySurviveProb π (m + 4) h' .z1 = 0 := fun m h' => by
    rw [certainExitPolicySurviveProb_succ]; dsimp only; rw [hez1, hez1, hy1, hy1]; ring
  have hz2 : ∀ m h', certainExitPolicySurviveProb π (m + 4) h' .z2 = 0 := fun m h' => by
    rw [certainExitPolicySurviveProb_succ]; dsimp only; rw [hez2, hez2, hy2, hy2]; ring
  have hx1 : ∀ m h', certainExitPolicySurviveProb π (m + 5) h' .x1 = 0 := fun m h' => by
    rw [certainExitPolicySurviveProb_succ]; dsimp only; rw [hex1f, hex1t, hy1 (m + 1), hz1]; ring
  have hx2 : ∀ m h', certainExitPolicySurviveProb π (m + 5) h' .x2 = 0 := fun m h' => by
    rw [certainExitPolicySurviveProb_succ]; dsimp only; rw [hex2f, hex2t, hy2 (m + 1), hz2]; ring
  cases st with
  | w => exact hw (k + 5) h
  | h1 => exact hh1 (k + 4) h
  | h2 => exact hh2 (k + 4) h
  | y1 => exact hy1 (k + 3) h
  | y2 => exact hy2 (k + 3) h
  | z1 => exact hz1 (k + 2) h
  | z2 => exact hz2 (k + 2) h
  | x1 => exact hx1 (k + 1) h
  | x2 => exact hx2 (k + 1) h
  | s =>
    rw [certainExitPolicySurviveProb_succ]; dsimp only; rw [hes, hes, hx1 k, hx2 k, hx1 k, hx2 k]; ring

lemma certainExitPolicyLenFin_le_rank (π : HistRandPolicy) :
    ∀ k h st, certainExitPolicyLenFin π k h st ≤ (preWRank st + 1 : ℝ) := by
  intro k
  induction k with
  | zero => intro _ st; simp [certainExitPolicyLenFin]; positivity
  | succ k ih =>
    intro h st
    have hp0 := π.prob_nonneg h st
    have hp1 := π.prob_le_one h st
    rw [certainExitPolicyLenFin_succ]; dsimp only
    have h0 : certainExitExpected (certainExitPolicyLenFin π k ((st, false) :: h)) st false ≤
        (preWRank st : ℝ) := by
      refine le_trans (certainExitExpected_mono (ih ((st, false) :: h)) st false) ?_
      cases st <;> simp [certainExitExpected, certainExitTrans, cyclicTrans, preWRank] <;> norm_num
    have h1 : certainExitExpected (certainExitPolicyLenFin π k ((st, true) :: h)) st true ≤
        (preWRank st : ℝ) := by
      refine le_trans (certainExitExpected_mono (ih ((st, true) :: h)) st true) ?_
      cases st <;> simp [certainExitExpected, certainExitTrans, cyclicTrans, preWRank] <;> norm_num
    nlinarith

private lemma nextStoredStep_certainExit_rank (pol : CyclicState → Bool)
    (repOpt : Option (List (CyclicState × Bool) → CyclicState → Bool))
    (tbl : EpisodeTable) (brCoin : Bool) (goodCoin1 goodCoin2 : ℕ → Bool)
    (visitedPairs : List (CyclicState × Bool)) (st : CyclicState) (st' : CyclicState) (ws' : ℕ)
    (hnext : (nextStoredStep pol repOpt tbl brCoin goodCoin1 goodCoin2 (fun _ => true)
      visitedPairs st 0).2 = some (st', ws')) :
    preWRank st' < preWRank st ∧ ws' = 0 := by
  cases st <;> unfold nextStoredStep at hnext <;> dsimp only at hnext
  all_goals
    try simp only [↓reduceIte] at hnext
    try split_ifs at hnext
    all_goals (cases hnext <;> exact ⟨by decide, rfl⟩)

private lemma certainExitTrace_nodup_and_len (pol : CyclicState → Bool)
    (repOpt : Option (List (CyclicState × Bool) → CyclicState → Bool))
    (tbl : EpisodeTable) (brCoin : Bool) (goodCoin1 goodCoin2 : ℕ → Bool) :
    ∀ k visitedPairs st,
      let tr := generateStoredTraceAux pol repOpt tbl brCoin goodCoin1 goodCoin2 (fun _ => true)
        k visitedPairs st 0
      (∀ p ∈ tr, preWRank p.1 ≤ preWRank st) ∧
      (tr.map Prod.fst).Nodup ∧
      tr.length ≤ preWRank st + 1 := by
  intro k
  induction k with
  | zero => intro _ _; simp [generateStoredTraceAux]
  | succ k ih =>
    intro visitedPairs st
    dsimp only
    rw [generateStoredTraceAux_succ']
    dsimp only
    have hst1 : (nextStoredStep pol repOpt tbl brCoin goodCoin1 goodCoin2 (fun _ => true)
        visitedPairs st 0).1.1 = st := rfl
    cases hn : (nextStoredStep pol repOpt tbl brCoin goodCoin1 goodCoin2 (fun _ => true)
        visitedPairs st 0).2 with
    | none =>
      refine ⟨fun p hp => by simp only [List.mem_singleton] at hp; rw [hp, hst1],
        by simp, by simp⟩
    | some q =>
      rcases q with ⟨st', ws'⟩
      rcases nextStoredStep_certainExit_rank pol repOpt tbl brCoin goodCoin1 goodCoin2
        visitedPairs st st' ws' hn with ⟨hlt, rfl⟩
      have hrec := ih (((nextStoredStep pol repOpt tbl brCoin goodCoin1 goodCoin2 (fun _ => true)
        visitedPairs st 0).1.1, (nextStoredStep pol repOpt tbl brCoin goodCoin1 goodCoin2 (fun _ => true)
        visitedPairs st 0).1.2.1) :: visitedPairs) st'
      dsimp only at hrec
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hrest
        · rw [hst1]
        · exact le_trans (hrec.1 p hrest) (le_of_lt hlt)
      · rw [List.map_cons, List.nodup_cons, hst1]
        refine ⟨?_, hrec.2.1⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
        have hle := hrec.1 p hp
        rw [hpeq] at hle
        omega
      · simp only [List.length_cons]
        have hlen := hrec.2.2
        omega

/-- Full MDP properties of the bounded-length OPFF certain-exit variant:
1. `certainExitTrans` is a valid probability transition kernel that strictly decreases `preWRank`
   on every nonterminal transition and terminates deterministically at `w` (hence strictly acyclic
   and OPFF — zero state revisits under every policy).
2. Optimal state and action values over all history-dependent randomized policies are identically
   preserved (`certainExitPolicyVal π st = policyVal π st`, `V* = cyclicVStar`, `Q* = cyclicQStar`).
3. Every episode terminates within at most 6 steps (`P^π(T > 6) = 0`, `L^π(st) ≤ 6`) and every
   generated trace has `Nodup` states and length `≤ 6`. -/
theorem certainExit_mdp_properties :
    (∀ st a next, 0 ≤ certainExitTrans st a next) ∧
    (∀ st a, certainExitTrans st a none +
      (certainExitTrans st a (some .s) + certainExitTrans st a (some .x1) +
       certainExitTrans st a (some .x2) + certainExitTrans st a (some .z1) +
       certainExitTrans st a (some .z2) + certainExitTrans st a (some .y1) +
       certainExitTrans st a (some .y2) + certainExitTrans st a (some .h1) +
       certainExitTrans st a (some .h2) + certainExitTrans st a (some .w)) = 1) ∧
    (∀ st a st', 0 < certainExitTrans st a (some st') → preWRank st' < preWRank st) ∧
    (∀ a, certainExitTrans .w a none = 1) ∧
    (∀ st : CyclicState,
      IsGreatest (Set.range (fun π : HistRandPolicy => certainExitPolicyVal π st)) (cyclicVStar st) ∧
      (∀ (π : HistRandPolicy) (a : Bool),
        cyclicReward st a + certainExitExpected (certainExitPolicyVal π) st a ≤ cyclicQStar st a) ∧
      (∀ a : Bool,
        cyclicReward st a + certainExitExpected (certainExitPolicyVal optHistPolicy) st a = cyclicQStar st a) ∧
      (∀ π : HistRandPolicy,
        certainExitPolicyLen π st ≤ 6 ∧
        ∀ k, certainExitPolicySurviveProb π (k + 6) [] st = 0)) ∧
    (∀ (pol : CyclicState → Bool)
       (repOpt : Option (List (CyclicState × Bool) → CyclicState → Bool))
       (tbl : EpisodeTable) (brCoin : Bool) (goodCoin1 goodCoin2 : ℕ → Bool) (k : ℕ),
      let tr := generateStoredTraceAux pol repOpt tbl brCoin goodCoin1 goodCoin2 (fun _ => true) k [] .s 0
      (tr.map Prod.fst).Nodup ∧ tr.length ≤ 6) := by
  have hval_eq : ∀ π st, certainExitPolicyVal π st = policyVal π st := fun π st => by
    unfold certainExitPolicyVal policyVal
    simp only [certainExitPolicyValFin_eq_cyclic]
  refine ⟨certainExitTrans_nonneg, certainExitTrans_sum_one, ?_, fun _ => rfl, ?_, ?_⟩
  · intro st a st' hpos
    cases st <;> cases a <;> cases st' <;>
      simp [certainExitTrans, cyclicTrans, preWRank] at hpos ⊢
  · intro st
    have hopt := cyclicVStar_optimal_histRandPolicy st
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [hval_eq] using hopt.1
    · intro π a
      have he : certainExitExpected (certainExitPolicyVal π) st a = cyclicExpected (policyVal π) st a := by
        cases st with
        | w =>
          have hw : policyVal π .w = 0 := by
            apply le_antisymm
            · exact (cyclicVStar_optimal_histRandPolicy .w).1.2 ⟨π, rfl⟩
            · unfold policyVal
              exact le_ciSup_of_le ⟨cyclicVStar .w, by rintro _ ⟨k, rfl⟩; exact policyValFin_le_vStar π k [] .w⟩ 0 (by simp [policyValFin])
          simp [certainExitExpected, certainExitTrans, cyclicExpected, cyclicTrans, hw]
        | s | x1 | x2 | z1 | z2 | y1 | y2 | h1 | h2 =>
          unfold certainExitExpected cyclicExpected
          simp only [certainExitTrans, hval_eq]
      rw [he]
      exact hopt.2.2.1 π a
    · intro a
      have he : certainExitExpected (certainExitPolicyVal optHistPolicy) st a =
          cyclicExpected (policyVal optHistPolicy) st a := by
        cases st with
        | w =>
          have hw : policyVal optHistPolicy .w = 0 := by
            apply le_antisymm
            · exact (cyclicVStar_optimal_histRandPolicy .w).1.2 ⟨optHistPolicy, rfl⟩
            · unfold policyVal
              exact le_ciSup_of_le ⟨cyclicVStar .w, by rintro _ ⟨k, rfl⟩; exact policyValFin_le_vStar optHistPolicy k [] .w⟩ 0 (by simp [policyValFin])
          simp [certainExitExpected, certainExitTrans, cyclicExpected, cyclicTrans, hw]
        | s | x1 | x2 | z1 | z2 | y1 | y2 | h1 | h2 =>
          unfold certainExitExpected cyclicExpected
          simp only [certainExitTrans, hval_eq]
      rw [he]
      exact hopt.2.2.2 a
    · intro π
      refine ⟨?_, fun k => certainExitPolicySurviveProb_six π k [] st⟩
      unfold certainExitPolicyLen
      refine ciSup_le (fun k => le_trans (certainExitPolicyLenFin_le_rank π k [] st) ?_)
      cases st <;> simp [preWRank] <;> norm_num
  · intro pol repOpt tbl brCoin goodCoin1 goodCoin2 k
    have h := certainExitTrace_nodup_and_len pol repOpt tbl brCoin goodCoin1 goodCoin2 k [] .s
    exact ⟨h.2.1, by simpa [preWRank] using h.2.2⟩

/-- Coin space for the certain-exit 10-state MDP (no random termination coin at `w`):
- `ω.1 t` is the branch coin at `s` in episode `t`;
- `ω.2.1 k` is the `k`-th good-action coin at `y₁`;
- `ω.2.2 k` is the `k`-th good-action coin at `y₂`. -/
abbrev CertainExitCoinSpace : Type :=
  (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)

/-- Product probability measure on `CertainExitCoinSpace`. -/
noncomputable def certainExitCoinMeasure : Measure CertainExitCoinSpace :=
  fairCoinSeq.prod (fairCoinSeq.prod fairCoinSeq)

instance instIsProbabilityMeasureCertainExitCoinMeasure :
    IsProbabilityMeasure certainExitCoinMeasure := by
  unfold certainExitCoinMeasure
  infer_instance

/-- Legacy fixed-schedule certain-exit run. -/
noncomputable def certainExitRun (rule : UpdateRule) (M : Option ℕ) (b : ℝ)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) (ω : CertainExitCoinSpace) :
    ℕ → EpisodeTable :=
  cyclicRun rule M b init tie repeatAct (ω.1, ω.2.1, ω.2.2, fun _ _ => true)

/-- Admissible stored-policy MC-UCB run on the bounded-length OPFF certain-exit 10-state MDP
(deterministic termination at `w`, `wCoin = fun _ _ => true`). -/
noncomputable def storedCertainExitRun (rule : UpdateRule) (M : Option ℕ) (b : ℝ)
    (init : CyclicState → Bool)
    (tieRule : List (List (CyclicState × Bool × ℝ)) → EpisodeTable → CyclicState → Bool)
    (repeatRule : Option (List (List (CyclicState × Bool × ℝ)) → EpisodeTable →
      List (CyclicState × Bool) → CyclicState → Bool))
    (ω : CertainExitCoinSpace) : ℕ → McUcbState :=
  storedCyclicRun rule M b init tieRule repeatRule (ω.1, ω.2.1, ω.2.2, fun _ _ => true)

/-- Legacy fixed-schedule Variant 2 (certain-exit at `w`): permanent estimate `1` (absolute error
`3 d_i / 2`) and logarithmic visit count at `x_i`. -/
theorem certainExitRun_ae_nonconvergence (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 6 ≤ m) {b : ℝ} (hb : 0 < b)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) :
    ∀ᵐ ω ∂certainExitCoinMeasure,
      GelfondSchneider →
      (∃ a : Bool,
        cyclicQStar .x1 a = 1 + (3 / 2 : ℝ) * branchScale false ∧
        (5 / 2 : ℝ) ≤ cyclicQStar .x1 a ∧
        (∀ t : ℕ, 0 < (certainExitRun rule M b init tie repeatAct ω t).N .x1 a →
          (certainExitRun rule M b init tie repeatAct ω t).mean .x1 a = 1) ∧
        Tendsto
          (fun t => ((certainExitRun rule M b init tie repeatAct ω t).N .x1 a : ℝ) /
            ((b / ((3 / 2 : ℝ) * branchScale false)) ^ 2 *
              Real.log ((certainExitRun rule M b init tie repeatAct ω t).Ntot .x1 : ℝ)))
          atTop (nhds 1)) ∨
      (∃ a : Bool,
        cyclicQStar .x2 a = 1 + (3 / 2 : ℝ) * branchScale true ∧
        (5 / 2 : ℝ) ≤ cyclicQStar .x2 a ∧
        (∀ t : ℕ, 0 < (certainExitRun rule M b init tie repeatAct ω t).N .x2 a →
          (certainExitRun rule M b init tie repeatAct ω t).mean .x2 a = 1) ∧
        Tendsto
          (fun t => ((certainExitRun rule M b init tie repeatAct ω t).N .x2 a : ℝ) /
            ((b / ((3 / 2 : ℝ) * branchScale true)) ^ 2 *
              Real.log ((certainExitRun rule M b init tie repeatAct ω t).Ntot .x2 : ℝ)))
          atTop (nhds 1)) := by
  have h1 : ∀ᵐ ω ∂certainExitCoinMeasure,
      (∀ N : ℕ, ∃ n ≥ N, ω.1 n = false) ∧ (∀ N : ℕ, ∃ n ≥ N, ω.1 n = true) :=
    Measure.quasiMeasurePreserving_fst.ae fairCoinSeq_ae_infinitely_often
  have h2 : ∀ᵐ ω ∂certainExitCoinMeasure,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, coinIndicator k ω.2.1) / (n : ℝ))
        atTop (nhds (1 / 2 : ℝ)) :=
    (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae fairCoinSeq_slln
  have h3 : ∀ᵐ ω ∂certainExitCoinMeasure,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, coinIndicator k ω.2.2) / (n : ℝ))
        atTop (nhds (1 / 2 : ℝ)) :=
    (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae fairCoinSeq_slln
  have hM5 : ∀ m, M = some m → 5 ≤ m := fun m hm => le_trans (by norm_num) (hM m hm)
  filter_upwards [h1, h2, h3] with ω ⟨hinf1, hinf2⟩ hslln1 hslln2 hGS
  exact cyclicRun_pathwise_nonconvergence rule hM5 hb init tie repeatAct
    (ω.1, ω.2.1, ω.2.2, fun _ _ => true) hinf1 hinf2 hslln1 hslln2 hGS

/-- Full Variant 2 (bounded-length OPFF certain-exit 10-state MDP, uncapped or cap `M ≥ 6`):
almost surely under `certainExitCoinMeasure`, simultaneously for EVERY initialization `init`,
EVERY history-dependent nonanticipating tie-breaking rule `tieRule`, and EVERY optional
per-occurrence repeat-pair override `repeatRule`:
1. all 20 nonterminal state-action pairs `(st, a)` are sampled infinitely often;
2. assuming `GelfondSchneider`, at least one branch `i ∈ {1, 2}` has an optimal action `a` at
   `x_i` with `Q*(x_i, a) = 1 + 3 d_i / 2 ≥ 5 / 2`, permanent estimate `1` after every sample
   (absolute error `3 d_i / 2`), and asymptotic count `N_t(x_i, a) / ((b / μ_i)^2 * log Ntot_t(x_i)) → 1`;
3. if `b` is algebraic over `ℚ` and `HermiteLindemann` holds, BOTH branches fail simultaneously. -/
theorem storedCertainExitRun_ae_full (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 6 ≤ m) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ ω ∂certainExitCoinMeasure,
      ∀ (init : CyclicState → Bool)
        (tieRule : List (List (CyclicState × Bool × ℝ)) → EpisodeTable → CyclicState → Bool)
        (repeatRule : Option (List (List (CyclicState × Bool × ℝ)) → EpisodeTable →
          List (CyclicState × Bool) → CyclicState → Bool)),
      (∀ (st : CyclicState) (a : Bool),
        Tendsto (fun t => (storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.N st a)
          atTop atTop) ∧
      (GelfondSchneider →
        (∃ a : Bool,
          cyclicQStar .x1 a = 1 + (3 / 2 : ℝ) * branchScale false ∧
          (5 / 2 : ℝ) ≤ cyclicQStar .x1 a ∧
          (∀ t : ℕ, 0 < (storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.N .x1 a →
            (storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.mean .x1 a = 1) ∧
          Tendsto
            (fun t => ((storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.N .x1 a : ℝ) /
              ((b / ((3 / 2 : ℝ) * branchScale false)) ^ 2 *
                Real.log ((storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.Ntot .x1 : ℝ)))
            atTop (nhds 1)) ∨
        (∃ a : Bool,
          cyclicQStar .x2 a = 1 + (3 / 2 : ℝ) * branchScale true ∧
          (5 / 2 : ℝ) ≤ cyclicQStar .x2 a ∧
          (∀ t : ℕ, 0 < (storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.N .x2 a →
            (storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.mean .x2 a = 1) ∧
          Tendsto
            (fun t => ((storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.N .x2 a : ℝ) /
              ((b / ((3 / 2 : ℝ) * branchScale true)) ^ 2 *
                Real.log ((storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.Ntot .x2 : ℝ)))
            atTop (nhds 1))) ∧
      (IsAlgebraic ℚ b → HermiteLindemann →
        (∃ a : Bool,
          cyclicQStar .x1 a = 1 + (3 / 2 : ℝ) * branchScale false ∧
          (5 / 2 : ℝ) ≤ cyclicQStar .x1 a ∧
          (∀ t : ℕ, 0 < (storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.N .x1 a →
            (storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.mean .x1 a = 1) ∧
          Tendsto
            (fun t => ((storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.N .x1 a : ℝ) /
              ((b / ((3 / 2 : ℝ) * branchScale false)) ^ 2 *
                Real.log ((storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.Ntot .x1 : ℝ)))
            atTop (nhds 1)) ∧
        (∃ a : Bool,
          cyclicQStar .x2 a = 1 + (3 / 2 : ℝ) * branchScale true ∧
          (5 / 2 : ℝ) ≤ cyclicQStar .x2 a ∧
          (∀ t : ℕ, 0 < (storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.N .x2 a →
            (storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.mean .x2 a = 1) ∧
          Tendsto
            (fun t => ((storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.N .x2 a : ℝ) /
              ((b / ((3 / 2 : ℝ) * branchScale true)) ^ 2 *
                Real.log ((storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.Ntot .x2 : ℝ)))
            atTop (nhds 1))) := by
  have h1 : ∀ᵐ ω ∂certainExitCoinMeasure,
      (∀ N : ℕ, ∃ n ≥ N, ω.1 n = false) ∧ (∀ N : ℕ, ∃ n ≥ N, ω.1 n = true) :=
    Measure.quasiMeasurePreserving_fst.ae fairCoinSeq_ae_infinitely_often
  have h2 : ∀ᵐ ω ∂certainExitCoinMeasure,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, coinIndicator k ω.2.1) / (n : ℝ))
        atTop (nhds (1 / 2 : ℝ)) :=
    (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae fairCoinSeq_slln
  have h3 : ∀ᵐ ω ∂certainExitCoinMeasure,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, coinIndicator k ω.2.2) / (n : ℝ))
        atTop (nhds (1 / 2 : ℝ)) :=
    (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae fairCoinSeq_slln
  have hio1 : ∀ᵐ ω ∂certainExitCoinMeasure, ∀ N, ∃ k ≥ N, ω.2.1 k = true := by
    have h : ∀ᵐ ω ∂certainExitCoinMeasure,
        (∀ N : ℕ, ∃ n ≥ N, ω.2.1 n = false) ∧ (∀ N : ℕ, ∃ n ≥ N, ω.2.1 n = true) :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae
        fairCoinSeq_ae_infinitely_often
    filter_upwards [h] with ω hω; exact hω.2
  have hio2 : ∀ᵐ ω ∂certainExitCoinMeasure, ∀ N, ∃ k ≥ N, ω.2.2 k = true := by
    have h : ∀ᵐ ω ∂certainExitCoinMeasure,
        (∀ N : ℕ, ∃ n ≥ N, ω.2.2 n = false) ∧ (∀ N : ℕ, ∃ n ≥ N, ω.2.2 n = true) :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae
        fairCoinSeq_ae_infinitely_often
    filter_upwards [h] with ω hω; exact hω.2
  have hM5 : ∀ m, M = some m → 5 ≤ m := fun m hm => le_trans (by norm_num) (hM m hm)
  filter_upwards [h1, h2, h3, hio1, hio2] with ω ⟨hinf1, hinf2⟩ hslln1 hslln2 hgc1 hgc2 init tieRule repeatRule
  rcases storedCyclicRun_eq_cyclicRun rule M b init tieRule repeatRule
      (ω.1, ω.2.1, ω.2.2, fun _ _ => true) with ⟨tieSched, repSched, heq⟩
  refine ⟨?_, ?_, ?_⟩
  · intro st a
    simpa only [storedCertainExitRun, heq] using
      cyclicRun_pathwise_all_pairs_diverge rule hM5 hb init tieSched repSched
        (ω.1, ω.2.1, ω.2.2, fun _ _ => true) hinf1 hinf2 hgc1 hgc2 st a
  · intro hGS
    simpa only [storedCertainExitRun, heq] using
      cyclicRun_pathwise_nonconvergence rule hM5 hb init tieSched repSched
        (ω.1, ω.2.1, ω.2.2, fun _ _ => true) hinf1 hinf2 hslln1 hslln2 hGS
  · intro hbalg hHL
    simpa only [storedCertainExitRun, heq] using
      cyclicRun_pathwise_algebraic rule hM5 hb hbalg init tieSched repSched
        (ω.1, ω.2.1, ω.2.2, fun _ _ => true) hinf1 hinf2 hslln1 hslln2 hHL

end McUcbCounterexample
