/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import McUcbCounterexample.Mdp

set_option autoImplicit false

@[expose] public section

open Filter Topology

namespace McUcbCounterexample

/-- A history-dependent randomized policy assigns to each finite state-action history `h`
and current state `st` a probability `probFalse h st ∈ [0, 1]` of choosing action `false`
(and `1 - probFalse h st` of choosing action `true`). -/
structure HistRandPolicy where
  probFalse : List (CyclicState × Bool) → CyclicState → ℝ
  prob_nonneg : ∀ h st, 0 ≤ probFalse h st
  prob_le_one : ∀ h st, probFalse h st ≤ 1

/-- Finite-horizon (`k`-step) expected cumulative reward of a history-dependent randomized
policy `π` starting from state `st` after history `h`. -/
noncomputable def policyValFin (π : HistRandPolicy) :
    ℕ → List (CyclicState × Bool) → CyclicState → ℝ
  | 0, _, _ => 0
  | k + 1, h, st =>
    let p := π.probFalse h st
    p * (cyclicReward st false + cyclicExpected (policyValFin π k ((st, false) :: h)) st false) +
      (1 - p) * (cyclicReward st true + cyclicExpected (policyValFin π k ((st, true) :: h)) st true)

/-- Finite-horizon (`k`-step) expected episode duration of a history-dependent randomized
policy `π` starting from state `st` after history `h`. -/
noncomputable def policyLenFin (π : HistRandPolicy) :
    ℕ → List (CyclicState × Bool) → CyclicState → ℝ
  | 0, _, _ => 0
  | k + 1, h, st =>
    let p := π.probFalse h st
    1 + p * cyclicExpected (policyLenFin π k ((st, false) :: h)) st false +
      (1 - p) * cyclicExpected (policyLenFin π k ((st, true) :: h)) st true

/-- Uncapped expected cumulative reward `V^π(st) = sup_k V^π_k(st)` of a history-dependent
randomized policy `π` from state `st`. -/
noncomputable def policyVal (π : HistRandPolicy) (st : CyclicState) : ℝ :=
  ⨆ k : ℕ, policyValFin π k [] st

/-- Uncapped expected episode duration `L^π(st) = sup_k L^π_k(st)` of a history-dependent
randomized policy `π` from state `st`. -/
noncomputable def policyLen (π : HistRandPolicy) (st : CyclicState) : ℝ :=
  ⨆ k : ℕ, policyLenFin π k [] st

/-- Optimal stationary deterministic policy `π*` (always selects action `false`). -/
def optHistPolicy : HistRandPolicy where
  probFalse _ _ := 1
  prob_nonneg _ _ := zero_le_one
  prob_le_one _ _ := le_refl 1

private lemma cyclicExpected_mono {f g : CyclicState → ℝ} (hfg : ∀ x, f x ≤ g x)
    (st : CyclicState) (a : Bool) :
    cyclicExpected f st a ≤ cyclicExpected g st a := by
  unfold cyclicExpected
  have hnn := cyclicTrans_nonneg st a
  gcongr <;> first | exact hnn _ | exact hfg _

private lemma cyclicReward_nonneg (st : CyclicState) (a : Bool) :
    0 ≤ cyclicReward st a := by
  have h1 : (0 : ℝ) ≤ branchScale false := by unfold branchScale; norm_num
  have h2 : (0 : ℝ) ≤ branchScale true := le_trans (by norm_num) branchScale_true_ge_one
  cases st <;> cases a <;> simp [cyclicReward] <;> linarith

private lemma policyValFin_nonneg (π : HistRandPolicy) (k : ℕ) :
    ∀ h st, 0 ≤ policyValFin π k h st := by
  induction k with
  | zero => intro _ _; simp [policyValFin]
  | succ k ih =>
    intro h st
    unfold policyValFin
    have hp0 := π.prob_nonneg h st
    have hp1 := π.prob_le_one h st
    have hr0 := cyclicReward_nonneg st false
    have hr1 := cyclicReward_nonneg st true
    have he0 : 0 ≤ cyclicExpected (policyValFin π k ((st, false) :: h)) st false := by
      have := cyclicExpected_mono (ih ((st, false) :: h)) st false
      simpa [cyclicExpected] using this
    have he1 : 0 ≤ cyclicExpected (policyValFin π k ((st, true) :: h)) st true := by
      have := cyclicExpected_mono (ih ((st, true) :: h)) st true
      simpa [cyclicExpected] using this
    nlinarith

private lemma policyValFin_mono (π : HistRandPolicy) :
    ∀ k h st, policyValFin π k h st ≤ policyValFin π (k + 1) h st := by
  intro k
  induction k with
  | zero => intro h st; exact policyValFin_nonneg π 1 h st
  | succ k ih =>
    intro h st
    unfold policyValFin
    have hp0 := π.prob_nonneg h st
    have hp1 := π.prob_le_one h st
    have he0 := cyclicExpected_mono (ih ((st, false) :: h)) st false
    have he1 := cyclicExpected_mono (ih ((st, true) :: h)) st true
    nlinarith

private lemma policyLenFin_nonneg (π : HistRandPolicy) (k : ℕ) :
    ∀ h st, 0 ≤ policyLenFin π k h st := by
  induction k with
  | zero => intro _ _; simp [policyLenFin]
  | succ k ih =>
    intro h st
    unfold policyLenFin
    have hp0 := π.prob_nonneg h st
    have hp1 := π.prob_le_one h st
    have he0 : 0 ≤ cyclicExpected (policyLenFin π k ((st, false) :: h)) st false := by
      have := cyclicExpected_mono (ih ((st, false) :: h)) st false
      simpa [cyclicExpected] using this
    have he1 : 0 ≤ cyclicExpected (policyLenFin π k ((st, true) :: h)) st true := by
      have := cyclicExpected_mono (ih ((st, true) :: h)) st true
      simpa [cyclicExpected] using this
    nlinarith

private lemma policyLenFin_mono (π : HistRandPolicy) :
    ∀ k h st, policyLenFin π k h st ≤ policyLenFin π (k + 1) h st := by
  intro k
  induction k with
  | zero => intro h st; exact policyLenFin_nonneg π 1 h st
  | succ k ih =>
    intro h st
    unfold policyLenFin
    have hp0 := π.prob_nonneg h st
    have hp1 := π.prob_le_one h st
    have he0 := cyclicExpected_mono (ih ((st, false) :: h)) st false
    have he1 := cyclicExpected_mono (ih ((st, true) :: h)) st true
    nlinarith

private lemma cyclicVStar_nonneg (st : CyclicState) : 0 ≤ cyclicVStar st := by
  have h1 : (0 : ℝ) ≤ branchScale false := by unfold branchScale; norm_num
  have h2 : (0 : ℝ) ≤ branchScale true := le_trans (by norm_num) branchScale_true_ge_one
  cases st <;> simp [cyclicVStar] <;> linarith

private lemma cyclicMaxExpLen_nonneg (st : CyclicState) : 0 ≤ cyclicMaxExpLen st := by
  cases st <;> simp [cyclicMaxExpLen] <;> norm_num

/-- Finite-horizon Bellman dominance: every history-dependent randomized policy `π`
satisfies `V^π_k(st) ≤ V*(st)` for all horizons `k`, histories `h`, and states `st`. -/
theorem policyValFin_le_vStar (π : HistRandPolicy) (k : ℕ) :
    ∀ h st, policyValFin π k h st ≤ cyclicVStar st := by
  induction k with
  | zero => intro _ st; simpa [policyValFin] using cyclicVStar_nonneg st
  | succ k ih =>
    intro h st
    unfold policyValFin
    have hp0 := π.prob_nonneg h st
    have hp1 := π.prob_le_one h st
    have hq0 : cyclicReward st false + cyclicExpected (policyValFin π k ((st, false) :: h)) st false ≤
        cyclicQStar st false := by
      rw [cyclicQStar_eq_bellman]
      linarith [cyclicExpected_mono (ih ((st, false) :: h)) st false]
    have hq1 : cyclicReward st true + cyclicExpected (policyValFin π k ((st, true) :: h)) st true ≤
        cyclicQStar st true := by
      rw [cyclicQStar_eq_bellman]
      linarith [cyclicExpected_mono (ih ((st, true) :: h)) st true]
    have hbell := cyclic_mdp_bellman_and_properness.1 st
    have hm0 : cyclicQStar st false ≤ cyclicVStar st := by rw [hbell]; exact le_max_left _ _
    have hm1 : cyclicQStar st true ≤ cyclicVStar st := by rw [hbell]; exact le_max_right _ _
    nlinarith

/-- Finite-horizon duration dominance: every history-dependent randomized policy `π`
satisfies `L^π_k(st) ≤ cyclicMaxExpLen st ≤ 7` for all horizons `k`, histories `h`, and states `st`. -/
theorem policyLenFin_le_maxExpLen (π : HistRandPolicy) (k : ℕ) :
    ∀ h st, policyLenFin π k h st ≤ cyclicMaxExpLen st := by
  induction k with
  | zero => intro _ st; simpa [policyLenFin] using cyclicMaxExpLen_nonneg st
  | succ k ih =>
    intro h st
    unfold policyLenFin
    have hp0 := π.prob_nonneg h st
    have hp1 := π.prob_le_one h st
    have hl0 : 1 + cyclicExpected (policyLenFin π k ((st, false) :: h)) st false ≤
        cyclicMaxExpLen st := by
      have hb := cyclicMaxExpLen_bellman st false
      linarith [cyclicExpected_mono (ih ((st, false) :: h)) st false]
    have hl1 : 1 + cyclicExpected (policyLenFin π k ((st, true) :: h)) st true ≤
        cyclicMaxExpLen st := by
      have hb := cyclicMaxExpLen_bellman st true
      linarith [cyclicExpected_mono (ih ((st, true) :: h)) st true]
    nlinarith

private lemma policyValFin_opt_succ (k : ℕ) (h : List (CyclicState × Bool)) (st : CyclicState) :
    policyValFin optHistPolicy (k + 1) h st =
      cyclicReward st false + cyclicExpected (policyValFin optHistPolicy k ((st, false) :: h)) st false := by
  rw [policyValFin]
  change (1 : ℝ) * _ + (1 - 1) * _ = _
  ring

private lemma optHistPolicy_val_w (k : ℕ) (h : List (CyclicState × Bool)) :
    policyValFin optHistPolicy k h .w = 0 := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    rw [policyValFin_opt_succ]
    simp [cyclicReward, cyclicExpected, cyclicTrans, ih]

private lemma optHistPolicy_val_h1 (k : ℕ) (h : List (CyclicState × Bool)) :
    policyValFin optHistPolicy (k + 1) h .h1 = branchScale false := by
  rw [policyValFin_opt_succ]
  simp [cyclicReward, cyclicExpected, cyclicTrans, optHistPolicy_val_w]

private lemma optHistPolicy_val_h2 (k : ℕ) (h : List (CyclicState × Bool)) :
    policyValFin optHistPolicy (k + 1) h .h2 = branchScale true := by
  rw [policyValFin_opt_succ]
  simp [cyclicReward, cyclicExpected, cyclicTrans, optHistPolicy_val_w]

private lemma optHistPolicy_val_y1 (k : ℕ) (h : List (CyclicState × Bool)) :
    policyValFin optHistPolicy (k + 2) h .y1 = (3 / 2 : ℝ) * branchScale false := by
  rw [policyValFin_opt_succ]
  simp [cyclicReward, cyclicExpected, cyclicTrans, optHistPolicy_val_h1, optHistPolicy_val_w]
  ring

private lemma optHistPolicy_val_y2 (k : ℕ) (h : List (CyclicState × Bool)) :
    policyValFin optHistPolicy (k + 2) h .y2 = (3 / 2 : ℝ) * branchScale true := by
  rw [policyValFin_opt_succ]
  simp [cyclicReward, cyclicExpected, cyclicTrans, optHistPolicy_val_h2, optHistPolicy_val_w]
  ring

private lemma optHistPolicy_val_ge_five (h : List (CyclicState × Bool)) (st : CyclicState) :
    policyValFin optHistPolicy 5 h st = cyclicVStar st := by
  cases st with
  | w => exact optHistPolicy_val_w 5 h
  | h1 => exact optHistPolicy_val_h1 4 h
  | h2 => exact optHistPolicy_val_h2 4 h
  | y1 => exact optHistPolicy_val_y1 3 h
  | y2 => exact optHistPolicy_val_y2 3 h
  | z1 =>
    rw [policyValFin_opt_succ]
    simp [cyclicReward, cyclicExpected, cyclicTrans, optHistPolicy_val_y1 2, cyclicVStar]
  | z2 =>
    rw [policyValFin_opt_succ]
    simp [cyclicReward, cyclicExpected, cyclicTrans, optHistPolicy_val_y2 2, cyclicVStar]
  | x1 =>
    rw [policyValFin_opt_succ]
    simp [cyclicReward, cyclicExpected, cyclicTrans, optHistPolicy_val_y1 2, cyclicVStar]
  | x2 =>
    rw [policyValFin_opt_succ]
    simp [cyclicReward, cyclicExpected, cyclicTrans, optHistPolicy_val_y2 2, cyclicVStar]
  | s =>
    have hx1 : ∀ h', policyValFin optHistPolicy 4 h' .x1 = 1 + (3 / 2 : ℝ) * branchScale false := by
      intro h'
      rw [policyValFin_opt_succ]
      simp [cyclicReward, cyclicExpected, cyclicTrans, optHistPolicy_val_y1 1]
    have hx2 : ∀ h', policyValFin optHistPolicy 4 h' .x2 = 1 + (3 / 2 : ℝ) * branchScale true := by
      intro h'
      rw [policyValFin_opt_succ]
      simp [cyclicReward, cyclicExpected, cyclicTrans, optHistPolicy_val_y2 1]
    rw [policyValFin_opt_succ]
    simp [cyclicReward, cyclicExpected, cyclicTrans, hx1, hx2, cyclicVStar]
    ring

/-- Uncapped optimality over all history-dependent randomized policies:
1. For every `π : HistRandPolicy` and state `st`, `policyVal π st ≤ cyclicVStar st` and
   `policyLen π st ≤ cyclicMaxExpLen st ≤ 7`.
2. `cyclicVStar st` is attained by `optHistPolicy` (so `V*(st) = max_π V^π(st)` over all
   history-dependent randomized policies).
3. Forced first-action optimality: for every `π`, state `st`, and action `a`,
   `r(st, a) + E_{s' ~ P(st, a)}[V^π(s')] ≤ Q*(st, a)`, with equality at `optHistPolicy`. -/
theorem cyclicVStar_optimal_histRandPolicy (st : CyclicState) :
    IsGreatest (Set.range (fun π : HistRandPolicy => policyVal π st)) (cyclicVStar st) ∧
    (∀ π : HistRandPolicy, policyLen π st ≤ cyclicMaxExpLen st ∧ policyLen π st ≤ 7) ∧
    (∀ (π : HistRandPolicy) (a : Bool),
      cyclicReward st a + cyclicExpected (policyVal π) st a ≤ cyclicQStar st a) ∧
    (∀ a : Bool,
      cyclicReward st a + cyclicExpected (policyVal optHistPolicy) st a = cyclicQStar st a) := by
  have hval_le : ∀ π : HistRandPolicy, ∀ s : CyclicState, policyVal π s ≤ cyclicVStar s := by
    intro π s
    unfold policyVal
    exact ciSup_le (fun k => policyValFin_le_vStar π k [] s)
  have hopt_eq : ∀ s : CyclicState, policyVal optHistPolicy s = cyclicVStar s := by
    intro s
    apply le_antisymm (hval_le optHistPolicy s)
    unfold policyVal
    have hbdd : BddAbove (Set.range (fun k : ℕ => policyValFin optHistPolicy k [] s)) :=
      ⟨cyclicVStar s, by rintro _ ⟨k, rfl⟩; exact policyValFin_le_vStar optHistPolicy k [] s⟩
    rw [← optHistPolicy_val_ge_five [] s]
    exact le_ciSup hbdd 5
  refine ⟨⟨⟨optHistPolicy, hopt_eq st⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨π, rfl⟩
    exact hval_le π st
  · intro π
    have h1 : policyLen π st ≤ cyclicMaxExpLen st := by
      unfold policyLen
      exact ciSup_le (fun k => policyLenFin_le_maxExpLen π k [] st)
    exact ⟨h1, le_trans h1 (cyclic_mdp_bellman_and_properness.2.2.2.2 st)⟩
  · intro π a
    rw [cyclicQStar_eq_bellman]
    linarith [cyclicExpected_mono (hval_le π) st a]
  · intro a
    rw [cyclicQStar_eq_bellman]
    have heq : cyclicExpected (policyVal optHistPolicy) st a = cyclicExpected cyclicVStar st a := by
      unfold cyclicExpected
      simp only [hopt_eq]
    rw [heq]

/-! ### Full policy-level optimality family, survival tails, reachability, and revisit probability -/

/-- Exact probability under history-dependent randomized policy `π` (starting from `st` after
history `h`) that the episode has not yet terminated after `k` actions (`T > k`). -/
noncomputable def policySurviveProb (π : HistRandPolicy) :
    ℕ → List (CyclicState × Bool) → CyclicState → ℝ
  | 0, _, _ => 1
  | k + 1, h, st =>
    let p := π.probFalse h st
    p * cyclicExpected (policySurviveProb π k ((st, false) :: h)) st false +
      (1 - p) * cyclicExpected (policySurviveProb π k ((st, true) :: h)) st true

/-- Exact probability under `π` (starting from `st` after history `h`) of reaching state `w`
within at most `k` actions. -/
noncomputable def policyReachWProb (π : HistRandPolicy) :
    ℕ → List (CyclicState × Bool) → CyclicState → ℝ
  | 0, _, st => if st = .w then 1 else 0
  | k + 1, h, st =>
    if st = .w then 1
    else
      let p := π.probFalse h st
      p * cyclicExpected (policyReachWProb π k ((st, false) :: h)) st false +
        (1 - p) * cyclicExpected (policyReachWProb π k ((st, true) :: h)) st true

/-- Exact probability under `π` (starting from `st` after history `h`) of visiting state `w`
at least twice (reaching `w` and taking a `w → w` transition) within at most `k` actions. -/
noncomputable def policyRevisitWProb (π : HistRandPolicy) :
    ℕ → List (CyclicState × Bool) → CyclicState → ℝ
  | 0, _, _ => 0
  | k + 1, h, st =>
    if st = .w then
      let p := π.probFalse h .w
      p * cyclicTrans .w false (some .w) + (1 - p) * cyclicTrans .w true (some .w)
    else
      let p := π.probFalse h st
      p * cyclicExpected (policyRevisitWProb π k ((st, false) :: h)) st false +
        (1 - p) * cyclicExpected (policyRevisitWProb π k ((st, true) :: h)) st true

private lemma cyclicExpected_add (f g : CyclicState → ℝ) (st : CyclicState) (a : Bool) :
    cyclicExpected (fun s => f s + g s) st a = cyclicExpected f st a + cyclicExpected g st a := by
  unfold cyclicExpected
  ring

private lemma cyclicExpected_sum {ι : Type*} (S : Finset ι) (f : ι → CyclicState → ℝ)
    (st : CyclicState) (a : Bool) :
    cyclicExpected (fun s => ∑ i ∈ S, f i s) st a =
      ∑ i ∈ S, cyclicExpected (f i) st a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cyclicExpected]
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    rw [cyclicExpected_add, ih]

private lemma cyclicExpected_w (f : CyclicState → ℝ) (a : Bool) :
    cyclicExpected f .w a = (1 / 2 : ℝ) * f .w := by
  cases a <;> simp [cyclicExpected, cyclicTrans]

private lemma cyclicExpected_h1 (f : CyclicState → ℝ) (a : Bool) :
    cyclicExpected f .h1 a = f .w := by
  cases a <;> simp [cyclicExpected, cyclicTrans]

private lemma cyclicExpected_h2 (f : CyclicState → ℝ) (a : Bool) :
    cyclicExpected f .h2 a = f .w := by
  cases a <;> simp [cyclicExpected, cyclicTrans]

private lemma cyclicExpected_y1_false (f : CyclicState → ℝ) :
    cyclicExpected f .y1 false = (1 / 2 : ℝ) * f .h1 + (1 / 2 : ℝ) * f .w := by
  simp [cyclicExpected, cyclicTrans]

private lemma cyclicExpected_y1_true (f : CyclicState → ℝ) :
    cyclicExpected f .y1 true = f .w := by
  simp [cyclicExpected, cyclicTrans]

private lemma cyclicExpected_y2_false (f : CyclicState → ℝ) :
    cyclicExpected f .y2 false = (1 / 2 : ℝ) * f .h2 + (1 / 2 : ℝ) * f .w := by
  simp [cyclicExpected, cyclicTrans]

private lemma cyclicExpected_y2_true (f : CyclicState → ℝ) :
    cyclicExpected f .y2 true = f .w := by
  simp [cyclicExpected, cyclicTrans]

private lemma cyclicExpected_z1 (f : CyclicState → ℝ) (a : Bool) :
    cyclicExpected f .z1 a = f .y1 := by
  cases a <;> simp [cyclicExpected, cyclicTrans]

private lemma cyclicExpected_z2 (f : CyclicState → ℝ) (a : Bool) :
    cyclicExpected f .z2 a = f .y2 := by
  cases a <;> simp [cyclicExpected, cyclicTrans]

private lemma cyclicExpected_x1_false (f : CyclicState → ℝ) :
    cyclicExpected f .x1 false = f .y1 := by
  simp [cyclicExpected, cyclicTrans]

private lemma cyclicExpected_x1_true (f : CyclicState → ℝ) :
    cyclicExpected f .x1 true = f .z1 := by
  simp [cyclicExpected, cyclicTrans]

private lemma cyclicExpected_x2_false (f : CyclicState → ℝ) :
    cyclicExpected f .x2 false = f .y2 := by
  simp [cyclicExpected, cyclicTrans]

private lemma cyclicExpected_x2_true (f : CyclicState → ℝ) :
    cyclicExpected f .x2 true = f .z2 := by
  simp [cyclicExpected, cyclicTrans]

private lemma cyclicExpected_s (f : CyclicState → ℝ) (a : Bool) :
    cyclicExpected f .s a = (1 / 2 : ℝ) * f .x1 + (1 / 2 : ℝ) * f .x2 := by
  cases a <;> simp [cyclicExpected, cyclicTrans]

/-- Tail-sum identity: for every history-dependent randomized policy `π`, horizon `k`, history `h`,
and state `st`, `L^π_k(st) = ∑_{j < k} P^π(T > j)`. -/
theorem policyLenFin_eq_sum_survive (π : HistRandPolicy) (k : ℕ) :
    ∀ h st, policyLenFin π k h st = ∑ j ∈ Finset.range k, policySurviveProb π j h st := by
  induction k with
  | zero => intro _ _; simp [policyLenFin]
  | succ k ih =>
    intro h st
    rw [Finset.sum_range_succ']
    simp only [policyLenFin, policySurviveProb]
    have h0 : cyclicExpected (policyLenFin π k ((st, false) :: h)) st false =
        ∑ j ∈ Finset.range k, cyclicExpected (policySurviveProb π j ((st, false) :: h)) st false := by
      have hf : policyLenFin π k ((st, false) :: h) =
          fun s => ∑ j ∈ Finset.range k, policySurviveProb π j ((st, false) :: h) s := by
        funext s; exact ih ((st, false) :: h) s
      rw [hf, cyclicExpected_sum]
    have h1 : cyclicExpected (policyLenFin π k ((st, true) :: h)) st true =
        ∑ j ∈ Finset.range k, cyclicExpected (policySurviveProb π j ((st, true) :: h)) st true := by
      have hf : policyLenFin π k ((st, true) :: h) =
          fun s => ∑ j ∈ Finset.range k, policySurviveProb π j ((st, true) :: h) s := by
        funext s; exact ih ((st, true) :: h) s
      rw [hf, cyclicExpected_sum]
    rw [h0, h1, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib, add_comm]

/-- At state `w`, the `k`-step survival probability is identically `(1 / 2)^k` under every policy. -/
theorem policySurviveProb_w (π : HistRandPolicy) (k : ℕ) :
    ∀ h, policySurviveProb π k h .w = (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => intro _; simp [policySurviveProb]
  | succ k ih =>
    intro h
    rw [policySurviveProb, cyclicExpected_w, cyclicExpected_w, ih, ih]
    ring

private lemma policySurviveProb_nonneg (π : HistRandPolicy) (k : ℕ) :
    ∀ h st, 0 ≤ policySurviveProb π k h st := by
  induction k with
  | zero => intro _ _; simp [policySurviveProb]
  | succ k ih =>
    intro h st
    rw [policySurviveProb]
    have hp0 := π.prob_nonneg h st
    have hp1 := π.prob_le_one h st
    have he0 : 0 ≤ cyclicExpected (policySurviveProb π k ((st, false) :: h)) st false := by
      have := cyclicExpected_mono (ih ((st, false) :: h)) st false
      simpa [cyclicExpected] using this
    have he1 : 0 ≤ cyclicExpected (policySurviveProb π k ((st, true) :: h)) st true := by
      have := cyclicExpected_mono (ih ((st, true) :: h)) st true
      simpa [cyclicExpected] using this
    nlinarith

/-- Unbounded episode length lower bound: for every policy `π`, every horizon `k`, every history `h`,
and every state `st`, `P^π(T > k) ≥ (1 / 2)^k > 0`. -/
theorem policySurviveProb_ge_pow_half (π : HistRandPolicy) (k : ℕ) :
    ∀ h st, (1 / 2 : ℝ) ^ k ≤ policySurviveProb π k h st := by
  induction k with
  | zero => intro _ _; simp [policySurviveProb]
  | succ k ih =>
    intro h st
    rw [policySurviveProb]
    have hp0 := π.prob_nonneg h st
    have hp1 := π.prob_le_one h st
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    have hconst : ∀ a, (1 / 2 : ℝ) ^ (k + 1) ≤
        cyclicExpected (fun _ => (1 / 2 : ℝ) ^ k) st a := by
      intro a
      rw [pow_succ]
      cases st with
      | s => rw [cyclicExpected_s]; linarith
      | x1 => cases a <;> simp [cyclicExpected_x1_false, cyclicExpected_x1_true] <;> linarith
      | x2 => cases a <;> simp [cyclicExpected_x2_false, cyclicExpected_x2_true] <;> linarith
      | z1 => rw [cyclicExpected_z1]; linarith
      | z2 => rw [cyclicExpected_z2]; linarith
      | y1 => cases a
              · rw [cyclicExpected_y1_false]; linarith
              · rw [cyclicExpected_y1_true]; linarith
      | y2 => cases a
              · rw [cyclicExpected_y2_false]; linarith
              · rw [cyclicExpected_y2_true]; linarith
      | h1 => rw [cyclicExpected_h1]; linarith
      | h2 => rw [cyclicExpected_h2]; linarith
      | w => rw [cyclicExpected_w]; linarith
    have he0 : (1 / 2 : ℝ) ^ (k + 1) ≤
        cyclicExpected (policySurviveProb π k ((st, false) :: h)) st false :=
      le_trans (hconst false) (cyclicExpected_mono (ih ((st, false) :: h)) st false)
    have he1 : (1 / 2 : ℝ) ^ (k + 1) ≤
        cyclicExpected (policySurviveProb π k ((st, true) :: h)) st true :=
      le_trans (hconst true) (cyclicExpected_mono (ih ((st, true) :: h)) st true)
    nlinarith

private lemma policySurviveProb_le_pow_half_h1 (π : HistRandPolicy) (k : ℕ) (h : List (CyclicState × Bool)) :
    policySurviveProb π (k + 1) h .h1 ≤ (1 / 2 : ℝ) ^ k := by
  rw [policySurviveProb, cyclicExpected_h1, cyclicExpected_h1, policySurviveProb_w, policySurviveProb_w]
  linarith

private lemma policySurviveProb_le_pow_half_h2 (π : HistRandPolicy) (k : ℕ) (h : List (CyclicState × Bool)) :
    policySurviveProb π (k + 1) h .h2 ≤ (1 / 2 : ℝ) ^ k := by
  rw [policySurviveProb, cyclicExpected_h2, cyclicExpected_h2, policySurviveProb_w, policySurviveProb_w]
  linarith

private lemma policySurviveProb_le_pow_half_y1 (π : HistRandPolicy) (k : ℕ) (h : List (CyclicState × Bool)) :
    policySurviveProb π (k + 2) h .y1 ≤ (1 / 2 : ℝ) ^ k := by
  rw [policySurviveProb, cyclicExpected_y1_false, cyclicExpected_y1_true,
    policySurviveProb_w, policySurviveProb_w]
  have hp0 := π.prob_nonneg h .y1
  have hp1 := π.prob_le_one h .y1
  have hh := policySurviveProb_le_pow_half_h1 π k ((.y1, false) :: h)
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by rw [pow_succ]; linarith
  nlinarith

private lemma policySurviveProb_le_pow_half_y2 (π : HistRandPolicy) (k : ℕ) (h : List (CyclicState × Bool)) :
    policySurviveProb π (k + 2) h .y2 ≤ (1 / 2 : ℝ) ^ k := by
  rw [policySurviveProb, cyclicExpected_y2_false, cyclicExpected_y2_true,
    policySurviveProb_w, policySurviveProb_w]
  have hp0 := π.prob_nonneg h .y2
  have hp1 := π.prob_le_one h .y2
  have hh := policySurviveProb_le_pow_half_h2 π k ((.y2, false) :: h)
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by rw [pow_succ]; linarith
  nlinarith

private lemma policySurviveProb_le_pow_half_z1 (π : HistRandPolicy) (k : ℕ) (h : List (CyclicState × Bool)) :
    policySurviveProb π (k + 3) h .z1 ≤ (1 / 2 : ℝ) ^ k := by
  rw [policySurviveProb, cyclicExpected_z1, cyclicExpected_z1]
  have hp0 := π.prob_nonneg h .z1
  have hp1 := π.prob_le_one h .z1
  have h0 := policySurviveProb_le_pow_half_y1 π k ((.z1, false) :: h)
  have h1 := policySurviveProb_le_pow_half_y1 π k ((.z1, true) :: h)
  nlinarith

private lemma policySurviveProb_le_pow_half_z2 (π : HistRandPolicy) (k : ℕ) (h : List (CyclicState × Bool)) :
    policySurviveProb π (k + 3) h .z2 ≤ (1 / 2 : ℝ) ^ k := by
  rw [policySurviveProb, cyclicExpected_z2, cyclicExpected_z2]
  have hp0 := π.prob_nonneg h .z2
  have hp1 := π.prob_le_one h .z2
  have h0 := policySurviveProb_le_pow_half_y2 π k ((.z2, false) :: h)
  have h1 := policySurviveProb_le_pow_half_y2 π k ((.z2, true) :: h)
  nlinarith

private lemma policySurviveProb_le_pow_half_x1 (π : HistRandPolicy) (k : ℕ) (h : List (CyclicState × Bool)) :
    policySurviveProb π (k + 4) h .x1 ≤ (1 / 2 : ℝ) ^ k := by
  rw [policySurviveProb, cyclicExpected_x1_false, cyclicExpected_x1_true]
  have hp0 := π.prob_nonneg h .x1
  have hp1 := π.prob_le_one h .x1
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by rw [pow_succ]; linarith
  have h0 := le_trans (policySurviveProb_le_pow_half_y1 π (k + 1) ((.x1, false) :: h)) hpow
  have h1 := policySurviveProb_le_pow_half_z1 π k ((.x1, true) :: h)
  nlinarith

private lemma policySurviveProb_le_pow_half_x2 (π : HistRandPolicy) (k : ℕ) (h : List (CyclicState × Bool)) :
    policySurviveProb π (k + 4) h .x2 ≤ (1 / 2 : ℝ) ^ k := by
  rw [policySurviveProb, cyclicExpected_x2_false, cyclicExpected_x2_true]
  have hp0 := π.prob_nonneg h .x2
  have hp1 := π.prob_le_one h .x2
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by rw [pow_succ]; linarith
  have h0 := le_trans (policySurviveProb_le_pow_half_y2 π (k + 1) ((.x2, false) :: h)) hpow
  have h1 := policySurviveProb_le_pow_half_z2 π k ((.x2, true) :: h)
  nlinarith

/-- Geometric survival upper bound from every state: `P^π(T > k + 5) ≤ (1 / 2)^k`. -/
theorem policySurviveProb_le_pow_half_shift (π : HistRandPolicy) (k : ℕ)
    (h : List (CyclicState × Bool)) (st : CyclicState) :
    policySurviveProb π (k + 5) h st ≤ (1 / 2 : ℝ) ^ k := by
  have hdec : ∀ m : ℕ, (1 / 2 : ℝ) ^ (k + m) ≤ (1 / 2 : ℝ) ^ k := fun m => by
    rw [pow_add]
    have h1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    nlinarith
  cases st with
  | w => rw [policySurviveProb_w]; exact hdec 5
  | h1 => exact le_trans (policySurviveProb_le_pow_half_h1 π (k + 4) h) (hdec 4)
  | h2 => exact le_trans (policySurviveProb_le_pow_half_h2 π (k + 4) h) (hdec 4)
  | y1 => exact le_trans (policySurviveProb_le_pow_half_y1 π (k + 3) h) (hdec 3)
  | y2 => exact le_trans (policySurviveProb_le_pow_half_y2 π (k + 3) h) (hdec 3)
  | z1 => exact le_trans (policySurviveProb_le_pow_half_z1 π (k + 2) h) (hdec 2)
  | z2 => exact le_trans (policySurviveProb_le_pow_half_z2 π (k + 2) h) (hdec 2)
  | x1 => exact le_trans (policySurviveProb_le_pow_half_x1 π (k + 1) h) (hdec 1)
  | x2 => exact le_trans (policySurviveProb_le_pow_half_x2 π (k + 1) h) (hdec 1)
  | s =>
    rw [policySurviveProb, cyclicExpected_s, cyclicExpected_s]
    have hp0 := π.prob_nonneg h .s
    have hp1 := π.prob_le_one h .s
    have hx10 := policySurviveProb_le_pow_half_x1 π k ((.s, false) :: h)
    have hx20 := policySurviveProb_le_pow_half_x2 π k ((.s, false) :: h)
    have hx11 := policySurviveProb_le_pow_half_x1 π k ((.s, true) :: h)
    have hx21 := policySurviveProb_le_pow_half_x2 π k ((.s, true) :: h)
    nlinarith

/-- Almost-sure termination under every history-dependent randomized policy from every state. -/
theorem policySurviveProb_tendsto_zero (π : HistRandPolicy) (st : CyclicState) :
    Tendsto (fun k : ℕ => policySurviveProb π k [] st) atTop (nhds 0) := by
  have hshift : Tendsto (fun k : ℕ => policySurviveProb π (k + 5) [] st) atTop (nhds 0) :=
    squeeze_zero (fun k => policySurviveProb_nonneg π (k + 5) [] st)
      (fun k => policySurviveProb_le_pow_half_shift π k [] st)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact (tendsto_add_atTop_iff_nat 5).mp hshift

/-- Every policy reaches state `w` within at most 5 actions with probability `1` from every state. -/
theorem policyReachWProb_ge_five (π : HistRandPolicy) (k : ℕ) (h : List (CyclicState × Bool))
    (st : CyclicState) :
    policyReachWProb π (k + 5) h st = 1 := by
  have hw : ∀ m h', policyReachWProb π m h' .w = 1 := fun m h' => by
    cases m <;> rfl
  have hh1 : ∀ m h', policyReachWProb π (m + 1) h' .h1 = 1 := fun m h' => by
    rw [policyReachWProb]; dsimp only; rw [if_neg (by decide), cyclicExpected_h1, cyclicExpected_h1, hw, hw]; ring
  have hh2 : ∀ m h', policyReachWProb π (m + 1) h' .h2 = 1 := fun m h' => by
    rw [policyReachWProb]; dsimp only; rw [if_neg (by decide), cyclicExpected_h2, cyclicExpected_h2, hw, hw]; ring
  have hy1 : ∀ m h', policyReachWProb π (m + 2) h' .y1 = 1 := fun m h' => by
    rw [policyReachWProb]; dsimp only; rw [if_neg (by decide), cyclicExpected_y1_false, cyclicExpected_y1_true, hh1, hw, hw]; ring
  have hy2 : ∀ m h', policyReachWProb π (m + 2) h' .y2 = 1 := fun m h' => by
    rw [policyReachWProb]; dsimp only; rw [if_neg (by decide), cyclicExpected_y2_false, cyclicExpected_y2_true, hh2, hw, hw]; ring
  have hz1 : ∀ m h', policyReachWProb π (m + 3) h' .z1 = 1 := fun m h' => by
    rw [policyReachWProb]; dsimp only; rw [if_neg (by decide), cyclicExpected_z1, cyclicExpected_z1, hy1, hy1]; ring
  have hz2 : ∀ m h', policyReachWProb π (m + 3) h' .z2 = 1 := fun m h' => by
    rw [policyReachWProb]; dsimp only; rw [if_neg (by decide), cyclicExpected_z2, cyclicExpected_z2, hy2, hy2]; ring
  have hx1 : ∀ m h', policyReachWProb π (m + 4) h' .x1 = 1 := fun m h' => by
    rw [policyReachWProb]; dsimp only; rw [if_neg (by decide), cyclicExpected_x1_false, cyclicExpected_x1_true, hy1 (m + 1), hz1]; ring
  have hx2 : ∀ m h', policyReachWProb π (m + 4) h' .x2 = 1 := fun m h' => by
    rw [policyReachWProb]; dsimp only; rw [if_neg (by decide), cyclicExpected_x2_false, cyclicExpected_x2_true, hy2 (m + 1), hz2]; ring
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
    rw [policyReachWProb]; dsimp only
    rw [if_neg (by decide), cyclicExpected_s, cyclicExpected_s, hx1 k, hx2 k, hx1 k, hx2 k]
    ring

/-- Every policy revisits state `w` with exact probability `1 / 2` from every state (non-OPFF). -/
theorem policyRevisitWProb_ge_six (π : HistRandPolicy) (k : ℕ) (h : List (CyclicState × Bool))
    (st : CyclicState) :
    policyRevisitWProb π (k + 6) h st = 1 / 2 := by
  have hw : ∀ m h', policyRevisitWProb π (m + 1) h' .w = 1 / 2 := fun m h' => by
    rw [policyRevisitWProb]; simp [cyclicTrans]; ring
  have hh1 : ∀ m h', policyRevisitWProb π (m + 2) h' .h1 = 1 / 2 := fun m h' => by
    rw [policyRevisitWProb]; dsimp only; rw [if_neg (by decide), cyclicExpected_h1, cyclicExpected_h1, hw, hw]; ring
  have hh2 : ∀ m h', policyRevisitWProb π (m + 2) h' .h2 = 1 / 2 := fun m h' => by
    rw [policyRevisitWProb]; dsimp only; rw [if_neg (by decide), cyclicExpected_h2, cyclicExpected_h2, hw, hw]; ring
  have hy1 : ∀ m h', policyRevisitWProb π (m + 3) h' .y1 = 1 / 2 := fun m h' => by
    rw [policyRevisitWProb]; dsimp only; rw [if_neg (by decide), cyclicExpected_y1_false, cyclicExpected_y1_true, hh1, hw (m + 1), hw (m + 1)]; ring
  have hy2 : ∀ m h', policyRevisitWProb π (m + 3) h' .y2 = 1 / 2 := fun m h' => by
    rw [policyRevisitWProb]; dsimp only; rw [if_neg (by decide), cyclicExpected_y2_false, cyclicExpected_y2_true, hh2, hw (m + 1), hw (m + 1)]; ring
  have hz1 : ∀ m h', policyRevisitWProb π (m + 4) h' .z1 = 1 / 2 := fun m h' => by
    rw [policyRevisitWProb]; dsimp only; rw [if_neg (by decide), cyclicExpected_z1, cyclicExpected_z1, hy1, hy1]; ring
  have hz2 : ∀ m h', policyRevisitWProb π (m + 4) h' .z2 = 1 / 2 := fun m h' => by
    rw [policyRevisitWProb]; dsimp only; rw [if_neg (by decide), cyclicExpected_z2, cyclicExpected_z2, hy2, hy2]; ring
  have hx1 : ∀ m h', policyRevisitWProb π (m + 5) h' .x1 = 1 / 2 := fun m h' => by
    rw [policyRevisitWProb]; dsimp only; rw [if_neg (by decide), cyclicExpected_x1_false, cyclicExpected_x1_true, hy1 (m + 1), hz1]; ring
  have hx2 : ∀ m h', policyRevisitWProb π (m + 5) h' .x2 = 1 / 2 := fun m h' => by
    rw [policyRevisitWProb]; dsimp only; rw [if_neg (by decide), cyclicExpected_x2_false, cyclicExpected_x2_true, hy2 (m + 1), hz2]; ring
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
    rw [policyRevisitWProb]; dsimp only
    rw [if_neg (by decide), cyclicExpected_s, cyclicExpected_s, hx1 k, hx2 k, hx1 k, hx2 k]
    ring

/-- Every history-dependent randomized policy choosing action `false` with probability `1` at
`y1` and `y2` attains `V*` from every state, with all other choices completely arbitrary. -/
theorem policyVal_eq_vStar_of_y_false (π : HistRandPolicy)
    (hy1 : ∀ h, π.probFalse h .y1 = 1) (hy2 : ∀ h, π.probFalse h .y2 = 1)
    (st : CyclicState) :
    policyVal π st = cyclicVStar st := by
  have hw : ∀ k h, policyValFin π k h .w = 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro h; rw [policyValFin, cyclicExpected_w, cyclicExpected_w, ih, ih]
      simp [cyclicReward]
  have hh1 : ∀ k h, policyValFin π (k + 1) h .h1 = branchScale false := fun k h => by
    rw [policyValFin, cyclicExpected_h1, cyclicExpected_h1, hw, hw]; simp only [cyclicReward]; ring
  have hh2 : ∀ k h, policyValFin π (k + 1) h .h2 = branchScale true := fun k h => by
    rw [policyValFin, cyclicExpected_h2, cyclicExpected_h2, hw, hw]; simp only [cyclicReward]; ring
  have hy1v : ∀ k h, policyValFin π (k + 2) h .y1 = (3 / 2 : ℝ) * branchScale false := fun k h => by
    rw [policyValFin, hy1, cyclicExpected_y1_false, cyclicExpected_y1_true, hh1, hw, hw]; simp only [cyclicReward]; ring
  have hy2v : ∀ k h, policyValFin π (k + 2) h .y2 = (3 / 2 : ℝ) * branchScale true := fun k h => by
    rw [policyValFin, hy2, cyclicExpected_y2_false, cyclicExpected_y2_true, hh2, hw, hw]; simp only [cyclicReward]; ring
  have hz1v : ∀ k h, policyValFin π (k + 3) h .z1 = 1 + (3 / 2 : ℝ) * branchScale false := fun k h => by
    rw [policyValFin, cyclicExpected_z1, cyclicExpected_z1, hy1v, hy1v]; simp only [cyclicReward]; ring
  have hz2v : ∀ k h, policyValFin π (k + 3) h .z2 = 1 + (3 / 2 : ℝ) * branchScale true := fun k h => by
    rw [policyValFin, cyclicExpected_z2, cyclicExpected_z2, hy2v, hy2v]; simp only [cyclicReward]; ring
  have hx1v : ∀ k h, policyValFin π (k + 4) h .x1 = 1 + (3 / 2 : ℝ) * branchScale false := fun k h => by
    rw [policyValFin, cyclicExpected_x1_false, cyclicExpected_x1_true, hy1v (k + 1), hz1v]; simp only [cyclicReward]; ring
  have hx2v : ∀ k h, policyValFin π (k + 4) h .x2 = 1 + (3 / 2 : ℝ) * branchScale true := fun k h => by
    rw [policyValFin, cyclicExpected_x2_false, cyclicExpected_x2_true, hy2v (k + 1), hz2v]; simp only [cyclicReward]; ring
  have h5 : policyValFin π 5 [] st = cyclicVStar st := by
    cases st with
    | w => exact hw 5 []
    | h1 => exact hh1 4 []
    | h2 => exact hh2 4 []
    | y1 => exact hy1v 3 []
    | y2 => exact hy2v 3 []
    | z1 => exact hz1v 2 []
    | z2 => exact hz2v 2 []
    | x1 => exact hx1v 1 []
    | x2 => exact hx2v 1 []
    | s =>
      rw [policyValFin, cyclicExpected_s, cyclicExpected_s, hx1v 0, hx2v 0, hx1v 0, hx2v 0]
      simp only [cyclicReward, cyclicVStar]
      ring
  apply le_antisymm (ciSup_le (fun k => policyValFin_le_vStar π k [] st))
  have hbdd : BddAbove (Set.range (fun k : ℕ => policyValFin π k [] st)) :=
    ⟨cyclicVStar st, by rintro _ ⟨k, rfl⟩; exact policyValFin_le_vStar π k [] st⟩
  rw [← h5]
  exact le_ciSup hbdd 5

/-- Full C1 theorem: exact Bellman values, full history-dependent randomized policy optimality
(including the complete family of optimal policies choosing `false` at both `y_i` with all other
choices arbitrary), expected episode length `≤ 7` via tail-sum identity, exact `(1 / 2)^j`
survival at `w`, unbounded episode length (`P^π(T > k) ≥ (1 / 2)^k > 0`), almost-sure
termination (`P^π(T > k) → 0`), probability-1 arrival at `w` within 5 steps, and exact
probability-`1 / 2` revisit of `w` (non-OPFF) under every policy from every state. -/
theorem cyclic_mdp_full_properness_and_optimality :
    (cyclicVStar .w = 0 ∧ cyclicVStar .h1 = branchScale false ∧ cyclicVStar .h2 = branchScale true ∧
      cyclicQStar .y1 false = (3 / 2 : ℝ) * branchScale false ∧ cyclicQStar .y1 true = 0 ∧
      cyclicQStar .y2 false = (3 / 2 : ℝ) * branchScale true ∧ cyclicQStar .y2 true = 0 ∧
      (∀ a : Bool, cyclicQStar .x1 a = 1 + (3 / 2 : ℝ) * branchScale false ∧ (5 / 2 : ℝ) ≤ cyclicQStar .x1 a) ∧
      (∀ a : Bool, cyclicQStar .x2 a = 1 + (3 / 2 : ℝ) * branchScale true ∧ (5 / 2 : ℝ) ≤ cyclicQStar .x2 a)) ∧
    (∀ st : CyclicState,
      cyclicVStar st = max (cyclicQStar st false) (cyclicQStar st true) ∧
      (∀ a : Bool, cyclicQStar st a = cyclicReward st a + cyclicExpected cyclicVStar st a) ∧
      IsGreatest (Set.range (fun π : HistRandPolicy => policyVal π st)) (cyclicVStar st) ∧
      (∀ π : HistRandPolicy, (∀ h, π.probFalse h .y1 = 1) → (∀ h, π.probFalse h .y2 = 1) →
        policyVal π st = cyclicVStar st) ∧
      (∀ (π : HistRandPolicy) (a : Bool),
        cyclicReward st a + cyclicExpected (policyVal π) st a ≤ cyclicQStar st a) ∧
      (∀ a : Bool,
        cyclicReward st a + cyclicExpected (policyVal optHistPolicy) st a = cyclicQStar st a) ∧
      (∀ π : HistRandPolicy,
        policyLen π st ≤ cyclicMaxExpLen st ∧ policyLen π st ≤ 7 ∧
        (∀ k, policyLenFin π k [] st = ∑ j ∈ Finset.range k, policySurviveProb π j [] st) ∧
        (∀ j, policySurviveProb π j [] .w = (1 / 2 : ℝ) ^ j) ∧
        (∀ k, (1 / 2 : ℝ) ^ k ≤ policySurviveProb π k [] st) ∧
        Tendsto (fun k : ℕ => policySurviveProb π k [] st) atTop (nhds 0) ∧
        (∀ k, policyReachWProb π (k + 5) [] st = 1) ∧
        (∀ k, policyRevisitWProb π (k + 6) [] st = 1 / 2))) := by
  have hmdp := cyclic_mdp_bellman_and_properness
  refine ⟨⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [cyclicQStar, cyclicVStar]; ring
  · simp [cyclicQStar, cyclicVStar]
  · simp [cyclicQStar, cyclicVStar]; ring
  · simp [cyclicQStar, cyclicVStar]
  · intro a; exact ⟨hmdp.2.1 a, (hmdp.2.2.2.1 a).1⟩
  · intro a; exact ⟨hmdp.2.2.1 a, (hmdp.2.2.2.1 a).2⟩
  · intro st
    have hopt := cyclicVStar_optimal_histRandPolicy st
    refine ⟨hmdp.1 st, fun a => cyclicQStar_eq_bellman st a, hopt.1,
      fun π hy1 hy2 => policyVal_eq_vStar_of_y_false π hy1 hy2 st,
      hopt.2.2.1, hopt.2.2.2, fun π => ?_⟩
    exact ⟨(hopt.2.1 π).1, (hopt.2.1 π).2,
      fun k => policyLenFin_eq_sum_survive π k [] st,
      fun j => policySurviveProb_w π j [],
      fun k => policySurviveProb_ge_pow_half π k [] st,
      policySurviveProb_tendsto_zero π st,
      fun k => policyReachWProb_ge_five π k [] st,
      fun k => policyRevisitWProb_ge_six π k [] st⟩

end McUcbCounterexample
