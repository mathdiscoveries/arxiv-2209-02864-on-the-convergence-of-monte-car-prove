/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import McUcbCounterexample.Stochastic

set_option autoImplicit false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace McUcbCounterexample

/-- Monte Carlo update rule: first-visit or every-visit. -/
inductive UpdateRule : Type
  | firstVisit
  | everyVisit
  deriving DecidableEq, Repr

/-- Tabular Monte Carlo statistics: visit counts `N` and cumulative returns `sumRet`. -/
structure EpisodeTable where
  N : CyclicState → Bool → ℕ
  sumRet : CyclicState → Bool → ℝ

/-- Initial empty table with zero counts and zero cumulative returns. -/
def EpisodeTable.init : EpisodeTable where
  N := fun _ _ => 0
  sumRet := fun _ _ => 0

/-- Total visit count at state `st`. -/
def EpisodeTable.Ntot (tbl : EpisodeTable) (st : CyclicState) : ℕ :=
  tbl.N st false + tbl.N st true

/-- Empirical mean return at `(st, a)`. -/
noncomputable def EpisodeTable.mean (tbl : EpisodeTable) (st : CyclicState) (a : Bool) : ℝ :=
  tbl.sumRet st a / (tbl.N st a : ℝ)

/-- UCB action selection with untried-action priority `init` and tie-breaker `tie`. -/
noncomputable def pickUcbAction (b : ℝ) (init tie : CyclicState → Bool)
    (tbl : EpisodeTable) (st : CyclicState) : Bool :=
  if tbl.N st (init st) = 0 then init st
  else if tbl.N st (!(init st)) = 0 then !(init st)
  else
    let s0 := ucbScore b (tbl.mean st false) (tbl.Ntot st) (tbl.N st false)
    let s1 := ucbScore b (tbl.mean st true) (tbl.Ntot st) (tbl.N st true)
    if s0 < s1 then true
    else if s1 < s0 then false
    else tie st

open Classical in
/-- Uncapped episode step budget: if `wCoin` terminates at some step, `Nat.find h + 6` steps
suffice to reach `w` (at most 5 steps) and absorb naturally at `w`. -/
noncomputable def uncappedBudget (wCoin : ℕ → Bool) : ℕ :=
  if h : ∃ step, wCoin step = true then Nat.find h + 6 else 5

/-- Effective episode step budget for `M : Option ℕ` (`none` = uncapped absorption,
`some m` = fixed cutoff `m`). -/
noncomputable def episodeBudget (M : Option ℕ) (wCoin : ℕ → Bool) : ℕ :=
  match M with
  | some m => m
  | none => uncappedBudget wCoin

/-- Single transition step in the 10-state cyclic MDP under the fixed policy of `tbl`
(with optional repeat-visit action substitution `repeatAct` when `isRepeat = true`). -/
noncomputable def nextCyclicStep (b : ℝ) (init tie : CyclicState → Bool)
    (repeatAct : Option (CyclicState → ℕ → Bool)) (tbl : EpisodeTable)
    (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool)
    (st : CyclicState) (isRepeat : Bool) (wStep : ℕ) :
    (CyclicState × Bool × ℝ) × Option (CyclicState × ℕ) :=
  let a :=
    match isRepeat, repeatAct with
    | true, some rep => rep st wStep
    | _, _ => pickUcbAction b init tie tbl st
  let r := cyclicReward st a
  let nxt : Option (CyclicState × ℕ) :=
    CyclicState.rec
      (some (if brCoin then .x2 else .x1, wStep))
      (some (if a then .z1 else .y1, wStep))
      (some (.y1, wStep))
      (some (if a then .w else if goodCoin1 (tbl.N .y1 false) then .h1 else .w, wStep))
      (some (.w, wStep))
      (some (if a then .z2 else .y2, wStep))
      (some (.y2, wStep))
      (some (if a then .w else if goodCoin2 (tbl.N .y2 false) then .h2 else .w, wStep))
      (some (.w, wStep))
      (if wCoin wStep then none else some (.w, wStep + 1))
      st
  ((st, a, r), nxt)

/-- Generate an episode trace of length at most `k` starting from `(st, wStep)`, tracking
`visited` states for optional repeat-visit action substitution `repeatAct`. -/
noncomputable def generateTraceAux (b : ℝ) (init tie : CyclicState → Bool)
    (repeatAct : Option (CyclicState → ℕ → Bool)) (tbl : EpisodeTable)
    (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool) :
    ℕ → List CyclicState → CyclicState → ℕ → List (CyclicState × Bool × ℝ)
  | 0, _, _, _ => []
  | k + 1, visited, st, wStep =>
    let isRepeat := visited.contains st
    let (step, nxt) := nextCyclicStep b init tie repeatAct tbl brCoin goodCoin1 goodCoin2 wCoin st isRepeat wStep
    match nxt with
    | none => [step]
    | some (st', wStep') =>
      step :: generateTraceAux b init tie repeatAct tbl brCoin goodCoin1 goodCoin2 wCoin k (st :: visited) st' wStep'

/-- Total reward along a trace suffix. -/
def traceTotalReward : List (CyclicState × Bool × ℝ) → ℝ
  | [] => 0
  | (_, _, r) :: rest => r + traceTotalReward rest

/-- Record one Monte Carlo return sample `G` for `(st, a)`. -/
def addSample (tbl : EpisodeTable) (st : CyclicState) (a : Bool) (G : ℝ) : EpisodeTable where
  N := fun s act => if s = st ∧ act = a then tbl.N s act + 1 else tbl.N s act
  sumRet := fun s act => if s = st ∧ act = a then tbl.sumRet s act + G else tbl.sumRet s act

/-- Apply first-visit or every-visit Monte Carlo updates along a trace. -/
def applyMcUpdatesAux (rule : UpdateRule) :
    List (CyclicState × Bool) → List (CyclicState × Bool × ℝ) → EpisodeTable → EpisodeTable
  | _, [], tbl => tbl
  | seen, (st, a, r) :: rest, tbl =>
    let G := r + traceTotalReward rest
    let shouldUpdate :=
      match rule with
      | .everyVisit => true
      | .firstVisit => !(seen.contains (st, a))
    let tbl' := if shouldUpdate then addSample tbl st a G else tbl
    applyMcUpdatesAux rule ((st, a) :: seen) rest tbl'

/-- Apply first-visit or every-visit Monte Carlo updates from an empty `seen` list. -/
def applyMcUpdates (rule : UpdateRule) (tr : List (CyclicState × Bool × ℝ))
    (tbl : EpisodeTable) : EpisodeTable :=
  applyMcUpdatesAux rule [] tr tbl

/-- Execute one episode of MC-UCB on the 10-state cyclic MDP with optional cutoff `M`
(`none` = uncapped absorption, `some m` = cutoff `m`) and optional repeat-visit action
substitution `repeatAct`, returning the episode trace and the updated `EpisodeTable`. -/
noncomputable def runCyclicEpisode (rule : UpdateRule) (M : Option ℕ) (b : ℝ)
    (init tie : CyclicState → Bool) (repeatAct : Option (CyclicState → ℕ → Bool))
    (tbl : EpisodeTable) (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool) :
    List (CyclicState × Bool × ℝ) × EpisodeTable :=
  let tr := generateTraceAux b init tie repeatAct tbl brCoin goodCoin1 goodCoin2 wCoin
    (episodeBudget M wCoin) [] .s 0
  (tr, applyMcUpdates rule tr tbl)

/-- Full multi-episode MC-UCB run on `CyclicCoinSpace` with time-varying tie-breaking
`tie : ℕ → CyclicState → Bool`, optional cutoff `M : Option ℕ`, and optional repeat-visit
action substitution `repeatAct`, returning the table after `t` episodes. -/
noncomputable def cyclicRun (rule : UpdateRule) (M : Option ℕ) (b : ℝ)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) (ω : CyclicCoinSpace) : ℕ → EpisodeTable
  | 0 => EpisodeTable.init
  | t + 1 =>
    (runCyclicEpisode rule M b init (tie t) (repeatAct t) (cyclicRun rule M b init tie repeatAct ω t)
      (ω.1 t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2

/-! ### Elementary properties of `pickUcbAction` and `w`-tails -/

private lemma pickUcbAction_ucb_le {b : ℝ} {init tie : CyclicState → Bool} {tbl : EpisodeTable}
    {st : CyclicState} (h0 : 0 < tbl.N st false) (h1 : 0 < tbl.N st true) :
    let a := pickUcbAction b init tie tbl st
    ucbScore b (tbl.mean st (!a)) (tbl.Ntot st) (tbl.N st (!a)) ≤
      ucbScore b (tbl.mean st a) (tbl.Ntot st) (tbl.N st a) := by
  have hi0 : tbl.N st (init st) ≠ 0 := by
    cases h : init st <;> omega
  have hi1 : tbl.N st (!(init st)) ≠ 0 := by
    cases h : init st <;> simp <;> omega
  dsimp only [pickUcbAction]
  rw [if_neg hi0, if_neg hi1]
  split_ifs with hlt1 hlt2
  · exact le_of_lt hlt1
  · exact le_of_lt hlt2
  · have heq : ucbScore b (tbl.mean st false) (tbl.Ntot st) (tbl.N st false) =
        ucbScore b (tbl.mean st true) (tbl.Ntot st) (tbl.N st true) :=
      le_antisymm (not_lt.mp hlt2) (not_lt.mp hlt1)
    cases tie st <;> simp [heq]

private lemma episodeBudget_ge_five {M : Option ℕ} (hM : ∀ m, M = some m → 5 ≤ m)
    (wCoin : ℕ → Bool) : 5 ≤ episodeBudget M wCoin := by
  cases M with
  | some m => exact hM m rfl
  | none =>
    simp only [episodeBudget, uncappedBudget]
    split_ifs <;> omega

private lemma traceTotalReward_generateTraceAux_w (b : ℝ) (init tie : CyclicState → Bool)
    (repeatAct : Option (CyclicState → ℕ → Bool)) (tbl : EpisodeTable)
    (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool)
    (k : ℕ) (visited : List CyclicState) (wStep : ℕ) :
    traceTotalReward (generateTraceAux b init tie repeatAct tbl brCoin goodCoin1 goodCoin2 wCoin k visited .w wStep) = 0 := by
  induction k generalizing visited wStep with
  | zero => rfl
  | succ k ih =>
    simp only [generateTraceAux, nextCyclicStep, cyclicReward]
    split_ifs
    · simp [traceTotalReward]
    · simp [traceTotalReward, ih (.w :: visited) (wStep + 1)]

private lemma applyMcUpdatesAux_w_preserves_ne (rule : UpdateRule) (b : ℝ) (init tie : CyclicState → Bool)
    (repeatAct : Option (CyclicState → ℕ → Bool)) (tbl0 : EpisodeTable)
    (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool)
    (k : ℕ) (visited : List CyclicState) (wStep : ℕ) (seen : List (CyclicState × Bool)) (tbl : EpisodeTable)
    {st : CyclicState} (hst : st ≠ .w) (a : Bool) :
    (applyMcUpdatesAux rule seen
      (generateTraceAux b init tie repeatAct tbl0 brCoin goodCoin1 goodCoin2 wCoin k visited .w wStep) tbl).N st a =
      tbl.N st a ∧
    (applyMcUpdatesAux rule seen
      (generateTraceAux b init tie repeatAct tbl0 brCoin goodCoin1 goodCoin2 wCoin k visited .w wStep) tbl).sumRet st a =
      tbl.sumRet st a := by
  induction k generalizing visited wStep seen tbl with
  | zero => simp [generateTraceAux, applyMcUpdatesAux]
  | succ k ih =>
    simp only [generateTraceAux, nextCyclicStep]
    split_ifs
    · simp only [applyMcUpdatesAux]
      split_ifs <;> simp [addSample, hst]
    · simp only [applyMcUpdatesAux]
      rw [(ih (.w :: visited) (wStep + 1) _ _).1, (ih (.w :: visited) (wStep + 1) _ _).2]
      split_ifs <;> simp [addSample, hst]

private lemma applyMcUpdatesAux_w_N_ne (rule : UpdateRule) (b : ℝ) (init tie : CyclicState → Bool)
    (repeatAct : Option (CyclicState → ℕ → Bool)) (tbl0 : EpisodeTable)
    (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool)
    (k : ℕ) (visited : List CyclicState) (wStep : ℕ) (seen : List (CyclicState × Bool)) (tbl : EpisodeTable)
    {st : CyclicState} (hst : st ≠ .w) (a : Bool) :
    (applyMcUpdatesAux rule seen
      (generateTraceAux b init tie repeatAct tbl0 brCoin goodCoin1 goodCoin2 wCoin k visited .w wStep) tbl).N st a =
      tbl.N st a :=
  (applyMcUpdatesAux_w_preserves_ne rule b init tie repeatAct tbl0 brCoin goodCoin1 goodCoin2 wCoin k visited wStep seen tbl hst a).1

private lemma applyMcUpdatesAux_w_sumRet_ne (rule : UpdateRule) (b : ℝ) (init tie : CyclicState → Bool)
    (repeatAct : Option (CyclicState → ℕ → Bool)) (tbl0 : EpisodeTable)
    (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool)
    (k : ℕ) (visited : List CyclicState) (wStep : ℕ) (seen : List (CyclicState × Bool)) (tbl : EpisodeTable)
    {st : CyclicState} (hst : st ≠ .w) (a : Bool) :
    (applyMcUpdatesAux rule seen
      (generateTraceAux b init tie repeatAct tbl0 brCoin goodCoin1 goodCoin2 wCoin k visited .w wStep) tbl).sumRet st a =
      tbl.sumRet st a :=
  (applyMcUpdatesAux_w_preserves_ne rule b init tie repeatAct tbl0 brCoin goodCoin1 goodCoin2 wCoin k visited wStep seen tbl hst a).2

private lemma applyMcUpdatesAux_w_sumRet_w (rule : UpdateRule) (b : ℝ) (init tie : CyclicState → Bool)
    (repeatAct : Option (CyclicState → ℕ → Bool)) (tbl0 : EpisodeTable)
    (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool)
    (k : ℕ) (visited : List CyclicState) (wStep : ℕ) (seen : List (CyclicState × Bool)) (tbl : EpisodeTable) (a : Bool) :
    (applyMcUpdatesAux rule seen
      (generateTraceAux b init tie repeatAct tbl0 brCoin goodCoin1 goodCoin2 wCoin k visited .w wStep) tbl).sumRet .w a =
      tbl.sumRet .w a := by
  induction k generalizing visited wStep seen tbl with
  | zero => simp [generateTraceAux, applyMcUpdatesAux]
  | succ k ih =>
    simp only [generateTraceAux, nextCyclicStep]
    split_ifs
    · simp only [applyMcUpdatesAux, cyclicReward, traceTotalReward, add_zero]
      split_ifs <;> simp [addSample]
    · simp only [applyMcUpdatesAux, cyclicReward, traceTotalReward_generateTraceAux_w, add_zero]
      rw [ih (.w :: visited) (wStep + 1)]
      split_ifs <;> simp [addSample]

private lemma applyMcUpdatesAux_w_N_ge (rule : UpdateRule) (b : ℝ) (init tie : CyclicState → Bool)
    (repeatAct : Option (CyclicState → ℕ → Bool)) (tbl0 : EpisodeTable)
    (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool)
    (k : ℕ) (visited : List CyclicState) (wStep : ℕ) (seen : List (CyclicState × Bool)) (tbl : EpisodeTable) (a : Bool) :
    tbl.N .w a ≤
      (applyMcUpdatesAux rule seen
        (generateTraceAux b init tie repeatAct tbl0 brCoin goodCoin1 goodCoin2 wCoin k visited .w wStep) tbl).N .w a := by
  induction k generalizing visited wStep seen tbl with
  | zero => simp [generateTraceAux, applyMcUpdatesAux]
  | succ k ih =>
    simp only [generateTraceAux, nextCyclicStep]
    split_ifs
    · simp only [applyMcUpdatesAux]
      split_ifs <;> simp [addSample]
      split_ifs <;> omega
    · simp only [applyMcUpdatesAux]
      refine le_trans ?_ (ih (.w :: visited) (wStep + 1) _ _)
      split_ifs <;> simp [addSample]
      split_ifs <;> omega

private lemma applyMcUpdatesAux_cons_not_mem (rule : UpdateRule)
    (seen : List (CyclicState × Bool)) (st : CyclicState) (a : Bool) (r : ℝ)
    (rest : List (CyclicState × Bool × ℝ)) (tbl : EpisodeTable)
    (hseen : ∀ act, (st, act) ∉ seen) :
    applyMcUpdatesAux rule seen ((st, a, r) :: rest) tbl =
      applyMcUpdatesAux rule ((st, a) :: seen) rest
        (addSample tbl st a (r + traceTotalReward rest)) := by
  cases rule <;> simp [applyMcUpdatesAux, hseen a]

private lemma applyMcUpdatesAux_w_N_pos_step (rule : UpdateRule) (b : ℝ) (init tie : CyclicState → Bool)
    (repeatAct : Option (CyclicState → ℕ → Bool)) (tbl0 : EpisodeTable)
    (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool)
    (k : ℕ) (visited : List CyclicState) (wStep : ℕ) (seen : List (CyclicState × Bool)) (tbl : EpisodeTable)
    (hvis : .w ∉ visited) (hseen : ∀ act, (.w, act) ∉ seen) :
    tbl.N .w (pickUcbAction b init tie tbl0 .w) + 1 ≤
      (applyMcUpdatesAux rule seen
        (generateTraceAux b init tie repeatAct tbl0 brCoin goodCoin1 goodCoin2 wCoin (k + 1) visited .w wStep) tbl).N
        .w (pickUcbAction b init tie tbl0 .w) := by
  have hnc : visited.contains .w = false := by
    cases h : visited.contains .w
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hvis
  simp only [generateTraceAux, hnc, nextCyclicStep]
  split_ifs
  · rw [applyMcUpdatesAux_cons_not_mem rule seen .w _ _ [] tbl hseen]
    simp [applyMcUpdatesAux, addSample]
  · rw [applyMcUpdatesAux_cons_not_mem rule seen .w _ _ _ tbl hseen]
    have hge := applyMcUpdatesAux_w_N_ge rule b init tie repeatAct tbl0 brCoin goodCoin1 goodCoin2 wCoin
      k (.w :: visited) (wStep + 1) ((.w, pickUcbAction b init tie tbl0 .w) :: seen)
      (addSample tbl .w (pickUcbAction b init tie tbl0 .w)
        (cyclicReward .w (pickUcbAction b init tie tbl0 .w) +
          traceTotalReward (generateTraceAux b init tie repeatAct tbl0 brCoin goodCoin1 goodCoin2 wCoin k (.w :: visited) .w (wStep + 1))))
      (pickUcbAction b init tie tbl0 .w)
    simpa [addSample] using hge

/-! ### Exact one-episode update equations for `5 ≤ M` -/

/-- Branch-1 return at `y1` in one episode. -/
noncomputable def branch1YRet (b : ℝ) (init tie : CyclicState → Bool) (tbl : EpisodeTable)
    (goodCoin1 : ℕ → Bool) : ℝ :=
  if pickUcbAction b init tie tbl .y1 = false then
    branchScale false * (1 + coinIndicator (tbl.N .y1 false) goodCoin1)
  else 0

/-- Branch-2 return at `y2` in one episode. -/
noncomputable def branch2YRet (b : ℝ) (init tie : CyclicState → Bool) (tbl : EpisodeTable)
    (goodCoin2 : ℕ → Bool) : ℝ :=
  if pickUcbAction b init tie tbl .y2 = false then
    branchScale true * (1 + coinIndicator (tbl.N .y2 false) goodCoin2)
  else 0

private lemma generateTraceAux_step_ne_w (b : ℝ) (init tie : CyclicState → Bool)
    (repeatAct : Option (CyclicState → ℕ → Bool)) (tbl : EpisodeTable)
    (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool)
    (k : ℕ) (visited : List CyclicState) {st : CyclicState} (_hst : st ≠ .w)
    (hvis : st ∉ visited) (wStep : ℕ) :
    generateTraceAux b init tie repeatAct tbl brCoin goodCoin1 goodCoin2 wCoin (k + 1) visited st wStep =
      let (step, nxt) := nextCyclicStep b init tie repeatAct tbl brCoin goodCoin1 goodCoin2 wCoin st false wStep
      match nxt with
      | none => [step]
      | some (st', wStep') =>
        step :: generateTraceAux b init tie repeatAct tbl brCoin goodCoin1 goodCoin2 wCoin k (st :: visited) st' wStep' := by
  have hnc : visited.contains st = false := by
    cases h : visited.contains st
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hvis
  simp only [generateTraceAux, hnc]

private lemma runCyclicEpisode_branch1 (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) (b : ℝ)
    (init tie : CyclicState → Bool) (repeatAct : Option (CyclicState → ℕ → Bool)) (tbl : EpisodeTable)
    (goodCoin1 goodCoin2 wCoin : ℕ → Bool) :
    let tbl' := (runCyclicEpisode rule M b init tie repeatAct tbl false goodCoin1 goodCoin2 wCoin).2
    let ax1 := pickUcbAction b init tie tbl .x1
    let ay1 := pickUcbAction b init tie tbl .y1
    let ry1 := branch1YRet b init tie tbl goodCoin1
    (∀ a, tbl'.N .x1 a = (addSample tbl .x1 ax1 (1 + ry1)).N .x1 a ∧
          tbl'.sumRet .x1 a = (addSample tbl .x1 ax1 (1 + ry1)).sumRet .x1 a) ∧
    (∀ a, tbl'.N .y1 a = (addSample tbl .y1 ay1 ry1).N .y1 a ∧
          tbl'.sumRet .y1 a = (addSample tbl .y1 ay1 ry1).sumRet .y1 a) ∧
    (∀ a, tbl'.N .x2 a = tbl.N .x2 a ∧ tbl'.sumRet .x2 a = tbl.sumRet .x2 a) ∧
    (∀ a, tbl'.N .y2 a = tbl.N .y2 a ∧ tbl'.sumRet .y2 a = tbl.sumRet .y2 a) ∧
    (∀ a, tbl'.N .s a = (addSample tbl .s (pickUcbAction b init tie tbl .s) (1 + ry1)).N .s a ∧
          tbl'.sumRet .s a = (addSample tbl .s (pickUcbAction b init tie tbl .s) (1 + ry1)).sumRet .s a) ∧
    (ax1 = true → ∀ a, tbl'.N .z1 a = (addSample tbl .z1 (pickUcbAction b init tie tbl .z1) (1 + ry1)).N .z1 a ∧
          tbl'.sumRet .z1 a = (addSample tbl .z1 (pickUcbAction b init tie tbl .z1) (1 + ry1)).sumRet .z1 a) ∧
    (ax1 = false → ∀ a, tbl'.N .z1 a = tbl.N .z1 a ∧ tbl'.sumRet .z1 a = tbl.sumRet .z1 a) ∧
    (ay1 = false ∧ goodCoin1 (tbl.N .y1 false) = true →
      ∀ a, tbl'.N .h1 a = (addSample tbl .h1 (pickUcbAction b init tie tbl .h1) (branchScale false)).N .h1 a ∧
           tbl'.sumRet .h1 a = (addSample tbl .h1 (pickUcbAction b init tie tbl .h1) (branchScale false)).sumRet .h1 a) ∧
    (¬(ay1 = false ∧ goodCoin1 (tbl.N .y1 false) = true) →
      ∀ a, tbl'.N .h1 a = tbl.N .h1 a ∧ tbl'.sumRet .h1 a = tbl.sumRet .h1 a) ∧
    (∀ a, tbl'.N .z2 a = tbl.N .z2 a ∧ tbl'.sumRet .z2 a = tbl.sumRet .z2 a) ∧
    (∀ a, tbl'.N .h2 a = tbl.N .h2 a ∧ tbl'.sumRet .h2 a = tbl.sumRet .h2 a) ∧
    (∀ a, tbl'.sumRet .w a = tbl.sumRet .w a) ∧
    (∀ a, tbl.N .w a ≤ tbl'.N .w a) ∧
    (ay1 = true → tbl.N .w (pickUcbAction b init tie tbl .w) + 1 ≤ tbl'.N .w (pickUcbAction b init tie tbl .w)) := by
  have hge5 := episodeBudget_ge_five hM wCoin
  obtain ⟨m, hm⟩ : ∃ m, episodeBudget M wCoin = m + 1 + 1 + 1 + 1 + 1 :=
    ⟨episodeBudget M wCoin - 5, by omega⟩
  simp only [runCyclicEpisode, applyMcUpdates, branch1YRet, hm]
  cases hax : pickUcbAction b init tie tbl .x1 <;>
  cases hay : pickUcbAction b init tie tbl .y1 <;>
  cases hgc : goodCoin1 (tbl.N .y1 false) <;>
  ( repeat (
      rw [generateTraceAux_step_ne_w]
      swap
      · decide
      swap
      · simp
      simp only [nextCyclicStep, hax, hay, hgc, Bool.false_eq_true, ↓reduceIte, cyclicReward, coinIndicator])
    repeat (
      rw [applyMcUpdatesAux_cons_not_mem]
      swap
      · intro act; simp)
    simp only [traceTotalReward, traceTotalReward_generateTraceAux_w, add_zero, zero_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; constructor <;> (simp [addSample]; try ring; try (split_ifs <;> ring))
    · intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; constructor <;> (simp [addSample]; try ring; try (split_ifs <;> ring))
    · intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; simp [addSample]
    · intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; simp [addSample]
    · intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; constructor <;> (simp [addSample]; try ring; try (split_ifs <;> ring))
    · intro h; first | exact absurd h (by decide) | (intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; constructor <;> (simp [addSample]; try ring; try (split_ifs <;> ring)))
    · intro h; first | exact absurd h (by decide) | (intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; simp [addSample])
    · intro h; first | exact absurd h (by decide) | (intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; simp [addSample])
    · intro h; first | exact absurd h (by decide) | (intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; simp [addSample])
    · intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; simp [addSample]
    · intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; simp [addSample]
    · intro a; rw [applyMcUpdatesAux_w_sumRet_w]; simp [addSample]
    · intro a; refine le_trans ?_ (applyMcUpdatesAux_w_N_ge rule b init tie repeatAct tbl false goodCoin1 goodCoin2 wCoin _ _ 0 _ _ a); simp [addSample]
    · intro h; first | exact absurd h (by decide) | (refine le_trans ?_ (applyMcUpdatesAux_w_N_pos_step rule b init tie repeatAct tbl false goodCoin1 goodCoin2 wCoin _ _ 0 _ _ ?_ ?_); simp [addSample]; simp; intro act; simp) )

private lemma runCyclicEpisode_branch2 (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) (b : ℝ)
    (init tie : CyclicState → Bool) (repeatAct : Option (CyclicState → ℕ → Bool)) (tbl : EpisodeTable)
    (goodCoin1 goodCoin2 wCoin : ℕ → Bool) :
    let tbl' := (runCyclicEpisode rule M b init tie repeatAct tbl true goodCoin1 goodCoin2 wCoin).2
    let ax2 := pickUcbAction b init tie tbl .x2
    let ay2 := pickUcbAction b init tie tbl .y2
    let ry2 := branch2YRet b init tie tbl goodCoin2
    (∀ a, tbl'.N .x2 a = (addSample tbl .x2 ax2 (1 + ry2)).N .x2 a ∧
          tbl'.sumRet .x2 a = (addSample tbl .x2 ax2 (1 + ry2)).sumRet .x2 a) ∧
    (∀ a, tbl'.N .y2 a = (addSample tbl .y2 ay2 ry2).N .y2 a ∧
          tbl'.sumRet .y2 a = (addSample tbl .y2 ay2 ry2).sumRet .y2 a) ∧
    (∀ a, tbl'.N .x1 a = tbl.N .x1 a ∧ tbl'.sumRet .x1 a = tbl.sumRet .x1 a) ∧
    (∀ a, tbl'.N .y1 a = tbl.N .y1 a ∧ tbl'.sumRet .y1 a = tbl.sumRet .y1 a) ∧
    (∀ a, tbl'.N .s a = (addSample tbl .s (pickUcbAction b init tie tbl .s) (1 + ry2)).N .s a ∧
          tbl'.sumRet .s a = (addSample tbl .s (pickUcbAction b init tie tbl .s) (1 + ry2)).sumRet .s a) ∧
    (ax2 = true → ∀ a, tbl'.N .z2 a = (addSample tbl .z2 (pickUcbAction b init tie tbl .z2) (1 + ry2)).N .z2 a ∧
          tbl'.sumRet .z2 a = (addSample tbl .z2 (pickUcbAction b init tie tbl .z2) (1 + ry2)).sumRet .z2 a) ∧
    (ax2 = false → ∀ a, tbl'.N .z2 a = tbl.N .z2 a ∧ tbl'.sumRet .z2 a = tbl.sumRet .z2 a) ∧
    (ay2 = false ∧ goodCoin2 (tbl.N .y2 false) = true →
      ∀ a, tbl'.N .h2 a = (addSample tbl .h2 (pickUcbAction b init tie tbl .h2) (branchScale true)).N .h2 a ∧
           tbl'.sumRet .h2 a = (addSample tbl .h2 (pickUcbAction b init tie tbl .h2) (branchScale true)).sumRet .h2 a) ∧
    (¬(ay2 = false ∧ goodCoin2 (tbl.N .y2 false) = true) →
      ∀ a, tbl'.N .h2 a = tbl.N .h2 a ∧ tbl'.sumRet .h2 a = tbl.sumRet .h2 a) ∧
    (∀ a, tbl'.N .z1 a = tbl.N .z1 a ∧ tbl'.sumRet .z1 a = tbl.sumRet .z1 a) ∧
    (∀ a, tbl'.N .h1 a = tbl.N .h1 a ∧ tbl'.sumRet .h1 a = tbl.sumRet .h1 a) ∧
    (∀ a, tbl'.sumRet .w a = tbl.sumRet .w a) ∧
    (∀ a, tbl.N .w a ≤ tbl'.N .w a) ∧
    (ay2 = true → tbl.N .w (pickUcbAction b init tie tbl .w) + 1 ≤ tbl'.N .w (pickUcbAction b init tie tbl .w)) := by
  have hge5 := episodeBudget_ge_five hM wCoin
  obtain ⟨m, hm⟩ : ∃ m, episodeBudget M wCoin = m + 1 + 1 + 1 + 1 + 1 :=
    ⟨episodeBudget M wCoin - 5, by omega⟩
  simp only [runCyclicEpisode, applyMcUpdates, branch2YRet, hm]
  cases hax : pickUcbAction b init tie tbl .x2 <;>
  cases hay : pickUcbAction b init tie tbl .y2 <;>
  cases hgc : goodCoin2 (tbl.N .y2 false) <;>
  ( repeat (
      rw [generateTraceAux_step_ne_w]
      swap
      · decide
      swap
      · simp
      simp only [nextCyclicStep, hax, hay, hgc, Bool.false_eq_true, ↓reduceIte, cyclicReward, coinIndicator])
    repeat (
      rw [applyMcUpdatesAux_cons_not_mem]
      swap
      · intro act; simp)
    simp only [traceTotalReward, traceTotalReward_generateTraceAux_w, add_zero, zero_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; constructor <;> (simp [addSample]; try ring; try (split_ifs <;> ring))
    · intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; constructor <;> (simp [addSample]; try ring; try (split_ifs <;> ring))
    · intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; simp [addSample]
    · intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; simp [addSample]
    · intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; constructor <;> (simp [addSample]; try ring; try (split_ifs <;> ring))
    · intro h; first | exact absurd h (by decide) | (intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; constructor <;> (simp [addSample]; try ring; try (split_ifs <;> ring)))
    · intro h; first | exact absurd h (by decide) | (intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; simp [addSample])
    · intro h; first | exact absurd h (by decide) | (intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; simp [addSample])
    · intro h; first | exact absurd h (by decide) | (intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; simp [addSample])
    · intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; simp [addSample]
    · intro a; simp only [applyMcUpdatesAux_w_N_ne, applyMcUpdatesAux_w_sumRet_ne, ne_eq, reduceCtorEq, not_false_eq_true]; simp [addSample]
    · intro a; rw [applyMcUpdatesAux_w_sumRet_w]; simp [addSample]
    · intro a; refine le_trans ?_ (applyMcUpdatesAux_w_N_ge rule b init tie repeatAct tbl true goodCoin1 goodCoin2 wCoin _ _ 0 _ _ a); simp [addSample]
    · intro h; first | exact absurd h (by decide) | (refine le_trans ?_ (applyMcUpdatesAux_w_N_pos_step rule b init tie repeatAct tbl true goodCoin1 goodCoin2 wCoin _ _ 0 _ _ ?_ ?_); simp [addSample]; simp; intro act; simp) )

/-! ### General diverging-count theorem for bounded-return `TwoActionUcbTrace` -/

/-- Any `TwoActionUcbTrace b` with `0 < b` and bounded returns visits both actions infinitely
often (`tr.count n a → ∞` as `n → ∞`). -/
theorem twoActionUcbTrace_count_tendsto_atTop {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (tr : TwoActionUcbTrace b) (hbdd : ∀ t, |tr.ret t| ≤ C) (a : Bool) :
    Tendsto (fun n => tr.count n a) atTop atTop := by
  have hmean_bdd : ∀ t act, |tr.mean t act| ≤ C := by
    intro t act
    unfold TwoActionUcbTrace.mean TwoActionUcbTrace.sumRet
    by_cases hc : tr.count t act = 0
    · simp [hc, hC]
    · have hpos : (0 : ℝ) < (tr.count t act : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      calc |∑ j ∈ (Finset.range t).filter (fun j => tr.act j = act), tr.ret j|
          ≤ ∑ j ∈ (Finset.range t).filter (fun j => tr.act j = act), |tr.ret j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ (Finset.range t).filter (fun j => tr.act j = act), C :=
            Finset.sum_le_sum (fun j _ => hbdd j)
        _ = C * (tr.count t act : ℝ) := by
            simp [TwoActionUcbTrace.count, mul_comm]
  rw [tendsto_atTop_atTop]
  intro K
  by_contra hnot
  push_neg at hnot
  have hleK : ∀ n, tr.count n a ≤ K := by
    intro n
    rcases hnot n with ⟨m, hnm, hmK⟩
    exact le_trans (count_mono tr a hnm) (le_of_lt hmK)
  -- Since `tr.count n a` is monotone and bounded by `K`, it attains a maximum `K0 ≤ K` at some `N0`
  have hmax : ∃ N0, ∀ n ≥ N0, tr.count n a = tr.count N0 a := by
    by_contra hall
    push_neg at hall
    have hgrow : ∀ k, ∃ n, k ≤ tr.count n a := by
      intro k
      induction k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k ih =>
        rcases ih with ⟨n, hn⟩
        rcases hall n with ⟨m, hnm, hne⟩
        have hlt : tr.count n a < tr.count m a :=
          lt_of_le_of_ne (count_mono tr a hnm) (Ne.symm hne)
        exact ⟨m, by omega⟩
    rcases hgrow (K + 1) with ⟨n, hn⟩
    have := hleK n
    omega
  rcases hmax with ⟨N0, hN0⟩
  -- For all `t ≥ max N0 2`, `tr.act t = !a`
  have hact_other : ∀ t ≥ max N0 2, tr.act t = !a := by
    intro t ht
    have h1 := hN0 t (le_trans (le_max_left _ _) ht)
    have h2 := hN0 (t + 1) (by omega)
    rw [count_succ] at h2
    have hne : tr.act t ≠ a := by
      intro heq
      rw [if_pos heq] at h2
      omega
    cases ha : tr.act t <;> cases a <;> simp_all
  -- For large `t`, `ucbScore` of `a` exceeds `ucbScore` of `!a`
  set K1 : ℕ := max (tr.count N0 a) 1
  have hK1_pos : (0 : ℝ) < (K1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_div_K1 : Tendsto (fun t : ℕ => b * Real.sqrt (Real.log (t : ℝ) / (K1 : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun t : ℕ => Real.log (t : ℝ) / (K1 : ℝ)) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hK1_pos
    exact (Filter.Tendsto.const_mul_atTop hb (Real.tendsto_sqrt_atTop.comp h1))
  have hlog_div_half : Tendsto (fun t : ℕ => b * Real.sqrt (2 * (Real.log (t : ℝ) / (t : ℝ)))) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℕ => 2 * (Real.log (t : ℝ) / (t : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_log_div_nat.const_mul 2
    have h2 : Tendsto (fun t : ℕ => Real.sqrt (2 * (Real.log (t : ℝ) / (t : ℝ)))) atTop (nhds 0) := by
      rw [← Real.sqrt_zero]
      exact (Real.continuous_sqrt.tendsto 0).comp h1
    simpa using h2.const_mul b
  have hev1 : ∀ᶠ t : ℕ in atTop, 2 * C + 1 < b * Real.sqrt (Real.log (t : ℝ) / (K1 : ℝ)) :=
    hlog_div_K1.eventually (eventually_gt_atTop (2 * C + 1))
  have hev2 : ∀ᶠ t : ℕ in atTop, b * Real.sqrt (2 * (Real.log (t : ℝ) / (t : ℝ))) < 1 :=
    hlog_div_half.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hev3 : ∀ᶠ t : ℕ in atTop, max N0 2 ≤ t ∧ 2 * K1 ≤ t :=
    (eventually_ge_atTop (max N0 2)).and (eventually_ge_atTop (2 * K1))
  rcases (hev1.and (hev2.and hev3)).exists with ⟨t, h1, h2, htN, htK⟩
  have ht2 : 2 ≤ t := le_trans (le_max_right _ _) htN
  have hact : tr.act t = !a := hact_other t htN
  have hucb := tr.ucb_rule t ht2
  change ucbScore b (tr.mean t (!(tr.act t))) t (tr.count t (!(tr.act t))) ≤
      ucbScore b (tr.mean t (tr.act t)) t (tr.count t (tr.act t)) at hucb
  rw [hact, Bool.not_not] at hucb
  have hca_pos : 0 < tr.count t a := count_pos_of_two_le tr ht2 a
  have hca_le : tr.count t a ≤ K1 := by
    rw [hN0 t (le_trans (le_max_left _ _) htN)]
    exact le_max_left _ _
  have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
  have hbon_a : b * Real.sqrt (Real.log (t : ℝ) / (K1 : ℝ)) ≤ ucbBonus b t (tr.count t a) := by
    unfold ucbBonus
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hb)
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_left hlog_nn (Nat.cast_pos.mpr hca_pos) (Nat.cast_le.mpr hca_le)
  have hc_other_ge : (t : ℝ) / 2 ≤ (tr.count t (!a) : ℝ) := by
    have hsum := count_add_count tr t
    have hle : tr.count t a ≤ K1 := hca_le
    have : t ≤ 2 * tr.count t (!a) := by cases a <;> simp_all <;> omega
    have hreal : (t : ℝ) ≤ 2 * (tr.count t (!a) : ℝ) := by exact_mod_cast this
    linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbon_other : ucbBonus b t (tr.count t (!a)) ≤ b * Real.sqrt (2 * (Real.log (t : ℝ) / (t : ℝ))) := by
    unfold ucbBonus
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hb)
    apply Real.sqrt_le_sqrt
    have hdiv : Real.log (t : ℝ) / (tr.count t (!a) : ℝ) ≤ Real.log (t : ℝ) / ((t : ℝ) / 2) :=
      div_le_div_of_nonneg_left hlog_nn (by positivity) hc_other_ge
    have heq : Real.log (t : ℝ) / ((t : ℝ) / 2) = 2 * (Real.log (t : ℝ) / (t : ℝ)) := by ring
    linarith
  have hm_a : -C ≤ tr.mean t a := (abs_le.mp (hmean_bdd t a)).1
  have hm_other : tr.mean t (!a) ≤ C := (abs_le.mp (hmean_bdd t (!a))).2
  unfold ucbScore at hucb
  linarith

/-! ### Subsequence extraction for visits to a predicate `P : ℕ → Prop` -/

/-- The `k`-th index `n : ℕ` where `P n` holds, given `∀ N, ∃ n ≥ N, P n`. -/
noncomputable def nthIndex (P : ℕ → Prop) [DecidablePred P]
    (hinf : ∀ N, ∃ n ≥ N, P n) : ℕ → ℕ
  | 0 => Nat.find (hinf 0)
  | k + 1 => Nat.find (hinf (nthIndex P hinf k + 1))

private lemma nthIndex_spec (P : ℕ → Prop) [DecidablePred P] (hinf : ∀ N, ∃ n ≥ N, P n) (k : ℕ) :
    P (nthIndex P hinf k) := by
  cases k with
  | zero => exact (Nat.find_spec (hinf 0)).2
  | succ k => exact (Nat.find_spec (hinf (nthIndex P hinf k + 1))).2

private lemma nthIndex_strictMono (P : ℕ → Prop) [DecidablePred P] (hinf : ∀ N, ∃ n ≥ N, P n) :
    StrictMono (nthIndex P hinf) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := (Nat.find_spec (hinf (nthIndex P hinf k + 1))).1
  exact Nat.lt_of_succ_le h

private lemma nthIndex_none_before_zero (P : ℕ → Prop) [DecidablePred P] (hinf : ∀ N, ∃ n ≥ N, P n)
    {t : ℕ} (ht : t < nthIndex P hinf 0) : ¬ P t := by
  intro hP
  have hle := Nat.find_min' (hinf 0) ⟨Nat.zero_le t, hP⟩
  exact not_le_of_gt ht hle

private lemma nthIndex_none_between (P : ℕ → Prop) [DecidablePred P] (hinf : ∀ N, ∃ n ≥ N, P n)
    (k : ℕ) {t : ℕ} (ht1 : nthIndex P hinf k < t) (ht2 : t < nthIndex P hinf (k + 1)) :
    ¬ P t := by
  intro hP
  have hle := Nat.find_min' (hinf (nthIndex P hinf k + 1)) ⟨Nat.succ_le_of_lt ht1, hP⟩
  exact not_le_of_gt ht2 hle

/-! ### Generic construction of `TwoActionUcbTrace b` from `cyclicRun` on a state `st` -/

/-- Construct a `TwoActionUcbTrace b` for a state `st` visited exactly at `nthIndex P hinf`,
with `tbl` unchanged at `st` on non-`P` episodes and updated by `addSample` on `P` episodes. -/
noncomputable def stateSubsequenceTrace {b : ℝ} {init : CyclicState → Bool}
    {tie : ℕ → CyclicState → Bool}
    (tblSeq : ℕ → EpisodeTable) (st : CyclicState)
    (P : ℕ → Prop) [DecidablePred P] (hinf : ∀ N, ∃ n ≥ N, P n)
    (retAt : ℕ → ℝ)
    (hinit : ∀ a, (tblSeq 0).N st a = 0 ∧ (tblSeq 0).sumRet st a = 0)
    (hskip : ∀ t, ¬ P t → ∀ a, (tblSeq (t + 1)).N st a = (tblSeq t).N st a ∧
      (tblSeq (t + 1)).sumRet st a = (tblSeq t).sumRet st a)
    (hstep : ∀ t, P t → ∀ a,
      (tblSeq (t + 1)).N st a = (addSample (tblSeq t) st (pickUcbAction b init (tie t) (tblSeq t) st) (retAt t)).N st a ∧
      (tblSeq (t + 1)).sumRet st a = (addSample (tblSeq t) st (pickUcbAction b init (tie t) (tblSeq t) st) (retAt t)).sumRet st a) :
    TwoActionUcbTrace b :=
  let idx := nthIndex P hinf
  let actSeq : ℕ → Bool := fun k => pickUcbAction b init (tie (idx k)) (tblSeq (idx k)) st
  let retSeq : ℕ → ℝ := fun k => retAt (idx k)
  have hconst_between : ∀ t1 t2, t1 ≤ t2 → (∀ t, t1 ≤ t → t < t2 → ¬ P t) →
      ∀ a, (tblSeq t2).N st a = (tblSeq t1).N st a ∧ (tblSeq t2).sumRet st a = (tblSeq t1).sumRet st a := by
    intro t1 t2 ht12 hno a
    induction t2 with
    | zero =>
      have : t1 = 0 := by omega
      subst this; exact ⟨rfl, rfl⟩
    | succ t2 ih =>
      by_cases hle : t1 ≤ t2
      · have h1 := hskip t2 (hno t2 hle (Nat.lt_succ_self t2)) a
        have h2 := ih hle (fun t ht1 ht2 => hno t ht1 (Nat.lt_succ_of_lt ht2))
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      · have : t1 = t2 + 1 := by omega
        subst this; exact ⟨rfl, rfl⟩
  have htbl_eq : ∀ k a,
      (tblSeq (idx k)).N st a = ((Finset.range k).filter (fun j => actSeq j = a)).card ∧
      (tblSeq (idx k)).sumRet st a = ∑ j ∈ (Finset.range k).filter (fun j => actSeq j = a), retSeq j := by
    intro k
    induction k with
    | zero =>
      intro a
      have h0 := hconst_between 0 (idx 0) (Nat.zero_le _) (fun t _ ht => nthIndex_none_before_zero P hinf ht) a
      rw [h0.1, h0.2, (hinit a).1, (hinit a).2]
      simp
    | succ k ih =>
      intro a
      have hbet := hconst_between (idx k + 1) (idx (k + 1))
        (Nat.succ_le_of_lt (nthIndex_strictMono P hinf (Nat.lt_succ_self k)))
        (fun t ht1 ht2 => nthIndex_none_between P hinf k (Nat.lt_of_succ_le ht1) ht2) a
      have hst := hstep (idx k) (nthIndex_spec P hinf k) a
      rw [hbet.1, hbet.2, hst.1, hst.2]
      simp only [addSample, true_and, Finset.range_add_one, Finset.filter_insert]
      by_cases ha : actSeq k = a
      · subst ha
        have hmem : k ∉ (Finset.range k).filter (fun j => actSeq j = actSeq k) := by simp
        simp only [actSeq, ↓reduceIte, Finset.card_insert_of_notMem hmem,
          Finset.sum_insert hmem, (ih _).1, (ih _).2, retSeq]
        exact ⟨trivial, add_comm _ _⟩
      · have ha' : a ≠ pickUcbAction b init (tie (idx k)) (tblSeq (idx k)) st := Ne.symm ha
        simp only [ha, ha', ↓reduceIte, (ih a).1, (ih a).2]
        exact ⟨trivial, trivial⟩
  { act := actSeq
    ret := retSeq
    init_distinct := by
      have h0f := (htbl_eq 0 false).1
      have h0t := (htbl_eq 0 true).1
      simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty] at h0f h0t
      have ha0 : actSeq 0 = init st := by
        dsimp only [actSeq, pickUcbAction]
        cases hi : init st
        · rw [if_pos h0f]
        · rw [if_pos h0t]
      have h1i : (tblSeq (idx 1)).N st (init st) = 1 := by
        rw [(htbl_eq 1 (init st)).1]
        have : Finset.range 1 = {0} := rfl
        rw [this, Finset.filter_singleton, if_pos ha0, Finset.card_singleton]
      have h1ni : (tblSeq (idx 1)).N st (!(init st)) = 0 := by
        rw [(htbl_eq 1 (!(init st))).1]
        have : Finset.range 1 = {0} := rfl
        have hne : actSeq 0 ≠ !(init st) := by rw [ha0]; cases init st <;> decide
        rw [this, Finset.filter_singleton, if_neg hne, Finset.card_empty]
      have ha1 : actSeq 1 = !(init st) := by
        dsimp only [actSeq, pickUcbAction]
        rw [h1i, h1ni]
        simp
      rw [ha0, ha1]
      cases init st <;> decide
    ucb_rule := by
      intro k hk
      have hcf := (htbl_eq k false).1
      have hct := (htbl_eq k true).1
      have hsf := (htbl_eq k false).2
      have hst := (htbl_eq k true).2
      have htot : (tblSeq (idx k)).Ntot st = k := by
        unfold EpisodeTable.Ntot
        rw [hcf, hct]
        have hdisj : Disjoint ((Finset.range k).filter (fun j => actSeq j = false))
            ((Finset.range k).filter (fun j => actSeq j = true)) := by
          rw [Finset.disjoint_filter]
          intro j _ h1 h2; rw [h1] at h2; exact Bool.false_ne_true h2
        rw [← Finset.card_union_of_disjoint hdisj]
        have hu : (Finset.range k).filter (fun j => actSeq j = false) ∪
            (Finset.range k).filter (fun j => actSeq j = true) = Finset.range k := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
          · intro hj; cases h : actSeq j <;> simp [hj]
        rw [hu, Finset.card_range]
      have h0f := (htbl_eq 0 false).1
      have h0t := (htbl_eq 0 true).1
      simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty] at h0f h0t
      have ha0 : actSeq 0 = init st := by
        dsimp only [actSeq, pickUcbAction]
        cases hi : init st
        · rw [if_pos h0f]
        · rw [if_pos h0t]
      have h1i : (tblSeq (idx 1)).N st (init st) = 1 := by
        rw [(htbl_eq 1 (init st)).1]
        have : Finset.range 1 = {0} := rfl
        rw [this, Finset.filter_singleton, if_pos ha0, Finset.card_singleton]
      have h1ni : (tblSeq (idx 1)).N st (!(init st)) = 0 := by
        rw [(htbl_eq 1 (!(init st))).1]
        have : Finset.range 1 = {0} := rfl
        have hne : actSeq 0 ≠ !(init st) := by rw [ha0]; cases init st <;> decide
        rw [this, Finset.filter_singleton, if_neg hne, Finset.card_empty]
      have ha1 : actSeq 1 = !(init st) := by
        dsimp only [actSeq, pickUcbAction]; rw [h1i, h1ni]; simp
      have hpos : ∀ a, 0 < (tblSeq (idx k)).N st a := by
        intro a
        rw [(htbl_eq k a).1]
        apply Finset.card_pos.mpr
        by_cases h : init st = a
        · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [ha0, h]⟩⟩
        · have h' : (!init st) = a := by cases hi : init st <;> cases a <;> simp_all
          exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [ha1, h']⟩⟩
      have hucb := pickUcbAction_ucb_le (b := b) (init := init) (tie := tie (idx k))
        (tbl := tblSeq (idx k)) (st := st) (hpos false) (hpos true)
      change ucbScore b ((tblSeq (idx k)).mean st (!(actSeq k))) ((tblSeq (idx k)).Ntot st)
          ((tblSeq (idx k)).N st (!(actSeq k))) ≤
        ucbScore b ((tblSeq (idx k)).mean st (actSeq k)) ((tblSeq (idx k)).Ntot st)
          ((tblSeq (idx k)).N st (actSeq k)) at hucb
      rw [htot] at hucb
      have hmean_eq : ∀ a, (tblSeq (idx k)).mean st a =
          (∑ j ∈ (Finset.range k).filter (fun j => actSeq j = a), retSeq j) /
          (((Finset.range k).filter (fun j => actSeq j = a)).card : ℝ) := by
        intro a
        unfold EpisodeTable.mean
        rw [(htbl_eq k a).1, (htbl_eq k a).2]
      rw [hmean_eq (actSeq k), hmean_eq (!(actSeq k)),
        (htbl_eq k (actSeq k)).1, (htbl_eq k (!(actSeq k))).1] at hucb
      exact hucb }

private lemma stateSubsequenceTrace_count_eq {b : ℝ} {init : CyclicState → Bool}
    {tie : ℕ → CyclicState → Bool}
    (tblSeq : ℕ → EpisodeTable) (st : CyclicState)
    (P : ℕ → Prop) [DecidablePred P] (hinf : ∀ N, ∃ n ≥ N, P n)
    (retAt : ℕ → ℝ)
    (hinit : ∀ a, (tblSeq 0).N st a = 0 ∧ (tblSeq 0).sumRet st a = 0)
    (hskip : ∀ t, ¬ P t → ∀ a, (tblSeq (t + 1)).N st a = (tblSeq t).N st a ∧
      (tblSeq (t + 1)).sumRet st a = (tblSeq t).sumRet st a)
    (hstep : ∀ t, P t → ∀ a,
      (tblSeq (t + 1)).N st a = (addSample (tblSeq t) st (pickUcbAction b init (tie t) (tblSeq t) st) (retAt t)).N st a ∧
      (tblSeq (t + 1)).sumRet st a = (addSample (tblSeq t) st (pickUcbAction b init (tie t) (tblSeq t) st) (retAt t)).sumRet st a)
    (k : ℕ) (a : Bool) :
    (stateSubsequenceTrace tblSeq st P hinf retAt hinit hskip hstep).count k a =
      (tblSeq (nthIndex P hinf k)).N st a := by
  have hconst_between : ∀ t1 t2, t1 ≤ t2 → (∀ t, t1 ≤ t → t < t2 → ¬ P t) →
      (tblSeq t2).N st a = (tblSeq t1).N st a := by
    intro t1 t2 ht12 hno
    induction t2 with
    | zero =>
      have : t1 = 0 := by omega
      subst this; rfl
    | succ t2 ih =>
      by_cases hle : t1 ≤ t2
      · exact (hskip t2 (hno t2 hle (Nat.lt_succ_self t2)) a).1.trans
          (ih hle (fun t ht1 ht2 => hno t ht1 (Nat.lt_succ_of_lt ht2)))
      · have : t1 = t2 + 1 := by omega
        subst this; rfl
  induction k with
  | zero =>
    have h0 := hconst_between 0 (nthIndex P hinf 0) (Nat.zero_le _) (fun t _ ht => nthIndex_none_before_zero P hinf ht)
    rw [h0, (hinit a).1]
    simp [TwoActionUcbTrace.count]
  | succ k ih =>
    have hbet := hconst_between (nthIndex P hinf k + 1) (nthIndex P hinf (k + 1))
      (Nat.succ_le_of_lt (nthIndex_strictMono P hinf (Nat.lt_succ_self k)))
      (fun t ht1 ht2 => nthIndex_none_between P hinf k (Nat.lt_of_succ_le ht1) ht2)
    have hst := (hstep (nthIndex P hinf k) (nthIndex_spec P hinf k) a).1
    rw [hbet, hst, count_succ, ih]
    simp only [addSample, true_and]
    change ((tblSeq (nthIndex P hinf k)).N st a +
            if pickUcbAction b init (tie (nthIndex P hinf k)) (tblSeq (nthIndex P hinf k)) st = a then 1 else 0) =
           (if a = pickUcbAction b init (tie (nthIndex P hinf k)) (tblSeq (nthIndex P hinf k)) st
            then (tblSeq (nthIndex P hinf k)).N st a + 1 else (tblSeq (nthIndex P hinf k)).N st a)
    by_cases ha : pickUcbAction b init (tie (nthIndex P hinf k)) (tblSeq (nthIndex P hinf k)) st = a
    · rw [if_pos ha, if_pos ha.symm]
    · rw [if_neg ha, if_neg (Ne.symm ha), add_zero]

private lemma stateSubsequenceTrace_mean_eq {b : ℝ} {init : CyclicState → Bool}
    {tie : ℕ → CyclicState → Bool}
    (tblSeq : ℕ → EpisodeTable) (st : CyclicState)
    (P : ℕ → Prop) [DecidablePred P] (hinf : ∀ N, ∃ n ≥ N, P n)
    (retAt : ℕ → ℝ)
    (hinit : ∀ a, (tblSeq 0).N st a = 0 ∧ (tblSeq 0).sumRet st a = 0)
    (hskip : ∀ t, ¬ P t → ∀ a, (tblSeq (t + 1)).N st a = (tblSeq t).N st a ∧
      (tblSeq (t + 1)).sumRet st a = (tblSeq t).sumRet st a)
    (hstep : ∀ t, P t → ∀ a,
      (tblSeq (t + 1)).N st a = (addSample (tblSeq t) st (pickUcbAction b init (tie t) (tblSeq t) st) (retAt t)).N st a ∧
      (tblSeq (t + 1)).sumRet st a = (addSample (tblSeq t) st (pickUcbAction b init (tie t) (tblSeq t) st) (retAt t)).sumRet st a)
    (k : ℕ) (a : Bool) :
    (stateSubsequenceTrace tblSeq st P hinf retAt hinit hskip hstep).mean k a =
      (tblSeq (nthIndex P hinf k)).mean st a := by
  have hsum : (stateSubsequenceTrace tblSeq st P hinf retAt hinit hskip hstep).sumRet k a =
      (tblSeq (nthIndex P hinf k)).sumRet st a := by
    have hconst_between : ∀ t1 t2, t1 ≤ t2 → (∀ t, t1 ≤ t → t < t2 → ¬ P t) →
        (tblSeq t2).sumRet st a = (tblSeq t1).sumRet st a := by
      intro t1 t2 ht12 hno
      induction t2 with
      | zero =>
        have : t1 = 0 := by omega
        subst this; rfl
      | succ t2 ih =>
        by_cases hle : t1 ≤ t2
        · exact (hskip t2 (hno t2 hle (Nat.lt_succ_self t2)) a).2.trans
            (ih hle (fun t ht1 ht2 => hno t ht1 (Nat.lt_succ_of_lt ht2)))
        · have : t1 = t2 + 1 := by omega
          subst this; rfl
    induction k with
    | zero =>
      have h0 := hconst_between 0 (nthIndex P hinf 0) (Nat.zero_le _) (fun t _ ht => nthIndex_none_before_zero P hinf ht)
      rw [h0, (hinit a).2]
      simp [TwoActionUcbTrace.sumRet]
    | succ k ih =>
      have hbet := hconst_between (nthIndex P hinf k + 1) (nthIndex P hinf (k + 1))
        (Nat.succ_le_of_lt (nthIndex_strictMono P hinf (Nat.lt_succ_self k)))
        (fun t ht1 ht2 => nthIndex_none_between P hinf k (Nat.lt_of_succ_le ht1) ht2)
      have hst := (hstep (nthIndex P hinf k) (nthIndex_spec P hinf k) a).2
      rw [hbet, hst]
      unfold TwoActionUcbTrace.sumRet at ih ⊢
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases ha : (stateSubsequenceTrace tblSeq st P hinf retAt hinit hskip hstep).act k = a
      · have hmem : k ∉ (Finset.range k).filter
            (fun j => (stateSubsequenceTrace tblSeq st P hinf retAt hinit hskip hstep).act j = a) := by simp
        simp only [ha, ↓reduceIte, Finset.sum_insert hmem, ih]
        simp only [stateSubsequenceTrace] at ha ⊢
        rw [ha]; simp [addSample, add_comm]
      · simp only [ha, ↓reduceIte, ih]
        simp only [stateSubsequenceTrace] at ha ⊢
        simp [addSample, Ne.symm ha]
  unfold TwoActionUcbTrace.mean EpisodeTable.mean
  rw [hsum, stateSubsequenceTrace_count_eq]

/-- R3 bridge: for EVERY episode `t : ℕ`, `(tblSeq t).N st a` and `(tblSeq t).mean st a` equal
`tr.count k a` and `tr.mean k a` at `k = (tblSeq t).Ntot st`, and `(tblSeq t).Ntot st → ∞`. -/
private lemma stateSubsequenceTrace_all_t_eq {b : ℝ} {init : CyclicState → Bool}
    {tie : ℕ → CyclicState → Bool}
    (tblSeq : ℕ → EpisodeTable) (st : CyclicState)
    (P : ℕ → Prop) [DecidablePred P] (hinf : ∀ N, ∃ n ≥ N, P n)
    (retAt : ℕ → ℝ)
    (hinit : ∀ a, (tblSeq 0).N st a = 0 ∧ (tblSeq 0).sumRet st a = 0)
    (hskip : ∀ t, ¬ P t → ∀ a, (tblSeq (t + 1)).N st a = (tblSeq t).N st a ∧
      (tblSeq (t + 1)).sumRet st a = (tblSeq t).sumRet st a)
    (hstep : ∀ t, P t → ∀ a,
      (tblSeq (t + 1)).N st a = (addSample (tblSeq t) st (pickUcbAction b init (tie t) (tblSeq t) st) (retAt t)).N st a ∧
      (tblSeq (t + 1)).sumRet st a = (addSample (tblSeq t) st (pickUcbAction b init (tie t) (tblSeq t) st) (retAt t)).sumRet st a) :
    let tr := stateSubsequenceTrace tblSeq st P hinf retAt hinit hskip hstep
    (∀ t a, (tblSeq t).N st a = tr.count ((tblSeq t).Ntot st) a ∧
            (tblSeq t).mean st a = tr.mean ((tblSeq t).Ntot st) a) ∧
    Tendsto (fun t => (tblSeq t).Ntot st) atTop atTop := by
  intro tr
  have hconst_between : ∀ t1 t2, t1 ≤ t2 → (∀ t, t1 ≤ t → t < t2 → ¬ P t) →
      ∀ a, (tblSeq t2).N st a = (tblSeq t1).N st a ∧ (tblSeq t2).sumRet st a = (tblSeq t1).sumRet st a := by
    intro t1 t2 ht12 hno a
    induction t2 with
    | zero =>
      have : t1 = 0 := by omega
      subst this; exact ⟨rfl, rfl⟩
    | succ t2 ih =>
      by_cases hle : t1 ≤ t2
      · have h1 := hskip t2 (hno t2 hle (Nat.lt_succ_self t2)) a
        have h2 := ih hle (fun t ht1 ht2 => hno t ht1 (Nat.lt_succ_of_lt ht2))
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      · have : t1 = t2 + 1 := by omega
        subst this; exact ⟨rfl, rfl⟩
  have htot_at_idx : ∀ k, (tblSeq (nthIndex P hinf k)).Ntot st = k := by
    intro k
    unfold EpisodeTable.Ntot
    rw [← stateSubsequenceTrace_count_eq tblSeq st P hinf retAt hinit hskip hstep k false,
      ← stateSubsequenceTrace_count_eq tblSeq st P hinf retAt hinit hskip hstep k true]
    exact count_add_count tr k
  constructor
  · intro t a
    by_cases hlt0 : t ≤ nthIndex P hinf 0
    · have hc := hconst_between t (nthIndex P hinf 0) hlt0
        (fun s _ hs => nthIndex_none_before_zero P hinf hs)
      have htot : (tblSeq t).Ntot st = 0 := by
        unfold EpisodeTable.Ntot
        rw [← (hc false).1, ← (hc true).1]
        exact htot_at_idx 0
      rw [htot]
      have hN : (tblSeq t).N st a = tr.count 0 a := by
        rw [← (hc a).1]
        exact (stateSubsequenceTrace_count_eq tblSeq st P hinf retAt hinit hskip hstep 0 a).symm
      have hM : (tblSeq t).mean st a = tr.mean 0 a := by
        unfold EpisodeTable.mean
        rw [← (hc a).1, ← (hc a).2]
        exact (stateSubsequenceTrace_mean_eq tblSeq st P hinf retAt hinit hskip hstep 0 a).symm
      exact ⟨hN, hM⟩
    · have hex : ∃ k, t ≤ nthIndex P hinf k :=
        ⟨t, (nthIndex_strictMono P hinf).id_le t⟩
      let k := Nat.find hex
      have hk_ge : t ≤ nthIndex P hinf k := Nat.find_spec hex
      have hk_pos : 0 < k := by
        by_contra h0
        have : k = 0 := by omega
        rw [this] at hk_ge
        omega
      have hk_prev : nthIndex P hinf (k - 1) < t :=
        lt_of_not_ge (Nat.find_min hex (by omega))
      have hk_eq : (k - 1) + 1 = k := by omega
      have hc := hconst_between t (nthIndex P hinf k) hk_ge
        (fun s hts hsk => nthIndex_none_between P hinf (k - 1) (lt_of_lt_of_le hk_prev hts) (by rwa [hk_eq]))
      have htot : (tblSeq t).Ntot st = k := by
        unfold EpisodeTable.Ntot
        rw [← (hc false).1, ← (hc true).1]
        exact htot_at_idx k
      rw [htot]
      have hN : (tblSeq t).N st a = tr.count k a := by
        rw [← (hc a).1]
        exact (stateSubsequenceTrace_count_eq tblSeq st P hinf retAt hinit hskip hstep k a).symm
      have hM : (tblSeq t).mean st a = tr.mean k a := by
        unfold EpisodeTable.mean
        rw [← (hc a).1, ← (hc a).2]
        exact (stateSubsequenceTrace_mean_eq tblSeq st P hinf retAt hinit hskip hstep k a).symm
      exact ⟨hN, hM⟩
  · rw [tendsto_atTop_atTop]
    intro K
    refine ⟨nthIndex P hinf K, fun t ht => ?_⟩
    have hmono : Monotone (fun n => (tblSeq n).Ntot st) := by
      apply monotone_nat_of_le_succ
      intro n
      unfold EpisodeTable.Ntot
      by_cases hP : P n
      · rw [(hstep n hP false).1, (hstep n hP true).1]
        simp [addSample]; split_ifs <;> omega
      · rw [(hskip n hP false).1, (hskip n hP true).1]
    calc K = (tblSeq (nthIndex P hinf K)).Ntot st := (htot_at_idx K).symm
      _ ≤ (tblSeq t).Ntot st := hmono ht

/-- Coin-prefix sum identity for a `TwoActionUcbTrace` whose `false`-action returns at step `k`
use `coin (tr.count k false)`. -/
private lemma coin_prefix_mean_of_good_returns {b d : ℝ} (tr : TwoActionUcbTrace b) (coin : ℕ → Bool)
    (hret : ∀ k, tr.act k = false → tr.ret k = d * (1 + coinIndicator (tr.count k false) coin)) :
    ∀ n, 0 < tr.count n false →
      tr.mean n false = d * (1 + (∑ j ∈ Finset.range (tr.count n false), coinIndicator j coin) / (tr.count n false : ℝ)) := by
  have hsum : ∀ n, tr.sumRet n false =
      d * ((tr.count n false : ℝ) + ∑ j ∈ Finset.range (tr.count n false), coinIndicator j coin) := by
    intro n
    induction n with
    | zero => simp [TwoActionUcbTrace.sumRet, TwoActionUcbTrace.count]
    | succ n ih =>
      unfold TwoActionUcbTrace.sumRet at ih ⊢
      rw [Finset.range_add_one, Finset.filter_insert, count_succ]
      by_cases ha : tr.act n = false
      · have hmem : n ∉ (Finset.range n).filter (fun j => tr.act j = false) := by simp
        simp only [ha, ↓reduceIte, Finset.sum_insert hmem, ih, Finset.sum_range_succ, hret n ha]
        push_cast
        ring
      · simp [ha, ih]
  intro n hpos
  unfold TwoActionUcbTrace.mean
  rw [hsum n]
  have hne : (tr.count n false : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  field_simp

/-! ### Branch-1 and Branch-2 trace constructors and main theorems -/

/-- Branch-1 `x1` trace extracted from `cyclicRun`. -/
noncomputable def cyclicRunTraceX1 (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) (b : ℝ)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) (ω : CyclicCoinSpace)
    (hinf1 : ∀ N, ∃ n ≥ N, ω.1 n = false) : TwoActionUcbTrace b :=
  stateSubsequenceTrace (init := init) (tie := tie) (cyclicRun rule M b init tie repeatAct ω)
    .x1 (fun t => ω.1 t = false) hinf1
    (fun t => 1 + branch1YRet b init (tie t) (cyclicRun rule M b init tie repeatAct ω t) ω.2.1)
    (fun _ => ⟨rfl, rfl⟩)
    (fun t ht => by
      have htrue : ω.1 t = true := by cases h : ω.1 t <;> simp_all
      simpa [cyclicRun, htrue] using
        (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (cyclicRun rule M b init tie repeatAct ω t)
          ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.1)
    (fun t ht => by
      simpa [cyclicRun, ht] using
        (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (cyclicRun rule M b init tie repeatAct ω t)
          ω.2.1 ω.2.2.1 (ω.2.2.2 t)).1)

/-- Branch-1 `y1` trace extracted from `cyclicRun`. -/
noncomputable def cyclicRunTraceY1 (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) (b : ℝ)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) (ω : CyclicCoinSpace)
    (hinf1 : ∀ N, ∃ n ≥ N, ω.1 n = false) : TwoActionUcbTrace b :=
  stateSubsequenceTrace (init := init) (tie := tie) (cyclicRun rule M b init tie repeatAct ω)
    .y1 (fun t => ω.1 t = false) hinf1
    (fun t => branch1YRet b init (tie t) (cyclicRun rule M b init tie repeatAct ω t) ω.2.1)
    (fun _ => ⟨rfl, rfl⟩)
    (fun t ht => by
      have htrue : ω.1 t = true := by cases h : ω.1 t <;> simp_all
      simpa [cyclicRun, htrue] using
        (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (cyclicRun rule M b init tie repeatAct ω t)
          ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.1)
    (fun t ht => by
      simpa [cyclicRun, ht] using
        (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (cyclicRun rule M b init tie repeatAct ω t)
          ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.1)

/-- Branch-2 `x2` trace extracted from `cyclicRun`. -/
noncomputable def cyclicRunTraceX2 (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) (b : ℝ)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) (ω : CyclicCoinSpace)
    (hinf2 : ∀ N, ∃ n ≥ N, ω.1 n = true) : TwoActionUcbTrace b :=
  stateSubsequenceTrace (init := init) (tie := tie) (cyclicRun rule M b init tie repeatAct ω)
    .x2 (fun t => ω.1 t = true) hinf2
    (fun t => 1 + branch2YRet b init (tie t) (cyclicRun rule M b init tie repeatAct ω t) ω.2.2.1)
    (fun _ => ⟨rfl, rfl⟩)
    (fun t ht => by
      have hfalse : ω.1 t = false := by cases h : ω.1 t <;> simp_all
      simpa [cyclicRun, hfalse] using
        (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (cyclicRun rule M b init tie repeatAct ω t)
          ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.1)
    (fun t ht => by
      simpa [cyclicRun, ht] using
        (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (cyclicRun rule M b init tie repeatAct ω t)
          ω.2.1 ω.2.2.1 (ω.2.2.2 t)).1)

/-- Branch-2 `y2` trace extracted from `cyclicRun`. -/
noncomputable def cyclicRunTraceY2 (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) (b : ℝ)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) (ω : CyclicCoinSpace)
    (hinf2 : ∀ N, ∃ n ≥ N, ω.1 n = true) : TwoActionUcbTrace b :=
  stateSubsequenceTrace (init := init) (tie := tie) (cyclicRun rule M b init tie repeatAct ω)
    .y2 (fun t => ω.1 t = true) hinf2
    (fun t => branch2YRet b init (tie t) (cyclicRun rule M b init tie repeatAct ω t) ω.2.2.1)
    (fun _ => ⟨rfl, rfl⟩)
    (fun t ht => by
      have hfalse : ω.1 t = false := by cases h : ω.1 t <;> simp_all
      simpa [cyclicRun, hfalse] using
        (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (cyclicRun rule M b init tie repeatAct ω t)
          ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.1)
    (fun t ht => by
      simpa [cyclicRun, ht] using
        (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (cyclicRun rule M b init tie repeatAct ω t)
          ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.1)

private lemma cyclicRunTraceX1_all_t_eq (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) (b : ℝ)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) (ω : CyclicCoinSpace)
    (hinf1 : ∀ N, ∃ n ≥ N, ω.1 n = false) :
    (∀ t a,
      (cyclicRun rule M b init tie repeatAct ω t).N .x1 a =
        (cyclicRunTraceX1 rule hM b init tie repeatAct ω hinf1).count
          ((cyclicRun rule M b init tie repeatAct ω t).Ntot .x1) a ∧
      (cyclicRun rule M b init tie repeatAct ω t).mean .x1 a =
        (cyclicRunTraceX1 rule hM b init tie repeatAct ω hinf1).mean
          ((cyclicRun rule M b init tie repeatAct ω t).Ntot .x1) a) ∧
    Tendsto (fun t => (cyclicRun rule M b init tie repeatAct ω t).Ntot .x1) atTop atTop :=
  stateSubsequenceTrace_all_t_eq (init := init) (tie := tie)
    (cyclicRun rule M b init tie repeatAct ω) .x1 (fun t => ω.1 t = false) hinf1
    (fun t => 1 + branch1YRet b init (tie t) (cyclicRun rule M b init tie repeatAct ω t) ω.2.1)
    (fun _ => ⟨rfl, rfl⟩)
    (fun t ht => by
      have htrue : ω.1 t = true := by cases h : ω.1 t <;> simp_all
      simpa [cyclicRun, htrue] using
        (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (cyclicRun rule M b init tie repeatAct ω t)
          ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.1)
    (fun t ht => by
      simpa [cyclicRun, ht] using
        (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (cyclicRun rule M b init tie repeatAct ω t)
          ω.2.1 ω.2.2.1 (ω.2.2.2 t)).1)

private lemma cyclicRunTraceX2_all_t_eq (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) (b : ℝ)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) (ω : CyclicCoinSpace)
    (hinf2 : ∀ N, ∃ n ≥ N, ω.1 n = true) :
    (∀ t a,
      (cyclicRun rule M b init tie repeatAct ω t).N .x2 a =
        (cyclicRunTraceX2 rule hM b init tie repeatAct ω hinf2).count
          ((cyclicRun rule M b init tie repeatAct ω t).Ntot .x2) a ∧
      (cyclicRun rule M b init tie repeatAct ω t).mean .x2 a =
        (cyclicRunTraceX2 rule hM b init tie repeatAct ω hinf2).mean
          ((cyclicRun rule M b init tie repeatAct ω t).Ntot .x2) a) ∧
    Tendsto (fun t => (cyclicRun rule M b init tie repeatAct ω t).Ntot .x2) atTop atTop :=
  stateSubsequenceTrace_all_t_eq (init := init) (tie := tie)
    (cyclicRun rule M b init tie repeatAct ω) .x2 (fun t => ω.1 t = true) hinf2
    (fun t => 1 + branch2YRet b init (tie t) (cyclicRun rule M b init tie repeatAct ω t) ω.2.2.1)
    (fun _ => ⟨rfl, rfl⟩)
    (fun t ht => by
      have hfalse : ω.1 t = false := by cases h : ω.1 t <;> simp_all
      simpa [cyclicRun, hfalse] using
        (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (cyclicRun rule M b init tie repeatAct ω t)
          ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.1)
    (fun t ht => by
      simpa [cyclicRun, ht] using
        (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (cyclicRun rule M b init tie repeatAct ω t)
          ω.2.1 ω.2.2.1 (ω.2.2.2 t)).1)

/-- Almost-sure non-convergence of the concrete episode-level MC-UCB algorithm `cyclicRun`
(for both first-visit and every-visit updates, uncapped absorption `M = none` or any cutoff
`some m` with `5 ≤ m`, any `b > 0`, any `init`, any time-varying `tie : ℕ → CyclicState → Bool`,
and any optional repeat-visit action substitution `repeatAct`, assuming `GelfondSchneider`):
almost surely under `cyclicCoinMeasure`, at least one branch `i ∈ {false, true}` has an optimal
action `a` at `x_i` with `Q*(x_i, a) = 1 + 3 d_i / 2 ≥ 5 / 2`, permanent empirical mean `1`
for ALL completed episodes `t` after its first sample, and asymptotic count
`N_t(x_i, a) / ((b / (3 d_i / 2))^2 * log (Ntot_t(x_i))) → 1` as `t → ∞`. -/
theorem cyclicRun_ae_nonconvergence (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) {b : ℝ} (hb : 0 < b)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) :
    ∀ᵐ ω ∂cyclicCoinMeasure,
      GelfondSchneider →
      (∃ a : Bool,
        cyclicQStar .x1 a = 1 + (3 / 2 : ℝ) * branchScale false ∧
        (5 / 2 : ℝ) ≤ cyclicQStar .x1 a ∧
        (∀ t : ℕ, 0 < (cyclicRun rule M b init tie repeatAct ω t).N .x1 a →
          (cyclicRun rule M b init tie repeatAct ω t).mean .x1 a = 1) ∧
        Tendsto
          (fun t => ((cyclicRun rule M b init tie repeatAct ω t).N .x1 a : ℝ) /
            ((b / ((3 / 2 : ℝ) * branchScale false)) ^ 2 *
              Real.log ((cyclicRun rule M b init tie repeatAct ω t).Ntot .x1 : ℝ)))
          atTop (nhds 1)) ∨
      (∃ a : Bool,
        cyclicQStar .x2 a = 1 + (3 / 2 : ℝ) * branchScale true ∧
        (5 / 2 : ℝ) ≤ cyclicQStar .x2 a ∧
        (∀ t : ℕ, 0 < (cyclicRun rule M b init tie repeatAct ω t).N .x2 a →
          (cyclicRun rule M b init tie repeatAct ω t).mean .x2 a = 1) ∧
        Tendsto
          (fun t => ((cyclicRun rule M b init tie repeatAct ω t).N .x2 a : ℝ) /
            ((b / ((3 / 2 : ℝ) * branchScale true)) ^ 2 *
              Real.log ((cyclicRun rule M b init tie repeatAct ω t).Ntot .x2 : ℝ)))
          atTop (nhds 1)) := by
  filter_upwards [cyclic_mdp_ae_nonconvergence] with ω ⟨⟨hinf1, hinf2⟩, _, hmain⟩ hGS
  let x1 := cyclicRunTraceX1 rule hM b init tie repeatAct ω hinf1
  let y1 := cyclicRunTraceY1 rule hM b init tie repeatAct ω hinf1
  let x2 := cyclicRunTraceX2 rule hM b init tie repeatAct ω hinf2
  let y2 := cyclicRunTraceY2 rule hM b init tie repeatAct ω hinf2
  have hsh1 : ∀ t, x1.ret t = 1 + y1.ret t := fun _ => rfl
  have hsh2 : ∀ t, x2.ret t = 1 + y2.ret t := fun _ => rfl
  have hg1 : ∀ t, y1.act t = false → y1.ret t = branchScale false ∨ y1.ret t = 2 * branchScale false := by
    intro t ht
    change branch1YRet b init _ _ ω.2.1 = _ ∨ branch1YRet b init _ _ ω.2.1 = _
    unfold branch1YRet
    change pickUcbAction b init _ _ .y1 = false at ht
    rw [if_pos ht]
    unfold coinIndicator
    split_ifs
    · right; ring
    · left; ring
  have hg2 : ∀ t, y2.act t = false → y2.ret t = branchScale true ∨ y2.ret t = 2 * branchScale true := by
    intro t ht
    change branch2YRet b init _ _ ω.2.2.1 = _ ∨ branch2YRet b init _ _ ω.2.2.1 = _
    unfold branch2YRet
    change pickUcbAction b init _ _ .y2 = false at ht
    rw [if_pos ht]
    unfold coinIndicator
    split_ifs
    · right; ring
    · left; ring
  have hz1 : ∀ t, y1.act t = true → y1.ret t = 0 := by
    intro t ht
    change branch1YRet b init _ _ ω.2.1 = 0
    unfold branch1YRet
    change pickUcbAction b init _ _ .y1 = true at ht
    simp [ht]
  have hz2 : ∀ t, y2.act t = true → y2.ret t = 0 := by
    intro t ht
    change branch2YRet b init _ _ ω.2.2.1 = 0
    unfold branch2YRet
    change pickUcbAction b init _ _ .y2 = true at ht
    simp [ht]
  have hcoup1 : ∀ n, 0 < y1.count n false →
      y1.mean n false = branchScale false *
        (1 + (∑ k ∈ Finset.range (y1.count n false), coinIndicator k ω.2.1) / (y1.count n false : ℝ)) := by
    apply coin_prefix_mean_of_good_returns y1 ω.2.1
    intro k hk
    have hceq : y1.count k false =
        (cyclicRun rule M b init tie repeatAct ω (nthIndex (fun t => ω.1 t = false) hinf1 k)).N .y1 false :=
      stateSubsequenceTrace_count_eq (init := init) (tie := tie) (cyclicRun rule M b init tie repeatAct ω) .y1
        (fun t => ω.1 t = false) hinf1 _ _ _ _ k false
    change branch1YRet b init _ _ ω.2.1 = _
    unfold branch1YRet
    change pickUcbAction b init _ _ .y1 = false at hk
    rw [if_pos hk, hceq]
  have hcoup2 : ∀ n, 0 < y2.count n false →
      y2.mean n false = branchScale true *
        (1 + (∑ k ∈ Finset.range (y2.count n false), coinIndicator k ω.2.2.1) / (y2.count n false : ℝ)) := by
    apply coin_prefix_mean_of_good_returns y2 ω.2.2.1
    intro k hk
    have hceq : y2.count k false =
        (cyclicRun rule M b init tie repeatAct ω (nthIndex (fun t => ω.1 t = true) hinf2 k)).N .y2 false :=
      stateSubsequenceTrace_count_eq (init := init) (tie := tie) (cyclicRun rule M b init tie repeatAct ω) .y2
        (fun t => ω.1 t = true) hinf2 _ _ _ _ k false
    change branch2YRet b init _ _ ω.2.2.1 = _
    unfold branch2YRet
    change pickUcbAction b init _ _ .y2 = false at hk
    rw [if_pos hk, hceq]
  have hd1_pos : (0 : ℝ) ≤ 2 * branchScale false := by rw [branchScale_false]; norm_num
  have hd2_pos : (0 : ℝ) ≤ 2 * branchScale true := by
    have := branchScale_true_ge_one; linarith
  have hbdd1 : ∀ t, |y1.ret t| ≤ 2 * branchScale false := by
    intro t
    cases h : y1.act t
    · rcases hg1 t h with hr | hr <;> rw [hr, abs_of_nonneg (by rw [branchScale_false]; norm_num)] <;>
        rw [branchScale_false] <;> norm_num
    · rw [hz1 t h, abs_zero]; exact hd1_pos
  have hbdd2 : ∀ t, |y2.ret t| ≤ 2 * branchScale true := by
    intro t
    cases h : y2.act t
    · have hge := branchScale_true_ge_one
      rcases hg2 t h with hr | hr <;> rw [hr, abs_of_nonneg (by linarith)] <;> linarith
    · rw [hz2 t h, abs_zero]; exact hd2_pos
  have hd10 := twoActionUcbTrace_count_tendsto_atTop hb hd1_pos y1 hbdd1 false
  have hd11 := twoActionUcbTrace_count_tendsto_atTop hb hd1_pos y1 hbdd1 true
  have hd20 := twoActionUcbTrace_count_tendsto_atTop hb hd2_pos y2 hbdd2 false
  have hd21 := twoActionUcbTrace_count_tendsto_atTop hb hd2_pos y2 hbdd2 true
  have hx1_all := cyclicRunTraceX1_all_t_eq rule hM b init tie repeatAct ω hinf1
  have hx2_all := cyclicRunTraceX2_all_t_eq rule hM b init tie repeatAct ω hinf2
  rcases hmain hb hGS x1 y1 x2 y2 hsh1 hsh2 hg1 hg2 hz1 hz2 hcoup1 hcoup2 hd10 hd11 hd20 hd21 with
    ⟨a, hq, hge, hconst, hasymp⟩ | ⟨a, hq, hge, hconst, hasymp⟩
  · left
    refine ⟨a, hq, hge, ?_, ?_⟩
    · intro t hpos
      have hN := (hx1_all.1 t a).1
      have hM' := (hx1_all.1 t a).2
      rw [hM']
      exact hconst _ (by rw [← hN]; exact hpos)
    · have hcomp := hasymp.comp hx1_all.2
      refine hcomp.congr (fun t => ?_)
      dsimp only [Function.comp_apply]
      rw [← (hx1_all.1 t a).1]
  · right
    refine ⟨a, hq, hge, ?_, ?_⟩
    · intro t hpos
      have hN := (hx2_all.1 t a).1
      have hM' := (hx2_all.1 t a).2
      rw [hM']
      exact hconst _ (by rw [← hN]; exact hpos)
    · have hcomp := hasymp.comp hx2_all.2
      refine hcomp.congr (fun t => ?_)
      dsimp only [Function.comp_apply]
      rw [← (hx2_all.1 t a).1]

/-- Stronger algebraic-`b` non-convergence theorem: when `b > 0` is algebraic over `ℚ`
(assuming `HermiteLindemann`), BOTH branches fail to converge almost surely under `cyclicRun`. -/
theorem cyclicRun_ae_nonconvergence_algebraic (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) {b : ℝ} (hb : 0 < b) (hbalg : IsAlgebraic ℚ b)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) :
    ∀ᵐ ω ∂cyclicCoinMeasure,
      HermiteLindemann →
      (∃ a : Bool,
        cyclicQStar .x1 a = 1 + (3 / 2 : ℝ) * branchScale false ∧
        (5 / 2 : ℝ) ≤ cyclicQStar .x1 a ∧
        (∀ t : ℕ, 0 < (cyclicRun rule M b init tie repeatAct ω t).N .x1 a →
          (cyclicRun rule M b init tie repeatAct ω t).mean .x1 a = 1) ∧
        Tendsto
          (fun t => ((cyclicRun rule M b init tie repeatAct ω t).N .x1 a : ℝ) /
            ((b / ((3 / 2 : ℝ) * branchScale false)) ^ 2 *
              Real.log ((cyclicRun rule M b init tie repeatAct ω t).Ntot .x1 : ℝ)))
          atTop (nhds 1)) ∧
      (∃ a : Bool,
        cyclicQStar .x2 a = 1 + (3 / 2 : ℝ) * branchScale true ∧
        (5 / 2 : ℝ) ≤ cyclicQStar .x2 a ∧
        (∀ t : ℕ, 0 < (cyclicRun rule M b init tie repeatAct ω t).N .x2 a →
          (cyclicRun rule M b init tie repeatAct ω t).mean .x2 a = 1) ∧
        Tendsto
          (fun t => ((cyclicRun rule M b init tie repeatAct ω t).N .x2 a : ℝ) /
            ((b / ((3 / 2 : ℝ) * branchScale true)) ^ 2 *
              Real.log ((cyclicRun rule M b init tie repeatAct ω t).Ntot .x2 : ℝ)))
          atTop (nhds 1)) := by
  filter_upwards [cyclicCoinMeasure_ae_good_event] with ω ⟨⟨hinf1, hinf2⟩, hslln1, hslln2, _⟩ hHL
  have hnotie1 : ¬ HasScoreTie b (branchScale false) := by
    intro ht
    have hd1 : (0 : ℝ) < branchScale false := by rw [branchScale_false]; norm_num
    have halg1 : IsAlgebraic ℚ (b / branchScale false) := by
      rw [branchScale_false, div_one]; exact hbalg
    exact no_tie_of_algebraic_ratio hb hd1 halg1 ⟨hHL, ht⟩
  have hnotie2 : ¬ HasScoreTie b (branchScale true) := by
    intro ht
    have hd2 : (0 : ℝ) < branchScale true := by have := branchScale_true_ge_one; linarith
    have hd2_alg : IsAlgebraic ℚ (branchScale true) := by
      refine ⟨Polynomial.X ^ 3 - Polynomial.C (2 : ℚ), ?_, ?_⟩
      · exact (Polynomial.monic_X_pow_sub_C _ (by norm_num)).ne_zero
      · simp only [Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C,
          map_ofNat, sub_eq_zero]
        unfold branchScale
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
    have halg2 : IsAlgebraic ℚ (b / branchScale true) := by
      rw [div_eq_mul_inv]
      exact hbalg.mul hd2_alg.inv
    exact no_tie_of_algebraic_ratio hb hd2 halg2 ⟨hHL, ht⟩
  let x1 := cyclicRunTraceX1 rule hM b init tie repeatAct ω hinf1
  let y1 := cyclicRunTraceY1 rule hM b init tie repeatAct ω hinf1
  let x2 := cyclicRunTraceX2 rule hM b init tie repeatAct ω hinf2
  let y2 := cyclicRunTraceY2 rule hM b init tie repeatAct ω hinf2
  have hsh1 : ∀ t, x1.ret t = 1 + y1.ret t := fun _ => rfl
  have hsh2 : ∀ t, x2.ret t = 1 + y2.ret t := fun _ => rfl
  have hg1 : ∀ t, y1.act t = false → y1.ret t = branchScale false ∨ y1.ret t = 2 * branchScale false := by
    intro t ht
    change branch1YRet b init _ _ ω.2.1 = _ ∨ branch1YRet b init _ _ ω.2.1 = _
    unfold branch1YRet
    change pickUcbAction b init _ _ .y1 = false at ht
    rw [if_pos ht]; unfold coinIndicator; split_ifs
    · right; ring
    · left; ring
  have hg2 : ∀ t, y2.act t = false → y2.ret t = branchScale true ∨ y2.ret t = 2 * branchScale true := by
    intro t ht
    change branch2YRet b init _ _ ω.2.2.1 = _ ∨ branch2YRet b init _ _ ω.2.2.1 = _
    unfold branch2YRet
    change pickUcbAction b init _ _ .y2 = false at ht
    rw [if_pos ht]; unfold coinIndicator; split_ifs
    · right; ring
    · left; ring
  have hz1 : ∀ t, y1.act t = true → y1.ret t = 0 := by
    intro t ht; change branch1YRet b init _ _ ω.2.1 = 0; unfold branch1YRet
    change pickUcbAction b init _ _ .y1 = true at ht; simp [ht]
  have hz2 : ∀ t, y2.act t = true → y2.ret t = 0 := by
    intro t ht; change branch2YRet b init _ _ ω.2.2.1 = 0; unfold branch2YRet
    change pickUcbAction b init _ _ .y2 = true at ht; simp [ht]
  have hd1_pos : (0 : ℝ) ≤ 2 * branchScale false := by rw [branchScale_false]; norm_num
  have hd2_pos : (0 : ℝ) ≤ 2 * branchScale true := by have := branchScale_true_ge_one; linarith
  have hbdd1 : ∀ t, |y1.ret t| ≤ 2 * branchScale false := by
    intro t; cases h : y1.act t
    · rcases hg1 t h with hr | hr <;> rw [hr, abs_of_nonneg (by rw [branchScale_false]; norm_num)] <;>
        rw [branchScale_false] <;> norm_num
    · rw [hz1 t h, abs_zero]; exact hd1_pos
  have hbdd2 : ∀ t, |y2.ret t| ≤ 2 * branchScale true := by
    intro t; cases h : y2.act t
    · have hge := branchScale_true_ge_one
      rcases hg2 t h with hr | hr <;> rw [hr, abs_of_nonneg (by linarith)] <;> linarith
    · rw [hz2 t h, abs_zero]; exact hd2_pos
  have hd10 := twoActionUcbTrace_count_tendsto_atTop hb hd1_pos y1 hbdd1 false
  have hd11 := twoActionUcbTrace_count_tendsto_atTop hb hd1_pos y1 hbdd1 true
  have hd20 := twoActionUcbTrace_count_tendsto_atTop hb hd2_pos y2 hbdd2 false
  have hd21 := twoActionUcbTrace_count_tendsto_atTop hb hd2_pos y2 hbdd2 true
  have hcoup1 : ∀ n, 0 < y1.count n false →
      y1.mean n false = branchScale false *
        (1 + (∑ k ∈ Finset.range (y1.count n false), coinIndicator k ω.2.1) / (y1.count n false : ℝ)) := by
    apply coin_prefix_mean_of_good_returns y1 ω.2.1
    intro k hk
    have hceq : y1.count k false =
        (cyclicRun rule M b init tie repeatAct ω (nthIndex (fun t => ω.1 t = false) hinf1 k)).N .y1 false :=
      stateSubsequenceTrace_count_eq (init := init) (tie := tie) (cyclicRun rule M b init tie repeatAct ω) .y1
        (fun t => ω.1 t = false) hinf1 _ _ _ _ k false
    change branch1YRet b init _ _ ω.2.1 = _
    unfold branch1YRet; change pickUcbAction b init _ _ .y1 = false at hk
    rw [if_pos hk, hceq]
  have hcoup2 : ∀ n, 0 < y2.count n false →
      y2.mean n false = branchScale true *
        (1 + (∑ k ∈ Finset.range (y2.count n false), coinIndicator k ω.2.2.1) / (y2.count n false : ℝ)) := by
    apply coin_prefix_mean_of_good_returns y2 ω.2.2.1
    intro k hk
    have hceq : y2.count k false =
        (cyclicRun rule M b init tie repeatAct ω (nthIndex (fun t => ω.1 t = true) hinf2 k)).N .y2 false :=
      stateSubsequenceTrace_count_eq (init := init) (tie := tie) (cyclicRun rule M b init tie repeatAct ω) .y2
        (fun t => ω.1 t = true) hinf2 _ _ _ _ k false
    change branch2YRet b init _ _ ω.2.2.1 = _
    unfold branch2YRet; change pickUcbAction b init _ _ .y2 = false at hk
    rw [if_pos hk, hceq]
  have hmean1 : Tendsto (fun n => y1.mean n false) atTop (nhds ((3 / 2 : ℝ) * branchScale false)) := by
    have hlim : Tendsto
        (fun n => branchScale false *
          (1 + (∑ k ∈ Finset.range (y1.count n false), coinIndicator k ω.2.1) / (y1.count n false : ℝ)))
        atTop (nhds ((3 / 2 : ℝ) * branchScale false)) := by
      have h : Tendsto
          (fun n => branchScale false *
            (1 + (∑ k ∈ Finset.range (y1.count n false), coinIndicator k ω.2.1) / (y1.count n false : ℝ)))
          atTop (nhds (branchScale false * (1 + 1 / 2))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add (hslln1.comp hd10))
      have hEq : branchScale false * (1 + 1 / 2 : ℝ) = (3 / 2 : ℝ) * branchScale false := by ring
      rwa [hEq] at h
    refine hlim.congr' ?_
    filter_upwards [hd10.eventually (eventually_ge_atTop 1)] with n hn
    exact (hcoup1 n (by omega)).symm
  have hmean2 : Tendsto (fun n => y2.mean n false) atTop (nhds ((3 / 2 : ℝ) * branchScale true)) := by
    have hlim : Tendsto
        (fun n => branchScale true *
          (1 + (∑ k ∈ Finset.range (y2.count n false), coinIndicator k ω.2.2.1) / (y2.count n false : ℝ)))
        atTop (nhds ((3 / 2 : ℝ) * branchScale true)) := by
      have h : Tendsto
          (fun n => branchScale true *
            (1 + (∑ k ∈ Finset.range (y2.count n false), coinIndicator k ω.2.2.1) / (y2.count n false : ℝ)))
          atTop (nhds (branchScale true * (1 + 1 / 2))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add (hslln2.comp hd20))
      have hEq : branchScale true * (1 + 1 / 2 : ℝ) = (3 / 2 : ℝ) * branchScale true := by ring
      rwa [hEq] at h
    refine hlim.congr' ?_
    filter_upwards [hd20.eventually (eventually_ge_atTop 1)] with n hn
    exact (hcoup2 n (by omega)).symm
  have hx1_all := cyclicRunTraceX1_all_t_eq rule hM b init tie repeatAct ω hinf1
  have hx2_all := cyclicRunTraceX2_all_t_eq rule hM b init tie repeatAct ω hinf2
  have hmdp := cyclic_mdp_bellman_and_properness
  constructor
  · have hnt1 := noPostInitTie_of_not_hasScoreTie y1 hg1 hz1 hnotie1
    rcases (initialPerm_bijective x1 y1).2 true with ⟨a, ha⟩
    have hμ1 : (0 : ℝ) < (3 / 2 : ℝ) * branchScale false := by rw [branchScale_false]; norm_num
    rcases pairing_persistence_of_no_ties_full hb hμ1 x1 y1 hsh1 hz1 hnt1 hmean1 hd10 hd11 a ha with
      ⟨_, hconst, hasymp⟩
    refine ⟨a, hmdp.2.1 a, (hmdp.2.2.2.1 a).1, ?_, ?_⟩
    · intro t hpos
      have hN := (hx1_all.1 t a).1
      have hM' := (hx1_all.1 t a).2
      rw [hM']
      exact hconst _ (by rw [← hN]; exact hpos)
    · have hcomp := hasymp.comp hx1_all.2
      refine hcomp.congr (fun t => ?_)
      dsimp only [Function.comp_apply]
      rw [← (hx1_all.1 t a).1]
  · have hnt2 := noPostInitTie_of_not_hasScoreTie y2 hg2 hz2 hnotie2
    rcases (initialPerm_bijective x2 y2).2 true with ⟨a, ha⟩
    have hμ2 : (0 : ℝ) < (3 / 2 : ℝ) * branchScale true := by have := branchScale_true_ge_one; linarith
    rcases pairing_persistence_of_no_ties_full hb hμ2 x2 y2 hsh2 hz2 hnt2 hmean2 hd20 hd21 a ha with
      ⟨_, hconst, hasymp⟩
    refine ⟨a, hmdp.2.2.1 a, (hmdp.2.2.2.1 a).2, ?_, ?_⟩
    · intro t hpos
      have hN := (hx2_all.1 t a).1
      have hM' := (hx2_all.1 t a).2
      rw [hM']
      exact hconst _ (by rw [← hN]; exact hpos)
    · have hcomp := hasymp.comp hx2_all.2
      refine hcomp.congr (fun t => ?_)
      dsimp only [Function.comp_apply]
      rw [← (hx2_all.1 t a).1]

/-! ### R4: Every state-action pair `(st, a)` is visited infinitely often along `cyclicRun` -/

/-- Helper: if `N` is monotone and diverges along a subsequence `idx`, then `N` diverges. -/
private lemma tendsto_atTop_of_mono_subseq {f : ℕ → ℕ} (hmono : Monotone f) {idx : ℕ → ℕ}
    (hsub : Tendsto (fun k => f (idx k)) atTop atTop) :
    Tendsto f atTop atTop := by
  rw [tendsto_atTop_atTop] at hsub ⊢
  intro K
  rcases hsub K with ⟨k, hk⟩
  exact ⟨idx k, fun n hn => le_trans (hk k (le_refl k)) (hmono hn)⟩

/-- Helper: `tbl.N st a` is monotone in episode index `t` for every `(st, a)`. -/
private lemma cyclicRun_N_mono (rule : UpdateRule) {M : Option ℕ} (hM : ∀ m, M = some m → 5 ≤ m) (b : ℝ)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool) (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) (ω : CyclicCoinSpace) (st : CyclicState) (a : Bool) :
    Monotone (fun t => (cyclicRun rule M b init tie repeatAct ω t).N st a) := by
  apply monotone_nat_of_le_succ
  intro t
  cases hbr : ω.1 t
  · have h1 := runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (cyclicRun rule M b init tie repeatAct ω t)
      ω.2.1 ω.2.2.1 (ω.2.2.2 t)
    dsimp only [cyclicRun]
    rw [hbr]
    cases st
    · rw [(h1.2.2.2.2.1 a).1]; simp [addSample]; split_ifs <;> omega
    · rw [(h1.1 a).1]; simp [addSample]; split_ifs <;> omega
    · by_cases hax : pickUcbAction b init (tie t) (cyclicRun rule M b init tie repeatAct ω t) .x1 = true
      · rw [(h1.2.2.2.2.2.1 hax a).1]; simp [addSample]; split_ifs <;> omega
      · have hax' : pickUcbAction b init (tie t) (cyclicRun rule M b init tie repeatAct ω t) .x1 = false := by
          cases h : pickUcbAction b init (tie t) (cyclicRun rule M b init tie repeatAct ω t) .x1 <;> simp_all
        rw [(h1.2.2.2.2.2.2.1 hax' a).1]
    · rw [(h1.2.1 a).1]; simp [addSample]; split_ifs <;> omega
    · by_cases hh : pickUcbAction b init (tie t) (cyclicRun rule M b init tie repeatAct ω t) .y1 = false ∧
          ω.2.1 ((cyclicRun rule M b init tie repeatAct ω t).N .y1 false) = true
      · rw [(h1.2.2.2.2.2.2.2.1 hh a).1]; simp [addSample]; split_ifs <;> omega
      · rw [(h1.2.2.2.2.2.2.2.2.1 hh a).1]
    · rw [(h1.2.2.1 a).1]
    · rw [(h1.2.2.2.2.2.2.2.2.2.1 a).1]
    · rw [(h1.2.2.2.1 a).1]
    · rw [(h1.2.2.2.2.2.2.2.2.2.2.1 a).1]
    · exact h1.2.2.2.2.2.2.2.2.2.2.2.2.1 a
  · have h2 := runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (cyclicRun rule M b init tie repeatAct ω t)
      ω.2.1 ω.2.2.1 (ω.2.2.2 t)
    dsimp only [cyclicRun]
    rw [hbr]
    cases st
    · rw [(h2.2.2.2.2.1 a).1]; simp [addSample]; split_ifs <;> omega
    · rw [(h2.2.2.1 a).1]
    · rw [(h2.2.2.2.2.2.2.2.2.2.1 a).1]
    · rw [(h2.2.2.2.1 a).1]
    · rw [(h2.2.2.2.2.2.2.2.2.2.2.1 a).1]
    · rw [(h2.1 a).1]; simp [addSample]; split_ifs <;> omega
    · by_cases hax : pickUcbAction b init (tie t) (cyclicRun rule M b init tie repeatAct ω t) .x2 = true
      · rw [(h2.2.2.2.2.2.1 hax a).1]; simp [addSample]; split_ifs <;> omega
      · have hax' : pickUcbAction b init (tie t) (cyclicRun rule M b init tie repeatAct ω t) .x2 = false := by
          cases h : pickUcbAction b init (tie t) (cyclicRun rule M b init tie repeatAct ω t) .x2 <;> simp_all
        rw [(h2.2.2.2.2.2.2.1 hax' a).1]
    · rw [(h2.2.1 a).1]; simp [addSample]; split_ifs <;> omega
    · by_cases hh : pickUcbAction b init (tie t) (cyclicRun rule M b init tie repeatAct ω t) .y2 = false ∧
          ω.2.2.1 ((cyclicRun rule M b init tie repeatAct ω t).N .y2 false) = true
      · rw [(h2.2.2.2.2.2.2.2.1 hh a).1]; simp [addSample]; split_ifs <;> omega
      · rw [(h2.2.2.2.2.2.2.2.2.1 hh a).1]
    · exact h2.2.2.2.2.2.2.2.2.2.2.2.2.1 a

/-- Almost surely under `cyclicCoinMeasure`, every state-action pair `(st, a)` of the 10-state
cyclic MDP is visited infinitely often along `cyclicRun`. -/
theorem cyclicRun_all_pairs_diverge (rule : UpdateRule) {M : Option ℕ} (hM : ∀ m, M = some m → 5 ≤ m)
    {b : ℝ} (hb : 0 < b) (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool) (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) :
    ∀ᵐ ω ∂cyclicCoinMeasure,
      ∀ (st : CyclicState) (a : Bool),
        Tendsto (fun t => (cyclicRun rule M b init tie repeatAct ω t).N st a) atTop atTop := by
  have hcoin1_io : ∀ᵐ ω ∂cyclicCoinMeasure, ∀ N, ∃ k ≥ N, ω.2.1 k = true := by
    have h : ∀ᵐ ω ∂cyclicCoinMeasure,
        (∀ N : ℕ, ∃ n ≥ N, ω.2.1 n = false) ∧ (∀ N : ℕ, ∃ n ≥ N, ω.2.1 n = true) :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae
        fairCoinSeq_ae_infinitely_often
    filter_upwards [h] with ω hω
    exact hω.2
  have hcoin2_io : ∀ᵐ ω ∂cyclicCoinMeasure, ∀ N, ∃ k ≥ N, ω.2.2.1 k = true := by
    have h : ∀ᵐ ω ∂cyclicCoinMeasure,
        (∀ N : ℕ, ∃ n ≥ N, ω.2.2.1 n = false) ∧ (∀ N : ℕ, ∃ n ≥ N, ω.2.2.1 n = true) :=
      (Measure.quasiMeasurePreserving_fst.comp
        (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)).ae
        fairCoinSeq_ae_infinitely_often
    filter_upwards [h] with ω hω
    exact hω.2
  filter_upwards [cyclicCoinMeasure_ae_good_event, hcoin1_io, hcoin2_io] with
    ω ⟨⟨hinf1, hinf2⟩, _, _, _⟩ hgc1_io hgc2_io
  let tbl := cyclicRun rule M b init tie repeatAct ω
  let x1 := cyclicRunTraceX1 rule hM b init tie repeatAct ω hinf1
  let y1 := cyclicRunTraceY1 rule hM b init tie repeatAct ω hinf1
  let x2 := cyclicRunTraceX2 rule hM b init tie repeatAct ω hinf2
  let y2 := cyclicRunTraceY2 rule hM b init tie repeatAct ω hinf2
  have hd1_pos : (0 : ℝ) ≤ 2 * branchScale false := by rw [branchScale_false]; norm_num
  have hd2_pos : (0 : ℝ) ≤ 2 * branchScale true := by have := branchScale_true_ge_one; linarith
  have hC_pos : (0 : ℝ) ≤ 1 + 2 * branchScale true := by linarith
  have hy1_bdd : ∀ t, |y1.ret t| ≤ 1 + 2 * branchScale true := by
    intro t
    change |branch1YRet b init _ _ ω.2.1| ≤ _
    unfold branch1YRet coinIndicator
    have hge := branchScale_true_ge_one
    split_ifs
    · rw [branchScale_false, abs_of_nonneg (by norm_num)]; linarith
    · rw [branchScale_false, abs_of_nonneg (by norm_num)]; linarith
    · rw [abs_zero]; linarith
  have hy2_bdd : ∀ t, |y2.ret t| ≤ 1 + 2 * branchScale true := by
    intro t
    change |branch2YRet b init _ _ ω.2.2.1| ≤ _
    unfold branch2YRet coinIndicator
    have hge := branchScale_true_ge_one
    split_ifs
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_zero]; linarith
  have hx1_bdd : ∀ t, |x1.ret t| ≤ 2 + 2 * branchScale true := by
    intro t
    have hy := hy1_bdd t
    have : x1.ret t = 1 + y1.ret t := rfl
    rw [this]
    have := abs_add_le (1 : ℝ) (y1.ret t)
    simp only [abs_one] at this
    linarith
  have hx2_bdd : ∀ t, |x2.ret t| ≤ 2 + 2 * branchScale true := by
    intro t
    have hy := hy2_bdd t
    have : x2.ret t = 1 + y2.ret t := rfl
    rw [this]
    have := abs_add_le (1 : ℝ) (y2.ret t)
    simp only [abs_one] at this
    linarith
  have hC2_pos : (0 : ℝ) ≤ 2 + 2 * branchScale true := by linarith
  have hx1_div : ∀ a, Tendsto (fun k => x1.count k a) atTop atTop :=
    fun a => twoActionUcbTrace_count_tendsto_atTop hb hC2_pos x1 hx1_bdd a
  have hy1_div : ∀ a, Tendsto (fun k => y1.count k a) atTop atTop :=
    fun a => twoActionUcbTrace_count_tendsto_atTop hb hC_pos y1 hy1_bdd a
  have hx2_div : ∀ a, Tendsto (fun k => x2.count k a) atTop atTop :=
    fun a => twoActionUcbTrace_count_tendsto_atTop hb hC2_pos x2 hx2_bdd a
  have hy2_div : ∀ a, Tendsto (fun k => y2.count k a) atTop atTop :=
    fun a => twoActionUcbTrace_count_tendsto_atTop hb hC_pos y2 hy2_bdd a
  intro st a
  cases st
  · -- .s: visited every episode
    have hinf_s : ∀ N : ℕ, ∃ n ≥ N, True := fun N => ⟨N, le_refl N, trivial⟩
    let trS := stateSubsequenceTrace (init := init) (tie := tie) tbl .s (fun _ => True) hinf_s
      (fun t => if ω.1 t = false then 1 + branch1YRet b init (tie t) (tbl t) ω.2.1
                else 1 + branch2YRet b init (tie t) (tbl t) ω.2.2.1)
      (fun _ => ⟨rfl, rfl⟩)
      (fun _ h => absurd trivial h)
      (fun t _ => by
        cases hbr : ω.1 t
        · simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.1
        · simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.1)
    have hbdd_s : ∀ k, |trS.ret k| ≤ 2 + 2 * branchScale true := by
      intro k
      change |if ω.1 _ = false then 1 + branch1YRet b init _ _ ω.2.1
              else 1 + branch2YRet b init _ _ ω.2.2.1| ≤ _
      have hge := branchScale_true_ge_one
      split_ifs
      · unfold branch1YRet coinIndicator
        split_ifs
        · rw [branchScale_false, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ _)]; linarith
        · rw [branchScale_false, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ _)]; linarith
        · rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ _)]; linarith
      · unfold branch2YRet coinIndicator
        split_ifs
        · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ _)]; linarith
        · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ _)]; linarith
        · rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ _)]; linarith
    have hsub := twoActionUcbTrace_count_tendsto_atTop hb hC2_pos trS hbdd_s a
    refine tendsto_atTop_of_mono_subseq (cyclicRun_N_mono rule hM b init tie repeatAct ω .s a)
      (idx := nthIndex (fun _ : ℕ => True) hinf_s) ?_
    simpa only [trS, stateSubsequenceTrace_count_eq] using hsub
  · -- .x1
    refine tendsto_atTop_of_mono_subseq (cyclicRun_N_mono rule hM b init tie repeatAct ω .x1 a)
      (idx := nthIndex (fun t => ω.1 t = false) hinf1) ?_
    simpa only [x1, cyclicRunTraceX1, stateSubsequenceTrace_count_eq] using hx1_div a
  · -- .z1: visited when ω.1 t = false ∧ pickUcbAction ... .x1 = true
    have hinf_z1 : ∀ N, ∃ n ≥ N, ω.1 n = false ∧ pickUcbAction b init (tie n) (tbl n) .x1 = true := by
      intro N
      have hdiv := hx1_div true
      rw [tendsto_atTop_atTop] at hdiv
      rcases hdiv (x1.count N true + 1) with ⟨K, hK⟩
      have hlt : x1.count N true < x1.count K true := by linarith [hK K (le_refl K)]
      have hne : ∃ j, N ≤ j ∧ j < K ∧ x1.act j = true := by
        by_contra hall
        push_neg at hall
        have hle : x1.count K true ≤ x1.count N true := by
          unfold TwoActionUcbTrace.count
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
          refine ⟨?_, hj.2⟩
          by_contra hge
          push_neg at hge
          exact hall j hge hj.1 hj.2
        omega
      rcases hne with ⟨j, hjN, _, hjact⟩
      refine ⟨nthIndex (fun t => ω.1 t = false) hinf1 j, ?_, nthIndex_spec _ hinf1 j, hjact⟩
      exact le_trans hjN ((nthIndex_strictMono _ hinf1).id_le j)
    let trZ1 := stateSubsequenceTrace (init := init) (tie := tie) tbl .z1
      (fun t => ω.1 t = false ∧ pickUcbAction b init (tie t) (tbl t) .x1 = true) hinf_z1
      (fun t => 1 + branch1YRet b init (tie t) (tbl t) ω.2.1)
      (fun _ => ⟨rfl, rfl⟩)
      (fun t ht => by
        cases hbr : ω.1 t
        · have hax : pickUcbAction b init (tie t) (tbl t) .x1 = false := by
            cases h : pickUcbAction b init (tie t) (tbl t) .x1 <;> simp_all
          simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.1 hax
        · simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.2.2.1)
      (fun t ⟨hbr, hax⟩ => by
        simpa [tbl, cyclicRun, hbr] using
          (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.1 hax)
    have hbdd_z1 : ∀ k, |trZ1.ret k| ≤ 2 + 2 * branchScale true := by
      intro k
      change |1 + branch1YRet b init _ _ ω.2.1| ≤ _
      unfold branch1YRet coinIndicator
      have hge := branchScale_true_ge_one
      split_ifs
      · rw [branchScale_false, abs_of_nonneg (by norm_num)]; linarith
      · rw [branchScale_false, abs_of_nonneg (by norm_num)]; linarith
      · rw [abs_of_nonneg (by norm_num)]; linarith
    refine tendsto_atTop_of_mono_subseq (cyclicRun_N_mono rule hM b init tie repeatAct ω .z1 a)
      (idx := nthIndex (fun t => ω.1 t = false ∧ pickUcbAction b init (tie t) (tbl t) .x1 = true) hinf_z1) ?_
    simpa only [trZ1, stateSubsequenceTrace_count_eq] using
      twoActionUcbTrace_count_tendsto_atTop hb hC2_pos trZ1 hbdd_z1 a
  · -- .y1
    refine tendsto_atTop_of_mono_subseq (cyclicRun_N_mono rule hM b init tie repeatAct ω .y1 a)
      (idx := nthIndex (fun t => ω.1 t = false) hinf1) ?_
    simpa only [y1, cyclicRunTraceY1, stateSubsequenceTrace_count_eq] using hy1_div a
  · -- .h1: visited when ω.1 t = false ∧ pickUcbAction ... .y1 = false ∧ ω.2.1 ((tbl t).N .y1 false) = true
    have hinf_h1 : ∀ N, ∃ n ≥ N,
        ω.1 n = false ∧ pickUcbAction b init (tie n) (tbl n) .y1 = false ∧ ω.2.1 ((tbl n).N .y1 false) = true := by
      intro N
      rcases hgc1_io (y1.count N false) with ⟨c, hcge, hctrue⟩
      have hdiv := hy1_div false
      rw [tendsto_atTop_atTop] at hdiv
      rcases hdiv (c + 1) with ⟨K, hK⟩
      have hKge : c + 1 ≤ y1.count K false := hK K (le_refl K)
      -- Find the first j ≥ N where y1.count j false = c and y1.act j = false
      have hex : ∃ j, N ≤ j ∧ y1.count j false = c ∧ y1.act j = false := by
        have hstep_exists : ∀ m, y1.count N false ≤ m → m < y1.count K false →
            ∃ j, N ≤ j ∧ j < K ∧ y1.count j false = m ∧ y1.act j = false := by
          intro m hNm hmK
          let S := (Finset.range K).filter (fun j => y1.count j false = m ∧ y1.act j = false)
          -- Use least j such that y1.count (j + 1) false > m
          have hex_gt : ∃ j, y1.count j false > m := ⟨K, hmK⟩
          let j0 := Nat.find hex_gt
          have hj0_gt : m < y1.count j0 false := Nat.find_spec hex_gt
          have hj0_pos : 0 < j0 := by
            by_contra h0
            have : j0 = 0 := by omega
            rw [this] at hj0_gt
            simp [TwoActionUcbTrace.count] at hj0_gt
          let j := j0 - 1
          have hj_lt : j < j0 := by omega
          have hj_le : y1.count j false ≤ m := not_lt.mp (Nat.find_min hex_gt hj_lt)
          have hsucc : y1.count (j + 1) false = y1.count j false + if y1.act j = false then 1 else 0 :=
            count_succ y1 j false
          have hj1 : j + 1 = j0 := by omega
          rw [hj1] at hsucc
          have hj_act : y1.act j = false := by
            by_contra hne
            rw [if_neg hne, add_zero] at hsucc
            omega
          have hj_eq : y1.count j false = m := by
            rw [if_pos hj_act] at hsucc
            omega
          have hj_ge_N : N ≤ j := by
            by_contra hltN
            push_neg at hltN
            have : y1.count (j + 1) false ≤ y1.count N false := count_mono y1 false (by omega)
            rw [hj1] at this
            omega
          have hj_lt_K : j < K := by
            have : j0 ≤ K := Nat.find_min' hex_gt hmK
            omega
          exact ⟨j, hj_ge_N, hj_lt_K, hj_eq, hj_act⟩
        rcases hstep_exists c hcge (by omega) with ⟨j, hjN, _, hjeq, hjact⟩
        exact ⟨j, hjN, hjeq, hjact⟩
      rcases hex with ⟨j, hjN, hjeq, hjact⟩
      have hceq : y1.count j false =
          (tbl (nthIndex (fun t => ω.1 t = false) hinf1 j)).N .y1 false :=
        stateSubsequenceTrace_count_eq (init := init) (tie := tie) tbl .y1 (fun t => ω.1 t = false) hinf1 _ _ _ _ j false
      refine ⟨nthIndex (fun t => ω.1 t = false) hinf1 j,
        le_trans hjN ((nthIndex_strictMono _ hinf1).id_le j),
        nthIndex_spec _ hinf1 j, hjact, ?_⟩
      rw [← hceq, hjeq]
      exact hctrue
    let trH1 := stateSubsequenceTrace (init := init) (tie := tie) tbl .h1
      (fun t => ω.1 t = false ∧ pickUcbAction b init (tie t) (tbl t) .y1 = false ∧ ω.2.1 ((tbl t).N .y1 false) = true) hinf_h1
      (fun _ => branchScale false)
      (fun _ => ⟨rfl, rfl⟩)
      (fun t ht => by
        cases hbr : ω.1 t
        · have hnot : ¬ (pickUcbAction b init (tie t) (tbl t) .y1 = false ∧ ω.2.1 ((tbl t).N .y1 false) = true) :=
            fun h => ht ⟨hbr, h⟩
          simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.2.1 hnot
        · simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.2.2.2.1)
      (fun t ⟨hbr, hy, hgc⟩ => by
        simpa [tbl, cyclicRun, hbr] using
          (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.1 ⟨hy, hgc⟩)
    have hbdd_h1 : ∀ k, |trH1.ret k| ≤ 1 := by
      intro k; change |branchScale false| ≤ 1; rw [branchScale_false]; norm_num
    refine tendsto_atTop_of_mono_subseq (cyclicRun_N_mono rule hM b init tie repeatAct ω .h1 a)
      (idx := nthIndex (fun t => ω.1 t = false ∧ pickUcbAction b init (tie t) (tbl t) .y1 = false ∧ ω.2.1 ((tbl t).N .y1 false) = true) hinf_h1) ?_
    simpa only [trH1, stateSubsequenceTrace_count_eq] using
      twoActionUcbTrace_count_tendsto_atTop hb (by norm_num) trH1 hbdd_h1 a
  · -- .x2
    refine tendsto_atTop_of_mono_subseq (cyclicRun_N_mono rule hM b init tie repeatAct ω .x2 a)
      (idx := nthIndex (fun t => ω.1 t = true) hinf2) ?_
    simpa only [x2, cyclicRunTraceX2, stateSubsequenceTrace_count_eq] using hx2_div a
  · -- .z2
    have hinf_z2 : ∀ N, ∃ n ≥ N, ω.1 n = true ∧ pickUcbAction b init (tie n) (tbl n) .x2 = true := by
      intro N
      have hdiv := hx2_div true
      rw [tendsto_atTop_atTop] at hdiv
      rcases hdiv (x2.count N true + 1) with ⟨K, hK⟩
      have hlt : x2.count N true < x2.count K true := by linarith [hK K (le_refl K)]
      have hne : ∃ j, N ≤ j ∧ j < K ∧ x2.act j = true := by
        by_contra hall
        push_neg at hall
        have hle : x2.count K true ≤ x2.count N true := by
          unfold TwoActionUcbTrace.count
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
          refine ⟨?_, hj.2⟩
          by_contra hge
          push_neg at hge
          exact hall j hge hj.1 hj.2
        omega
      rcases hne with ⟨j, hjN, _, hjact⟩
      refine ⟨nthIndex (fun t => ω.1 t = true) hinf2 j, ?_, nthIndex_spec _ hinf2 j, hjact⟩
      exact le_trans hjN ((nthIndex_strictMono _ hinf2).id_le j)
    let trZ2 := stateSubsequenceTrace (init := init) (tie := tie) tbl .z2
      (fun t => ω.1 t = true ∧ pickUcbAction b init (tie t) (tbl t) .x2 = true) hinf_z2
      (fun t => 1 + branch2YRet b init (tie t) (tbl t) ω.2.2.1)
      (fun _ => ⟨rfl, rfl⟩)
      (fun t ht => by
        cases hbr : ω.1 t
        · simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.2.2.1
        · have hax : pickUcbAction b init (tie t) (tbl t) .x2 = false := by
            cases h : pickUcbAction b init (tie t) (tbl t) .x2 <;> simp_all
          simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.1 hax)
      (fun t ⟨hbr, hax⟩ => by
        simpa [tbl, cyclicRun, hbr] using
          (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.1 hax)
    have hbdd_z2 : ∀ k, |trZ2.ret k| ≤ 2 + 2 * branchScale true := by
      intro k
      change |1 + branch2YRet b init _ _ ω.2.2.1| ≤ _
      unfold branch2YRet coinIndicator
      have hge := branchScale_true_ge_one
      split_ifs <;> rw [abs_of_nonneg (by linarith)] <;> linarith
    refine tendsto_atTop_of_mono_subseq (cyclicRun_N_mono rule hM b init tie repeatAct ω .z2 a)
      (idx := nthIndex (fun t => ω.1 t = true ∧ pickUcbAction b init (tie t) (tbl t) .x2 = true) hinf_z2) ?_
    simpa only [trZ2, stateSubsequenceTrace_count_eq] using
      twoActionUcbTrace_count_tendsto_atTop hb hC2_pos trZ2 hbdd_z2 a
  · -- .y2
    refine tendsto_atTop_of_mono_subseq (cyclicRun_N_mono rule hM b init tie repeatAct ω .y2 a)
      (idx := nthIndex (fun t => ω.1 t = true) hinf2) ?_
    simpa only [y2, cyclicRunTraceY2, stateSubsequenceTrace_count_eq] using hy2_div a
  · -- .h2
    have hinf_h2 : ∀ N, ∃ n ≥ N,
        ω.1 n = true ∧ pickUcbAction b init (tie n) (tbl n) .y2 = false ∧ ω.2.2.1 ((tbl n).N .y2 false) = true := by
      intro N
      rcases hgc2_io (y2.count N false) with ⟨c, hcge, hctrue⟩
      have hdiv := hy2_div false
      rw [tendsto_atTop_atTop] at hdiv
      rcases hdiv (c + 1) with ⟨K, hK⟩
      have hKge : c + 1 ≤ y2.count K false := hK K (le_refl K)
      have hex : ∃ j, N ≤ j ∧ y2.count j false = c ∧ y2.act j = false := by
        have hex_gt : ∃ j, y2.count j false > c := ⟨K, by omega⟩
        let j0 := Nat.find hex_gt
        have hj0_gt : c < y2.count j0 false := Nat.find_spec hex_gt
        have hj0_pos : 0 < j0 := by
          by_contra h0; have : j0 = 0 := by omega
          rw [this] at hj0_gt; simp [TwoActionUcbTrace.count] at hj0_gt
        let j := j0 - 1
        have hj_le : y2.count j false ≤ c := not_lt.mp (Nat.find_min hex_gt (by omega))
        have hsucc : y2.count (j + 1) false = y2.count j false + if y2.act j = false then 1 else 0 :=
          count_succ y2 j false
        have hj1 : j + 1 = j0 := by omega
        rw [hj1] at hsucc
        have hj_act : y2.act j = false := by
          by_contra hne; rw [if_neg hne, add_zero] at hsucc; omega
        have hj_eq : y2.count j false = c := by rw [if_pos hj_act] at hsucc; omega
        have hj_ge_N : N ≤ j := by
          by_contra hltN; push_neg at hltN
          have : y2.count (j + 1) false ≤ y2.count N false := count_mono y2 false (by omega)
          rw [hj1] at this
          omega
        exact ⟨j, hj_ge_N, hj_eq, hj_act⟩
      rcases hex with ⟨j, hjN, hjeq, hjact⟩
      have hceq : y2.count j false =
          (tbl (nthIndex (fun t => ω.1 t = true) hinf2 j)).N .y2 false :=
        stateSubsequenceTrace_count_eq (init := init) (tie := tie) tbl .y2 (fun t => ω.1 t = true) hinf2 _ _ _ _ j false
      refine ⟨nthIndex (fun t => ω.1 t = true) hinf2 j,
        le_trans hjN ((nthIndex_strictMono _ hinf2).id_le j),
        nthIndex_spec _ hinf2 j, hjact, ?_⟩
      rw [← hceq, hjeq]
      exact hctrue
    let trH2 := stateSubsequenceTrace (init := init) (tie := tie) tbl .h2
      (fun t => ω.1 t = true ∧ pickUcbAction b init (tie t) (tbl t) .y2 = false ∧ ω.2.2.1 ((tbl t).N .y2 false) = true) hinf_h2
      (fun _ => branchScale true)
      (fun _ => ⟨rfl, rfl⟩)
      (fun t ht => by
        cases hbr : ω.1 t
        · simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.2.2.2.1
        · have hnot : ¬ (pickUcbAction b init (tie t) (tbl t) .y2 = false ∧ ω.2.2.1 ((tbl t).N .y2 false) = true) :=
            fun h => ht ⟨hbr, h⟩
          simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.2.1 hnot)
      (fun t ⟨hbr, hy, hgc⟩ => by
        simpa [tbl, cyclicRun, hbr] using
          (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.1 ⟨hy, hgc⟩)
    have hbdd_h2 : ∀ k, |trH2.ret k| ≤ branchScale true := by
      intro k; change |branchScale true| ≤ branchScale true
      have hge := branchScale_true_ge_one
      rw [abs_of_nonneg (by linarith)]
    refine tendsto_atTop_of_mono_subseq (cyclicRun_N_mono rule hM b init tie repeatAct ω .h2 a)
      (idx := nthIndex (fun t => ω.1 t = true ∧ pickUcbAction b init (tie t) (tbl t) .y2 = false ∧ ω.2.2.1 ((tbl t).N .y2 false) = true) hinf_h2) ?_
    simpa only [trH2, stateSubsequenceTrace_count_eq] using
      twoActionUcbTrace_count_tendsto_atTop hb (by have := branchScale_true_ge_one; linarith) trH2 hbdd_h2 a
  · -- .w: sumRet is always 0, and every episode where ω.1 t = false ∧ y1 picks true increments N .w (pickUcbAction ... .w)
    have hw_sum0 : ∀ t act, (tbl t).sumRet .w act = 0 := by
      intro t act
      induction t with
      | zero => rfl
      | succ t ih =>
        cases hbr : ω.1 t
        · have h1 := (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.2.2.2.2.1 act
          simpa [tbl, cyclicRun, hbr, ih] using h1
        · have h2 := (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.2.2.2.2.1 act
          simpa [tbl, cyclicRun, hbr, ih] using h2
    have hinf_w : ∀ N, ∃ n ≥ N, ω.1 n = false ∧ pickUcbAction b init (tie n) (tbl n) .y1 = true := by
      intro N
      have hdiv := hy1_div true
      rw [tendsto_atTop_atTop] at hdiv
      rcases hdiv (y1.count N true + 1) with ⟨K, hK⟩
      have hlt : y1.count N true < y1.count K true := by linarith [hK K (le_refl K)]
      have hne : ∃ j, N ≤ j ∧ j < K ∧ y1.act j = true := by
        by_contra hall
        push_neg at hall
        have hle : y1.count K true ≤ y1.count N true := by
          unfold TwoActionUcbTrace.count
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
          refine ⟨?_, hj.2⟩
          by_contra hge
          push_neg at hge
          exact hall j hge hj.1 hj.2
        omega
      rcases hne with ⟨j, hjN, _, hjact⟩
      refine ⟨nthIndex (fun t => ω.1 t = false) hinf1 j, ?_, nthIndex_spec _ hinf1 j, hjact⟩
      exact le_trans hjN ((nthIndex_strictMono _ hinf1).id_le j)
    -- Total visits to .w diverge
    have hw_tot_div : Tendsto (fun t => (tbl t).Ntot .w) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro K
      induction K with
      | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
      | succ K ih =>
        rcases ih with ⟨N, hN⟩
        rcases hinf_w N with ⟨n, hnN, hbr, hay⟩
        refine ⟨n + 1, fun t ht => ?_⟩
        have hstep := (runCyclicEpisode_branch1 rule hM b init (tie n) (repeatAct n) (tbl n) ω.2.1 ω.2.2.1 (ω.2.2.2 n)).2.2.2.2.2.2.2.2.2.2.2.2.2 hay
        have hmono_f := cyclicRun_N_mono rule hM b init tie repeatAct ω .w false
        have hmono_t := cyclicRun_N_mono rule hM b init tie repeatAct ω .w true
        have htot_step : (tbl n).Ntot .w + 1 ≤ (tbl (n + 1)).Ntot .w := by
          unfold EpisodeTable.Ntot
          have hmf := hmono_f (Nat.le_succ n)
          have hmt := hmono_t (Nat.le_succ n)
          dsimp only [tbl, cyclicRun] at hmf hmt hstep ⊢
          rw [hbr] at hmf hmt ⊢
          cases hpw : pickUcbAction b init (tie n) (cyclicRun rule M b init tie repeatAct ω n) .w <;>
            rw [hpw] at hstep <;> omega
        have htot_mono : (tbl (n + 1)).Ntot .w ≤ (tbl t).Ntot .w := by
          unfold EpisodeTable.Ntot
          exact Nat.add_le_add (hmono_f ht) (hmono_t ht)
        have hKn : K ≤ (tbl n).Ntot .w := hN n hnN
        omega
    -- Now show (tbl t).N .w a → ∞: if bounded by K, once N .w (!a) > K, pickUcbAction picks a!
    rw [tendsto_atTop_atTop]
    intro K
    by_contra hnot
    push_neg at hnot
    have hleK : ∀ t, (tbl t).N .w a ≤ K := by
      intro t
      rcases hnot t with ⟨m, htm, hmK⟩
      exact le_trans (cyclicRun_N_mono rule hM b init tie repeatAct ω .w a htm) (le_of_lt hmK)
    -- Wait until Ntot .w ≥ 2 * K + 2
    rw [tendsto_atTop_atTop] at hw_tot_div
    rcases hw_tot_div (2 * K + 2) with ⟨N0, hN0⟩
    -- At every subsequent w-visit n ≥ N0, pickUcbAction picks a, so N .w a increases by ≥ 1!
    have hpick_a : ∀ n ≥ N0, pickUcbAction b init (tie n) (tbl n) .w = a := by
      intro n hn
      have htot : 2 * K + 2 ≤ (tbl n).Ntot .w := hN0 n hn
      have hca : (tbl n).N .w a ≤ K := hleK n
      have hcna : K + 2 ≤ (tbl n).N .w (!a) := by
        unfold EpisodeTable.Ntot at htot
        cases a <;> simp at hca ⊢ <;> omega
      by_cases h0 : (tbl n).N .w a = 0
      · unfold pickUcbAction
        cases ha : a <;> cases hi : init .w
        · simp [ha, hi] at h0; simp [hi, h0]
        · have hne : (tbl n).N .w true ≠ 0 := by simp [ha] at hcna; omega
          simp [ha, hi] at h0; simp [hi, hne, h0]
        · have hne : (tbl n).N .w false ≠ 0 := by simp [ha] at hcna; omega
          simp [ha, hi] at h0; simp [hi, hne, h0]
        · simp [ha, hi] at h0; simp [hi, h0]
      · have hpos_a : 0 < (tbl n).N .w a := Nat.pos_of_ne_zero h0
        have hpos_na : 0 < (tbl n).N .w (!a) := by omega
        have hlog_pos : 0 < Real.log ((tbl n).Ntot .w : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < (tbl n).Ntot .w))
        have hlt_score : ucbScore b ((tbl n).mean .w (!a)) ((tbl n).Ntot .w) ((tbl n).N .w (!a)) <
            ucbScore b ((tbl n).mean .w a) ((tbl n).Ntot .w) ((tbl n).N .w a) := by
          unfold ucbScore ucbBonus EpisodeTable.mean
          rw [hw_sum0 n a, hw_sum0 n (!a), zero_div, zero_div, zero_add, zero_add]
          apply mul_lt_mul_of_pos_left _ hb
          apply Real.sqrt_lt_sqrt (by positivity)
          exact div_lt_div_of_pos_left hlog_pos (Nat.cast_pos.mpr hpos_a)
            (Nat.cast_lt.mpr (by omega))
        have hne_i : (tbl n).N .w (init .w) ≠ 0 := by
          cases hi : init .w <;> cases a <;> simp_all <;> omega
        have hne_ni : (tbl n).N .w (!(init .w)) ≠ 0 := by
          cases hi : init .w <;> cases a <;> simp_all <;> omega
        unfold pickUcbAction
        rw [if_neg hne_i, if_neg hne_ni]
        dsimp only
        cases a
        · simp only [Bool.not_false] at hlt_score
          rw [if_neg (not_lt_of_gt hlt_score), if_pos hlt_score]
        · simp only [Bool.not_true] at hlt_score
          rw [if_pos hlt_score]
    -- Inductively, N .w a grows beyond K
    have hgrow : ∀ m, ∃ t ≥ N0, m ≤ (tbl t).N .w a := by
      intro m
      induction m with
      | zero => exact ⟨N0, le_refl N0, Nat.zero_le _⟩
      | succ m ih =>
        rcases ih with ⟨t, htN0, hmt⟩
        rcases hinf_w t with ⟨n, hnt, hbr, hay⟩
        have hnN0 : N0 ≤ n := le_trans htN0 hnt
        have hpa := hpick_a n hnN0
        have hstep := (runCyclicEpisode_branch1 rule hM b init (tie n) (repeatAct n) (tbl n) ω.2.1 ω.2.2.1 (ω.2.2.2 n)).2.2.2.2.2.2.2.2.2.2.2.2.2 hay
        rw [hpa] at hstep
        have hmn : m ≤ (tbl n).N .w a := le_trans hmt (cyclicRun_N_mono rule hM b init tie repeatAct ω .w a hnt)
        refine ⟨n + 1, by omega, ?_⟩
        have : (tbl n).N .w a + 1 ≤ (tbl (n + 1)).N .w a := by
          simpa [tbl, cyclicRun, hbr] using hstep
        omega
    rcases hgrow (K + 1) with ⟨t, _, ht⟩
    have := hleK t
    omega

/-- Pathwise non-convergence of `cyclicRun` on any `ω : CyclicCoinSpace` whose start coin visits
both branches infinitely often and whose good-action coins satisfy the SLLN (independent of `ω.2.2.2`). -/
theorem cyclicRun_pathwise_nonconvergence (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) {b : ℝ} (hb : 0 < b)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) (ω : CyclicCoinSpace)
    (hinf1 : ∀ N, ∃ n ≥ N, ω.1 n = false) (hinf2 : ∀ N, ∃ n ≥ N, ω.1 n = true)
    (hslln1 : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, coinIndicator k ω.2.1) / (n : ℝ))
      atTop (nhds (1 / 2 : ℝ)))
    (hslln2 : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, coinIndicator k ω.2.2.1) / (n : ℝ))
      atTop (nhds (1 / 2 : ℝ)))
    (hGS : GelfondSchneider) :
    (∃ a : Bool,
      cyclicQStar .x1 a = 1 + (3 / 2 : ℝ) * branchScale false ∧
      (5 / 2 : ℝ) ≤ cyclicQStar .x1 a ∧
      (∀ t : ℕ, 0 < (cyclicRun rule M b init tie repeatAct ω t).N .x1 a →
        (cyclicRun rule M b init tie repeatAct ω t).mean .x1 a = 1) ∧
      Tendsto
        (fun t => ((cyclicRun rule M b init tie repeatAct ω t).N .x1 a : ℝ) /
          ((b / ((3 / 2 : ℝ) * branchScale false)) ^ 2 *
            Real.log ((cyclicRun rule M b init tie repeatAct ω t).Ntot .x1 : ℝ)))
        atTop (nhds 1)) ∨
    (∃ a : Bool,
      cyclicQStar .x2 a = 1 + (3 / 2 : ℝ) * branchScale true ∧
      (5 / 2 : ℝ) ≤ cyclicQStar .x2 a ∧
      (∀ t : ℕ, 0 < (cyclicRun rule M b init tie repeatAct ω t).N .x2 a →
        (cyclicRun rule M b init tie repeatAct ω t).mean .x2 a = 1) ∧
      Tendsto
        (fun t => ((cyclicRun rule M b init tie repeatAct ω t).N .x2 a : ℝ) /
          ((b / ((3 / 2 : ℝ) * branchScale true)) ^ 2 *
            Real.log ((cyclicRun rule M b init tie repeatAct ω t).Ntot .x2 : ℝ)))
        atTop (nhds 1)) := by
  let x1 := cyclicRunTraceX1 rule hM b init tie repeatAct ω hinf1
  let y1 := cyclicRunTraceY1 rule hM b init tie repeatAct ω hinf1
  let x2 := cyclicRunTraceX2 rule hM b init tie repeatAct ω hinf2
  let y2 := cyclicRunTraceY2 rule hM b init tie repeatAct ω hinf2
  have hsh1 : ∀ t, x1.ret t = 1 + y1.ret t := fun _ => rfl
  have hsh2 : ∀ t, x2.ret t = 1 + y2.ret t := fun _ => rfl
  have hg1 : ∀ t, y1.act t = false → y1.ret t = branchScale false ∨ y1.ret t = 2 * branchScale false := by
    intro t ht; change branch1YRet b init _ _ ω.2.1 = _ ∨ branch1YRet b init _ _ ω.2.1 = _
    unfold branch1YRet; change pickUcbAction b init _ _ .y1 = false at ht
    rw [if_pos ht]; unfold coinIndicator; split_ifs
    · right; ring
    · left; ring
  have hg2 : ∀ t, y2.act t = false → y2.ret t = branchScale true ∨ y2.ret t = 2 * branchScale true := by
    intro t ht; change branch2YRet b init _ _ ω.2.2.1 = _ ∨ branch2YRet b init _ _ ω.2.2.1 = _
    unfold branch2YRet; change pickUcbAction b init _ _ .y2 = false at ht
    rw [if_pos ht]; unfold coinIndicator; split_ifs
    · right; ring
    · left; ring
  have hz1 : ∀ t, y1.act t = true → y1.ret t = 0 := by
    intro t ht; change branch1YRet b init _ _ ω.2.1 = 0; unfold branch1YRet
    change pickUcbAction b init _ _ .y1 = true at ht; simp [ht]
  have hz2 : ∀ t, y2.act t = true → y2.ret t = 0 := by
    intro t ht; change branch2YRet b init _ _ ω.2.2.1 = 0; unfold branch2YRet
    change pickUcbAction b init _ _ .y2 = true at ht; simp [ht]
  have hd1_pos : (0 : ℝ) ≤ 2 * branchScale false := by rw [branchScale_false]; norm_num
  have hd2_pos : (0 : ℝ) ≤ 2 * branchScale true := by have := branchScale_true_ge_one; linarith
  have hbdd1 : ∀ t, |y1.ret t| ≤ 2 * branchScale false := by
    intro t; cases h : y1.act t
    · rcases hg1 t h with hr | hr <;> rw [hr, abs_of_nonneg (by rw [branchScale_false]; norm_num)] <;>
        rw [branchScale_false] <;> norm_num
    · rw [hz1 t h, abs_zero]; exact hd1_pos
  have hbdd2 : ∀ t, |y2.ret t| ≤ 2 * branchScale true := by
    intro t; cases h : y2.act t
    · have hge := branchScale_true_ge_one
      rcases hg2 t h with hr | hr <;> rw [hr, abs_of_nonneg (by linarith)] <;> linarith
    · rw [hz2 t h, abs_zero]; exact hd2_pos
  have hd10 := twoActionUcbTrace_count_tendsto_atTop hb hd1_pos y1 hbdd1 false
  have hd11 := twoActionUcbTrace_count_tendsto_atTop hb hd1_pos y1 hbdd1 true
  have hd20 := twoActionUcbTrace_count_tendsto_atTop hb hd2_pos y2 hbdd2 false
  have hd21 := twoActionUcbTrace_count_tendsto_atTop hb hd2_pos y2 hbdd2 true
  have hcoup1 : ∀ n, 0 < y1.count n false →
      y1.mean n false = branchScale false *
        (1 + (∑ k ∈ Finset.range (y1.count n false), coinIndicator k ω.2.1) / (y1.count n false : ℝ)) := by
    apply coin_prefix_mean_of_good_returns y1 ω.2.1
    intro k hk
    have hceq : y1.count k false =
        (cyclicRun rule M b init tie repeatAct ω (nthIndex (fun t => ω.1 t = false) hinf1 k)).N .y1 false :=
      stateSubsequenceTrace_count_eq (init := init) (tie := tie) (cyclicRun rule M b init tie repeatAct ω) .y1
        (fun t => ω.1 t = false) hinf1 _ _ _ _ k false
    change branch1YRet b init _ _ ω.2.1 = _
    unfold branch1YRet; change pickUcbAction b init _ _ .y1 = false at hk
    rw [if_pos hk, hceq]
  have hcoup2 : ∀ n, 0 < y2.count n false →
      y2.mean n false = branchScale true *
        (1 + (∑ k ∈ Finset.range (y2.count n false), coinIndicator k ω.2.2.1) / (y2.count n false : ℝ)) := by
    apply coin_prefix_mean_of_good_returns y2 ω.2.2.1
    intro k hk
    have hceq : y2.count k false =
        (cyclicRun rule M b init tie repeatAct ω (nthIndex (fun t => ω.1 t = true) hinf2 k)).N .y2 false :=
      stateSubsequenceTrace_count_eq (init := init) (tie := tie) (cyclicRun rule M b init tie repeatAct ω) .y2
        (fun t => ω.1 t = true) hinf2 _ _ _ _ k false
    change branch2YRet b init _ _ ω.2.2.1 = _
    unfold branch2YRet; change pickUcbAction b init _ _ .y2 = false at hk
    rw [if_pos hk, hceq]
  have hmean1 : Tendsto (fun n => y1.mean n false) atTop (nhds ((3 / 2 : ℝ) * branchScale false)) := by
    have hlim : Tendsto
        (fun n => branchScale false *
          (1 + (∑ k ∈ Finset.range (y1.count n false), coinIndicator k ω.2.1) / (y1.count n false : ℝ)))
        atTop (nhds ((3 / 2 : ℝ) * branchScale false)) := by
      have h : Tendsto
          (fun n => branchScale false *
            (1 + (∑ k ∈ Finset.range (y1.count n false), coinIndicator k ω.2.1) / (y1.count n false : ℝ)))
          atTop (nhds (branchScale false * (1 + 1 / 2))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add (hslln1.comp hd10))
      have hEq : branchScale false * (1 + 1 / 2 : ℝ) = (3 / 2 : ℝ) * branchScale false := by ring
      rwa [hEq] at h
    refine hlim.congr' ?_
    filter_upwards [hd10.eventually (eventually_ge_atTop 1)] with n hn
    exact (hcoup1 n (by omega)).symm
  have hmean2 : Tendsto (fun n => y2.mean n false) atTop (nhds ((3 / 2 : ℝ) * branchScale true)) := by
    have hlim : Tendsto
        (fun n => branchScale true *
          (1 + (∑ k ∈ Finset.range (y2.count n false), coinIndicator k ω.2.2.1) / (y2.count n false : ℝ)))
        atTop (nhds ((3 / 2 : ℝ) * branchScale true)) := by
      have h : Tendsto
          (fun n => branchScale true *
            (1 + (∑ k ∈ Finset.range (y2.count n false), coinIndicator k ω.2.2.1) / (y2.count n false : ℝ)))
          atTop (nhds (branchScale true * (1 + 1 / 2))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add (hslln2.comp hd20))
      have hEq : branchScale true * (1 + 1 / 2 : ℝ) = (3 / 2 : ℝ) * branchScale true := by ring
      rwa [hEq] at h
    refine hlim.congr' ?_
    filter_upwards [hd20.eventually (eventually_ge_atTop 1)] with n hn
    exact (hcoup2 n (by omega)).symm
  have hx1_all := cyclicRunTraceX1_all_t_eq rule hM b init tie repeatAct ω hinf1
  have hx2_all := cyclicRunTraceX2_all_t_eq rule hM b init tie repeatAct ω hinf2
  rcases cyclic_mdp_mc_ucb_nonconvergence hb hGS x1 y1 x2 y2 hsh1 hsh2 hg1 hg2 hz1 hz2
    hmean1 hmean2 hd10 hd11 hd20 hd21 with
    ⟨a, hq, hge, hconst, hasymp⟩ | ⟨a, hq, hge, hconst, hasymp⟩
  · left
    refine ⟨a, hq, hge, ?_, ?_⟩
    · intro t hpos
      have hN := (hx1_all.1 t a).1
      have hM' := (hx1_all.1 t a).2
      rw [hM']; exact hconst _ (by rw [← hN]; exact hpos)
    · have hcomp := hasymp.comp hx1_all.2
      refine hcomp.congr (fun t => ?_)
      dsimp only [Function.comp_apply]; rw [← (hx1_all.1 t a).1]
  · right
    refine ⟨a, hq, hge, ?_, ?_⟩
    · intro t hpos
      have hN := (hx2_all.1 t a).1
      have hM' := (hx2_all.1 t a).2
      rw [hM']; exact hconst _ (by rw [← hN]; exact hpos)
    · have hcomp := hasymp.comp hx2_all.2
      refine hcomp.congr (fun t => ?_)
      dsimp only [Function.comp_apply]; rw [← (hx2_all.1 t a).1]

/-- Pathwise branch-1 algebraic non-convergence and branch-1 divergence (for single-branch runs). -/
theorem cyclicRun_pathwise_branch1_algebraic (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) {b : ℝ} (hb : 0 < b) (hbalg : IsAlgebraic ℚ b)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) (ω : CyclicCoinSpace)
    (hinf1 : ∀ N, ∃ n ≥ N, ω.1 n = false)
    (hslln1 : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, coinIndicator k ω.2.1) / (n : ℝ))
      atTop (nhds (1 / 2 : ℝ)))
    (hHL : HermiteLindemann) :
    ∃ a : Bool,
      cyclicQStar .x1 a = (5 / 2 : ℝ) ∧
      (∀ t : ℕ, 0 < (cyclicRun rule M b init tie repeatAct ω t).N .x1 a →
        (cyclicRun rule M b init tie repeatAct ω t).mean .x1 a = 1) ∧
      Tendsto
        (fun t => ((cyclicRun rule M b init tie repeatAct ω t).N .x1 a : ℝ) /
          ((b / (3 / 2 : ℝ)) ^ 2 *
            Real.log ((cyclicRun rule M b init tie repeatAct ω t).Ntot .x1 : ℝ)))
        atTop (nhds 1) := by
  have hnotie1 : ¬ HasScoreTie b (branchScale false) := by
    intro ht
    have hd1 : (0 : ℝ) < branchScale false := by rw [branchScale_false]; norm_num
    have halg1 : IsAlgebraic ℚ (b / branchScale false) := by
      rw [branchScale_false, div_one]; exact hbalg
    exact no_tie_of_algebraic_ratio hb hd1 halg1 ⟨hHL, ht⟩
  let x1 := cyclicRunTraceX1 rule hM b init tie repeatAct ω hinf1
  let y1 := cyclicRunTraceY1 rule hM b init tie repeatAct ω hinf1
  have hsh1 : ∀ t, x1.ret t = 1 + y1.ret t := fun _ => rfl
  have hg1 : ∀ t, y1.act t = false → y1.ret t = branchScale false ∨ y1.ret t = 2 * branchScale false := by
    intro t ht; change branch1YRet b init _ _ ω.2.1 = _ ∨ branch1YRet b init _ _ ω.2.1 = _
    unfold branch1YRet; change pickUcbAction b init _ _ .y1 = false at ht
    rw [if_pos ht]; unfold coinIndicator; split_ifs
    · right; ring
    · left; ring
  have hz1 : ∀ t, y1.act t = true → y1.ret t = 0 := by
    intro t ht; change branch1YRet b init _ _ ω.2.1 = 0; unfold branch1YRet
    change pickUcbAction b init _ _ .y1 = true at ht; simp [ht]
  have hd1_pos : (0 : ℝ) ≤ 2 * branchScale false := by rw [branchScale_false]; norm_num
  have hbdd1 : ∀ t, |y1.ret t| ≤ 2 * branchScale false := by
    intro t; cases h : y1.act t
    · rcases hg1 t h with hr | hr <;> rw [hr, abs_of_nonneg (by rw [branchScale_false]; norm_num)] <;>
        rw [branchScale_false] <;> norm_num
    · rw [hz1 t h, abs_zero]; exact hd1_pos
  have hd10 := twoActionUcbTrace_count_tendsto_atTop hb hd1_pos y1 hbdd1 false
  have hd11 := twoActionUcbTrace_count_tendsto_atTop hb hd1_pos y1 hbdd1 true
  have hcoup1 : ∀ n, 0 < y1.count n false →
      y1.mean n false = branchScale false *
        (1 + (∑ k ∈ Finset.range (y1.count n false), coinIndicator k ω.2.1) / (y1.count n false : ℝ)) := by
    apply coin_prefix_mean_of_good_returns y1 ω.2.1
    intro k hk
    have hceq : y1.count k false =
        (cyclicRun rule M b init tie repeatAct ω (nthIndex (fun t => ω.1 t = false) hinf1 k)).N .y1 false :=
      stateSubsequenceTrace_count_eq (init := init) (tie := tie) (cyclicRun rule M b init tie repeatAct ω) .y1
        (fun t => ω.1 t = false) hinf1 _ _ _ _ k false
    change branch1YRet b init _ _ ω.2.1 = _
    unfold branch1YRet; change pickUcbAction b init _ _ .y1 = false at hk
    rw [if_pos hk, hceq]
  have hmean1 : Tendsto (fun n => y1.mean n false) atTop (nhds ((3 / 2 : ℝ) * branchScale false)) := by
    have hlim : Tendsto
        (fun n => branchScale false *
          (1 + (∑ k ∈ Finset.range (y1.count n false), coinIndicator k ω.2.1) / (y1.count n false : ℝ)))
        atTop (nhds ((3 / 2 : ℝ) * branchScale false)) := by
      have h : Tendsto
          (fun n => branchScale false *
            (1 + (∑ k ∈ Finset.range (y1.count n false), coinIndicator k ω.2.1) / (y1.count n false : ℝ)))
          atTop (nhds (branchScale false * (1 + 1 / 2))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add (hslln1.comp hd10))
      have hEq : branchScale false * (1 + 1 / 2 : ℝ) = (3 / 2 : ℝ) * branchScale false := by ring
      rwa [hEq] at h
    refine hlim.congr' ?_
    filter_upwards [hd10.eventually (eventually_ge_atTop 1)] with n hn
    exact (hcoup1 n (by omega)).symm
  have hx1_all := cyclicRunTraceX1_all_t_eq rule hM b init tie repeatAct ω hinf1
  have hnt1 := noPostInitTie_of_not_hasScoreTie y1 hg1 hz1 hnotie1
  rcases (initialPerm_bijective x1 y1).2 true with ⟨a, ha⟩
  have hμ1 : (0 : ℝ) < (3 / 2 : ℝ) * branchScale false := by rw [branchScale_false]; norm_num
  rcases pairing_persistence_of_no_ties_full hb hμ1 x1 y1 hsh1 hz1 hnt1 hmean1 hd10 hd11 a ha with
    ⟨_, hconst, hasymp⟩
  have hq : cyclicQStar .x1 a = (5 / 2 : ℝ) := by
    rw [cyclic_mdp_bellman_and_properness.2.1 a, branchScale_false]; norm_num
  refine ⟨a, hq, ?_, ?_⟩
  · intro t hpos
    have hN := (hx1_all.1 t a).1
    have hM' := (hx1_all.1 t a).2
    rw [hM']; exact hconst _ (by rw [← hN]; exact hpos)
  · have hcomp := hasymp.comp hx1_all.2
    rw [branchScale_false, mul_one] at hcomp
    refine hcomp.congr (fun t => ?_)
    dsimp only [Function.comp_apply]; rw [← (hx1_all.1 t a).1]

/-! ### Pathwise algebraic non-convergence and pathwise all-pairs / branch-1 divergence -/

/-- Predicate identifying the 5 states of branch 1 (plus the shared cyclic tail `w`). -/
def isBranch1State : CyclicState → Prop
  | .x1 | .z1 | .y1 | .h1 | .w => True
  | _ => False

/-- Pathwise algebraic-`b` non-convergence in BOTH branches of `cyclicRun` (independent of `ω.2.2.2`). -/
theorem cyclicRun_pathwise_algebraic (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) {b : ℝ} (hb : 0 < b) (hbalg : IsAlgebraic ℚ b)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) (ω : CyclicCoinSpace)
    (hinf1 : ∀ N, ∃ n ≥ N, ω.1 n = false) (hinf2 : ∀ N, ∃ n ≥ N, ω.1 n = true)
    (hslln1 : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, coinIndicator k ω.2.1) / (n : ℝ))
      atTop (nhds (1 / 2 : ℝ)))
    (hslln2 : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, coinIndicator k ω.2.2.1) / (n : ℝ))
      atTop (nhds (1 / 2 : ℝ)))
    (hHL : HermiteLindemann) :
    (∃ a : Bool,
      cyclicQStar .x1 a = 1 + (3 / 2 : ℝ) * branchScale false ∧
      (5 / 2 : ℝ) ≤ cyclicQStar .x1 a ∧
      (∀ t : ℕ, 0 < (cyclicRun rule M b init tie repeatAct ω t).N .x1 a →
        (cyclicRun rule M b init tie repeatAct ω t).mean .x1 a = 1) ∧
      Tendsto
        (fun t => ((cyclicRun rule M b init tie repeatAct ω t).N .x1 a : ℝ) /
          ((b / ((3 / 2 : ℝ) * branchScale false)) ^ 2 *
            Real.log ((cyclicRun rule M b init tie repeatAct ω t).Ntot .x1 : ℝ)))
        atTop (nhds 1)) ∧
    (∃ a : Bool,
      cyclicQStar .x2 a = 1 + (3 / 2 : ℝ) * branchScale true ∧
      (5 / 2 : ℝ) ≤ cyclicQStar .x2 a ∧
      (∀ t : ℕ, 0 < (cyclicRun rule M b init tie repeatAct ω t).N .x2 a →
        (cyclicRun rule M b init tie repeatAct ω t).mean .x2 a = 1) ∧
      Tendsto
        (fun t => ((cyclicRun rule M b init tie repeatAct ω t).N .x2 a : ℝ) /
          ((b / ((3 / 2 : ℝ) * branchScale true)) ^ 2 *
            Real.log ((cyclicRun rule M b init tie repeatAct ω t).Ntot .x2 : ℝ)))
        atTop (nhds 1)) := by
  have hnotie1 : ¬ HasScoreTie b (branchScale false) := by
    intro ht
    have hd1 : (0 : ℝ) < branchScale false := by rw [branchScale_false]; norm_num
    have halg1 : IsAlgebraic ℚ (b / branchScale false) := by
      rw [branchScale_false, div_one]; exact hbalg
    exact no_tie_of_algebraic_ratio hb hd1 halg1 ⟨hHL, ht⟩
  have hnotie2 : ¬ HasScoreTie b (branchScale true) := by
    intro ht
    have hd2 : (0 : ℝ) < branchScale true := by have := branchScale_true_ge_one; linarith
    have hd2_alg : IsAlgebraic ℚ (branchScale true) := by
      refine ⟨Polynomial.X ^ 3 - Polynomial.C (2 : ℚ), ?_, ?_⟩
      · exact (Polynomial.monic_X_pow_sub_C _ (by norm_num)).ne_zero
      · simp only [Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C,
          map_ofNat, sub_eq_zero]
        unfold branchScale
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
    have halg2 : IsAlgebraic ℚ (b / branchScale true) := by
      rw [div_eq_mul_inv]
      exact hbalg.mul hd2_alg.inv
    exact no_tie_of_algebraic_ratio hb hd2 halg2 ⟨hHL, ht⟩
  let x1 := cyclicRunTraceX1 rule hM b init tie repeatAct ω hinf1
  let y1 := cyclicRunTraceY1 rule hM b init tie repeatAct ω hinf1
  let x2 := cyclicRunTraceX2 rule hM b init tie repeatAct ω hinf2
  let y2 := cyclicRunTraceY2 rule hM b init tie repeatAct ω hinf2
  have hsh1 : ∀ t, x1.ret t = 1 + y1.ret t := fun _ => rfl
  have hsh2 : ∀ t, x2.ret t = 1 + y2.ret t := fun _ => rfl
  have hg1 : ∀ t, y1.act t = false → y1.ret t = branchScale false ∨ y1.ret t = 2 * branchScale false := by
    intro t ht
    change branch1YRet b init _ _ ω.2.1 = _ ∨ branch1YRet b init _ _ ω.2.1 = _
    unfold branch1YRet
    change pickUcbAction b init _ _ .y1 = false at ht
    rw [if_pos ht]; unfold coinIndicator; split_ifs
    · right; ring
    · left; ring
  have hg2 : ∀ t, y2.act t = false → y2.ret t = branchScale true ∨ y2.ret t = 2 * branchScale true := by
    intro t ht
    change branch2YRet b init _ _ ω.2.2.1 = _ ∨ branch2YRet b init _ _ ω.2.2.1 = _
    unfold branch2YRet
    change pickUcbAction b init _ _ .y2 = false at ht
    rw [if_pos ht]; unfold coinIndicator; split_ifs
    · right; ring
    · left; ring
  have hz1 : ∀ t, y1.act t = true → y1.ret t = 0 := by
    intro t ht; change branch1YRet b init _ _ ω.2.1 = 0; unfold branch1YRet
    change pickUcbAction b init _ _ .y1 = true at ht; simp [ht]
  have hz2 : ∀ t, y2.act t = true → y2.ret t = 0 := by
    intro t ht; change branch2YRet b init _ _ ω.2.2.1 = 0; unfold branch2YRet
    change pickUcbAction b init _ _ .y2 = true at ht; simp [ht]
  have hd1_pos : (0 : ℝ) ≤ 2 * branchScale false := by rw [branchScale_false]; norm_num
  have hd2_pos : (0 : ℝ) ≤ 2 * branchScale true := by have := branchScale_true_ge_one; linarith
  have hbdd1 : ∀ t, |y1.ret t| ≤ 2 * branchScale false := by
    intro t; cases h : y1.act t
    · rcases hg1 t h with hr | hr <;> rw [hr, abs_of_nonneg (by rw [branchScale_false]; norm_num)] <;>
        rw [branchScale_false] <;> norm_num
    · rw [hz1 t h, abs_zero]; exact hd1_pos
  have hbdd2 : ∀ t, |y2.ret t| ≤ 2 * branchScale true := by
    intro t; cases h : y2.act t
    · have hge := branchScale_true_ge_one
      rcases hg2 t h with hr | hr <;> rw [hr, abs_of_nonneg (by linarith)] <;> linarith
    · rw [hz2 t h, abs_zero]; exact hd2_pos
  have hd10 := twoActionUcbTrace_count_tendsto_atTop hb hd1_pos y1 hbdd1 false
  have hd11 := twoActionUcbTrace_count_tendsto_atTop hb hd1_pos y1 hbdd1 true
  have hd20 := twoActionUcbTrace_count_tendsto_atTop hb hd2_pos y2 hbdd2 false
  have hd21 := twoActionUcbTrace_count_tendsto_atTop hb hd2_pos y2 hbdd2 true
  have hcoup1 : ∀ n, 0 < y1.count n false →
      y1.mean n false = branchScale false *
        (1 + (∑ k ∈ Finset.range (y1.count n false), coinIndicator k ω.2.1) / (y1.count n false : ℝ)) := by
    apply coin_prefix_mean_of_good_returns y1 ω.2.1
    intro k hk
    have hceq : y1.count k false =
        (cyclicRun rule M b init tie repeatAct ω (nthIndex (fun t => ω.1 t = false) hinf1 k)).N .y1 false :=
      stateSubsequenceTrace_count_eq (init := init) (tie := tie) (cyclicRun rule M b init tie repeatAct ω) .y1
        (fun t => ω.1 t = false) hinf1 _ _ _ _ k false
    change branch1YRet b init _ _ ω.2.1 = _
    unfold branch1YRet; change pickUcbAction b init _ _ .y1 = false at hk
    rw [if_pos hk, hceq]
  have hcoup2 : ∀ n, 0 < y2.count n false →
      y2.mean n false = branchScale true *
        (1 + (∑ k ∈ Finset.range (y2.count n false), coinIndicator k ω.2.2.1) / (y2.count n false : ℝ)) := by
    apply coin_prefix_mean_of_good_returns y2 ω.2.2.1
    intro k hk
    have hceq : y2.count k false =
        (cyclicRun rule M b init tie repeatAct ω (nthIndex (fun t => ω.1 t = true) hinf2 k)).N .y2 false :=
      stateSubsequenceTrace_count_eq (init := init) (tie := tie) (cyclicRun rule M b init tie repeatAct ω) .y2
        (fun t => ω.1 t = true) hinf2 _ _ _ _ k false
    change branch2YRet b init _ _ ω.2.2.1 = _
    unfold branch2YRet; change pickUcbAction b init _ _ .y2 = false at hk
    rw [if_pos hk, hceq]
  have hmean1 : Tendsto (fun n => y1.mean n false) atTop (nhds ((3 / 2 : ℝ) * branchScale false)) := by
    have hlim : Tendsto
        (fun n => branchScale false *
          (1 + (∑ k ∈ Finset.range (y1.count n false), coinIndicator k ω.2.1) / (y1.count n false : ℝ)))
        atTop (nhds ((3 / 2 : ℝ) * branchScale false)) := by
      have h : Tendsto
          (fun n => branchScale false *
            (1 + (∑ k ∈ Finset.range (y1.count n false), coinIndicator k ω.2.1) / (y1.count n false : ℝ)))
          atTop (nhds (branchScale false * (1 + 1 / 2))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add (hslln1.comp hd10))
      have hEq : branchScale false * (1 + 1 / 2 : ℝ) = (3 / 2 : ℝ) * branchScale false := by ring
      rwa [hEq] at h
    refine hlim.congr' ?_
    filter_upwards [hd10.eventually (eventually_ge_atTop 1)] with n hn
    exact (hcoup1 n (by omega)).symm
  have hmean2 : Tendsto (fun n => y2.mean n false) atTop (nhds ((3 / 2 : ℝ) * branchScale true)) := by
    have hlim : Tendsto
        (fun n => branchScale true *
          (1 + (∑ k ∈ Finset.range (y2.count n false), coinIndicator k ω.2.2.1) / (y2.count n false : ℝ)))
        atTop (nhds ((3 / 2 : ℝ) * branchScale true)) := by
      have h : Tendsto
          (fun n => branchScale true *
            (1 + (∑ k ∈ Finset.range (y2.count n false), coinIndicator k ω.2.2.1) / (y2.count n false : ℝ)))
          atTop (nhds (branchScale true * (1 + 1 / 2))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add (hslln2.comp hd20))
      have hEq : branchScale true * (1 + 1 / 2 : ℝ) = (3 / 2 : ℝ) * branchScale true := by ring
      rwa [hEq] at h
    refine hlim.congr' ?_
    filter_upwards [hd20.eventually (eventually_ge_atTop 1)] with n hn
    exact (hcoup2 n (by omega)).symm
  have hx1_all := cyclicRunTraceX1_all_t_eq rule hM b init tie repeatAct ω hinf1
  have hx2_all := cyclicRunTraceX2_all_t_eq rule hM b init tie repeatAct ω hinf2
  have hmdp := cyclic_mdp_bellman_and_properness
  constructor
  · have hnt1 := noPostInitTie_of_not_hasScoreTie y1 hg1 hz1 hnotie1
    rcases (initialPerm_bijective x1 y1).2 true with ⟨a, ha⟩
    have hμ1 : (0 : ℝ) < (3 / 2 : ℝ) * branchScale false := by rw [branchScale_false]; norm_num
    rcases pairing_persistence_of_no_ties_full hb hμ1 x1 y1 hsh1 hz1 hnt1 hmean1 hd10 hd11 a ha with
      ⟨_, hconst, hasymp⟩
    refine ⟨a, hmdp.2.1 a, (hmdp.2.2.2.1 a).1, ?_, ?_⟩
    · intro t hpos
      have hN := (hx1_all.1 t a).1
      have hM' := (hx1_all.1 t a).2
      rw [hM']; exact hconst _ (by rw [← hN]; exact hpos)
    · have hcomp := hasymp.comp hx1_all.2
      refine hcomp.congr (fun t => ?_)
      dsimp only [Function.comp_apply]; rw [← (hx1_all.1 t a).1]
  · have hnt2 := noPostInitTie_of_not_hasScoreTie y2 hg2 hz2 hnotie2
    rcases (initialPerm_bijective x2 y2).2 true with ⟨a, ha⟩
    have hμ2 : (0 : ℝ) < (3 / 2 : ℝ) * branchScale true := by have := branchScale_true_ge_one; linarith
    rcases pairing_persistence_of_no_ties_full hb hμ2 x2 y2 hsh2 hz2 hnt2 hmean2 hd20 hd21 a ha with
      ⟨_, hconst, hasymp⟩
    refine ⟨a, hmdp.2.2.1 a, (hmdp.2.2.2.1 a).2, ?_, ?_⟩
    · intro t hpos
      have hN := (hx2_all.1 t a).1
      have hM' := (hx2_all.1 t a).2
      rw [hM']; exact hconst _ (by rw [← hN]; exact hpos)
    · have hcomp := hasymp.comp hx2_all.2
      refine hcomp.congr (fun t => ?_)
      dsimp only [Function.comp_apply]; rw [← (hx2_all.1 t a).1]

/-- Pathwise divergence of all 10 branch-1 + `w` state-action pairs (needs only `hinf1` and `hgc1_io`). -/
theorem cyclicRun_pathwise_branch1_pairs_diverge (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) {b : ℝ} (hb : 0 < b)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) (ω : CyclicCoinSpace)
    (hinf1 : ∀ N, ∃ n ≥ N, ω.1 n = false)
    (hgc1_io : ∀ N, ∃ k ≥ N, ω.2.1 k = true) :
    ∀ st : CyclicState, isBranch1State st → ∀ a : Bool,
      Tendsto (fun t => (cyclicRun rule M b init tie repeatAct ω t).N st a) atTop atTop := by
  let tbl := cyclicRun rule M b init tie repeatAct ω
  let x1 := cyclicRunTraceX1 rule hM b init tie repeatAct ω hinf1
  let y1 := cyclicRunTraceY1 rule hM b init tie repeatAct ω hinf1
  have hC_pos : (0 : ℝ) ≤ 1 + 2 * branchScale true := by have := branchScale_true_ge_one; linarith
  have hC2_pos : (0 : ℝ) ≤ 2 + 2 * branchScale true := by linarith
  have hy1_bdd : ∀ t, |y1.ret t| ≤ 1 + 2 * branchScale true := by
    intro t
    change |branch1YRet b init _ _ ω.2.1| ≤ _
    unfold branch1YRet coinIndicator
    have hge := branchScale_true_ge_one
    split_ifs
    · rw [branchScale_false, abs_of_nonneg (by norm_num)]; linarith
    · rw [branchScale_false, abs_of_nonneg (by norm_num)]; linarith
    · rw [abs_zero]; linarith
  have hx1_bdd : ∀ t, |x1.ret t| ≤ 2 + 2 * branchScale true := by
    intro t
    have hy := hy1_bdd t
    have : x1.ret t = 1 + y1.ret t := rfl
    rw [this]
    have := abs_add_le (1 : ℝ) (y1.ret t)
    simp only [abs_one] at this
    linarith
  have hx1_div : ∀ a, Tendsto (fun k => x1.count k a) atTop atTop :=
    fun a => twoActionUcbTrace_count_tendsto_atTop hb hC2_pos x1 hx1_bdd a
  have hy1_div : ∀ a, Tendsto (fun k => y1.count k a) atTop atTop :=
    fun a => twoActionUcbTrace_count_tendsto_atTop hb hC_pos y1 hy1_bdd a
  intro st hst a
  cases st
  · simp [isBranch1State] at hst
  · refine tendsto_atTop_of_mono_subseq (cyclicRun_N_mono rule hM b init tie repeatAct ω .x1 a)
      (idx := nthIndex (fun t => ω.1 t = false) hinf1) ?_
    simpa only [x1, cyclicRunTraceX1, stateSubsequenceTrace_count_eq] using hx1_div a
  · have hinf_z1 : ∀ N, ∃ n ≥ N, ω.1 n = false ∧ pickUcbAction b init (tie n) (tbl n) .x1 = true := by
      intro N
      have hdiv := hx1_div true
      rw [tendsto_atTop_atTop] at hdiv
      rcases hdiv (x1.count N true + 1) with ⟨K, hK⟩
      have hlt : x1.count N true < x1.count K true := by linarith [hK K (le_refl K)]
      have hne : ∃ j, N ≤ j ∧ j < K ∧ x1.act j = true := by
        by_contra hall; push_neg at hall
        have hle : x1.count K true ≤ x1.count N true := by
          unfold TwoActionUcbTrace.count
          apply Finset.card_le_card
          intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
          refine ⟨?_, hj.2⟩; by_contra hge; push_neg at hge; exact hall j hge hj.1 hj.2
        omega
      rcases hne with ⟨j, hjN, _, hjact⟩
      exact ⟨nthIndex (fun t => ω.1 t = false) hinf1 j,
        le_trans hjN ((nthIndex_strictMono _ hinf1).id_le j), nthIndex_spec _ hinf1 j, hjact⟩
    let trZ1 := stateSubsequenceTrace (init := init) (tie := tie) tbl .z1
      (fun t => ω.1 t = false ∧ pickUcbAction b init (tie t) (tbl t) .x1 = true) hinf_z1
      (fun t => 1 + branch1YRet b init (tie t) (tbl t) ω.2.1)
      (fun _ => ⟨rfl, rfl⟩)
      (fun t ht => by
        cases hbr : ω.1 t
        · have hax : pickUcbAction b init (tie t) (tbl t) .x1 = false := by
            cases h : pickUcbAction b init (tie t) (tbl t) .x1 <;> simp_all
          simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.1 hax
        · simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.2.2.1)
      (fun t ⟨hbr, hax⟩ => by
        simpa [tbl, cyclicRun, hbr] using
          (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.1 hax)
    have hbdd_z1 : ∀ k, |trZ1.ret k| ≤ 2 + 2 * branchScale true := by
      intro k; change |1 + branch1YRet b init _ _ ω.2.1| ≤ _
      unfold branch1YRet coinIndicator; have hge := branchScale_true_ge_one
      split_ifs
      · rw [branchScale_false, abs_of_nonneg (by norm_num)]; linarith
      · rw [branchScale_false, abs_of_nonneg (by norm_num)]; linarith
      · rw [abs_of_nonneg (by norm_num)]; linarith
    refine tendsto_atTop_of_mono_subseq (cyclicRun_N_mono rule hM b init tie repeatAct ω .z1 a)
      (idx := nthIndex (fun t => ω.1 t = false ∧ pickUcbAction b init (tie t) (tbl t) .x1 = true) hinf_z1) ?_
    simpa only [trZ1, stateSubsequenceTrace_count_eq] using
      twoActionUcbTrace_count_tendsto_atTop hb hC2_pos trZ1 hbdd_z1 a
  · refine tendsto_atTop_of_mono_subseq (cyclicRun_N_mono rule hM b init tie repeatAct ω .y1 a)
      (idx := nthIndex (fun t => ω.1 t = false) hinf1) ?_
    simpa only [y1, cyclicRunTraceY1, stateSubsequenceTrace_count_eq] using hy1_div a
  · have hinf_h1 : ∀ N, ∃ n ≥ N,
        ω.1 n = false ∧ pickUcbAction b init (tie n) (tbl n) .y1 = false ∧ ω.2.1 ((tbl n).N .y1 false) = true := by
      intro N
      rcases hgc1_io (y1.count N false) with ⟨c, hcge, hctrue⟩
      have hdiv := hy1_div false
      rw [tendsto_atTop_atTop] at hdiv
      rcases hdiv (c + 1) with ⟨K, hK⟩
      have hKge : c + 1 ≤ y1.count K false := hK K (le_refl K)
      have hex_gt : ∃ j, y1.count j false > c := ⟨K, by omega⟩
      let j0 := Nat.find hex_gt
      have hj0_gt : c < y1.count j0 false := Nat.find_spec hex_gt
      have hj0_pos : 0 < j0 := by
        by_contra h0; have : j0 = 0 := by omega
        rw [this] at hj0_gt; simp [TwoActionUcbTrace.count] at hj0_gt
      let j := j0 - 1
      have hj_le : y1.count j false ≤ c := not_lt.mp (Nat.find_min hex_gt (by omega))
      have hsucc : y1.count (j + 1) false = y1.count j false + if y1.act j = false then 1 else 0 :=
        count_succ y1 j false
      have hj1 : j + 1 = j0 := by omega
      rw [hj1] at hsucc
      have hj_act : y1.act j = false := by
        by_contra hne; rw [if_neg hne, add_zero] at hsucc; omega
      have hj_eq : y1.count j false = c := by rw [if_pos hj_act] at hsucc; omega
      have hj_ge_N : N ≤ j := by
        by_contra hltN; push_neg at hltN
        have : y1.count (j + 1) false ≤ y1.count N false := count_mono y1 false (by omega)
        rw [hj1] at this; omega
      have hceq : y1.count j false =
          (tbl (nthIndex (fun t => ω.1 t = false) hinf1 j)).N .y1 false :=
        stateSubsequenceTrace_count_eq (init := init) (tie := tie) tbl .y1 (fun t => ω.1 t = false) hinf1 _ _ _ _ j false
      refine ⟨nthIndex (fun t => ω.1 t = false) hinf1 j,
        le_trans hj_ge_N ((nthIndex_strictMono _ hinf1).id_le j),
        nthIndex_spec _ hinf1 j, hj_act, ?_⟩
      rw [← hceq, hj_eq]; exact hctrue
    let trH1 := stateSubsequenceTrace (init := init) (tie := tie) tbl .h1
      (fun t => ω.1 t = false ∧ pickUcbAction b init (tie t) (tbl t) .y1 = false ∧ ω.2.1 ((tbl t).N .y1 false) = true) hinf_h1
      (fun _ => branchScale false)
      (fun _ => ⟨rfl, rfl⟩)
      (fun t ht => by
        cases hbr : ω.1 t
        · have hnot : ¬ (pickUcbAction b init (tie t) (tbl t) .y1 = false ∧ ω.2.1 ((tbl t).N .y1 false) = true) :=
            fun h => ht ⟨hbr, h⟩
          simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.2.1 hnot
        · simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.2.2.2.1)
      (fun t ⟨hbr, hy, hgc⟩ => by
        simpa [tbl, cyclicRun, hbr] using
          (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.1 ⟨hy, hgc⟩)
    have hbdd_h1 : ∀ k, |trH1.ret k| ≤ 1 := by
      intro k; change |branchScale false| ≤ 1; rw [branchScale_false]; norm_num
    refine tendsto_atTop_of_mono_subseq (cyclicRun_N_mono rule hM b init tie repeatAct ω .h1 a)
      (idx := nthIndex (fun t => ω.1 t = false ∧ pickUcbAction b init (tie t) (tbl t) .y1 = false ∧ ω.2.1 ((tbl t).N .y1 false) = true) hinf_h1) ?_
    simpa only [trH1, stateSubsequenceTrace_count_eq] using
      twoActionUcbTrace_count_tendsto_atTop hb (by norm_num) trH1 hbdd_h1 a
  · simp [isBranch1State] at hst
  · simp [isBranch1State] at hst
  · simp [isBranch1State] at hst
  · simp [isBranch1State] at hst
  · have hw_sum0 : ∀ t act, (tbl t).sumRet .w act = 0 := by
      intro t act
      induction t with
      | zero => rfl
      | succ t ih =>
        cases hbr : ω.1 t
        · simpa [tbl, cyclicRun, hbr, ih] using
            (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.2.2.2.2.1 act
        · simpa [tbl, cyclicRun, hbr, ih] using
            (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.2.2.2.2.1 act
    have hinf_w : ∀ N, ∃ n ≥ N, ω.1 n = false ∧ pickUcbAction b init (tie n) (tbl n) .y1 = true := by
      intro N
      have hdiv := hy1_div true
      rw [tendsto_atTop_atTop] at hdiv
      rcases hdiv (y1.count N true + 1) with ⟨K, hK⟩
      have hlt : y1.count N true < y1.count K true := by linarith [hK K (le_refl K)]
      have hne : ∃ j, N ≤ j ∧ j < K ∧ y1.act j = true := by
        by_contra hall; push_neg at hall
        have hle : y1.count K true ≤ y1.count N true := by
          unfold TwoActionUcbTrace.count
          apply Finset.card_le_card
          intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
          refine ⟨?_, hj.2⟩; by_contra hge; push_neg at hge; exact hall j hge hj.1 hj.2
        omega
      rcases hne with ⟨j, hjN, _, hjact⟩
      exact ⟨nthIndex (fun t => ω.1 t = false) hinf1 j,
        le_trans hjN ((nthIndex_strictMono _ hinf1).id_le j), nthIndex_spec _ hinf1 j, hjact⟩
    have hw_tot_div : Tendsto (fun t => (tbl t).Ntot .w) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro K
      induction K with
      | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
      | succ K ih =>
        rcases ih with ⟨N, hN⟩
        rcases hinf_w N with ⟨n, hnN, hbr, hay⟩
        refine ⟨n + 1, fun t ht => ?_⟩
        have hstep := (runCyclicEpisode_branch1 rule hM b init (tie n) (repeatAct n) (tbl n) ω.2.1 ω.2.2.1 (ω.2.2.2 n)).2.2.2.2.2.2.2.2.2.2.2.2.2 hay
        have hmono_f := cyclicRun_N_mono rule hM b init tie repeatAct ω .w false
        have hmono_t := cyclicRun_N_mono rule hM b init tie repeatAct ω .w true
        have htot_step : (tbl n).Ntot .w + 1 ≤ (tbl (n + 1)).Ntot .w := by
          unfold EpisodeTable.Ntot
          have hmf := hmono_f (Nat.le_succ n)
          have hmt := hmono_t (Nat.le_succ n)
          dsimp only [tbl, cyclicRun] at hmf hmt hstep ⊢
          rw [hbr] at hmf hmt ⊢
          cases hpw : pickUcbAction b init (tie n) (cyclicRun rule M b init tie repeatAct ω n) .w <;>
            rw [hpw] at hstep <;> omega
        have htot_mono : (tbl (n + 1)).Ntot .w ≤ (tbl t).Ntot .w :=
          Nat.add_le_add (hmono_f ht) (hmono_t ht)
        have hKn : K ≤ (tbl n).Ntot .w := hN n hnN
        omega
    rw [tendsto_atTop_atTop]
    intro K
    by_contra hnot
    push_neg at hnot
    have hleK : ∀ t, (tbl t).N .w a ≤ K := by
      intro t
      rcases hnot t with ⟨m, htm, hmK⟩
      exact le_trans (cyclicRun_N_mono rule hM b init tie repeatAct ω .w a htm) (le_of_lt hmK)
    rw [tendsto_atTop_atTop] at hw_tot_div
    rcases hw_tot_div (2 * K + 2) with ⟨N0, hN0⟩
    have hpick_a : ∀ n ≥ N0, pickUcbAction b init (tie n) (tbl n) .w = a := by
      intro n hn
      have htot : 2 * K + 2 ≤ (tbl n).Ntot .w := hN0 n hn
      have hca : (tbl n).N .w a ≤ K := hleK n
      have hcna : K + 2 ≤ (tbl n).N .w (!a) := by
        unfold EpisodeTable.Ntot at htot
        cases a <;> simp at hca ⊢ <;> omega
      by_cases h0 : (tbl n).N .w a = 0
      · unfold pickUcbAction
        cases ha : a <;> cases hi : init .w
        · simp [ha, hi] at h0; simp [hi, h0]
        · have hne : (tbl n).N .w true ≠ 0 := by simp [ha] at hcna; omega
          simp [ha, hi] at h0; simp [hi, hne, h0]
        · have hne : (tbl n).N .w false ≠ 0 := by simp [ha] at hcna; omega
          simp [ha, hi] at h0; simp [hi, hne, h0]
        · simp [ha, hi] at h0; simp [hi, h0]
      · have hpos_a : 0 < (tbl n).N .w a := Nat.pos_of_ne_zero h0
        have hlog_pos : 0 < Real.log ((tbl n).Ntot .w : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < (tbl n).Ntot .w))
        have hlt_score : ucbScore b ((tbl n).mean .w (!a)) ((tbl n).Ntot .w) ((tbl n).N .w (!a)) <
            ucbScore b ((tbl n).mean .w a) ((tbl n).Ntot .w) ((tbl n).N .w a) := by
          unfold ucbScore ucbBonus EpisodeTable.mean
          rw [hw_sum0 n a, hw_sum0 n (!a), zero_div, zero_div, zero_add, zero_add]
          apply mul_lt_mul_of_pos_left _ hb
          apply Real.sqrt_lt_sqrt (by positivity)
          exact div_lt_div_of_pos_left hlog_pos (Nat.cast_pos.mpr hpos_a)
            (Nat.cast_lt.mpr (by omega))
        have hne_i : (tbl n).N .w (init .w) ≠ 0 := by
          cases hi : init .w <;> cases a <;> simp_all <;> omega
        have hne_ni : (tbl n).N .w (!(init .w)) ≠ 0 := by
          cases hi : init .w <;> cases a <;> simp_all <;> omega
        unfold pickUcbAction
        rw [if_neg hne_i, if_neg hne_ni]
        dsimp only
        cases a
        · simp only [Bool.not_false] at hlt_score
          rw [if_neg (not_lt_of_gt hlt_score), if_pos hlt_score]
        · simp only [Bool.not_true] at hlt_score
          rw [if_pos hlt_score]
    have hgrow : ∀ m, ∃ t ≥ N0, m ≤ (tbl t).N .w a := by
      intro m
      induction m with
      | zero => exact ⟨N0, le_refl N0, Nat.zero_le _⟩
      | succ m ih =>
        rcases ih with ⟨t, htN0, hmt⟩
        rcases hinf_w t with ⟨n, hnt, hbr, hay⟩
        have hpa := hpick_a n (le_trans htN0 hnt)
        have hstep := (runCyclicEpisode_branch1 rule hM b init (tie n) (repeatAct n) (tbl n) ω.2.1 ω.2.2.1 (ω.2.2.2 n)).2.2.2.2.2.2.2.2.2.2.2.2.2 hay
        rw [hpa] at hstep
        have hmn : m ≤ (tbl n).N .w a := le_trans hmt (cyclicRun_N_mono rule hM b init tie repeatAct ω .w a hnt)
        refine ⟨n + 1, by omega, ?_⟩
        have : (tbl n).N .w a + 1 ≤ (tbl (n + 1)).N .w a := by
          simpa [tbl, cyclicRun, hbr] using hstep
        omega
    rcases hgrow (K + 1) with ⟨t, _, ht⟩
    have := hleK t
    omega

/-- Pathwise divergence of all 20 state-action pairs of `cyclicRun` (independent of `ω.2.2.2`). -/
theorem cyclicRun_pathwise_all_pairs_diverge (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) {b : ℝ} (hb : 0 < b)
    (init : CyclicState → Bool) (tie : ℕ → CyclicState → Bool)
    (repeatAct : ℕ → Option (CyclicState → ℕ → Bool)) (ω : CyclicCoinSpace)
    (hinf1 : ∀ N, ∃ n ≥ N, ω.1 n = false) (hinf2 : ∀ N, ∃ n ≥ N, ω.1 n = true)
    (hgc1_io : ∀ N, ∃ k ≥ N, ω.2.1 k = true) (hgc2_io : ∀ N, ∃ k ≥ N, ω.2.2.1 k = true) :
    ∀ (st : CyclicState) (a : Bool),
      Tendsto (fun t => (cyclicRun rule M b init tie repeatAct ω t).N st a) atTop atTop := by
  let tbl := cyclicRun rule M b init tie repeatAct ω
  let x2 := cyclicRunTraceX2 rule hM b init tie repeatAct ω hinf2
  let y2 := cyclicRunTraceY2 rule hM b init tie repeatAct ω hinf2
  have hC_pos : (0 : ℝ) ≤ 1 + 2 * branchScale true := by have := branchScale_true_ge_one; linarith
  have hC2_pos : (0 : ℝ) ≤ 2 + 2 * branchScale true := by linarith
  have hy2_bdd : ∀ t, |y2.ret t| ≤ 1 + 2 * branchScale true := by
    intro t
    change |branch2YRet b init _ _ ω.2.2.1| ≤ _
    unfold branch2YRet coinIndicator; have hge := branchScale_true_ge_one
    split_ifs
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_zero]; linarith
  have hx2_bdd : ∀ t, |x2.ret t| ≤ 2 + 2 * branchScale true := by
    intro t
    have hy := hy2_bdd t
    have : x2.ret t = 1 + y2.ret t := rfl
    rw [this]
    have := abs_add_le (1 : ℝ) (y2.ret t)
    simp only [abs_one] at this; linarith
  have hx2_div : ∀ a, Tendsto (fun k => x2.count k a) atTop atTop :=
    fun a => twoActionUcbTrace_count_tendsto_atTop hb hC2_pos x2 hx2_bdd a
  have hy2_div : ∀ a, Tendsto (fun k => y2.count k a) atTop atTop :=
    fun a => twoActionUcbTrace_count_tendsto_atTop hb hC_pos y2 hy2_bdd a
  have hb1 := cyclicRun_pathwise_branch1_pairs_diverge rule hM hb init tie repeatAct ω hinf1 hgc1_io
  intro st a
  cases st
  · have hinf_s : ∀ N : ℕ, ∃ n ≥ N, True := fun N => ⟨N, le_refl N, trivial⟩
    let trS := stateSubsequenceTrace (init := init) (tie := tie) tbl .s (fun _ => True) hinf_s
      (fun t => if ω.1 t = false then 1 + branch1YRet b init (tie t) (tbl t) ω.2.1
                else 1 + branch2YRet b init (tie t) (tbl t) ω.2.2.1)
      (fun _ => ⟨rfl, rfl⟩)
      (fun _ h => absurd trivial h)
      (fun t _ => by
        cases hbr : ω.1 t
        · simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.1
        · simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.1)
    have hbdd_s : ∀ k, |trS.ret k| ≤ 2 + 2 * branchScale true := by
      intro k
      change |if ω.1 _ = false then 1 + branch1YRet b init _ _ ω.2.1
              else 1 + branch2YRet b init _ _ ω.2.2.1| ≤ _
      have hge := branchScale_true_ge_one
      split_ifs
      · unfold branch1YRet coinIndicator
        split_ifs
        · rw [branchScale_false, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ _)]; linarith
        · rw [branchScale_false, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ _)]; linarith
        · rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ _)]; linarith
      · unfold branch2YRet coinIndicator
        split_ifs
        · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ _)]; linarith
        · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ _)]; linarith
        · rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ _)]; linarith
    refine tendsto_atTop_of_mono_subseq (cyclicRun_N_mono rule hM b init tie repeatAct ω .s a)
      (idx := nthIndex (fun _ : ℕ => True) hinf_s) ?_
    simpa only [trS, stateSubsequenceTrace_count_eq] using
      twoActionUcbTrace_count_tendsto_atTop hb hC2_pos trS hbdd_s a
  · exact hb1 .x1 trivial a
  · exact hb1 .z1 trivial a
  · exact hb1 .y1 trivial a
  · exact hb1 .h1 trivial a
  · refine tendsto_atTop_of_mono_subseq (cyclicRun_N_mono rule hM b init tie repeatAct ω .x2 a)
      (idx := nthIndex (fun t => ω.1 t = true) hinf2) ?_
    simpa only [x2, cyclicRunTraceX2, stateSubsequenceTrace_count_eq] using hx2_div a
  · have hinf_z2 : ∀ N, ∃ n ≥ N, ω.1 n = true ∧ pickUcbAction b init (tie n) (tbl n) .x2 = true := by
      intro N
      have hdiv := hx2_div true
      rw [tendsto_atTop_atTop] at hdiv
      rcases hdiv (x2.count N true + 1) with ⟨K, hK⟩
      have hlt : x2.count N true < x2.count K true := by linarith [hK K (le_refl K)]
      have hne : ∃ j, N ≤ j ∧ j < K ∧ x2.act j = true := by
        by_contra hall; push_neg at hall
        have hle : x2.count K true ≤ x2.count N true := by
          unfold TwoActionUcbTrace.count
          apply Finset.card_le_card
          intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
          refine ⟨?_, hj.2⟩; by_contra hge; push_neg at hge; exact hall j hge hj.1 hj.2
        omega
      rcases hne with ⟨j, hjN, _, hjact⟩
      exact ⟨nthIndex (fun t => ω.1 t = true) hinf2 j,
        le_trans hjN ((nthIndex_strictMono _ hinf2).id_le j), nthIndex_spec _ hinf2 j, hjact⟩
    let trZ2 := stateSubsequenceTrace (init := init) (tie := tie) tbl .z2
      (fun t => ω.1 t = true ∧ pickUcbAction b init (tie t) (tbl t) .x2 = true) hinf_z2
      (fun t => 1 + branch2YRet b init (tie t) (tbl t) ω.2.2.1)
      (fun _ => ⟨rfl, rfl⟩)
      (fun t ht => by
        cases hbr : ω.1 t
        · simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.2.2.1
        · have hax : pickUcbAction b init (tie t) (tbl t) .x2 = false := by
            cases h : pickUcbAction b init (tie t) (tbl t) .x2 <;> simp_all
          simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.1 hax)
      (fun t ⟨hbr, hax⟩ => by
        simpa [tbl, cyclicRun, hbr] using
          (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.1 hax)
    have hbdd_z2 : ∀ k, |trZ2.ret k| ≤ 2 + 2 * branchScale true := by
      intro k; change |1 + branch2YRet b init _ _ ω.2.2.1| ≤ _
      unfold branch2YRet coinIndicator; have hge := branchScale_true_ge_one
      split_ifs <;> rw [abs_of_nonneg (by linarith)] <;> linarith
    refine tendsto_atTop_of_mono_subseq (cyclicRun_N_mono rule hM b init tie repeatAct ω .z2 a)
      (idx := nthIndex (fun t => ω.1 t = true ∧ pickUcbAction b init (tie t) (tbl t) .x2 = true) hinf_z2) ?_
    simpa only [trZ2, stateSubsequenceTrace_count_eq] using
      twoActionUcbTrace_count_tendsto_atTop hb hC2_pos trZ2 hbdd_z2 a
  · refine tendsto_atTop_of_mono_subseq (cyclicRun_N_mono rule hM b init tie repeatAct ω .y2 a)
      (idx := nthIndex (fun t => ω.1 t = true) hinf2) ?_
    simpa only [y2, cyclicRunTraceY2, stateSubsequenceTrace_count_eq] using hy2_div a
  · have hinf_h2 : ∀ N, ∃ n ≥ N,
        ω.1 n = true ∧ pickUcbAction b init (tie n) (tbl n) .y2 = false ∧ ω.2.2.1 ((tbl n).N .y2 false) = true := by
      intro N
      rcases hgc2_io (y2.count N false) with ⟨c, hcge, hctrue⟩
      have hdiv := hy2_div false
      rw [tendsto_atTop_atTop] at hdiv
      rcases hdiv (c + 1) with ⟨K, hK⟩
      have hKge : c + 1 ≤ y2.count K false := hK K (le_refl K)
      have hex_gt : ∃ j, y2.count j false > c := ⟨K, by omega⟩
      let j0 := Nat.find hex_gt
      have hj0_gt : c < y2.count j0 false := Nat.find_spec hex_gt
      have hj0_pos : 0 < j0 := by
        by_contra h0; have : j0 = 0 := by omega
        rw [this] at hj0_gt; simp [TwoActionUcbTrace.count] at hj0_gt
      let j := j0 - 1
      have hj_le : y2.count j false ≤ c := not_lt.mp (Nat.find_min hex_gt (by omega))
      have hsucc : y2.count (j + 1) false = y2.count j false + if y2.act j = false then 1 else 0 :=
        count_succ y2 j false
      have hj1 : j + 1 = j0 := by omega
      rw [hj1] at hsucc
      have hj_act : y2.act j = false := by
        by_contra hne; rw [if_neg hne, add_zero] at hsucc; omega
      have hj_eq : y2.count j false = c := by rw [if_pos hj_act] at hsucc; omega
      have hj_ge_N : N ≤ j := by
        by_contra hltN; push_neg at hltN
        have : y2.count (j + 1) false ≤ y2.count N false := count_mono y2 false (by omega)
        rw [hj1] at this; omega
      have hceq : y2.count j false =
          (tbl (nthIndex (fun t => ω.1 t = true) hinf2 j)).N .y2 false :=
        stateSubsequenceTrace_count_eq (init := init) (tie := tie) tbl .y2 (fun t => ω.1 t = true) hinf2 _ _ _ _ j false
      refine ⟨nthIndex (fun t => ω.1 t = true) hinf2 j,
        le_trans hj_ge_N ((nthIndex_strictMono _ hinf2).id_le j),
        nthIndex_spec _ hinf2 j, hj_act, ?_⟩
      rw [← hceq, hj_eq]; exact hctrue
    let trH2 := stateSubsequenceTrace (init := init) (tie := tie) tbl .h2
      (fun t => ω.1 t = true ∧ pickUcbAction b init (tie t) (tbl t) .y2 = false ∧ ω.2.2.1 ((tbl t).N .y2 false) = true) hinf_h2
      (fun _ => branchScale true)
      (fun _ => ⟨rfl, rfl⟩)
      (fun t ht => by
        cases hbr : ω.1 t
        · simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch1 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.2.2.2.1
        · have hnot : ¬ (pickUcbAction b init (tie t) (tbl t) .y2 = false ∧ ω.2.2.1 ((tbl t).N .y2 false) = true) :=
            fun h => ht ⟨hbr, h⟩
          simpa [tbl, cyclicRun, hbr] using
            (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.2.1 hnot)
      (fun t ⟨hbr, hy, hgc⟩ => by
        simpa [tbl, cyclicRun, hbr] using
          (runCyclicEpisode_branch2 rule hM b init (tie t) (repeatAct t) (tbl t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2.2.2.2.2.2.2.1 ⟨hy, hgc⟩)
    have hbdd_h2 : ∀ k, |trH2.ret k| ≤ branchScale true := by
      intro k; change |branchScale true| ≤ branchScale true
      have hge := branchScale_true_ge_one; rw [abs_of_nonneg (by linarith)]
    refine tendsto_atTop_of_mono_subseq (cyclicRun_N_mono rule hM b init tie repeatAct ω .h2 a)
      (idx := nthIndex (fun t => ω.1 t = true ∧ pickUcbAction b init (tie t) (tbl t) .y2 = false ∧ ω.2.2.1 ((tbl t).N .y2 false) = true) hinf_h2) ?_
    simpa only [trH2, stateSubsequenceTrace_count_eq] using
      twoActionUcbTrace_count_tendsto_atTop hb (by have := branchScale_true_ge_one; linarith) trH2 hbdd_h2 a
  · exact hb1 .w trivial a

/-! ### Stored-policy, history-dependent nonanticipating MC-UCB implementations (R2) -/

/-- State of an admissible stored-policy MC-UCB implementation: tabular statistics `tbl`,
stored policy table `pol` (fixed during each episode except on proposed repeated pairs, retained
for unvisited states after sweeps), and history `hist` of all prior episode traces. -/
structure McUcbState where
  tbl : EpisodeTable
  pol : CyclicState → Bool
  hist : List (List (CyclicState × Bool × ℝ))

/-- Initial state with empty statistics, arbitrary initial policy `init`, and empty history. -/
def McUcbState.init (init : CyclicState → Bool) : McUcbState where
  tbl := EpisodeTable.init
  pol := init
  hist := []

/-- Post-sweep UCB policy update at a visited state `st`: untried actions take priority;
when both actions have positive count, select a maximizer of `ucbScore`, breaking ties with
`tieChoice`. -/
noncomputable def updateVisitedPolicy (b : ℝ) (tbl : EpisodeTable) (tieChoice : Bool)
    (st : CyclicState) : Bool :=
  if tbl.N st false = 0 then false
  else if tbl.N st true = 0 then true
  else
    let s0 := ucbScore b (tbl.mean st false) (tbl.Ntot st) (tbl.N st false)
    let s1 := ucbScore b (tbl.mean st true) (tbl.Ntot st) (tbl.N st true)
    if s0 < s1 then true
    else if s1 < s0 then false
    else tieChoice

/-- Single transition step under a fixed stored policy `pol`, with optional nonanticipating
per-occurrence override `repeatChoice` on any proposed repeated state-action pair `(st, pol st)`. -/
noncomputable def nextStoredStep (pol : CyclicState → Bool)
    (repeatChoice : Option (List (CyclicState × Bool) → CyclicState → Bool))
    (tbl : EpisodeTable) (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool)
    (visitedPairs : List (CyclicState × Bool)) (st : CyclicState) (wStep : ℕ) :
    (CyclicState × Bool × ℝ) × Option (CyclicState × ℕ) :=
  let a0 := pol st
  let a :=
    if visitedPairs.contains (st, a0) then
      Option.rec a0 (fun rep => rep visitedPairs st) repeatChoice
    else a0
  let r := cyclicReward st a
  let nxt : Option (CyclicState × ℕ) :=
    CyclicState.rec
      (some (if brCoin then .x2 else .x1, wStep))
      (some (if a then .z1 else .y1, wStep))
      (some (.y1, wStep))
      (some (if a then .w else if goodCoin1 (tbl.N .y1 false) then .h1 else .w, wStep))
      (some (.w, wStep))
      (some (if a then .z2 else .y2, wStep))
      (some (.y2, wStep))
      (some (if a then .w else if goodCoin2 (tbl.N .y2 false) then .h2 else .w, wStep))
      (some (.w, wStep))
      (if wCoin wStep then none else some (.w, wStep + 1))
      st
  ((st, a, r), nxt)

/-- Generate an episode trace under fixed stored policy `pol`, tracking visited state-action
pairs `visitedPairs` for proposed-repeated-pair substitution. -/
noncomputable def generateStoredTraceAux (pol : CyclicState → Bool)
    (repeatChoice : Option (List (CyclicState × Bool) → CyclicState → Bool))
    (tbl : EpisodeTable) (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool)
    (k : ℕ) : List (CyclicState × Bool) → CyclicState → ℕ → List (CyclicState × Bool × ℝ) :=
  Nat.rec (fun _ _ _ => [])
    (fun _ rec visitedPairs st wStep =>
      let res := nextStoredStep pol repeatChoice tbl brCoin goodCoin1 goodCoin2 wCoin visitedPairs st wStep
      Option.rec [res.1] (fun q => res.1 :: rec ((res.1.1, res.1.2.1) :: visitedPairs) q.1 q.2) res.2)
    k

private lemma generateStoredTraceAux_succ (pol : CyclicState → Bool)
    (repeatChoice : Option (List (CyclicState × Bool) → CyclicState → Bool))
    (tbl : EpisodeTable) (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool)
    (k : ℕ) (visitedPairs : List (CyclicState × Bool)) (st : CyclicState) (wStep : ℕ) :
    generateStoredTraceAux pol repeatChoice tbl brCoin goodCoin1 goodCoin2 wCoin (k + 1) visitedPairs st wStep =
      let res := nextStoredStep pol repeatChoice tbl brCoin goodCoin1 goodCoin2 wCoin visitedPairs st wStep
      Option.rec [res.1]
        (fun q => res.1 :: generateStoredTraceAux pol repeatChoice tbl brCoin goodCoin1 goodCoin2 wCoin
          k ((res.1.1, res.1.2.1) :: visitedPairs) q.1 q.2)
        res.2 := rfl

/-- Execute one episode of an admissible stored-policy MC-UCB implementation:
generates the episode under `stState.pol` (with optional nonanticipating per-occurrence repeat
override `repeatRule`), applies first-visit or every-visit MC updates, and updates `pol st` ONLY
for states visited in the episode (unvisited states retain `stState.pol st`), breaking ties with
nonanticipating history-dependent `tieRule`. -/
noncomputable def runStoredEpisode (rule : UpdateRule) (M : Option ℕ) (b : ℝ)
    (tieRule : List (List (CyclicState × Bool × ℝ)) → EpisodeTable → CyclicState → Bool)
    (repeatRule : Option (List (List (CyclicState × Bool × ℝ)) → EpisodeTable →
      List (CyclicState × Bool) → CyclicState → Bool))
    (stState : McUcbState) (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool) :
    McUcbState :=
  let repOpt := repeatRule.map (fun f => f stState.hist stState.tbl)
  let tr := generateStoredTraceAux stState.pol repOpt stState.tbl brCoin goodCoin1 goodCoin2 wCoin
    (episodeBudget M wCoin) [] .s 0
  let tbl' := applyMcUpdates rule tr stState.tbl
  let hist' := tr :: stState.hist
  let pol' : CyclicState → Bool := fun st =>
    if tr.any (fun p => p.1 == st) then
      updateVisitedPolicy b tbl' (tieRule hist' tbl' st) st
    else stState.pol st
  ⟨tbl', pol', hist'⟩

/-- Full multi-episode run of an admissible stored-policy MC-UCB implementation on
`CyclicCoinSpace`. -/
noncomputable def storedCyclicRun (rule : UpdateRule) (M : Option ℕ) (b : ℝ)
    (init : CyclicState → Bool)
    (tieRule : List (List (CyclicState × Bool × ℝ)) → EpisodeTable → CyclicState → Bool)
    (repeatRule : Option (List (List (CyclicState × Bool × ℝ)) → EpisodeTable →
      List (CyclicState × Bool) → CyclicState → Bool))
    (ω : CyclicCoinSpace) (t : ℕ) : McUcbState :=
  Nat.rec (McUcbState.init init)
    (fun k S => runStoredEpisode rule M b tieRule repeatRule S (ω.1 k) ω.2.1 ω.2.2.1 (ω.2.2.2 k))
    t

/-- Stored-policy UCB invariant preserved at every completed episode boundary. -/
def PolicyInv (b : ℝ) (init : CyclicState → Bool) (S : McUcbState) : Prop :=
  ∀ st : CyclicState,
    (S.tbl.N st (init st) = 0 → S.tbl.N st (!(init st)) = 0 ∧ S.pol st = init st) ∧
    (0 < S.tbl.N st (init st) → S.tbl.N st (!(init st)) = 0 → S.pol st = !(init st)) ∧
    (0 < S.tbl.N st false → 0 < S.tbl.N st true →
      ucbScore b (S.tbl.mean st (!(S.pol st))) (S.tbl.Ntot st) (S.tbl.N st (!(S.pol st))) ≤
        ucbScore b (S.tbl.mean st (S.pol st)) (S.tbl.Ntot st) (S.tbl.N st (S.pol st)))

lemma PolicyInv_imp_pickUcbAction {b : ℝ} {init : CyclicState → Bool} {S : McUcbState}
    (hinv : PolicyInv b init S) (st : CyclicState) :
    pickUcbAction b init S.pol S.tbl st = S.pol st := by
  unfold pickUcbAction
  by_cases h0 : S.tbl.N st (init st) = 0
  · rw [if_pos h0]; exact ((hinv st).1 h0).2.symm
  · rw [if_neg h0]
    by_cases h1 : S.tbl.N st (!(init st)) = 0
    · rw [if_pos h1]; exact ((hinv st).2.1 (Nat.pos_of_ne_zero h0) h1).symm
    · rw [if_neg h1]
      have hf : 0 < S.tbl.N st false := by cases hi : init st <;> simp [hi] at h0 h1 <;> omega
      have ht : 0 < S.tbl.N st true := by cases hi : init st <;> simp [hi] at h0 h1 <;> omega
      have hmax := (hinv st).2.2 hf ht
      dsimp only
      split_ifs with hlt1 hlt2
      · cases hp : S.pol st
        · rw [hp] at hmax; simp only [Bool.not_false] at hmax; linarith
        · rfl
      · cases hp : S.pol st
        · rfl
        · rw [hp] at hmax; simp only [Bool.not_true] at hmax; linarith
      · rfl

private lemma applyMcUpdatesAux_N_mono_any (rule : UpdateRule)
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

private lemma applyMcUpdatesAux_unvisited_eq (rule : UpdateRule)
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

private lemma generateStoredTraceAux_first_visit_action (pol : CyclicState → Bool)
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
    rw [generateStoredTraceAux_succ] at hp ⊢
    dsimp only at hp ⊢
    by_cases hcur : cur = st
    · subst hcur
      have hnc : visitedPairs.contains (cur, pol cur) = false := by
        cases h : visitedPairs.contains (cur, pol cur)
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) (hnotvis (pol cur))
      have hact : (nextStoredStep pol repOpt tbl brCoin goodCoin1 goodCoin2 wCoin visitedPairs cur wStep).1.2.1 =
          pol cur := by
        unfold nextStoredStep
        dsimp only
        rw [hnc]
        simp only [Bool.false_eq_true, ↓reduceIte]
      have hst1 : (nextStoredStep pol repOpt tbl brCoin goodCoin1 goodCoin2 wCoin visitedPairs cur wStep).1.1 =
          cur := rfl
      cases hn : (nextStoredStep pol repOpt tbl brCoin goodCoin1 goodCoin2 wCoin visitedPairs cur wStep).2 with
      | none =>
        exact ⟨_, List.mem_singleton.mpr rfl, hst1, hact⟩
      | some q =>
        exact ⟨_, List.mem_cons_self .., hst1, hact⟩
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

private lemma applyMcUpdatesAux_pos_of_mem (rule : UpdateRule)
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
      have hge := applyMcUpdatesAux_N_mono_any rule ((s0, a0) :: seen) rest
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

lemma PolicyInv_step (rule : UpdateRule) (M : Option ℕ) (b : ℝ)
    (init : CyclicState → Bool)
    (tieRule : List (List (CyclicState × Bool × ℝ)) → EpisodeTable → CyclicState → Bool)
    (repeatRule : Option (List (List (CyclicState × Bool × ℝ)) → EpisodeTable →
      List (CyclicState × Bool) → CyclicState → Bool))
    (S : McUcbState) (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool)
    (hinv : PolicyInv b init S) :
    PolicyInv b init (runStoredEpisode rule M b tieRule repeatRule S brCoin goodCoin1 goodCoin2 wCoin) := by
  unfold runStoredEpisode
  dsimp only
  set repOpt := repeatRule.map (fun f => f S.hist S.tbl)
  set tr := generateStoredTraceAux S.pol repOpt S.tbl brCoin goodCoin1 goodCoin2 wCoin
    (episodeBudget M wCoin) [] .s 0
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
        rcases generateStoredTraceAux_first_visit_action S.pol repOpt S.tbl brCoin goodCoin1 goodCoin2 wCoin
            st _ [] .s 0 (fun _ h => by simp at h) hex_st with ⟨p, hpmem, hp1, hp2⟩
        rw [hpol] at hp2
        have hge := applyMcUpdatesAux_pos_of_mem rule [] tr S.tbl st (init st) (by simp) ⟨p, hpmem, hp1, hp2⟩
        change S.tbl.N st (init st) + 1 ≤ tbl'.N st (init st) at hge
        omega
      · have hge := applyMcUpdatesAux_N_mono_any rule [] tr S.tbl st (init st)
        change S.tbl.N st (init st) ≤ tbl'.N st (init st) at hge
        omega
    refine ⟨fun h => absurd h (Nat.ne_of_gt hpos_init), ?_, ?_⟩
    · intro _ hzero
      unfold updateVisitedPolicy
      cases hi : init st
      · rw [hi] at hpos_init hzero
        simp only [Bool.not_false] at hzero ⊢
        rw [if_neg (Nat.ne_of_gt hpos_init), if_pos hzero]
      · rw [hi] at hpos_init hzero
        simp only [Bool.not_true] at hzero ⊢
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
    have hunvis : ∀ p ∈ tr, p.1 ≠ st := by
      intro p hp hpeq
      exact hvis (List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr hpeq⟩)
    have hN : ∀ a, tbl'.N st a = S.tbl.N st a := fun a =>
      (applyMcUpdatesAux_unvisited_eq rule [] tr S.tbl st hunvis a).1
    have hS : ∀ a, tbl'.sumRet st a = S.tbl.sumRet st a := fun a =>
      (applyMcUpdatesAux_unvisited_eq rule [] tr S.tbl st hunvis a).2
    have hmean : ∀ a, tbl'.mean st a = S.tbl.mean st a := fun a => by
      unfold EpisodeTable.mean; rw [hN, hS]
    have hNtot : tbl'.Ntot st = S.tbl.Ntot st := by
      unfold EpisodeTable.Ntot; rw [hN, hN]
    refine ⟨fun h => ?_, fun h1 h2 => ?_, fun hf ht => ?_⟩
    · rw [hN] at h ⊢; exact (hinv st).1 h
    · rw [hN] at h1 h2; exact (hinv st).2.1 h1 h2
    · rw [hN] at hf ht; rw [hN, hN, hmean, hmean, hNtot]; exact (hinv st).2.2 hf ht

/-- Extract the sequence of actions taken at state `w` along a trace. -/
def extractWActs (tr : List (CyclicState × Bool × ℝ)) : List Bool :=
  (tr.filter (fun p => p.1 == .w)).map (fun p => p.2.1)

private lemma generateStoredTraceAux_w_all_w (pol : CyclicState → Bool)
    (repOpt : Option (List (CyclicState × Bool) → CyclicState → Bool))
    (tbl : EpisodeTable) (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool) :
    ∀ k visitedPairs wStep,
      ∀ p ∈ generateStoredTraceAux pol repOpt tbl brCoin goodCoin1 goodCoin2 wCoin k visitedPairs .w wStep,
        p.1 = .w := by
  intro k
  induction k with
  | zero => intro _ _ p hp; simp [generateStoredTraceAux] at hp
  | succ k ih =>
    intro visitedPairs wStep p hp
    rw [generateStoredTraceAux_succ] at hp
    dsimp only at hp
    cases hw : wCoin wStep
    · simp only [nextStoredStep, hw, Bool.false_eq_true, ↓reduceIte] at hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · rfl
      · exact ih _ (wStep + 1) p hrest
    · simp only [nextStoredStep, hw, ↓reduceIte, List.mem_singleton] at hp
      subst hp; rfl

private lemma extractWActs_of_all_w (tr : List (CyclicState × Bool × ℝ))
    (hall : ∀ p ∈ tr, p.1 = .w) :
    extractWActs tr = tr.map (fun p => p.2.1) := by
  unfold extractWActs
  have hf : tr.filter (fun p => p.1 == .w) = tr := by
    rw [List.filter_eq_self]
    intro p hp; exact beq_iff_eq.mpr (hall p hp)
  rw [hf]

private lemma generateStoredTraceAux_w_eq (b : ℝ) (init : CyclicState → Bool) (S : McUcbState)
    (hinv : PolicyInv b init S)
    (repOpt : Option (List (CyclicState × Bool) → CyclicState → Bool))
    (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool)
    (wActMap : ℕ → Bool) :
    ∀ k visitedPairs visited wStep,
      visitedPairs.contains (.w, S.pol .w) = visited.contains .w →
      (∀ j, j < (generateStoredTraceAux S.pol repOpt S.tbl brCoin goodCoin1 goodCoin2 wCoin k visitedPairs .w wStep).length →
        ((generateStoredTraceAux S.pol repOpt S.tbl brCoin goodCoin1 goodCoin2 wCoin k visitedPairs .w wStep).map (fun p => p.2.1)).getD j false =
          wActMap (wStep + j)) →
      generateStoredTraceAux S.pol repOpt S.tbl brCoin goodCoin1 goodCoin2 wCoin k visitedPairs .w wStep =
      generateTraceAux b init S.pol (repOpt.map (fun _ (_ : CyclicState) ws => wActMap ws)) S.tbl brCoin goodCoin1 goodCoin2 wCoin k visited .w wStep := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _; rfl
  | succ k ih =>
    intro visitedPairs visited wStep hcont hmap
    have hpick : pickUcbAction b init S.pol S.tbl .w = S.pol .w :=
      PolicyInv_imp_pickUcbAction hinv .w
    have ha_eq :
        (nextStoredStep S.pol repOpt S.tbl brCoin goodCoin1 goodCoin2 wCoin visitedPairs .w wStep).1.2.1 =
        (nextCyclicStep b init S.pol (repOpt.map (fun _ (_ : CyclicState) ws => wActMap ws)) S.tbl
          brCoin goodCoin1 goodCoin2 wCoin .w (visited.contains .w) wStep).1.2.1 := by
      unfold nextStoredStep nextCyclicStep
      dsimp only
      rw [hcont, hpick]
      cases hv : visited.contains .w
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        match repOpt, hmap with
        | none, _ => rfl
        | some rep, hmap' =>
          simp only [Option.map_some]
          have hlen_pos : 0 < (generateStoredTraceAux S.pol (some rep) S.tbl brCoin goodCoin1 goodCoin2 wCoin (k + 1) visitedPairs .w wStep).length := by
            rw [generateStoredTraceAux_succ]; dsimp only
            cases hw : wCoin wStep <;> simp [nextStoredStep, hw]
          have h0 := hmap' 0 hlen_pos
          simp only [add_zero] at h0
          rw [← h0]
          rw [generateStoredTraceAux_succ]; dsimp only
          unfold nextStoredStep; dsimp only
          rw [hcont, hv]
          cases hw : wCoin wStep <;> simp [hw]
    set aStored := (nextStoredStep S.pol repOpt S.tbl brCoin goodCoin1 goodCoin2 wCoin visitedPairs .w wStep).1.2.1
    set aSched := (nextCyclicStep b init S.pol (repOpt.map (fun _ (_ : CyclicState) ws => wActMap ws)) S.tbl
      brCoin goodCoin1 goodCoin2 wCoin .w (visited.contains .w) wStep).1.2.1
    have hcont' : ((.w, aStored) :: visitedPairs).contains (.w, S.pol .w) =
        (.w :: visited).contains .w := by
      simp only [List.contains_cons, beq_self_eq_true, Bool.true_or]
      cases hv : visited.contains .w
      · have ha0 : aStored = S.pol .w := by
          dsimp only [aStored]; unfold nextStoredStep; dsimp only
          rw [hcont, hv]; simp only [Bool.false_eq_true, ↓reduceIte]
        simp [ha0]
      · rw [hcont, hv, Bool.or_true]
    rw [generateStoredTraceAux_succ, generateTraceAux]
    dsimp only
    have hfst1 : (nextStoredStep S.pol repOpt S.tbl brCoin goodCoin1 goodCoin2 wCoin visitedPairs .w wStep).1 =
        (.w, aStored, cyclicReward .w aStored) := rfl
    have hfst2 : (nextCyclicStep b init S.pol (repOpt.map (fun _ (_ : CyclicState) ws => wActMap ws)) S.tbl
        brCoin goodCoin1 goodCoin2 wCoin .w (visited.contains .w) wStep).1 =
        (.w, aSched, cyclicReward .w aSched) := rfl
    have hsnd1 : (nextStoredStep S.pol repOpt S.tbl brCoin goodCoin1 goodCoin2 wCoin visitedPairs .w wStep).2 =
        if wCoin wStep = true then none else some (.w, wStep + 1) := rfl
    have hsnd2 : (nextCyclicStep b init S.pol (repOpt.map (fun _ (_ : CyclicState) ws => wActMap ws)) S.tbl
        brCoin goodCoin1 goodCoin2 wCoin .w (visited.contains .w) wStep).2 =
        if wCoin wStep = true then none else some (.w, wStep + 1) := rfl
    rw [hfst1, hfst2, hsnd1, hsnd2]
    cases hw : wCoin wStep
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ha_eq]
      congr 1
      refine ih ((.w, aSched) :: visitedPairs) (.w :: visited) (wStep + 1) (ha_eq ▸ hcont') ?_
      intro j hj
      have hlen : j + 1 < (generateStoredTraceAux S.pol repOpt S.tbl brCoin goodCoin1 goodCoin2 wCoin (k + 1) visitedPairs .w wStep).length := by
        rw [generateStoredTraceAux_succ]; dsimp only; rw [hfst1, hsnd1, hw]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        rw [ha_eq]; omega
      have hstep := hmap (j + 1) hlen
      have hshift : wStep + (j + 1) = wStep + 1 + j := by omega
      rw [hshift] at hstep
      rw [← hstep]
      rw [generateStoredTraceAux_succ]; dsimp only; rw [hfst1, hsnd1, hw]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.getD_cons_succ, ha_eq]
    · simp only [↓reduceIte, ha_eq]

/-- Acyclic rank before `.w` in the 10-state cyclic MDP (strictly decreases on every transition
from any state `st ≠ .w`). -/
def preWRank (st : CyclicState) : ℕ :=
  if st = .s then 5
  else if st = .x1 then 4
  else if st = .x2 then 4
  else if st = .z1 then 3
  else if st = .z2 then 3
  else if st = .y1 then 2
  else if st = .y2 then 2
  else if st = .h1 then 1
  else if st = .h2 then 1
  else 0

lemma generateStoredTraceAux_eq_generateTraceAux (b : ℝ) (init : CyclicState → Bool) (S : McUcbState)
    (hinv : PolicyInv b init S)
    (repOpt : Option (List (CyclicState × Bool) → CyclicState → Bool))
    (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool) :
    ∀ k visitedPairs visited st,
      (∀ p ∈ visitedPairs, preWRank st < preWRank p.1) →
      (∀ s ∈ visited, preWRank st < preWRank s) →
      let tr := generateStoredTraceAux S.pol repOpt S.tbl brCoin goodCoin1 goodCoin2 wCoin k visitedPairs st 0
      tr = generateTraceAux b init S.pol
        (repOpt.map (fun _ (_ : CyclicState) ws => (extractWActs tr).getD ws false))
        S.tbl brCoin goodCoin1 goodCoin2 wCoin k visited st 0 := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _; rfl
  | succ k ih =>
    intro visitedPairs visited st hvp hvis
    by_cases hst : st = .w
    · subst hst
      have hvp_w : visitedPairs.contains (.w, S.pol .w) = false := by
        cases h : visitedPairs.contains (.w, S.pol .w)
        · rfl
        · have := hvp (.w, S.pol .w) (List.contains_iff_mem.mp h)
          simp [preWRank] at this
      have hv_w : visited.contains .w = false := by
        cases h : visited.contains .w
        · rfl
        · have := hvis .w (List.contains_iff_mem.mp h)
          simp [preWRank] at this
      dsimp only
      refine generateStoredTraceAux_w_eq b init S hinv repOpt brCoin goodCoin1 goodCoin2 wCoin
        (fun ws => (extractWActs (generateStoredTraceAux S.pol repOpt S.tbl brCoin goodCoin1 goodCoin2 wCoin (k + 1) visitedPairs .w 0)).getD ws false)
        (k + 1) visitedPairs visited 0 (by rw [hvp_w, hv_w]) ?_
      intro j _
      rw [extractWActs_of_all_w _ (generateStoredTraceAux_w_all_w S.pol repOpt S.tbl brCoin goodCoin1 goodCoin2 wCoin (k + 1) visitedPairs 0)]
      simp
    · have hnot_vp : visitedPairs.contains (st, S.pol st) = false := by
        cases h : visitedPairs.contains (st, S.pol st)
        · rfl
        · exact absurd (hvp (st, S.pol st) (List.contains_iff_mem.mp h)) (lt_irrefl _)
      have hnot_v : visited.contains st = false := by
        cases h : visited.contains st
        · rfl
        · exact absurd (hvis st (List.contains_iff_mem.mp h)) (lt_irrefl _)
      have hpick : pickUcbAction b init S.pol S.tbl st = S.pol st :=
        PolicyInv_imp_pickUcbAction hinv st
      have hext : ∀ rest,
          extractWActs ((st, S.pol st, cyclicReward st (S.pol st)) :: rest) = extractWActs rest :=
        fun rest => by simp [extractWActs, hst]
      dsimp only
      cases st with
      | w => exact absurd rfl hst
      | s | x1 | x2 | z1 | z2 | y1 | y2 | h1 | h2 =>
        all_goals
          rw [generateStoredTraceAux_succ, generateTraceAux]
          simp only [nextStoredStep, nextCyclicStep, hnot_vp, hnot_v, hpick,
            Bool.false_eq_true, ↓reduceIte]
          try split_ifs
          all_goals
            rw [hext]
            congr 1
            exact ih _ _ _
              (fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hp'
                · dsimp only; decide
                · exact lt_trans (by decide) (hvp p hp'))
              (fun s hs => by
                rcases List.mem_cons.mp hs with rfl | hs'
                · decide
                · exact lt_trans (by decide) (hvis s hs'))

/-- Exact pathwise transfer from ANY admissible stored-policy, history-dependent,
nonanticipating MC-UCB implementation `storedCyclicRun` to `cyclicRun`: for every `ω`,
`init`, `tieRule`, and `repeatRule`, there exist schedules `tieSched` and `repSched` such that
`(storedCyclicRun ... ω t).tbl = cyclicRun ... tieSched repSched ω t` for all `t : ℕ`. -/
theorem storedCyclicRun_eq_cyclicRun (rule : UpdateRule) (M : Option ℕ) (b : ℝ)
    (init : CyclicState → Bool)
    (tieRule : List (List (CyclicState × Bool × ℝ)) → EpisodeTable → CyclicState → Bool)
    (repeatRule : Option (List (List (CyclicState × Bool × ℝ)) → EpisodeTable →
      List (CyclicState × Bool) → CyclicState → Bool))
    (ω : CyclicCoinSpace) :
    ∃ (tieSched : ℕ → CyclicState → Bool) (repSched : ℕ → Option (CyclicState → ℕ → Bool)),
      ∀ t : ℕ,
        (storedCyclicRun rule M b init tieRule repeatRule ω t).tbl =
          cyclicRun rule M b init tieSched repSched ω t := by
  let S : ℕ → McUcbState := storedCyclicRun rule M b init tieRule repeatRule ω
  have hinv : ∀ t, PolicyInv b init (S t) := by
    intro t
    induction t with
    | zero =>
      intro st
      refine ⟨fun _ => ⟨rfl, rfl⟩, fun h => by simp [S, storedCyclicRun, McUcbState.init, EpisodeTable.init] at h,
        fun h => by simp [S, storedCyclicRun, McUcbState.init, EpisodeTable.init] at h⟩
    | succ t ih =>
      exact PolicyInv_step rule M b init tieRule repeatRule (S t) (ω.1 t) ω.2.1 ω.2.2.1 (ω.2.2.2 t) ih
  let tieSched : ℕ → CyclicState → Bool := fun t => (S t).pol
  let repSched : ℕ → Option (CyclicState → ℕ → Bool) := fun t =>
    let repOpt := repeatRule.map (fun f => f (S t).hist (S t).tbl)
    let tr := generateStoredTraceAux (S t).pol repOpt (S t).tbl (ω.1 t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)
      (episodeBudget M (ω.2.2.2 t)) [] .s 0
    repOpt.map (fun _ (_ : CyclicState) ws => (extractWActs tr).getD ws false)
  refine ⟨tieSched, repSched, fun t => ?_⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    change (runStoredEpisode rule M b tieRule repeatRule (S t) (ω.1 t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).tbl =
      (runCyclicEpisode rule M b init (tieSched t) (repSched t)
        (cyclicRun rule M b init tieSched repSched ω t) (ω.1 t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)).2
    rw [← ih]
    unfold runStoredEpisode runCyclicEpisode
    dsimp only [tieSched, repSched]
    have htr := generateStoredTraceAux_eq_generateTraceAux b init (S t) (hinv t)
      (repeatRule.map (fun f => f (S t).hist (S t).tbl)) (ω.1 t) ω.2.1 ω.2.2.1 (ω.2.2.2 t)
      (episodeBudget M (ω.2.2.2 t)) [] [] .s (fun _ h => by simp at h) (fun _ h => by simp at h)
    dsimp only at htr
    rw [← htr]

/-- Main Theorem (sampling): almost surely under `cyclicCoinMeasure`, simultaneously for EVERY
initialization `init`, EVERY history-dependent nonanticipating tie-breaking rule `tieRule`, and
EVERY optional per-occurrence repeat-pair override `repeatRule`, every state-action pair `(st, a)`
of the 10-state cyclic MDP is sampled infinitely often along `storedCyclicRun`. -/
theorem storedCyclicRun_all_pairs_diverge (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ ω ∂cyclicCoinMeasure,
      ∀ (init : CyclicState → Bool)
        (tieRule : List (List (CyclicState × Bool × ℝ)) → EpisodeTable → CyclicState → Bool)
        (repeatRule : Option (List (List (CyclicState × Bool × ℝ)) → EpisodeTable →
          List (CyclicState × Bool) → CyclicState → Bool)),
      ∀ (st : CyclicState) (a : Bool),
        Tendsto (fun t => (storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.N st a)
          atTop atTop := by
  have hcoin1_io : ∀ᵐ ω ∂cyclicCoinMeasure, ∀ N, ∃ k ≥ N, ω.2.1 k = true := by
    have h : ∀ᵐ ω ∂cyclicCoinMeasure,
        (∀ N : ℕ, ∃ n ≥ N, ω.2.1 n = false) ∧ (∀ N : ℕ, ∃ n ≥ N, ω.2.1 n = true) :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae
        fairCoinSeq_ae_infinitely_often
    filter_upwards [h] with ω hω; exact hω.2
  have hcoin2_io : ∀ᵐ ω ∂cyclicCoinMeasure, ∀ N, ∃ k ≥ N, ω.2.2.1 k = true := by
    have h : ∀ᵐ ω ∂cyclicCoinMeasure,
        (∀ N : ℕ, ∃ n ≥ N, ω.2.2.1 n = false) ∧ (∀ N : ℕ, ∃ n ≥ N, ω.2.2.1 n = true) :=
      (Measure.quasiMeasurePreserving_fst.comp
        (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)).ae
        fairCoinSeq_ae_infinitely_often
    filter_upwards [h] with ω hω; exact hω.2
  filter_upwards [cyclicCoinMeasure_ae_good_event, hcoin1_io, hcoin2_io] with
    ω ⟨⟨hinf1, hinf2⟩, _, _, _⟩ hgc1_io hgc2_io init tieRule repeatRule st a
  rcases storedCyclicRun_eq_cyclicRun rule M b init tieRule repeatRule ω with ⟨tieSched, repSched, heq⟩
  simpa only [heq] using
    cyclicRun_pathwise_all_pairs_diverge rule hM hb init tieSched repSched ω hinf1 hinf2 hgc1_io hgc2_io st a

/-- Main Theorem (general `b > 0`): almost surely under `cyclicCoinMeasure`, simultaneously for
EVERY initialization `init`, EVERY history-dependent nonanticipating tie-breaking rule `tieRule`,
and EVERY optional per-occurrence repeat-pair override `repeatRule`, assuming `GelfondSchneider`,
at least one branch `i ∈ {1, 2}` has an optimal action `a` at `x_i` with
`Q*(x_i, a) = 1 + 3 d_i / 2 ≥ 5 / 2`, permanent empirical mean `1` after every sample, and
asymptotic count `N_t(x_i, a) / ((b / (3 d_i / 2))^2 * log (Ntot_t(x_i))) → 1`. -/
theorem storedCyclicRun_ae_nonconvergence (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ ω ∂cyclicCoinMeasure,
      ∀ (init : CyclicState → Bool)
        (tieRule : List (List (CyclicState × Bool × ℝ)) → EpisodeTable → CyclicState → Bool)
        (repeatRule : Option (List (List (CyclicState × Bool × ℝ)) → EpisodeTable →
          List (CyclicState × Bool) → CyclicState → Bool)),
      GelfondSchneider →
      (∃ a : Bool,
        cyclicQStar .x1 a = 1 + (3 / 2 : ℝ) * branchScale false ∧
        (5 / 2 : ℝ) ≤ cyclicQStar .x1 a ∧
        (∀ t : ℕ, 0 < (storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.N .x1 a →
          (storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.mean .x1 a = 1) ∧
        Tendsto
          (fun t => ((storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.N .x1 a : ℝ) /
            ((b / ((3 / 2 : ℝ) * branchScale false)) ^ 2 *
              Real.log ((storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.Ntot .x1 : ℝ)))
          atTop (nhds 1)) ∨
      (∃ a : Bool,
        cyclicQStar .x2 a = 1 + (3 / 2 : ℝ) * branchScale true ∧
        (5 / 2 : ℝ) ≤ cyclicQStar .x2 a ∧
        (∀ t : ℕ, 0 < (storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.N .x2 a →
          (storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.mean .x2 a = 1) ∧
        Tendsto
          (fun t => ((storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.N .x2 a : ℝ) /
            ((b / ((3 / 2 : ℝ) * branchScale true)) ^ 2 *
              Real.log ((storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.Ntot .x2 : ℝ)))
          atTop (nhds 1)) := by
  filter_upwards [cyclicCoinMeasure_ae_good_event] with
    ω ⟨⟨hinf1, hinf2⟩, hslln1, hslln2, _⟩ init tieRule repeatRule hGS
  rcases storedCyclicRun_eq_cyclicRun rule M b init tieRule repeatRule ω with ⟨tieSched, repSched, heq⟩
  simpa only [heq] using
    cyclicRun_pathwise_nonconvergence rule hM hb init tieSched repSched ω hinf1 hinf2 hslln1 hslln2 hGS

/-- Main Theorem (algebraic `b > 0`): almost surely under `cyclicCoinMeasure`, simultaneously for
EVERY initialization `init`, EVERY history-dependent nonanticipating tie-breaking rule `tieRule`,
and EVERY optional per-occurrence repeat-pair override `repeatRule`, assuming `HermiteLindemann`,
BOTH branches fail to converge. -/
theorem storedCyclicRun_ae_nonconvergence_algebraic (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) {b : ℝ} (hb : 0 < b) (hbalg : IsAlgebraic ℚ b) :
    ∀ᵐ ω ∂cyclicCoinMeasure,
      ∀ (init : CyclicState → Bool)
        (tieRule : List (List (CyclicState × Bool × ℝ)) → EpisodeTable → CyclicState → Bool)
        (repeatRule : Option (List (List (CyclicState × Bool × ℝ)) → EpisodeTable →
          List (CyclicState × Bool) → CyclicState → Bool)),
      HermiteLindemann →
      (∃ a : Bool,
        cyclicQStar .x1 a = 1 + (3 / 2 : ℝ) * branchScale false ∧
        (5 / 2 : ℝ) ≤ cyclicQStar .x1 a ∧
        (∀ t : ℕ, 0 < (storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.N .x1 a →
          (storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.mean .x1 a = 1) ∧
        Tendsto
          (fun t => ((storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.N .x1 a : ℝ) /
            ((b / ((3 / 2 : ℝ) * branchScale false)) ^ 2 *
              Real.log ((storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.Ntot .x1 : ℝ)))
          atTop (nhds 1)) ∧
      (∃ a : Bool,
        cyclicQStar .x2 a = 1 + (3 / 2 : ℝ) * branchScale true ∧
        (5 / 2 : ℝ) ≤ cyclicQStar .x2 a ∧
        (∀ t : ℕ, 0 < (storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.N .x2 a →
          (storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.mean .x2 a = 1) ∧
        Tendsto
          (fun t => ((storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.N .x2 a : ℝ) /
            ((b / ((3 / 2 : ℝ) * branchScale true)) ^ 2 *
              Real.log ((storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.Ntot .x2 : ℝ)))
          atTop (nhds 1)) := by
  filter_upwards [cyclicCoinMeasure_ae_good_event] with
    ω ⟨⟨hinf1, hinf2⟩, hslln1, hslln2, _⟩ init tieRule repeatRule hHL
  rcases storedCyclicRun_eq_cyclicRun rule M b init tieRule repeatRule ω with ⟨tieSched, repSched, heq⟩
  simpa only [heq] using
    cyclicRun_pathwise_algebraic rule hM hb hbalg init tieSched repSched ω hinf1 hinf2 hslln1 hslln2 hHL

end McUcbCounterexample
