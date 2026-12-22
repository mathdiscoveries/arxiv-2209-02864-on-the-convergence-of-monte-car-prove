/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.ProductMeasure

set_option autoImplicit false

@[expose] public section

namespace McUcbCounterexample

/-- UCB exploration bonus `b * √(log n / k)` for total count `n` and action count `k`. -/
noncomputable def ucbBonus (b : ℝ) (n k : ℕ) : ℝ :=
  b * Real.sqrt (Real.log (n : ℝ) / (k : ℝ))

/-- UCB index `q + b * √(log n / k)`. -/
noncomputable def ucbScore (b q : ℝ) (n k : ℕ) : ℝ :=
  q + ucbBonus b n k

/-- A two-action UCB trace visited once per round `t : ℕ`.
Rounds `0` and `1` try both actions (`act 0 ≠ act 1`, untried-action priority);
every round `t ≥ 2` selects a maximizer of `ucbScore` with arbitrary tie-breaking. -/
structure TwoActionUcbTrace (b : ℝ) where
  /-- Action chosen at round `t` (`false` = action 0, `true` = action 1). -/
  act : ℕ → Bool
  /-- Observed return at round `t`. -/
  ret : ℕ → ℝ
  /-- Untried-action priority: rounds 0 and 1 cover both actions. -/
  init_distinct : act 0 ≠ act 1
  /-- UCB maximization rule for `t ≥ 2` (arbitrary tie-breaking). -/
  ucb_rule : ∀ t : ℕ, 2 ≤ t →
    let count := fun a => ((Finset.range t).filter (fun j => act j = a)).card
    let sumRet := fun a => ∑ j ∈ (Finset.range t).filter (fun j => act j = a), ret j
    let mean := fun a => sumRet a / (count a : ℝ)
    ucbScore b (mean (!(act t))) t (count (!(act t))) ≤
      ucbScore b (mean (act t)) t (count (act t))

/-- Number of times action `a` was chosen before round `t`. -/
def TwoActionUcbTrace.count {b : ℝ} (tr : TwoActionUcbTrace b) (t : ℕ) (a : Bool) : ℕ :=
  ((Finset.range t).filter (fun j => tr.act j = a)).card

/-- Sum of returns for action `a` before round `t`. -/
noncomputable def TwoActionUcbTrace.sumRet {b : ℝ} (tr : TwoActionUcbTrace b) (t : ℕ)
    (a : Bool) : ℝ :=
  ∑ j ∈ (Finset.range t).filter (fun j => tr.act j = a), tr.ret j

/-- Empirical mean return for action `a` before round `t`. -/
noncomputable def TwoActionUcbTrace.mean {b : ℝ} (tr : TwoActionUcbTrace b) (t : ℕ)
    (a : Bool) : ℝ :=
  tr.sumRet t a / (tr.count t a : ℝ)

/-- Initial bijection `p : Bool → Bool` pairing `x.act t` with `y.act t` for `t ∈ {0, 1}`. -/
def initialPerm {b : ℝ} (x y : TwoActionUcbTrace b) (a : Bool) : Bool :=
  if a = x.act 0 then y.act 0 else y.act 1

/-- Absence of post-initialization score ties at a two-action UCB trace. -/
def NoPostInitTie {b : ℝ} (tr : TwoActionUcbTrace b) : Prop :=
  ∀ t : ℕ, 2 ≤ t →
    ucbScore b (tr.mean t false) t (tr.count t false) ≠
      ucbScore b (tr.mean t true) t (tr.count t true)

/-- Existence of a post-initialization score tie at `y_i` with reward scale `d` and
rational mean factor `q ∈ [1, 2]`. -/
def HasScoreTie (b d : ℝ) : Prop :=
  ∃ (m k : ℕ) (q : ℚ), 1 ≤ m ∧ 1 ≤ k ∧ (1 : ℚ) ≤ q ∧ q ≤ 2 ∧
    d * (q : ℝ) + ucbBonus b (m + k) m = ucbBonus b (m + k) k

/-- Real form of the classical Hermite–Lindemann theorem: `e^u` is transcendental for
every nonzero real algebraic `u`. -/
def HermiteLindemann : Prop :=
  ∀ u : ℝ, u ≠ 0 → IsAlgebraic ℚ u → ¬ IsAlgebraic ℚ (Real.exp u)

/-- Real form of the classical Gelfond–Schneider theorem: `A^v` is transcendental for
every real algebraic `A > 1` and real irrational algebraic `v`. -/
def GelfondSchneider : Prop :=
  ∀ A v : ℝ, 1 < A → IsAlgebraic ℚ A → IsAlgebraic ℚ v → (¬ ∃ q : ℚ, (q : ℝ) = v) →
    ¬ IsAlgebraic ℚ (A ^ v)

/-- The 10 nonterminal states of the cyclic non-OPFF MDP. -/
inductive CyclicState : Type
  | s | x1 | z1 | y1 | h1 | x2 | z2 | y2 | h2 | w
  deriving DecidableEq, Repr

/-- Reward scale `d_1 = 1`, `d_2 = 2^(1/3)`. -/
noncomputable def branchScale : Bool → ℝ
  | false => 1
  | true => (2 : ℝ) ^ ((1 : ℝ) / 3)

/-- Immediate reward `r(state, action)` in the 10-state cyclic MDP. -/
noncomputable def cyclicReward : CyclicState → Bool → ℝ
  | .s, _ => 0
  | .x1, false => 1
  | .x1, true => 0
  | .z1, _ => 1
  | .y1, false => branchScale false
  | .y1, true => 0
  | .h1, _ => branchScale false
  | .x2, false => 1
  | .x2, true => 0
  | .z2, _ => 1
  | .y2, false => branchScale true
  | .y2, true => 0
  | .h2, _ => branchScale true
  | .w, _ => 0

/-- Optimal state values `V*` for the 10-state cyclic MDP. -/
noncomputable def cyclicVStar : CyclicState → ℝ
  | .w => 0
  | .h1 => branchScale false
  | .h2 => branchScale true
  | .y1 => (3 / 2 : ℝ) * branchScale false
  | .y2 => (3 / 2 : ℝ) * branchScale true
  | .z1 => 1 + (3 / 2 : ℝ) * branchScale false
  | .z2 => 1 + (3 / 2 : ℝ) * branchScale true
  | .x1 => 1 + (3 / 2 : ℝ) * branchScale false
  | .x2 => 1 + (3 / 2 : ℝ) * branchScale true
  | .s => ((1 + (3 / 2 : ℝ) * branchScale false) + (1 + (3 / 2 : ℝ) * branchScale true)) / 2

/-- Optimal action values `Q*(state, action)` for the 10-state cyclic MDP. -/
noncomputable def cyclicQStar : CyclicState → Bool → ℝ
  | .s, _ => (cyclicVStar .x1 + cyclicVStar .x2) / 2
  | .x1, false => 1 + cyclicVStar .y1
  | .x1, true => 0 + cyclicVStar .z1
  | .z1, _ => 1 + cyclicVStar .y1
  | .y1, false => branchScale false + (cyclicVStar .h1 + cyclicVStar .w) / 2
  | .y1, true => 0 + cyclicVStar .w
  | .h1, _ => branchScale false + cyclicVStar .w
  | .x2, false => 1 + cyclicVStar .y2
  | .x2, true => 0 + cyclicVStar .z2
  | .z2, _ => 1 + cyclicVStar .y2
  | .y2, false => branchScale true + (cyclicVStar .h2 + cyclicVStar .w) / 2
  | .y2, true => 0 + cyclicVStar .w
  | .h2, _ => branchScale true + cyclicVStar .w
  | .w, _ => 0 + (cyclicVStar .w + 0) / 2

/-- Maximum expected episode length from each state under any policy (worst-case actions). -/
noncomputable def cyclicMaxExpLen : CyclicState → ℝ
  | .w => 2
  | .h1 => 3
  | .h2 => 3
  | .y1 => 7 / 2
  | .y2 => 7 / 2
  | .z1 => 9 / 2
  | .z2 => 9 / 2
  | .x1 => 11 / 2
  | .x2 => 11 / 2
  | .s => 13 / 2

/-- Explicit next-state transition kernel `P(s, a, s')` for the 10-state cyclic MDP. -/
noncomputable def cyclicTrans (st : CyclicState) (a : Bool) (next : Option CyclicState) : ℝ :=
  match st with
  | .s => if next = some .x1 ∨ next = some .x2 then 1 / 2 else 0
  | .x1 => if next = some (if a then .z1 else .y1) then 1 else 0
  | .x2 => if next = some (if a then .z2 else .y2) then 1 else 0
  | .z1 => if next = some .y1 then 1 else 0
  | .z2 => if next = some .y2 then 1 else 0
  | .y1 => if a then (if next = some .w then 1 else 0)
           else (if next = some .h1 ∨ next = some .w then 1 / 2 else 0)
  | .y2 => if a then (if next = some .w then 1 else 0)
           else (if next = some .h2 ∨ next = some .w then 1 / 2 else 0)
  | .h1 => if next = some .w then 1 else 0
  | .h2 => if next = some .w then 1 else 0
  | .w => if next = some .w ∨ next = none then 1 / 2 else 0

/-- Expected value of a state function `f : CyclicState → ℝ` under `cyclicTrans st a`. -/
noncomputable def cyclicExpected (f : CyclicState → ℝ) (st : CyclicState) (a : Bool) : ℝ :=
  cyclicTrans st a (some .s) * f .s + cyclicTrans st a (some .x1) * f .x1 +
  cyclicTrans st a (some .x2) * f .x2 + cyclicTrans st a (some .z1) * f .z1 +
  cyclicTrans st a (some .z2) * f .z2 + cyclicTrans st a (some .y1) * f .y1 +
  cyclicTrans st a (some .y2) * f .y2 + cyclicTrans st a (some .h1) * f .h1 +
  cyclicTrans st a (some .h2) * f .h2 + cyclicTrans st a (some .w) * f .w

/-- History-dependent randomized policy on the 10-state cyclic MDP. -/
structure HistRandPolicy where
  probFalse : List (CyclicState × Bool) → CyclicState → ℝ
  prob_nonneg : ∀ h st, 0 ≤ probFalse h st
  prob_le_one : ∀ h st, probFalse h st ≤ 1

/-- Finite-horizon (`k`-step) expected cumulative reward of `π`. -/
noncomputable def policyValFin (π : HistRandPolicy) :
    ℕ → List (CyclicState × Bool) → CyclicState → ℝ
  | 0, _, _ => 0
  | k + 1, h, st =>
    let p := π.probFalse h st
    p * (cyclicReward st false + cyclicExpected (policyValFin π k ((st, false) :: h)) st false) +
      (1 - p) * (cyclicReward st true + cyclicExpected (policyValFin π k ((st, true) :: h)) st true)

/-- Finite-horizon (`k`-step) expected episode duration of `π`. -/
noncomputable def policyLenFin (π : HistRandPolicy) :
    ℕ → List (CyclicState × Bool) → CyclicState → ℝ
  | 0, _, _ => 0
  | k + 1, h, st =>
    let p := π.probFalse h st
    1 + p * cyclicExpected (policyLenFin π k ((st, false) :: h)) st false +
      (1 - p) * cyclicExpected (policyLenFin π k ((st, true) :: h)) st true

/-- Uncapped expected cumulative reward `V^π(st) = sup_k V^π_k(st)`. -/
noncomputable def policyVal (π : HistRandPolicy) (st : CyclicState) : ℝ :=
  ⨆ k : ℕ, policyValFin π k [] st

/-- Uncapped expected episode duration `L^π(st) = sup_k L^π_k(st)`. -/
noncomputable def policyLen (π : HistRandPolicy) (st : CyclicState) : ℝ :=
  ⨆ k : ℕ, policyLenFin π k [] st

/-- Optimal stationary deterministic policy `π*` (always selects action `false`). -/
def optHistPolicy : HistRandPolicy where
  probFalse _ _ := 1
  prob_nonneg _ _ := zero_le_one
  prob_le_one _ _ := le_refl 1

/-- Exact probability under `π` that the episode survives strictly more than `k` actions (`T > k`). -/
noncomputable def policySurviveProb (π : HistRandPolicy) :
    ℕ → List (CyclicState × Bool) → CyclicState → ℝ
  | 0, _, _ => 1
  | k + 1, h, st =>
    let p := π.probFalse h st
    p * cyclicExpected (policySurviveProb π k ((st, false) :: h)) st false +
      (1 - p) * cyclicExpected (policySurviveProb π k ((st, true) :: h)) st true

/-- Exact probability under `π` of reaching state `w` within at most `k` actions. -/
noncomputable def policyReachWProb (π : HistRandPolicy) :
    ℕ → List (CyclicState × Bool) → CyclicState → ℝ
  | 0, _, st => if st = .w then 1 else 0
  | k + 1, h, st =>
    if st = .w then 1
    else
      let p := π.probFalse h st
      p * cyclicExpected (policyReachWProb π k ((st, false) :: h)) st false +
        (1 - p) * cyclicExpected (policyReachWProb π k ((st, true) :: h)) st true

/-- Exact probability under `π` of revisiting state `w` (taking a `w → w` transition) within at
most `k` actions. -/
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

/-- Fair Bernoulli(`1/2`) probability measure on `Bool`. -/
noncomputable def fairCoin : MeasureTheory.Measure Bool :=
  (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac true +
    (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac false

/-- Infinite product measure of i.i.d. fair coins on `ℕ → Bool`. -/
noncomputable def fairCoinSeq : MeasureTheory.Measure (ℕ → Bool) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ => fairCoin)

/-- Canonical product probability space for the 10-state cyclic MDP. -/
abbrev CyclicCoinSpace : Type :=
  (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool) × (ℕ → ℕ → Bool)

/-- Canonical product probability measure on `CyclicCoinSpace`. -/
noncomputable def cyclicCoinMeasure : MeasureTheory.Measure CyclicCoinSpace :=
  fairCoinSeq.prod (fairCoinSeq.prod (fairCoinSeq.prod
    (MeasureTheory.Measure.infinitePi (fun _ : ℕ => fairCoinSeq))))

/-- C1: Exact Bellman values, full history-dependent randomized policy optimality (including
the complete family choosing `0` at both `y_i` with all other choices arbitrary), expected
episode length `≤ 7` via tail-sum identity, exact `(1/2)^j` survival at `w`, unbounded episode
length (`P^π(T > k) ≥ (1/2)^k > 0`), almost-sure termination (`P^π(T > k) → 0`), probability-1
arrival at `w` within 5 steps, and exact probability-`1/2` revisit of `w` (non-OPFF). -/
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
        Filter.Tendsto (fun k : ℕ => policySurviveProb π k [] st) Filter.atTop (nhds 0) ∧
        (∀ k, policyReachWProb π (k + 5) [] st = 1) ∧
        (∀ k, policyRevisitWProb π (k + 6) [] st = 1 / 2))) := by
  sorry

/-- C1b (fresh-coin law): for preassigned i.i.d. fair coins, given any event `E` on the first `n`
exposed coins, the next unused coin `s n` is independent of the exposed prefix and takes each
value `v : Bool` with exact probability `1 / 2`. -/
theorem fairCoinSeq_next_indep_prefix (n : ℕ) (E : Set (Fin n → Bool)) (v : Bool) :
    fairCoinSeq ({s : ℕ → Bool | (fun i : Fin n => s i.1) ∈ E} ∩ {s : ℕ → Bool | s n = v}) =
      fairCoinSeq {s : ℕ → Bool | (fun i : Fin n => s i.1) ∈ E} * (1 / 2 : ENNReal) ∧
    fairCoinSeq {s : ℕ → Bool | s n = v} = (1 / 2 : ENNReal) := by
  sorry

/-- C2: Asymptotic count `k_n ~ (b / μ)^2 log n` of the zero-return action at any
two-action UCB state with arbitrary tie-breaking. -/
theorem zero_action_asymptotic_count {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ)
    (tr : TwoActionUcbTrace b)
    (hzero : ∀ t, tr.act t = true → tr.ret t = 0)
    (hmean : Filter.Tendsto (fun n => tr.mean n false) Filter.atTop (nhds μ))
    (hdiv0 : Filter.Tendsto (fun n => tr.count n false) Filter.atTop Filter.atTop)
    (hdiv1 : Filter.Tendsto (fun n => tr.count n true) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n => (tr.count n true : ℝ) / ((b / μ) ^ 2 * Real.log (n : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

/-- C3a: Pairing persistence by induction whenever `y` has no post-initialization score ties. -/
theorem pairing_persists_of_no_ties {b shift : ℝ} (x y : TwoActionUcbTrace b)
    (hshift : ∀ t, x.ret t = shift + y.ret t)
    (hnotie : NoPostInitTie y) :
    ∀ t : ℕ, initialPerm x y (x.act t) = y.act t := by
  sorry

/-- C3b: Under persistent pairing, the action paired with zero return at `y` has constant
empirical mean `shift` at `x` whenever `0 < x.count t a`. -/
theorem paired_zero_action_mean_const {b shift : ℝ} (x y : TwoActionUcbTrace b)
    (hshift : ∀ t, x.ret t = shift + y.ret t)
    (hy_zero : ∀ t, y.act t = true → y.ret t = 0)
    (hp : ∀ t, initialPerm x y (x.act t) = y.act t)
    (a : Bool) (ha : initialPerm x y a = true) :
    ∀ t : ℕ, 0 < x.count t a → x.mean t a = shift := by
  sorry

/-- C3 (combined): In a branch `(x, y)` with constant shift `shift`, when `y` has no
post-initialization ties, zero return on `true`, limiting good mean `μ > 0`, and diverging counts,
the initial bijection persists forever, the paired action `a` has constant empirical mean `shift`,
and `x.count n a / ((b / μ)^2 * log n) → 1`. -/
theorem pairing_persistence_of_no_ties_full {b shift μ : ℝ} (hb : 0 < b) (hμ : 0 < μ)
    (x y : TwoActionUcbTrace b)
    (hshift : ∀ t, x.ret t = shift + y.ret t)
    (hy_zero : ∀ t, y.act t = true → y.ret t = 0)
    (hnotie : NoPostInitTie y)
    (hmean : Filter.Tendsto (fun n => y.mean n false) Filter.atTop (nhds μ))
    (hdiv0 : Filter.Tendsto (fun n => y.count n false) Filter.atTop Filter.atTop)
    (hdiv1 : Filter.Tendsto (fun n => y.count n true) Filter.atTop Filter.atTop)
    (a : Bool) (ha : initialPerm x y a = true) :
    (∀ t : ℕ, initialPerm x y (x.act t) = y.act t) ∧
    (∀ t : ℕ, 0 < x.count t a → x.mean t a = shift) ∧
    Filter.Tendsto (fun n => (x.count n a : ℝ) / ((b / μ) ^ 2 * Real.log (n : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

/-- C4a: Under Hermite–Lindemann, algebraic `b / d` rules out all post-initialization ties. -/
theorem no_tie_of_algebraic_ratio {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (halg : IsAlgebraic ℚ (b / d)) : ¬ (HermiteLindemann ∧ HasScoreTie b d) := by
  sorry

/-- C4b: Under Gelfond–Schneider, no real `b > 0` admits post-initialization ties in both
branches (`d_1 = 1` and `d_2 = 2^(1/3)`). -/
theorem no_simultaneous_branch_ties {b : ℝ} (hb : 0 < b) :
    ¬ (GelfondSchneider ∧ HasScoreTie b (branchScale false) ∧ HasScoreTie b (branchScale true)) := by
  sorry

/-- C5a: Two-step deterministic classification, persistent branch. -/
theorem two_step_persistent_branch {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (x y : TwoActionUcbTrace b)
    (hret : ∀ t, x.ret t = y.ret t)
    (hy0 : ∀ t, y.act t = false → y.ret t = d)
    (hy1 : ∀ t, y.act t = true → y.ret t = 0)
    (hp : ∀ t, initialPerm x y (x.act t) = y.act t)
    (a : Bool) (ha : initialPerm x y a = true) :
    (∀ t, 0 < x.count t a → x.mean t a = 0) ∧
      Filter.Tendsto (fun n => (x.count n a : ℝ) / ((b / d) ^ 2 * Real.log (n : ℝ)))
        Filter.atTop (nhds 1) := by
  sorry

/-- C5b: Two-step deterministic classification, departure-recovery branch. -/
theorem two_step_departure_recovery {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (x y : TwoActionUcbTrace b)
    (hret : ∀ t, x.ret t = y.ret t)
    (hy0 : ∀ t, y.act t = false → y.ret t = d)
    (hy1 : ∀ t, y.act t = true → y.ret t = 0)
    (hdep : ∃ t, initialPerm x y (x.act t) ≠ y.act t) :
    (∀ a : Bool,
      Filter.Tendsto (fun n => x.mean n a) Filter.atTop (nhds d) ∧
        Filter.Tendsto (fun n => (x.count n a : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 / 2))) ∧
      (∀ t, 2 ≤ t → y.mean t false = d ∧ y.mean t true = 0) := by
  sorry

/-- C5c: Under Hermite–Lindemann, algebraic `b / d` rules out departure in the two-step setup. -/
theorem two_step_algebraic_persistent {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (halg : IsAlgebraic ℚ (b / d))
    (x y : TwoActionUcbTrace b)
    (hret : ∀ t, x.ret t = y.ret t)
    (hy0 : ∀ t, y.act t = false → y.ret t = d)
    (hy1 : ∀ t, y.act t = true → y.ret t = 0) :
    ¬ (HermiteLindemann ∧ ∃ t, initialPerm x y (x.act t) ≠ y.act t) := by
  sorry

/-- C5d: At `c = 1 / ((1 - 1 / √2) * √(log 3))` with `d = 1`, both persistent pairing and
departure occur among admissible two-step trace pairs. -/
theorem two_step_tie_both_outcomes :
    let c : ℝ := 1 / ((1 - 1 / Real.sqrt 2) * Real.sqrt (Real.log 3))
    (∃ x₁ y₁ : TwoActionUcbTrace c,
      (∀ t, x₁.ret t = y₁.ret t) ∧
      (∀ t, y₁.act t = false → y₁.ret t = 1) ∧
      (∀ t, y₁.act t = true → y₁.ret t = 0) ∧
      (∀ t, initialPerm x₁ y₁ (x₁.act t) = y₁.act t)) ∧
    (∃ x₂ y₂ : TwoActionUcbTrace c,
      (∀ t, x₂.ret t = y₂.ret t) ∧
      (∀ t, y₂.act t = false → y₂.ret t = 1) ∧
      (∀ t, y₂.act t = true → y₂.ret t = 0) ∧
      (∃ t, initialPerm x₂ y₂ (x₂.act t) ≠ y₂.act t)) := by
  sorry

/-- C5e (Section 6 — full average vs. incoming-transition subsequence at `b = d = 1`):
in the two-step deterministic OPFF example with `b = d = 1`, the full average over ALL downstream
visits at `y` equals `1 - k_n / n` for every `n > 0` and converges to `1`, whereas assuming
`HermiteLindemann` there is an earlier action `a` paired with `true` (`initialPerm x y a = true`)
whose count diverges (`x.count n a → ∞`), giving an infinite subsequence of visits preceded by
`x.act t = a` on which EVERY downstream return at `y` is `0` (and `x.mean t a = 0` forever). -/
theorem two_step_unit_full_average_vs_subsequence
    (x y : TwoActionUcbTrace 1)
    (hret : ∀ t, x.ret t = y.ret t)
    (hy0 : ∀ t, y.act t = false → y.ret t = 1)
    (hy1 : ∀ t, y.act t = true → y.ret t = 0) :
    (∀ n : ℕ, 0 < n →
      (∑ j ∈ Finset.range n, y.ret j) / (n : ℝ) = 1 - (y.count n true : ℝ) / (n : ℝ)) ∧
    Filter.Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, y.ret j) / (n : ℝ))
      Filter.atTop (nhds 1) ∧
    (HermiteLindemann →
      ∃ a : Bool,
        initialPerm x y a = true ∧
        Filter.Tendsto (fun n => x.count n a) Filter.atTop Filter.atTop ∧
        (∀ N : ℕ, ∃ t ≥ N, x.act t = a ∧ y.ret t = 0) ∧
        (∀ t : ℕ, x.act t = a → y.ret t = 0) ∧
        (∀ t : ℕ, 0 < x.count t a → x.mean t a = 0)) := by
  sorry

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

/-- Predicate identifying the 5 states of branch 1 (plus the shared cyclic tail `w`). -/
def isBranch1State : CyclicState → Prop
  | .x1 | .z1 | .y1 | .h1 | .w => True
  | _ => False

/-- Acyclic rank before `.w` in the 10-state cyclic MDP. -/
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

/-- State of an admissible stored-policy MC-UCB implementation: counts/returns `tbl`,
stored policy table `pol` (fixed during episode generation except on proposed repeated pairs,
retained on unvisited states), and history `hist` of prior episode traces. -/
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
when both actions have positive count, pick a maximizer of `ucbScore` with tie-breaker `tieChoice`. -/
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

/-- Single transition step under fixed stored policy `pol`, with optional nonanticipating
per-occurrence override `repeatChoice` when `(st, pol st)` is a proposed repeated pair. -/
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

/-- Generate an episode trace under fixed stored policy `pol`, tracking `visitedPairs` for
proposed-repeated-pair substitution. -/
noncomputable def generateStoredTraceAux (pol : CyclicState → Bool)
    (repeatChoice : Option (List (CyclicState × Bool) → CyclicState → Bool))
    (tbl : EpisodeTable) (brCoin : Bool) (goodCoin1 goodCoin2 wCoin : ℕ → Bool)
    (k : ℕ) : List (CyclicState × Bool) → CyclicState → ℕ → List (CyclicState × Bool × ℝ) :=
  Nat.rec (fun _ _ _ => [])
    (fun _ rec visitedPairs st wStep =>
      let res := nextStoredStep pol repeatChoice tbl brCoin goodCoin1 goodCoin2 wCoin visitedPairs st wStep
      Option.rec [res.1] (fun q => res.1 :: rec ((res.1.1, res.1.2.1) :: visitedPairs) q.1 q.2) res.2)
    k

/-- Execute one episode of an admissible stored-policy MC-UCB implementation: fixed stored policy
during generation (with optional nonanticipating per-occurrence repeat override), first-visit or
every-visit MC updates, and post-sweep policy updates on visited states only (retaining unvisited
policy entries) with nonanticipating history-dependent tie-breaking. -/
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

/-- C6 (Main Theorem — infinite sampling): almost surely under `cyclicCoinMeasure`,
simultaneously for every initialization `init`, every history-dependent nonanticipating tie rule
`tieRule`, and every optional per-occurrence repeat override `repeatRule`, every nonterminal
state-action pair `(st, a)` is sampled infinitely often. -/
theorem storedCyclicRun_all_pairs_diverge (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 5 ≤ m) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ ω ∂cyclicCoinMeasure,
      ∀ (init : CyclicState → Bool)
        (tieRule : List (List (CyclicState × Bool × ℝ)) → EpisodeTable → CyclicState → Bool)
        (repeatRule : Option (List (List (CyclicState × Bool × ℝ)) → EpisodeTable →
          List (CyclicState × Bool) → CyclicState → Bool)),
      ∀ (st : CyclicState) (a : Bool),
        Filter.Tendsto (fun t => (storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.N st a)
          Filter.atTop Filter.atTop := by
  sorry

/-- C7 (Main Theorem — general `b > 0`): almost surely under `cyclicCoinMeasure`, simultaneously
for every initialization, every history-dependent nonanticipating tie rule, and every optional
per-occurrence repeat override, assuming `GelfondSchneider`, at least one branch `i ∈ {1, 2}` has
an optimal action `a` at `x_i` with `Q*(x_i, a) = 1 + 3 d_i / 2 ≥ 5 / 2`, permanent estimate `1`
after every sample, and asymptotic count `N_t(x_i, a) / ((b / (3 d_i / 2))^2 * log Ntot_t(x_i)) → 1`. -/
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
        Filter.Tendsto
          (fun t => ((storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.N .x1 a : ℝ) /
            ((b / ((3 / 2 : ℝ) * branchScale false)) ^ 2 *
              Real.log ((storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.Ntot .x1 : ℝ)))
          Filter.atTop (nhds 1)) ∨
      (∃ a : Bool,
        cyclicQStar .x2 a = 1 + (3 / 2 : ℝ) * branchScale true ∧
        (5 / 2 : ℝ) ≤ cyclicQStar .x2 a ∧
        (∀ t : ℕ, 0 < (storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.N .x2 a →
          (storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.mean .x2 a = 1) ∧
        Filter.Tendsto
          (fun t => ((storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.N .x2 a : ℝ) /
            ((b / ((3 / 2 : ℝ) * branchScale true)) ^ 2 *
              Real.log ((storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.Ntot .x2 : ℝ)))
          Filter.atTop (nhds 1)) := by
  sorry

/-- C8 (Main Theorem — algebraic `b > 0`): almost surely under `cyclicCoinMeasure`, simultaneously
for every initialization, every history-dependent nonanticipating tie rule, and every optional
per-occurrence repeat override, assuming `HermiteLindemann`, BOTH branches fail to converge. -/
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
        Filter.Tendsto
          (fun t => ((storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.N .x1 a : ℝ) /
            ((b / ((3 / 2 : ℝ) * branchScale false)) ^ 2 *
              Real.log ((storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.Ntot .x1 : ℝ)))
          Filter.atTop (nhds 1)) ∧
      (∃ a : Bool,
        cyclicQStar .x2 a = 1 + (3 / 2 : ℝ) * branchScale true ∧
        (5 / 2 : ℝ) ≤ cyclicQStar .x2 a ∧
        (∀ t : ℕ, 0 < (storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.N .x2 a →
          (storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.mean .x2 a = 1) ∧
        Filter.Tendsto
          (fun t => ((storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.N .x2 a : ℝ) /
            ((b / ((3 / 2 : ℝ) * branchScale true)) ^ 2 *
              Real.log ((storedCyclicRun rule M b init tieRule repeatRule ω t).tbl.Ntot .x2 : ℝ)))
          Filter.atTop (nhds 1)) := by
  sorry

/-- Coin space for the single-branch cyclic MDP starting at `x₁`. -/
abbrev SingleBranchCoinSpace : Type :=
  (ℕ → Bool) × (ℕ → ℕ → Bool)

/-- Product probability measure on `SingleBranchCoinSpace`. -/
noncomputable def singleBranchCoinMeasure : MeasureTheory.Measure SingleBranchCoinSpace :=
  fairCoinSeq.prod (MeasureTheory.Measure.infinitePi (fun _ : ℕ => fairCoinSeq))

/-- Execute one episode of an admissible stored-policy MC-UCB run starting directly at `x₁`. -/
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

/-- C10 (Direct-start single-branch variant): for every algebraic `b > 0`, starting directly at `x₁` (omitting branch 2 and
`s`), almost surely under `singleBranchCoinMeasure`, simultaneously for every admissible
stored-policy implementation with uncapped episodes or cap `M ≥ 4`: all 10 reachable pairs
diverge, omitted states are never visited, and assuming `HermiteLindemann`,
`x₁` has an optimal action with `Q* = 5 / 2`, permanent estimate `1`, and logarithmic count. -/
theorem storedSingleBranchRun_ae_full (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 4 ≤ m) {b : ℝ} (hb : 0 < b) (hbalg : IsAlgebraic ℚ b) :
    ∀ᵐ ω ∂singleBranchCoinMeasure,
      ∀ (init : CyclicState → Bool)
        (tieRule : List (List (CyclicState × Bool × ℝ)) → EpisodeTable → CyclicState → Bool)
        (repeatRule : Option (List (List (CyclicState × Bool × ℝ)) → EpisodeTable →
          List (CyclicState × Bool) → CyclicState → Bool)),
      (∀ st : CyclicState, isBranch1State st → ∀ a : Bool,
        Filter.Tendsto (fun t => (storedSingleBranchRun rule M b init tieRule repeatRule ω t).tbl.N st a)
          Filter.atTop Filter.atTop) ∧
      (∀ st : CyclicState, ¬ isBranch1State st → ∀ t a,
        (storedSingleBranchRun rule M b init tieRule repeatRule ω t).tbl.N st a = 0) ∧
      (HermiteLindemann →
        ∃ a : Bool,
          cyclicQStar .x1 a = (5 / 2 : ℝ) ∧
          (∀ t : ℕ, 0 < (storedSingleBranchRun rule M b init tieRule repeatRule ω t).tbl.N .x1 a →
            (storedSingleBranchRun rule M b init tieRule repeatRule ω t).tbl.mean .x1 a = 1) ∧
          Filter.Tendsto
            (fun t => ((storedSingleBranchRun rule M b init tieRule repeatRule ω t).tbl.N .x1 a : ℝ) /
              ((b / (3 / 2 : ℝ)) ^ 2 *
                Real.log ((storedSingleBranchRun rule M b init tieRule repeatRule ω t).tbl.Ntot .x1 : ℝ)))
            Filter.atTop (nhds 1)) := by
  sorry

/-- Transition kernel for the bounded-length OPFF variant: deterministic termination at `w`. -/
noncomputable def certainExitTrans (st : CyclicState) (a : Bool) (next : Option CyclicState) : ℝ :=
  match st with
  | .w => if next = none then 1 else 0
  | _ => cyclicTrans st a next

/-- Expected value of `f` under `certainExitTrans st a`. -/
noncomputable def certainExitExpected (f : CyclicState → ℝ) (st : CyclicState) (a : Bool) : ℝ :=
  certainExitTrans st a (some .s) * f .s + certainExitTrans st a (some .x1) * f .x1 +
  certainExitTrans st a (some .x2) * f .x2 + certainExitTrans st a (some .z1) * f .z1 +
  certainExitTrans st a (some .z2) * f .z2 + certainExitTrans st a (some .y1) * f .y1 +
  certainExitTrans st a (some .y2) * f .y2 + certainExitTrans st a (some .h1) * f .h1 +
  certainExitTrans st a (some .h2) * f .h2 + certainExitTrans st a (some .w) * f .w

/-- Finite-horizon expected cumulative reward of `π` in the certain-exit MDP. -/
noncomputable def certainExitPolicyValFin (π : HistRandPolicy) (k : ℕ) :
    List (CyclicState × Bool) → CyclicState → ℝ :=
  Nat.rec (fun _ _ => 0)
    (fun _ rec h st =>
      let p := π.probFalse h st
      p * (cyclicReward st false + certainExitExpected (rec ((st, false) :: h)) st false) +
        (1 - p) * (cyclicReward st true + certainExitExpected (rec ((st, true) :: h)) st true))
    k

/-- Finite-horizon expected episode duration of `π` in the certain-exit MDP. -/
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

/-- C9a (Certain-exit OPFF MDP properties): valid transition kernel, strict acyclicity (OPFF,
zero state revisits), exact preservation of `cyclicVStar`/`cyclicQStar` over all `HistRandPolicy`,
and bounded episode length `≤ 6`. -/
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
  sorry

/-- Coin space for the certain-exit 10-state MDP. -/
abbrev CertainExitCoinSpace : Type :=
  (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)

/-- Product probability measure on `CertainExitCoinSpace`. -/
noncomputable def certainExitCoinMeasure : MeasureTheory.Measure CertainExitCoinSpace :=
  fairCoinSeq.prod (fairCoinSeq.prod fairCoinSeq)

/-- Admissible stored-policy MC-UCB run on the bounded-length OPFF certain-exit 10-state MDP. -/
noncomputable def storedCertainExitRun (rule : UpdateRule) (M : Option ℕ) (b : ℝ)
    (init : CyclicState → Bool)
    (tieRule : List (List (CyclicState × Bool × ℝ)) → EpisodeTable → CyclicState → Bool)
    (repeatRule : Option (List (List (CyclicState × Bool × ℝ)) → EpisodeTable →
      List (CyclicState × Bool) → CyclicState → Bool))
    (ω : CertainExitCoinSpace) : ℕ → McUcbState :=
  storedCyclicRun rule M b init tieRule repeatRule (ω.1, ω.2.1, ω.2.2, fun _ _ => true)

/-- C9b (Certain-exit OPFF variant training): almost surely under `certainExitCoinMeasure`,
simultaneously for every admissible stored-policy implementation (uncapped or cap `M ≥ 6`):
all 20 pairs diverge; assuming `GelfondSchneider`, at least one branch fails; and for algebraic
`b` assuming `HermiteLindemann`, BOTH branches fail. -/
theorem storedCertainExitRun_ae_full (rule : UpdateRule) {M : Option ℕ}
    (hM : ∀ m, M = some m → 6 ≤ m) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ ω ∂certainExitCoinMeasure,
      ∀ (init : CyclicState → Bool)
        (tieRule : List (List (CyclicState × Bool × ℝ)) → EpisodeTable → CyclicState → Bool)
        (repeatRule : Option (List (List (CyclicState × Bool × ℝ)) → EpisodeTable →
          List (CyclicState × Bool) → CyclicState → Bool)),
      (∀ (st : CyclicState) (a : Bool),
        Filter.Tendsto (fun t => (storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.N st a)
          Filter.atTop Filter.atTop) ∧
      (GelfondSchneider →
        (∃ a : Bool,
          cyclicQStar .x1 a = 1 + (3 / 2 : ℝ) * branchScale false ∧
          (5 / 2 : ℝ) ≤ cyclicQStar .x1 a ∧
          (∀ t : ℕ, 0 < (storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.N .x1 a →
            (storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.mean .x1 a = 1) ∧
          Filter.Tendsto
            (fun t => ((storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.N .x1 a : ℝ) /
              ((b / ((3 / 2 : ℝ) * branchScale false)) ^ 2 *
                Real.log ((storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.Ntot .x1 : ℝ)))
            Filter.atTop (nhds 1)) ∨
        (∃ a : Bool,
          cyclicQStar .x2 a = 1 + (3 / 2 : ℝ) * branchScale true ∧
          (5 / 2 : ℝ) ≤ cyclicQStar .x2 a ∧
          (∀ t : ℕ, 0 < (storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.N .x2 a →
            (storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.mean .x2 a = 1) ∧
          Filter.Tendsto
            (fun t => ((storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.N .x2 a : ℝ) /
              ((b / ((3 / 2 : ℝ) * branchScale true)) ^ 2 *
                Real.log ((storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.Ntot .x2 : ℝ)))
            Filter.atTop (nhds 1))) ∧
      (IsAlgebraic ℚ b → HermiteLindemann →
        (∃ a : Bool,
          cyclicQStar .x1 a = 1 + (3 / 2 : ℝ) * branchScale false ∧
          (5 / 2 : ℝ) ≤ cyclicQStar .x1 a ∧
          (∀ t : ℕ, 0 < (storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.N .x1 a →
            (storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.mean .x1 a = 1) ∧
          Filter.Tendsto
            (fun t => ((storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.N .x1 a : ℝ) /
              ((b / ((3 / 2 : ℝ) * branchScale false)) ^ 2 *
                Real.log ((storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.Ntot .x1 : ℝ)))
            Filter.atTop (nhds 1)) ∧
        (∃ a : Bool,
          cyclicQStar .x2 a = 1 + (3 / 2 : ℝ) * branchScale true ∧
          (5 / 2 : ℝ) ≤ cyclicQStar .x2 a ∧
          (∀ t : ℕ, 0 < (storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.N .x2 a →
            (storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.mean .x2 a = 1) ∧
          Filter.Tendsto
            (fun t => ((storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.N .x2 a : ℝ) /
              ((b / ((3 / 2 : ℝ) * branchScale true)) ^ 2 *
                Real.log ((storedCertainExitRun rule M b init tieRule repeatRule ω t).tbl.Ntot .x2 : ℝ)))
            Filter.atTop (nhds 1))) := by
  sorry

end McUcbCounterexample
