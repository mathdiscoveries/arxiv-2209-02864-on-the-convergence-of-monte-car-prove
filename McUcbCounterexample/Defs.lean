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
public import Mathlib.MeasureTheory.Measure.Dirac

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

/- `cyclicTrans` and `fairCoin` belong in this file, in this order: Lean names the hidden
`Nat.AtLeastTwo` proof of the numeral `2` after its first use in a file, so keeping them beside
`branchScale` makes their terms the same as in `Challenge.lean`. -/

/-- Explicit next-state transition kernel `P(s, a, s')` for the 10-state cyclic MDP,
where `none` represents the terminal state `∂` and `some s'` a nonterminal state. -/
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

/-- Fair Bernoulli(`1/2`) probability measure on `Bool`. -/
noncomputable def fairCoin : MeasureTheory.Measure Bool :=
  (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac true +
    (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac false

/-- Expected return `V^π(st)` of a stationary deterministic policy `π : CyclicState → Bool`
in the 10-state cyclic MDP. -/
noncomputable def cyclicPolicyVal (π : CyclicState → Bool) : CyclicState → ℝ
  | .w => 0
  | .h1 => branchScale false
  | .h2 => branchScale true
  | .y1 => if π .y1 then 0 else (3 / 2 : ℝ) * branchScale false
  | .y2 => if π .y2 then 0 else (3 / 2 : ℝ) * branchScale true
  | .z1 => 1 + (if π .y1 then 0 else (3 / 2 : ℝ) * branchScale false)
  | .z2 => 1 + (if π .y2 then 0 else (3 / 2 : ℝ) * branchScale true)
  | .x1 => 1 + (if π .y1 then 0 else (3 / 2 : ℝ) * branchScale false)
  | .x2 => 1 + (if π .y2 then 0 else (3 / 2 : ℝ) * branchScale true)
  | .s => ((1 + (if π .y1 then 0 else (3 / 2 : ℝ) * branchScale false)) +
           (1 + (if π .y2 then 0 else (3 / 2 : ℝ) * branchScale true))) / 2

end McUcbCounterexample
