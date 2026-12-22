/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import McUcbCounterexample.Defs

set_option autoImplicit false

@[expose] public section

namespace McUcbCounterexample

lemma branchScale_false : branchScale false = 1 := rfl

lemma branchScale_true_ge_one : (1 : ℝ) ≤ branchScale true := by
  unfold branchScale
  exact Real.one_le_rpow (by norm_num) (by norm_num)

/-- C1: Bellman optimality equations, `Q*(x_i, a) = 1 + 3 d_i / 2 ≥ 5 / 2`, and
expected episode length `≤ 7` for the 10-state cyclic non-OPFF MDP. -/
theorem cyclic_mdp_bellman_and_properness :
    (∀ st : CyclicState, cyclicVStar st = max (cyclicQStar st false) (cyclicQStar st true)) ∧
    (∀ a : Bool, cyclicQStar .x1 a = 1 + (3 / 2 : ℝ) * branchScale false) ∧
    (∀ a : Bool, cyclicQStar .x2 a = 1 + (3 / 2 : ℝ) * branchScale true) ∧
    (∀ a : Bool, (5 / 2 : ℝ) ≤ cyclicQStar .x1 a ∧ (5 / 2 : ℝ) ≤ cyclicQStar .x2 a) ∧
    (∀ st : CyclicState, cyclicMaxExpLen st ≤ 7) := by
  have h1 : (0 : ℝ) ≤ branchScale false := by unfold branchScale; norm_num
  have h2 : (1 : ℝ) ≤ branchScale true := branchScale_true_ge_one
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro st
    cases st <;> simp only [cyclicVStar, cyclicQStar, max_self] <;>
      first | (ring_nf; symm; apply max_eq_left; linarith) | ring
  · intro a; cases a <;> simp [cyclicQStar, cyclicVStar]
  · intro a; cases a <;> simp [cyclicQStar, cyclicVStar]
  · intro a
    cases a <;> simp [cyclicQStar, cyclicVStar, branchScale_false] <;> constructor <;> linarith
  · intro st; cases st <;> simp [cyclicMaxExpLen] <;> norm_num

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

lemma cyclicTrans_nonneg (st : CyclicState) (a : Bool) (next : Option CyclicState) :
    0 ≤ cyclicTrans st a next := by
  cases st <;> cases a <;> cases next with
  | none => simp [cyclicTrans]
  | some s' => cases s' <;> simp [cyclicTrans]

lemma cyclicTrans_sum_one (st : CyclicState) (a : Bool) :
    cyclicTrans st a none +
      (cyclicTrans st a (some .s) + cyclicTrans st a (some .x1) + cyclicTrans st a (some .x2) +
       cyclicTrans st a (some .z1) + cyclicTrans st a (some .z2) + cyclicTrans st a (some .y1) +
       cyclicTrans st a (some .y2) + cyclicTrans st a (some .h1) + cyclicTrans st a (some .h2) +
       cyclicTrans st a (some .w)) = 1 := by
  cases st <;> cases a <;> simp [cyclicTrans] <;> norm_num

/-- Expected value of a state function `f : CyclicState → ℝ` under `cyclicTrans st a`
(with terminal state `none` having value `0`). -/
noncomputable def cyclicExpected (f : CyclicState → ℝ) (st : CyclicState) (a : Bool) : ℝ :=
  cyclicTrans st a (some .s) * f .s + cyclicTrans st a (some .x1) * f .x1 +
  cyclicTrans st a (some .x2) * f .x2 + cyclicTrans st a (some .z1) * f .z1 +
  cyclicTrans st a (some .z2) * f .z2 + cyclicTrans st a (some .y1) * f .y1 +
  cyclicTrans st a (some .y2) * f .y2 + cyclicTrans st a (some .h1) * f .h1 +
  cyclicTrans st a (some .h2) * f .h2 + cyclicTrans st a (some .w) * f .w

/-- Exact Bellman action-value derivation from `cyclicReward` and `cyclicTrans`:
`Q*(s, a) = r(s, a) + E_{s' ~ P(s, a)}[V*(s')]` for every state `s` and action `a`. -/
theorem cyclicQStar_eq_bellman (st : CyclicState) (a : Bool) :
    cyclicQStar st a = cyclicReward st a + cyclicExpected cyclicVStar st a := by
  cases st <;> cases a <;> simp [cyclicQStar, cyclicReward, cyclicExpected, cyclicTrans, cyclicVStar] <;> ring

/-- Exact expected-length Bellman inequality from `cyclicTrans`: for every state `s` and
action `a`, `1 + E_{s' ~ P(s, a)}[L(s')] ≤ L(s)` (with equality `1 + (1/2) * 2 = 2` at `w`),
and `L(s) ≤ 7` for all `s`. -/
theorem cyclicMaxExpLen_bellman (st : CyclicState) (a : Bool) :
    1 + cyclicExpected cyclicMaxExpLen st a ≤ cyclicMaxExpLen st := by
  cases st <;> cases a <;> simp [cyclicExpected, cyclicTrans, cyclicMaxExpLen] <;> norm_num

/-- Non-OPFF and unbounded-length properties at `w`: for every action `a`, the transition at `w`
revisits `w` with probability `1/2` and terminates with probability `1/2`, so the `j`-step
survival probability `(1/2)^j` is strictly positive for all `j` (unbounded support) and
converges to `0` as `j → ∞` (almost-sure termination). -/
theorem cyclic_w_revisit_and_survival (a : Bool) :
    cyclicTrans .w a (some .w) = 1 / 2 ∧
    cyclicTrans .w a none = 1 / 2 ∧
    (∀ j : ℕ, 0 < ((1 / 2 : ℝ) ^ j)) ∧
    Filter.Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) Filter.atTop (nhds 0) := by
  refine ⟨by cases a <;> rfl, by cases a <;> rfl, fun j => by positivity, ?_⟩
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Exact policy-evaluation Bellman equation for every stationary deterministic policy `π`:
`V^π(st) = r(st, π(st)) + E_{s' ~ P(st, π(st))}[V^π(s')]`. -/
theorem cyclicPolicyVal_bellman (π : CyclicState → Bool) (st : CyclicState) :
    cyclicPolicyVal π st =
      cyclicReward st (π st) + cyclicExpected (cyclicPolicyVal π) st (π st) := by
  cases st with
  | s => cases h : π .s <;> simp [cyclicPolicyVal, cyclicReward, cyclicExpected, cyclicTrans] <;> ring
  | x1 => cases h : π .x1 <;> simp [cyclicPolicyVal, cyclicReward, cyclicExpected, cyclicTrans]
  | x2 => cases h : π .x2 <;> simp [cyclicPolicyVal, cyclicReward, cyclicExpected, cyclicTrans]
  | z1 => cases h : π .z1 <;> simp [cyclicPolicyVal, cyclicReward, cyclicExpected, cyclicTrans]
  | z2 => cases h : π .z2 <;> simp [cyclicPolicyVal, cyclicReward, cyclicExpected, cyclicTrans]
  | y1 => cases h : π .y1 <;> simp [cyclicPolicyVal, cyclicReward, cyclicExpected, cyclicTrans, h] <;> ring
  | y2 => cases h : π .y2 <;> simp [cyclicPolicyVal, cyclicReward, cyclicExpected, cyclicTrans, h] <;> ring
  | h1 => cases h : π .h1 <;> simp [cyclicPolicyVal, cyclicReward, cyclicExpected, cyclicTrans]
  | h2 => cases h : π .h2 <;> simp [cyclicPolicyVal, cyclicReward, cyclicExpected, cyclicTrans]
  | w => cases h : π .w <;> simp [cyclicPolicyVal, cyclicReward, cyclicExpected, cyclicTrans]

/-- Policy-supremum characterization of `cyclicVStar`: for every state `st`,
`cyclicVStar st` is the maximum of `cyclicPolicyVal π st` over all stationary deterministic
policies `π : CyclicState → Bool` (attained by `π* = fun _ => false`). -/
theorem cyclicVStar_isGreatest_policyVal (st : CyclicState) :
    IsGreatest (Set.range (fun π : CyclicState → Bool => cyclicPolicyVal π st)) (cyclicVStar st) := by
  have h1 : (0 : ℝ) ≤ branchScale false := by unfold branchScale; norm_num
  have h2 : (0 : ℝ) ≤ branchScale true := le_trans (by norm_num) branchScale_true_ge_one
  refine ⟨⟨fun _ => false, ?_⟩, ?_⟩
  · cases st <;> simp [cyclicPolicyVal, cyclicVStar]
  · rintro _ ⟨π, rfl⟩
    cases st with
    | w => simp [cyclicPolicyVal, cyclicVStar]
    | h1 => simp [cyclicPolicyVal, cyclicVStar]
    | h2 => simp [cyclicPolicyVal, cyclicVStar]
    | y1 => cases h : π .y1 <;> simp [cyclicPolicyVal, cyclicVStar, h] <;> linarith
    | y2 => cases h : π .y2 <;> simp [cyclicPolicyVal, cyclicVStar, h] <;> linarith
    | z1 => cases h : π .y1 <;> simp [cyclicPolicyVal, cyclicVStar, h] <;> linarith
    | z2 => cases h : π .y2 <;> simp [cyclicPolicyVal, cyclicVStar, h] <;> linarith
    | x1 => cases h : π .y1 <;> simp [cyclicPolicyVal, cyclicVStar, h] <;> linarith
    | x2 => cases h : π .y2 <;> simp [cyclicPolicyVal, cyclicVStar, h] <;> linarith
    | s => cases hy1 : π .y1 <;> cases hy2 : π .y2 <;>
        simp [cyclicPolicyVal, cyclicVStar, hy1, hy2] <;> linarith

end McUcbCounterexample
