/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import McUcbCounterexample.Defs
public import McUcbCounterexample.Asymptotics
public import McUcbCounterexample.Mdp
public import McUcbCounterexample.Transcendence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace McUcbCounterexample

lemma initialPerm_act_zero {b : ℝ} (x y : TwoActionUcbTrace b) :
    initialPerm x y (x.act 0) = y.act 0 := by
  simp [initialPerm]

lemma initialPerm_act_one {b : ℝ} (x y : TwoActionUcbTrace b) :
    initialPerm x y (x.act 1) = y.act 1 := by
  have h : x.act 1 ≠ x.act 0 := x.init_distinct.symm
  simp [initialPerm, h]

lemma initialPerm_bijective {b : ℝ} (x y : TwoActionUcbTrace b) :
    Function.Bijective (initialPerm x y) := by
  constructor
  · intro a₁ a₂ h
    by_cases h1 : a₁ = x.act 0 <;> by_cases h2 : a₂ = x.act 0
    · exact h1.trans h2.symm
    · simp [initialPerm, h1, h2] at h; exact absurd h y.init_distinct
    · simp [initialPerm, h1, h2] at h; exact absurd h.symm y.init_distinct
    · cases a₁ <;> cases a₂ <;> cases hx : x.act 0 <;> simp_all
  · intro c
    by_cases hc : c = y.act 0
    · exact ⟨x.act 0, by simp [initialPerm, hc]⟩
    · have hc1 : c = y.act 1 := by
        cases c <;> cases hy0 : y.act 0 <;> cases hy1 : y.act 1 <;>
          have := y.init_distinct <;> simp_all
      exact ⟨x.act 1, by rw [initialPerm_act_one, hc1]⟩

lemma initialPerm_not {b : ℝ} (x y : TwoActionUcbTrace b) (a : Bool) :
    initialPerm x y (!a) = !(initialPerm x y a) := by
  have hinj := (initialPerm_bijective x y).1
  cases ha : initialPerm x y a <;> cases hna : initialPerm x y (!a)
  · exfalso; have := hinj (ha.trans hna.symm); cases a <;> simp at this
  · rfl
  · rfl
  · exfalso; have := hinj (ha.trans hna.symm); cases a <;> simp at this

lemma count_eq_of_paired {b : ℝ} (x y : TwoActionUcbTrace b) (t : ℕ)
    (hp : ∀ j < t, initialPerm x y (x.act j) = y.act j) (a : Bool) :
    x.count t a = y.count t (initialPerm x y a) := by
  unfold TwoActionUcbTrace.count
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, rfl⟩; exact ⟨hj, (hp j hj).symm⟩
  · rintro ⟨hj, hact⟩
    exact ⟨hj, (initialPerm_bijective x y).1 ((hp j hj).trans hact)⟩

lemma mean_eq_shift_add_of_paired {b shift : ℝ} (x y : TwoActionUcbTrace b) (t : ℕ)
    (hshift : ∀ j, x.ret j = shift + y.ret j)
    (hp : ∀ j < t, initialPerm x y (x.act j) = y.act j)
    (a : Bool) (hpos : 0 < y.count t (initialPerm x y a)) :
    x.mean t a = shift + y.mean t (initialPerm x y a) := by
  have hc : x.count t a = y.count t (initialPerm x y a) := count_eq_of_paired x y t hp a
  have hfilt : (Finset.range t).filter (fun j => x.act j = a) =
      (Finset.range t).filter (fun j => y.act j = initialPerm x y a) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, rfl⟩; exact ⟨hj, (hp j hj).symm⟩
    · rintro ⟨hj, hact⟩
      exact ⟨hj, (initialPerm_bijective x y).1 ((hp j hj).trans hact)⟩
  unfold TwoActionUcbTrace.mean TwoActionUcbTrace.sumRet
  rw [hfilt, hc]
  have hsum : ∑ j ∈ (Finset.range t).filter (fun j => y.act j = initialPerm x y a), x.ret j =
      (y.count t (initialPerm x y a) : ℝ) * shift +
      ∑ j ∈ (Finset.range t).filter (fun j => y.act j = initialPerm x y a), y.ret j := by
    simp_rw [hshift, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hsum]
  have hne : (y.count t (initialPerm x y a) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  field_simp

lemma count_pos_of_ge_two {b : ℝ} (tr : TwoActionUcbTrace b) {t : ℕ} (ht : 2 ≤ t) (a : Bool) :
    0 < tr.count t a := by
  unfold TwoActionUcbTrace.count
  apply Finset.card_pos.mpr
  by_cases h0 : tr.act 0 = a
  · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩⟩
  · have h1 : tr.act 1 = a := by
      cases a <;> cases h0' : tr.act 0 <;> cases h1' : tr.act 1 <;>
        have := tr.init_distinct <;> simp_all
    exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1⟩⟩

/-- Section 3 (Pairing persistence): if `x` and `y` are synchronized two-action UCB traces
with `x.ret t = shift + y.ret t` and `y` has no post-initialization score ties, then the
initial bijection `initialPerm x y` persists at every round `t : ℕ`. -/
theorem pairing_persists_of_no_ties {b shift : ℝ} (x y : TwoActionUcbTrace b)
    (hshift : ∀ t, x.ret t = shift + y.ret t)
    (hnotie : NoPostInitTie y) :
    ∀ t : ℕ, initialPerm x y (x.act t) = y.act t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    match t with
    | 0 => exact initialPerm_act_zero x y
    | 1 => exact initialPerm_act_one x y
    | t + 2 =>
      have ht : 2 ≤ t + 2 := by omega
      have hx := x.ucb_rule (t + 2) ht
      have hy := y.ucb_rule (t + 2) ht
      have hnt := hnotie (t + 2) ht
      have hstrict : ucbScore b (y.mean (t + 2) (!(y.act (t + 2)))) (t + 2)
          (y.count (t + 2) (!(y.act (t + 2)))) <
          ucbScore b (y.mean (t + 2) (y.act (t + 2))) (t + 2)
          (y.count (t + 2) (y.act (t + 2))) := by
        apply lt_of_le_of_ne hy
        cases hya : y.act (t + 2)
        · exact hnt.symm
        · exact hnt
      by_contra hne
      have heq : initialPerm x y (x.act (t + 2)) = !(y.act (t + 2)) := by
        cases h1 : initialPerm x y (x.act (t + 2)) <;> cases h2 : y.act (t + 2) <;> simp_all
      have hneq : initialPerm x y (!(x.act (t + 2))) = y.act (t + 2) := by
        rw [initialPerm_not, heq, Bool.not_not]
      have hm1 := mean_eq_shift_add_of_paired x y (t + 2) hshift ih (x.act (t + 2))
        (count_pos_of_ge_two y ht _)
      have hm2 := mean_eq_shift_add_of_paired x y (t + 2) hshift ih (!(x.act (t + 2)))
        (count_pos_of_ge_two y ht _)
      have hc1 := count_eq_of_paired x y (t + 2) ih (x.act (t + 2))
      have hc2 := count_eq_of_paired x y (t + 2) ih (!(x.act (t + 2)))
      change ucbScore b (x.mean (t + 2) (!(x.act (t + 2)))) (t + 2)
        (x.count (t + 2) (!(x.act (t + 2)))) ≤
        ucbScore b (x.mean (t + 2) (x.act (t + 2))) (t + 2)
        (x.count (t + 2) (x.act (t + 2))) at hx
      rw [hm1, hm2, hc1, hc2, heq, hneq] at hx
      unfold ucbScore at hx hstrict
      linarith

/-- Under persistent pairing, the action `a` at `x` paired with action `true` (return 0) at `y`
has empirical mean equal to `shift` whenever `0 < x.count t a` (i.e., after its first sample). -/
theorem paired_zero_action_mean_const {b shift : ℝ} (x y : TwoActionUcbTrace b)
    (hshift : ∀ t, x.ret t = shift + y.ret t)
    (hy_zero : ∀ t, y.act t = true → y.ret t = 0)
    (hp : ∀ t, initialPerm x y (x.act t) = y.act t)
    (a : Bool) (ha : initialPerm x y a = true) :
    ∀ t : ℕ, 0 < x.count t a → x.mean t a = shift := by
  intro t hpos
  have hypos : 0 < y.count t (initialPerm x y a) := by
    rwa [← count_eq_of_paired x y t (fun j _ => hp j) a]
  have hm := mean_eq_shift_add_of_paired x y t hshift (fun j _ => hp j) a hypos
  rw [hm, ha]
  have hymean : y.mean t true = 0 := by
    unfold TwoActionUcbTrace.mean TwoActionUcbTrace.sumRet
    have hsum : ∑ j ∈ (Finset.range t).filter (fun j => y.act j = true), y.ret j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact hy_zero j (Finset.mem_filter.mp hj).2
    rw [hsum, zero_div]
  rw [hymean, add_zero]

/-- If every good-action (`false`) draw at `y` returns either `d` or `2 * d`, then whenever
`m = y.count t false > 0`, the empirical good-action mean equals `(q : ℝ) * d` for a rational
`q = (m + H) / m ∈ [1, 2]`, where `H ≤ m` is the number of `2 * d` returns. -/
theorem good_action_mean_rational_factor {b d : ℝ} (y : TwoActionUcbTrace b)
    (hgood : ∀ t, y.act t = false → y.ret t = d ∨ y.ret t = 2 * d)
    (t : ℕ) (hm : 0 < y.count t false) :
    ∃ q : ℚ, 1 ≤ q ∧ q ≤ 2 ∧ y.mean t false = (q : ℝ) * d := by
  let S := (Finset.range t).filter (fun j => y.act j = false)
  let Sh := S.filter (fun j => y.ret j = 2 * d)
  let Sl := S.filter (fun j => y.ret j ≠ 2 * d)
  have hS_card : S.card = y.count t false := rfl
  have hSh_le : Sh.card ≤ S.card := Finset.card_filter_le _ _
  have hpart : S = Sh ∪ Sl := by
    ext j; simp only [Sh, Sl, Finset.mem_union, Finset.mem_filter]
    by_cases h : y.ret j = 2 * d <;> simp [h]
  have hdisj : Disjoint Sh Sl := by
    rw [Finset.disjoint_left]; intro j h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hcard_add : S.card = Sh.card + Sl.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hsum : y.sumRet t false = ((S.card + Sh.card : ℕ) : ℝ) * d := by
    unfold TwoActionUcbTrace.sumRet
    change ∑ j ∈ S, y.ret j = _
    rw [hpart, Finset.sum_union hdisj]
    have h1 : ∑ j ∈ Sh, y.ret j = (Sh.card : ℝ) * (2 * d) := by
      rw [Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2),
        Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ j ∈ Sl, y.ret j = (Sl.card : ℝ) * d := by
      have hval : ∀ j ∈ Sl, y.ret j = d := by
        intro j hj
        have hSmem : j ∈ S := (Finset.mem_filter.mp hj).1
        have hne : y.ret j ≠ 2 * d := (Finset.mem_filter.mp hj).2
        rcases hgood j (Finset.mem_filter.mp hSmem).2 with h | h
        · exact h
        · exact absurd h hne
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2, Finset.card_union_of_disjoint hdisj]
    push_cast
    ring
  refine ⟨((S.card + Sh.card : ℕ) : ℚ) / (S.card : ℚ), ?_, ?_, ?_⟩
  · have hpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr hm
    rw [one_le_div hpos]
    exact_mod_cast Nat.le_add_right S.card Sh.card
  · have hpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr hm
    rw [div_le_iff₀ hpos]
    have : (S.card + Sh.card : ℕ) ≤ 2 * S.card := by omega
    exact_mod_cast this
  · unfold TwoActionUcbTrace.mean
    rw [hsum, ← hS_card]
    push_cast
    ring

/-- Full C3 (`pairing_persistence_of_no_ties`): in a branch `(x, y)` with constant shift `shift`,
if `y` has no post-initialization score ties, action `true` at `y` always returns `0`, the
good-action mean converges to `μ > 0`, and both counts at `y` diverge, then:
1. the initial bijection `initialPerm x y` persists for all rounds `t : ℕ`;
2. the action `a` at `x` paired with `true` at `y` has mean `shift` after every sample; and
3. its count satisfies `x.count n a / ((b / μ)^2 * log n) → 1`. -/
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
  have hp := pairing_persists_of_no_ties x y hshift hnotie
  have hconst := paired_zero_action_mean_const x y hshift hy_zero hp a ha
  have hasymp := zero_action_asymptotic_count hb hμ y hy_zero hmean hdiv0 hdiv1
  have hcount : ∀ n : ℕ, x.count n a = y.count n true := fun n => by
    rw [count_eq_of_paired x y n (fun j _ => hp j) a, ha]
  refine ⟨hp, hconst, ?_⟩
  simpa only [hcount] using hasymp

/-- If `y` is a two-action UCB trace whose good-action returns lie in `{d, 2 * d}` and whose
zero-action returns are `0`, then `¬ HasScoreTie b d` implies `NoPostInitTie y`. -/
theorem noPostInitTie_of_not_hasScoreTie {b d : ℝ} (y : TwoActionUcbTrace b)
    (hgood : ∀ t, y.act t = false → y.ret t = d ∨ y.ret t = 2 * d)
    (hzero : ∀ t, y.act t = true → y.ret t = 0)
    (hnotie : ¬ HasScoreTie b d) :
    NoPostInitTie y := by
  intro t ht heq
  have hm : 0 < y.count t false := count_pos_of_ge_two y ht false
  have hk : 0 < y.count t true := count_pos_of_ge_two y ht true
  rcases good_action_mean_rational_factor y hgood t hm with ⟨q, hq1, hq2, hmean0⟩
  have hmean1 : y.mean t true = 0 := by
    unfold TwoActionUcbTrace.mean TwoActionUcbTrace.sumRet
    have hsum : ∑ j ∈ (Finset.range t).filter (fun j => y.act j = true), y.ret j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact hzero j (Finset.mem_filter.mp hj).2
    rw [hsum, zero_div]
  have hmk : y.count t false + y.count t true = t := count_add_count y t
  apply hnotie
  refine ⟨y.count t false, y.count t true, q, hm, hk, hq1, hq2, ?_⟩
  rw [hmk]
  rw [hmean0, hmean1] at heq
  unfold ucbScore at heq
  linarith

/-- End-to-end pathwise cyclic MDP counterexample theorem: for any `b > 0`, assuming
`GelfondSchneider`, given synchronized branch traces `(x1, y1)` and `(x2, y2)` with constant
shift `1`, good-action returns in `{d_i, 2 * d_i}` converging to `μ_i = 3 d_i / 2`, zero-action
returns `0`, and diverging counts at `y_i`, at least one branch `i ∈ {1, 2}` has an optimal
action `a` at `x_i` with `Q*(x_i, a) = 1 + μ_i ≥ 5 / 2`, permanent estimate `1` after its first
sample, and asymptotic count `x_i.count n a / ((b / μ_i)^2 * log n) → 1`. -/
theorem cyclic_mdp_mc_ucb_nonconvergence {b : ℝ} (hb : 0 < b) (hGS : GelfondSchneider)
    (x1 y1 x2 y2 : TwoActionUcbTrace b)
    (hshift1 : ∀ t, x1.ret t = 1 + y1.ret t)
    (hshift2 : ∀ t, x2.ret t = 1 + y2.ret t)
    (hgood1 : ∀ t, y1.act t = false → y1.ret t = branchScale false ∨ y1.ret t = 2 * branchScale false)
    (hgood2 : ∀ t, y2.act t = false → y2.ret t = branchScale true ∨ y2.ret t = 2 * branchScale true)
    (hzero1 : ∀ t, y1.act t = true → y1.ret t = 0)
    (hzero2 : ∀ t, y2.act t = true → y2.ret t = 0)
    (hmean1 : Filter.Tendsto (fun n => y1.mean n false) Filter.atTop (nhds ((3 / 2 : ℝ) * branchScale false)))
    (hmean2 : Filter.Tendsto (fun n => y2.mean n false) Filter.atTop (nhds ((3 / 2 : ℝ) * branchScale true)))
    (hdiv10 : Filter.Tendsto (fun n => y1.count n false) Filter.atTop Filter.atTop)
    (hdiv11 : Filter.Tendsto (fun n => y1.count n true) Filter.atTop Filter.atTop)
    (hdiv20 : Filter.Tendsto (fun n => y2.count n false) Filter.atTop Filter.atTop)
    (hdiv21 : Filter.Tendsto (fun n => y2.count n true) Filter.atTop Filter.atTop) :
    (∃ a : Bool,
      cyclicQStar .x1 a = 1 + (3 / 2 : ℝ) * branchScale false ∧
      (5 / 2 : ℝ) ≤ cyclicQStar .x1 a ∧
      (∀ t : ℕ, 0 < x1.count t a → x1.mean t a = 1) ∧
      Filter.Tendsto (fun n => (x1.count n a : ℝ) / ((b / ((3 / 2 : ℝ) * branchScale false)) ^ 2 * Real.log (n : ℝ)))
        Filter.atTop (nhds 1)) ∨
    (∃ a : Bool,
      cyclicQStar .x2 a = 1 + (3 / 2 : ℝ) * branchScale true ∧
      (5 / 2 : ℝ) ≤ cyclicQStar .x2 a ∧
      (∀ t : ℕ, 0 < x2.count t a → x2.mean t a = 1) ∧
      Filter.Tendsto (fun n => (x2.count n a : ℝ) / ((b / ((3 / 2 : ℝ) * branchScale true)) ^ 2 * Real.log (n : ℝ)))
        Filter.atTop (nhds 1)) := by
  have hno := no_simultaneous_branch_ties hb
  have hmdp := cyclic_mdp_bellman_and_properness
  by_cases ht1 : HasScoreTie b (branchScale false)
  · right
    have ht2 : ¬ HasScoreTie b (branchScale true) := fun h2 => hno ⟨hGS, ht1, h2⟩
    have hnotie2 := noPostInitTie_of_not_hasScoreTie y2 hgood2 hzero2 ht2
    rcases (initialPerm_bijective x2 y2).2 true with ⟨a, ha⟩
    have hμ2 : (0 : ℝ) < (3 / 2 : ℝ) * branchScale true := by
      have := branchScale_true_ge_one; linarith
    rcases pairing_persistence_of_no_ties_full hb hμ2 x2 y2 hshift2 hzero2 hnotie2 hmean2 hdiv20 hdiv21 a ha with
      ⟨_, hconst, hasymp⟩
    exact ⟨a, hmdp.2.2.1 a, (hmdp.2.2.2.1 a).2, hconst, hasymp⟩
  · left
    have hnotie1 := noPostInitTie_of_not_hasScoreTie y1 hgood1 hzero1 ht1
    rcases (initialPerm_bijective x1 y1).2 true with ⟨a, ha⟩
    have hμ1 : (0 : ℝ) < (3 / 2 : ℝ) * branchScale false := by
      rw [branchScale_false]; norm_num
    rcases pairing_persistence_of_no_ties_full hb hμ1 x1 y1 hshift1 hzero1 hnotie1 hmean1 hdiv10 hdiv11 a ha with
      ⟨_, hconst, hasymp⟩
    exact ⟨a, hmdp.2.1 a, (hmdp.2.2.2.1 a).1, hconst, hasymp⟩

end McUcbCounterexample
