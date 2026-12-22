/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import McUcbCounterexample

set_option autoImplicit false

@[expose] public section

namespace McUcbCounterexample

/-! ### Helper traces for hypothesis-satisfiability and definition tests -/

/-- Explicit zero-bonus UCB action sequence: `false` at 0, `true` at 1, `false` for `t ≥ 2`. -/
def zeroBonusAct (t : ℕ) : Bool :=
  t == 1

/-- Return sequence for `zeroBonusTrace`: `0` at 1, `1` elsewhere. -/
noncomputable def zeroBonusRet (t : ℕ) : ℝ :=
  if t == 1 then 0 else 1

private lemma zeroBonus_filter_true (t : ℕ) (ht : 2 ≤ t) :
    (Finset.range t).filter (fun j => zeroBonusAct j = true) = {1} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, zeroBonusAct, beq_iff_eq]
  constructor
  · rintro ⟨_, rfl⟩; rfl
  · rintro rfl; exact ⟨by omega, rfl⟩

private lemma zeroBonus_filter_false (t : ℕ) (ht : 2 ≤ t) :
    (Finset.range t).filter (fun j => zeroBonusAct j = false) = (Finset.range t).erase 1 := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, zeroBonusAct,
    beq_eq_false_iff_ne]
  tauto

private lemma zeroBonus_count_true (t : ℕ) (ht : 2 ≤ t) :
    ((Finset.range t).filter (fun j => zeroBonusAct j = true)).card = 1 := by
  rw [zeroBonus_filter_true t ht, Finset.card_singleton]

private lemma zeroBonus_count_false (t : ℕ) (ht : 2 ≤ t) :
    ((Finset.range t).filter (fun j => zeroBonusAct j = false)).card = t - 1 := by
  rw [zeroBonus_filter_false t ht, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),
    Finset.card_range]

private lemma zeroBonus_sumRet_true (t : ℕ) (ht : 2 ≤ t) :
    ∑ j ∈ (Finset.range t).filter (fun j => zeroBonusAct j = true), zeroBonusRet j = 0 := by
  rw [zeroBonus_filter_true t ht, Finset.sum_singleton]
  simp [zeroBonusRet]

private lemma zeroBonus_sumRet_false (t : ℕ) (ht : 2 ≤ t) :
    ∑ j ∈ (Finset.range t).filter (fun j => zeroBonusAct j = false), zeroBonusRet j =
      ((t - 1 : ℕ) : ℝ) := by
  have h1 : ∀ j ∈ (Finset.range t).filter (fun j => zeroBonusAct j = false),
      zeroBonusRet j = 1 := by
    intro j hj
    simp only [Finset.mem_filter, zeroBonusAct, beq_eq_false_iff_ne] at hj
    simp [zeroBonusRet, hj.2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
    zeroBonus_count_false t ht]

/-- Explicit zero-bonus UCB trace for hypothesis-satisfiability and definition tests. -/
noncomputable def zeroBonusTrace : TwoActionUcbTrace 0 where
  act := zeroBonusAct
  ret := zeroBonusRet
  init_distinct := by decide
  ucb_rule := by
    intro t ht
    have hact : zeroBonusAct t = false := by
      simp [zeroBonusAct, beq_eq_false_iff_ne]; omega
    simp only [hact, Bool.not_false]
    rw [zeroBonus_count_true t ht, zeroBonus_count_false t ht,
      zeroBonus_sumRet_true t ht, zeroBonus_sumRet_false t ht]
    have hpos : ((t - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : t - 1 ≠ 0)
    simp [ucbScore, ucbBonus, div_self hpos]

private lemma zeroBonusTrace_noPostInitTie : NoPostInitTie zeroBonusTrace := by
  intro t ht
  dsimp only [TwoActionUcbTrace.mean, TwoActionUcbTrace.sumRet, TwoActionUcbTrace.count,
    zeroBonusTrace]
  rw [zeroBonus_count_true t ht, zeroBonus_count_false t ht,
    zeroBonus_sumRet_true t ht, zeroBonus_sumRet_false t ht]
  have hpos : ((t - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : t - 1 ≠ 0)
  simp [ucbScore, ucbBonus, div_self hpos]

private lemma card_attach_filter {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.attach.filter (fun x => p x.1)).card = (s.filter p).card := by
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  congr 1
  ext x
  simp [and_comm]

private lemma sum_attach_filter {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p]
    (g : α → ℝ) :
    ∑ x ∈ s.attach.filter (fun x => p x.1), g x.1 = ∑ x ∈ s.filter p, g x := by
  have h : (s.attach.filter (fun x => p x.1)).map ⟨Subtype.val, Subtype.val_injective⟩ =
      s.filter p := by
    ext x; simp [and_comm]
  rw [← h, Finset.sum_map]
  rfl

/-- Greedy two-action UCB action sequence with deterministic returns `d` on `false` and `0` on
`true`, breaking ties in favor of `false`. -/
noncomputable def greedyAct (b d : ℝ) : ℕ → Bool
  | 0 => false
  | 1 => true
  | t + 2 =>
    let c0 := ((Finset.range (t + 2)).attach.filter (fun j => greedyAct b d j.1 = false)).card
    let c1 := ((Finset.range (t + 2)).attach.filter (fun j => greedyAct b d j.1 = true)).card
    @ite _ (ucbScore b 0 (t + 2) c1 ≤ ucbScore b d (t + 2) c0) (Classical.propDecidable _)
      false true
termination_by t => t
decreasing_by all_goals exact Finset.mem_range.mp (Subtype.property _)

private lemma greedyAct_zero (b d : ℝ) : greedyAct b d 0 = false := by
  simp [greedyAct]

private lemma greedyAct_one (b d : ℝ) : greedyAct b d 1 = true := by
  simp [greedyAct]

private lemma greedyAct_ge_two (b d : ℝ) (t : ℕ) (ht : 2 ≤ t) :
    greedyAct b d t =
      let c0 := ((Finset.range t).filter (fun j => greedyAct b d j = false)).card
      let c1 := ((Finset.range t).filter (fun j => greedyAct b d j = true)).card
      @ite _ (ucbScore b 0 t c1 ≤ ucbScore b d t c0) (Classical.propDecidable _)
        false true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  conv_lhs => unfold greedyAct
  dsimp only
  have hc0 := card_attach_filter (Finset.range (k + 2)) (fun j => greedyAct b d j = false)
  have hc1 := card_attach_filter (Finset.range (k + 2)) (fun j => greedyAct b d j = true)
  simp only [hc0, hc1]

/-- Deterministic returns `d` on `false` and `0` on `true` for `greedyAct`. -/
noncomputable def greedyRet (b d : ℝ) (t : ℕ) : ℝ :=
  if greedyAct b d t = false then d else 0

private lemma greedy_count_false_pos (b d : ℝ) (t : ℕ) (ht : 2 ≤ t) :
    0 < ((Finset.range t).filter (fun j => greedyAct b d j = false)).card := by
  apply Finset.card_pos.mpr
  exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), greedyAct_zero b d⟩⟩

private lemma greedy_sumRet_false (b d : ℝ) (t : ℕ) :
    ∑ j ∈ (Finset.range t).filter (fun j => greedyAct b d j = false), greedyRet b d j =
      (((Finset.range t).filter (fun j => greedyAct b d j = false)).card : ℝ) * d := by
  have h : ∀ j ∈ (Finset.range t).filter (fun j => greedyAct b d j = false),
      greedyRet b d j = d := by
    intro j hj
    simp [greedyRet, (Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

private lemma greedy_sumRet_true (b d : ℝ) (t : ℕ) :
    ∑ j ∈ (Finset.range t).filter (fun j => greedyAct b d j = true), greedyRet b d j = 0 := by
  have h : ∀ j ∈ (Finset.range t).filter (fun j => greedyAct b d j = true),
      greedyRet b d j = 0 := by
    intro j hj
    simp [greedyRet, (Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl h, Finset.sum_const_zero]

/-- Greedy two-action UCB trace with deterministic returns `d` on `false` and `0` on `true`. -/
noncomputable def greedyTrace (b d : ℝ) : TwoActionUcbTrace b where
  act := greedyAct b d
  ret := greedyRet b d
  init_distinct := by rw [greedyAct_zero, greedyAct_one]; decide
  ucb_rule := by
    intro t ht
    dsimp only
    have hc0 : (((Finset.range t).filter (fun j => greedyAct b d j = false)).card : ℝ) ≠ 0 := by
      exact_mod_cast (greedy_count_false_pos b d t ht).ne'
    have hm0 : (∑ j ∈ (Finset.range t).filter (fun j => greedyAct b d j = false),
        greedyRet b d j) /
        (((Finset.range t).filter (fun j => greedyAct b d j = false)).card : ℝ) = d := by
      rw [greedy_sumRet_false, mul_div_cancel_left₀ _ hc0]
    have hm1 : (∑ j ∈ (Finset.range t).filter (fun j => greedyAct b d j = true),
        greedyRet b d j) /
        (((Finset.range t).filter (fun j => greedyAct b d j = true)).card : ℝ) = 0 := by
      rw [greedy_sumRet_true, zero_div]
    rw [greedyAct_ge_two b d t ht]
    dsimp only
    split_ifs with h
    · simp only [Bool.not_false]
      rw [hm0, hm1]
      exact h
    · simp only [Bool.not_true]
      rw [hm0, hm1]
      exact le_of_not_ge h

private lemma greedyTrace_mean_false (b d : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    (greedyTrace b d).mean n false = d := by
  dsimp only [TwoActionUcbTrace.mean, TwoActionUcbTrace.sumRet, TwoActionUcbTrace.count,
    greedyTrace]
  have hc0 : (((Finset.range n).filter (fun j => greedyAct b d j = false)).card : ℝ) ≠ 0 := by
    exact_mod_cast (greedy_count_false_pos b d n hn).ne'
  rw [greedy_sumRet_false, mul_div_cancel_left₀ _ hc0]

private lemma greedyTrace_count_add (b d : ℝ) (n : ℕ) :
    (greedyTrace b d).count n false + (greedyTrace b d).count n true = n := by
  dsimp only [TwoActionUcbTrace.count, greedyTrace]
  have h : (Finset.range n).filter (fun j => greedyAct b d j = true) =
      (Finset.range n).filter (fun j => ¬ (greedyAct b d j = false)) := by
    ext j; simp
  rw [h, Finset.card_filter_add_card_filter_not, Finset.card_range]

private lemma greedyTrace_count_mono (b d : ℝ) (a : Bool) :
    Monotone (fun n => (greedyTrace b d).count n a) := by
  intro m n hmn
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmn))

private lemma greedyTrace_count_true_tendsto :
    Filter.Tendsto (fun n => (greedyTrace 1 1).count n true) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  by_contra h
  push Not at h
  have hbdd : ∀ n, (greedyTrace 1 1).count n true < M := by
    intro n
    obtain ⟨k, hk, hlt⟩ := h n
    exact lt_of_le_of_lt (greedyTrace_count_mono 1 1 true hk) hlt
  have hMpos : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hbdd 0)
  have hev : ∃ K, ∀ n ≥ K, (greedyTrace 1 1).count n true = (greedyTrace 1 1).count K true := by
    have hne : (Set.range (fun n => (greedyTrace 1 1).count n true)).Nonempty := ⟨_, 0, rfl⟩
    have htop : BddAbove (Set.range (fun n => (greedyTrace 1 1).count n true)) :=
      ⟨M, by rintro _ ⟨n, rfl⟩; exact le_of_lt (hbdd n)⟩
    obtain ⟨K, hK⟩ := Nat.sSup_mem hne htop
    dsimp only at hK
    refine ⟨K, fun n hn => le_antisymm ?_ (greedyTrace_count_mono 1 1 true hn)⟩
    rw [hK]
    exact le_csSup htop ⟨n, rfl⟩
  obtain ⟨K, hK⟩ := hev
  set n := max K (max (max 2 (4 * M)) (Nat.ceil (Real.exp (16 * (M : ℝ))) + 1))
  have hnK : K ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := le_trans (le_max_left 2 (4 * M)) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hn4M : 4 * M ≤ n := le_trans (le_max_right 2 (4 * M)) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hnexp : Real.exp (16 * (M : ℝ)) < (n : ℝ) := by
    have h1 : Real.exp (16 * (M : ℝ)) ≤ (Nat.ceil (Real.exp (16 * (M : ℝ))) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (16 * (M : ℝ))) + 1 : ℕ) ≤ n :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h3 : ((Nat.ceil (Real.exp (16 * (M : ℝ))) : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h2
    linarith
  have hlogn : 16 * (M : ℝ) < Real.log (n : ℝ) := by
    rw [← Real.log_exp (16 * (M : ℝ))]
    exact Real.log_lt_log (Real.exp_pos _) hnexp
  have hc1_eq : (greedyTrace 1 1).count (n + 1) true = (greedyTrace 1 1).count n true := by
    rw [hK (n + 1) (by omega), hK n hnK]
  have hact_n : greedyAct 1 1 n = false := by
    by_contra htrue
    have ht : greedyAct 1 1 n = true := by cases h' : greedyAct 1 1 n <;> simp_all
    have hstep : (greedyTrace 1 1).count (n + 1) true = (greedyTrace 1 1).count n true + 1 := by
      dsimp only [TwoActionUcbTrace.count, greedyTrace]
      rw [Finset.range_add_one, Finset.filter_insert]
      simp [ht]
    omega
  have hc1_lt_M : ((greedyTrace 1 1).count n true : ℝ) < (M : ℝ) := by exact_mod_cast hbdd n
  have hc1_pos_n : (0 : ℝ) < ((greedyTrace 1 1).count n true : ℝ) := by
    have : 0 < (greedyTrace 1 1).count n true := by
      dsimp only [TwoActionUcbTrace.count, greedyTrace]
      exact Finset.card_pos.mpr
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), greedyAct_one 1 1⟩⟩
    exact_mod_cast this
  have hc0_pos_n : (0 : ℝ) < ((greedyTrace 1 1).count n false : ℝ) := by
    exact_mod_cast greedy_count_false_pos 1 1 n hn2
  have hrule := (greedyTrace 1 1).ucb_rule n hn2
  dsimp only [greedyTrace] at hrule
  simp only [hact_n, Bool.not_false] at hrule
  have hc0_ne : (((Finset.range n).filter (fun j => greedyAct 1 1 j = false)).card : ℝ) ≠ 0 := by
    exact_mod_cast (greedy_count_false_pos 1 1 n hn2).ne'
  rw [greedy_sumRet_true, zero_div, greedy_sumRet_false, mul_div_cancel_left₀ _ hc0_ne] at hrule
  simp only [ucbScore, ucbBonus, one_mul, zero_add] at hrule
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    linarith
  have hdiv_lt : Real.log (n : ℝ) / ((greedyTrace 1 1).count n false : ℝ) ≤
      (1 / 3 : ℝ) * (Real.log (n : ℝ) / ((greedyTrace 1 1).count n true : ℝ)) := by
    have h1 : (greedyTrace 1 1).count n true * 3 ≤ (greedyTrace 1 1).count n false := by
      have := greedyTrace_count_add 1 1 n; have := hbdd n; omega
    have h1' : ((greedyTrace 1 1).count n true : ℝ) * 3 ≤
        ((greedyTrace 1 1).count n false : ℝ) := by exact_mod_cast h1
    rw [div_le_iff₀ hc0_pos_n]
    have h2 : Real.log (n : ℝ) * (((greedyTrace 1 1).count n true : ℝ) * 3) ≤
        Real.log (n : ℝ) * ((greedyTrace 1 1).count n false : ℝ) := by nlinarith
    have h3 : Real.log (n : ℝ) ≤
        Real.log (n : ℝ) * ((greedyTrace 1 1).count n false : ℝ) /
          (((greedyTrace 1 1).count n true : ℝ) * 3) := by
      rw [le_div_iff₀ (by positivity)]; exact h2
    calc Real.log (n : ℝ)
        ≤ Real.log (n : ℝ) * ((greedyTrace 1 1).count n false : ℝ) /
            (((greedyTrace 1 1).count n true : ℝ) * 3) := h3
      _ = (1 / 3 : ℝ) * (Real.log (n : ℝ) / ((greedyTrace 1 1).count n true : ℝ)) *
            ((greedyTrace 1 1).count n false : ℝ) := by ring
  have hsqrt_le : Real.sqrt (Real.log (n : ℝ) / ((greedyTrace 1 1).count n false : ℝ)) ≤
      Real.sqrt (1 / 3) * Real.sqrt (Real.log (n : ℝ) / ((greedyTrace 1 1).count n true : ℝ)) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hdiv_lt
  have hsqrt_third : Real.sqrt (1 / 3 : ℝ) ≤ 2 / 3 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hbig : 4 < Real.sqrt (Real.log (n : ℝ) / ((greedyTrace 1 1).count n true : ℝ)) := by
    rw [Real.lt_sqrt (by norm_num)]
    rw [lt_div_iff₀ hc1_pos_n]
    nlinarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt (Real.log (n : ℝ) / ((greedyTrace 1 1).count n true : ℝ)) :=
    Real.sqrt_nonneg _
  change Real.sqrt (Real.log (n : ℝ) / ((greedyTrace 1 1).count n true : ℝ)) ≤
    1 + Real.sqrt (Real.log (n : ℝ) / ((greedyTrace 1 1).count n false : ℝ)) at hrule
  nlinarith

private lemma greedyTrace_count_false_tendsto :
    Filter.Tendsto (fun n => (greedyTrace 1 1).count n false) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  by_contra h
  push Not at h
  have hbdd : ∀ n, (greedyTrace 1 1).count n false < M := by
    intro n
    obtain ⟨k, hk, hlt⟩ := h n
    exact lt_of_le_of_lt (greedyTrace_count_mono 1 1 false hk) hlt
  have hev : ∃ K, ∀ n ≥ K, (greedyTrace 1 1).count n false = (greedyTrace 1 1).count K false := by
    have hne : (Set.range (fun n => (greedyTrace 1 1).count n false)).Nonempty := ⟨_, 0, rfl⟩
    have htop : BddAbove (Set.range (fun n => (greedyTrace 1 1).count n false)) :=
      ⟨M, by rintro _ ⟨n, rfl⟩; exact le_of_lt (hbdd n)⟩
    obtain ⟨K, hK⟩ := Nat.sSup_mem hne htop
    dsimp only at hK
    refine ⟨K, fun n hn => le_antisymm ?_ (greedyTrace_count_mono 1 1 false hn)⟩
    rw [hK]
    exact le_csSup htop ⟨n, rfl⟩
  obtain ⟨K, hK⟩ := hev
  set n := max K (max 2 (2 * M))
  have hnK : K ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := le_trans (le_max_left 2 (2 * M)) (le_max_right _ _)
  have hn2M : 2 * M ≤ n := le_trans (le_max_right 2 (2 * M)) (le_max_right _ _)
  have hc0_eq : (greedyTrace 1 1).count (n + 1) false = (greedyTrace 1 1).count n false := by
    rw [hK (n + 1) (by omega), hK n hnK]
  have hact_n : greedyAct 1 1 n = true := by
    by_contra hfalse
    have hf : greedyAct 1 1 n = false := by cases h' : greedyAct 1 1 n <;> simp_all
    have hstep : (greedyTrace 1 1).count (n + 1) false = (greedyTrace 1 1).count n false + 1 := by
      dsimp only [TwoActionUcbTrace.count, greedyTrace]
      rw [Finset.range_add_one, Finset.filter_insert]
      simp [hf]
    omega
  have hrule := (greedyTrace 1 1).ucb_rule n hn2
  dsimp only [greedyTrace] at hrule
  simp only [hact_n, Bool.not_true] at hrule
  have hc0_ne : (((Finset.range n).filter (fun j => greedyAct 1 1 j = false)).card : ℝ) ≠ 0 := by
    exact_mod_cast (greedy_count_false_pos 1 1 n hn2).ne'
  rw [greedy_sumRet_true, zero_div, greedy_sumRet_false, mul_div_cancel_left₀ _ hc0_ne] at hrule
  simp only [ucbScore, ucbBonus, one_mul, zero_add] at hrule
  have hc0_le_c1 : ((greedyTrace 1 1).count n false : ℝ) ≤ ((greedyTrace 1 1).count n true : ℝ) := by
    have := greedyTrace_count_add 1 1 n; have := hbdd n; exact_mod_cast (by omega :
      (greedyTrace 1 1).count n false ≤ (greedyTrace 1 1).count n true)
  have hc0_pos : (0 : ℝ) < ((greedyTrace 1 1).count n false : ℝ) := by
    exact_mod_cast greedy_count_false_pos 1 1 n hn2
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hdiv_le : Real.log (n : ℝ) / ((greedyTrace 1 1).count n true : ℝ) ≤
      Real.log (n : ℝ) / ((greedyTrace 1 1).count n false : ℝ) :=
    div_le_div_of_nonneg_left hlog_nn hc0_pos hc0_le_c1
  have hsqrt_le := Real.sqrt_le_sqrt hdiv_le
  change 1 + Real.sqrt (Real.log (n : ℝ) / ((greedyTrace 1 1).count n false : ℝ)) ≤
    Real.sqrt (Real.log (n : ℝ) / ((greedyTrace 1 1).count n true : ℝ)) at hrule
  linarith

/-- Explicit tie constant `c = 1 / ((1 - 1 / √2) * √(log 3))`. -/
noncomputable def tieConst : ℝ :=
  1 / ((1 - 1 / Real.sqrt 2) * Real.sqrt (Real.log 3))

private lemma tieConst_pos : 0 < tieConst := by
  unfold tieConst
  apply div_pos one_pos
  apply mul_pos
  · have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2 : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one (by linarith)]; exact h1
    linarith
  · exact Real.sqrt_pos.mpr (Real.log_pos (by norm_num))

private lemma greedyAct_tieConst_two : greedyAct tieConst 1 2 = false := by
  rw [greedyAct_ge_two tieConst 1 2 le_rfl]
  have hf0 : ((Finset.range 2).filter (fun j => greedyAct tieConst 1 j = false)).card = 1 := by
    have : (Finset.range 2).filter (fun j => greedyAct tieConst 1 j = false) = {0} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro ⟨hj, hact⟩
        interval_cases j
        · rfl
        · rw [greedyAct_one] at hact; cases hact
      · rintro rfl; exact ⟨by omega, greedyAct_zero _ _⟩
    rw [this, Finset.card_singleton]
  have hf1 : ((Finset.range 2).filter (fun j => greedyAct tieConst 1 j = true)).card = 1 := by
    have : (Finset.range 2).filter (fun j => greedyAct tieConst 1 j = true) = {1} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro ⟨hj, hact⟩
        interval_cases j
        · rw [greedyAct_zero] at hact; cases hact
        · rfl
      · rintro rfl; exact ⟨by omega, greedyAct_one _ _⟩
    rw [this, Finset.card_singleton]
  dsimp only
  rw [hf0, hf1]
  have hle : ucbScore tieConst 0 2 1 ≤ ucbScore tieConst 1 2 1 := by
    simp [ucbScore]
  simp [hle]

private lemma greedyAct_tieConst_three : greedyAct tieConst 1 3 = false := by
  rw [greedyAct_ge_two tieConst 1 3 (by omega)]
  have hf0 : ((Finset.range 3).filter (fun j => greedyAct tieConst 1 j = false)).card = 2 := by
    have : (Finset.range 3).filter (fun j => greedyAct tieConst 1 j = false) = {0, 2} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro ⟨hj, hact⟩
        interval_cases j
        · left; rfl
        · rw [greedyAct_one] at hact; cases hact
        · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨by omega, greedyAct_zero _ _⟩
        · exact ⟨by omega, greedyAct_tieConst_two⟩
    rw [this, Finset.card_pair (by decide)]
  have hf1 : ((Finset.range 3).filter (fun j => greedyAct tieConst 1 j = true)).card = 1 := by
    have : (Finset.range 3).filter (fun j => greedyAct tieConst 1 j = true) = {1} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro ⟨hj, hact⟩
        interval_cases j
        · rw [greedyAct_zero] at hact; cases hact
        · rfl
        · rw [greedyAct_tieConst_two] at hact; cases hact
      · rintro rfl; exact ⟨by omega, greedyAct_one _ _⟩
    rw [this, Finset.card_singleton]
  dsimp only
  rw [hf0, hf1]
  have htie : ucbScore tieConst 0 3 1 = ucbScore tieConst 1 3 2 := by
    simp only [ucbScore, zero_add]
    exact two_step_tie_witness.symm
  simp [htie]

/-- A second greedy action sequence at `b = tieConst` with returns `greedyRet tieConst 1`,
breaking the tie at `t = 3` in favor of `true`. -/
private noncomputable def flip3Act : ℕ → Bool
  | 0 => false
  | 1 => true
  | 2 => false
  | 3 => true
  | t + 4 =>
    let ret := greedyRet tieConst 1
    let f0 := (Finset.range (t + 4)).attach.filter (fun j => flip3Act j.1 = false)
    let f1 := (Finset.range (t + 4)).attach.filter (fun j => flip3Act j.1 = true)
    let m0 := (∑ j ∈ f0, ret j.1) / (f0.card : ℝ)
    let m1 := (∑ j ∈ f1, ret j.1) / (f1.card : ℝ)
    @ite _ (ucbScore tieConst m1 (t + 4) f1.card ≤ ucbScore tieConst m0 (t + 4) f0.card)
      (Classical.propDecidable _) false true
termination_by t => t
decreasing_by all_goals exact Finset.mem_range.mp (Subtype.property _)

private lemma flip3Act_0 : flip3Act 0 = false := by simp [flip3Act]
private lemma flip3Act_1 : flip3Act 1 = true := by simp [flip3Act]
private lemma flip3Act_2 : flip3Act 2 = false := by simp [flip3Act]
private lemma flip3Act_3 : flip3Act 3 = true := by simp [flip3Act]

private lemma flip3Act_ge_four (t : ℕ) (ht : 4 ≤ t) :
    flip3Act t =
      let ret := greedyRet tieConst 1
      let f0 := (Finset.range t).filter (fun j => flip3Act j = false)
      let f1 := (Finset.range t).filter (fun j => flip3Act j = true)
      let m0 := (∑ j ∈ f0, ret j) / (f0.card : ℝ)
      let m1 := (∑ j ∈ f1, ret j) / (f1.card : ℝ)
      @ite _ (ucbScore tieConst m1 t f1.card ≤ ucbScore tieConst m0 t f0.card)
        (Classical.propDecidable _) false true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  conv_lhs => unfold flip3Act
  dsimp only
  have hc0 := card_attach_filter (Finset.range (k + 4)) (fun j => flip3Act j = false)
  have hc1 := card_attach_filter (Finset.range (k + 4)) (fun j => flip3Act j = true)
  have hs0 := sum_attach_filter (Finset.range (k + 4)) (fun j => flip3Act j = false)
    (greedyRet tieConst 1)
  have hs1 := sum_attach_filter (Finset.range (k + 4)) (fun j => flip3Act j = true)
    (greedyRet tieConst 1)
  simp only [hc0, hc1, hs0, hs1]

private noncomputable def flip3Trace : TwoActionUcbTrace tieConst where
  act := flip3Act
  ret := greedyRet tieConst 1
  init_distinct := by rw [flip3Act_0, flip3Act_1]; decide
  ucb_rule := by
    intro t ht
    dsimp only
    by_cases h2 : t = 2
    · subst h2
      simp only [flip3Act_2, Bool.not_false]
      have hf0 : (Finset.range 2).filter (fun j => flip3Act j = false) = {0} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro ⟨hj, hact⟩; interval_cases j
          · rfl
          · rw [flip3Act_1] at hact; cases hact
        · rintro rfl; exact ⟨by omega, flip3Act_0⟩
      have hf1 : (Finset.range 2).filter (fun j => flip3Act j = true) = {1} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro ⟨hj, hact⟩; interval_cases j
          · rw [flip3Act_0] at hact; cases hact
          · rfl
        · rintro rfl; exact ⟨by omega, flip3Act_1⟩
      rw [hf0, hf1, Finset.card_singleton, Finset.sum_singleton, Finset.sum_singleton]
      simp [greedyRet, greedyAct_zero, greedyAct_one, ucbScore]
    · by_cases h3 : t = 3
      · subst h3
        simp only [flip3Act_3, Bool.not_true]
        have hf0 : (Finset.range 3).filter (fun j => flip3Act j = false) = {0, 2} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro ⟨hj, hact⟩; interval_cases j
            · left; rfl
            · rw [flip3Act_1] at hact; cases hact
            · right; rfl
          · rintro (rfl | rfl)
            · exact ⟨by omega, flip3Act_0⟩
            · exact ⟨by omega, flip3Act_2⟩
        have hf1 : (Finset.range 3).filter (fun j => flip3Act j = true) = {1} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · intro ⟨hj, hact⟩; interval_cases j
            · rw [flip3Act_0] at hact; cases hact
            · rfl
            · rw [flip3Act_2] at hact; cases hact
          · rintro rfl; exact ⟨by omega, flip3Act_1⟩
        rw [hf0, hf1, Finset.card_pair (by decide), Finset.card_singleton,
          Finset.sum_pair (by decide), Finset.sum_singleton]
        have hr0 : greedyRet tieConst 1 0 = 1 := by simp [greedyRet, greedyAct_zero]
        have hr1 : greedyRet tieConst 1 1 = 0 := by simp [greedyRet, greedyAct_one]
        have hr2 : greedyRet tieConst 1 2 = 1 := by simp [greedyRet, greedyAct_tieConst_two]
        rw [hr0, hr1, hr2]
        have hmean0 : ((1 : ℝ) + 1) / (2 : ℕ) = 1 := by norm_num
        have hmean1 : (0 : ℝ) / (1 : ℕ) = 0 := by norm_num
        rw [hmean0, hmean1]
        simp only [ucbScore, zero_add]
        exact le_of_eq two_step_tie_witness
      · have h4 : 4 ≤ t := by omega
        rw [flip3Act_ge_four t h4]
        dsimp only
        split_ifs with h
        · simp only [Bool.not_false]
          exact h
        · simp only [Bool.not_true]
          exact le_of_not_ge h

/-! ### Hypothesis-satisfiability witnesses -/

theorem no_simultaneous_branch_ties_nonvacuous :
    ∃ (b : ℝ) (_ : 0 < b), True :=
  ⟨1, by norm_num, trivial⟩

theorem no_tie_of_algebraic_ratio_nonvacuous :
    ∃ (b : ℝ) (d : ℝ) (_ : 0 < b) (_ : 0 < d) (_ : IsAlgebraic ℚ (b / d)), True :=
  ⟨1, 1, by norm_num, by norm_num, by rw [div_self one_ne_zero]; exact isAlgebraic_one, trivial⟩

theorem pairing_persists_of_no_ties_nonvacuous :
    ∃ (b : ℝ) (shift : ℝ) (x : TwoActionUcbTrace b) (y : TwoActionUcbTrace b)
      (_ : ∀ (t : ℕ), x.ret t = shift + y.ret t)
      (_ : NoPostInitTie y) (t : ℕ), True :=
  ⟨0, 0, zeroBonusTrace, zeroBonusTrace, fun _ => by simp, zeroBonusTrace_noPostInitTie, 0, trivial⟩

theorem paired_zero_action_mean_const_nonvacuous :
    ∃ (b : ℝ) (shift : ℝ) (x : TwoActionUcbTrace b) (y : TwoActionUcbTrace b)
      (_ : ∀ (t : ℕ), x.ret t = shift + y.ret t)
      (_ : ∀ (t : ℕ), y.act t = true → y.ret t = 0)
      (_ : ∀ (t : ℕ), initialPerm x y (x.act t) = y.act t)
      (a : Bool) (_ : initialPerm x y a = true)
      (t : ℕ) (_ : 0 < x.count t a), True := by
  refine ⟨0, 0, zeroBonusTrace, zeroBonusTrace, fun _ => by simp, ?_, ?_, true, ?_, 2, ?_,
    trivial⟩
  · intro t ht; simp [zeroBonusTrace, zeroBonusAct, zeroBonusRet] at ht ⊢; exact ht
  · intro t; cases h : zeroBonusTrace.act t <;> rfl
  · rfl
  · dsimp only [TwoActionUcbTrace.count, zeroBonusTrace]
    rw [zeroBonus_count_true 2 le_rfl]; omega

theorem two_step_persistent_branch_nonvacuous :
    ∃ (b : ℝ) (d : ℝ) (_ : 0 < b) (_ : 0 < d)
      (x : TwoActionUcbTrace b) (y : TwoActionUcbTrace b)
      (_ : ∀ (t : ℕ), x.ret t = y.ret t)
      (_ : ∀ (t : ℕ), y.act t = false → y.ret t = d)
      (_ : ∀ (t : ℕ), y.act t = true → y.ret t = 0)
      (_ : ∀ (t : ℕ), initialPerm x y (x.act t) = y.act t)
      (a : Bool) (_ : initialPerm x y a = true), True := by
  refine ⟨1, 1, by norm_num, by norm_num, greedyTrace 1 1, greedyTrace 1 1,
    fun _ => rfl, ?_, ?_, ?_, true, ?_, trivial⟩
  · intro t ht; simp [greedyTrace, greedyRet] at ht ⊢; exact ht
  · intro t ht; simp [greedyTrace, greedyRet] at ht ⊢; exact ht
  · intro t
    simp only [initialPerm, greedyTrace, greedyAct_zero, greedyAct_one]
    cases greedyAct 1 1 t <;> rfl
  · simp [initialPerm, greedyTrace, greedyAct_zero, greedyAct_one]

theorem zero_action_asymptotic_count_nonvacuous :
    ∃ (b : ℝ) (μ : ℝ) (_ : 0 < b) (_ : 0 < μ)
      (tr : TwoActionUcbTrace b)
      (_ : ∀ (t : ℕ), tr.act t = true → tr.ret t = 0)
      (_ : Filter.Tendsto (fun (n : ℕ) => tr.mean n false) Filter.atTop (nhds μ))
      (_ : Filter.Tendsto (fun (n : ℕ) => tr.count n false) Filter.atTop Filter.atTop)
      (_ : Filter.Tendsto (fun (n : ℕ) => tr.count n true) Filter.atTop Filter.atTop), True := by
  refine ⟨1, 1, by norm_num, by norm_num, greedyTrace 1 1, ?_, ?_,
    greedyTrace_count_false_tendsto, greedyTrace_count_true_tendsto, trivial⟩
  · intro t ht; simp [greedyTrace, greedyRet] at ht ⊢; exact ht
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    exact (greedyTrace_mean_false 1 1 n hn).symm

theorem two_step_departure_recovery_nonvacuous :
    ∃ (b : ℝ) (d : ℝ) (_ : 0 < b) (_ : 0 < d)
      (x : TwoActionUcbTrace b) (y : TwoActionUcbTrace b)
      (_ : ∀ (t : ℕ), x.ret t = y.ret t)
      (_ : ∀ (t : ℕ), y.act t = false → y.ret t = d)
      (_ : ∀ (t : ℕ), y.act t = true → y.ret t = 0)
      (_ : ∃ (t : ℕ), initialPerm x y (x.act t) ≠ y.act t), True := by
  refine ⟨tieConst, 1, tieConst_pos, by norm_num, flip3Trace, greedyTrace tieConst 1,
    fun _ => rfl, ?_, ?_, ?_, trivial⟩
  · intro t ht; simp [greedyTrace, greedyRet] at ht ⊢; exact ht
  · intro t ht; simp [greedyTrace, greedyRet] at ht ⊢; exact ht
  · refine ⟨3, ?_⟩
    have hx0 : flip3Trace.act 0 = false := flip3Act_0
    have hx3 : flip3Trace.act 3 = true := flip3Act_3
    have hy0 : (greedyTrace tieConst 1).act 0 = false := greedyAct_zero _ _
    have hy1 : (greedyTrace tieConst 1).act 1 = true := greedyAct_one _ _
    have hy3 : (greedyTrace tieConst 1).act 3 = false := greedyAct_tieConst_three
    simp [initialPerm, hx0, hx3, hy0, hy1, hy3]

theorem two_step_algebraic_persistent_nonvacuous :
    ∃ (b : ℝ) (d : ℝ) (_ : 0 < b) (_ : 0 < d)
      (_ : IsAlgebraic ℚ (b / d))
      (x : TwoActionUcbTrace b) (y : TwoActionUcbTrace b)
      (_ : ∀ (t : ℕ), x.ret t = y.ret t)
      (_ : ∀ (t : ℕ), y.act t = false → y.ret t = d)
      (_ : ∀ (t : ℕ), y.act t = true → y.ret t = 0), True := by
  refine ⟨1, 1, by norm_num, by norm_num,
    by rw [div_self one_ne_zero]; exact isAlgebraic_one,
    greedyTrace 1 1, greedyTrace 1 1, fun _ => rfl, ?_, ?_, trivial⟩
  · intro t ht; simp [greedyTrace, greedyRet] at ht ⊢; exact ht
  · intro t ht; simp [greedyTrace, greedyRet] at ht ⊢; exact ht

theorem two_step_unit_full_average_vs_subsequence_nonvacuous :
    ∃ (x : TwoActionUcbTrace 1) (y : TwoActionUcbTrace 1)
      (_ : ∀ (t : ℕ), x.ret t = y.ret t)
      (_ : ∀ (t : ℕ), y.act t = false → y.ret t = 1)
      (_ : ∀ (t : ℕ), y.act t = true → y.ret t = 0), True := by
  refine ⟨greedyTrace 1 1, greedyTrace 1 1, fun _ => rfl, ?_, ?_, trivial⟩
  · intro t ht; simp [greedyTrace, greedyRet] at ht ⊢; exact ht
  · intro t ht; simp [greedyTrace, greedyRet] at ht ⊢; exact ht

/-! ### Affirmative and negative definition tests -/

theorem sanity_branchScale_pos : branchScale false = 1 := rfl

theorem sanity_branchScale_neg : branchScale false ≠ 2 := by
  unfold branchScale; norm_num

theorem sanity_cyclicMaxExpLen_pos : cyclicMaxExpLen .w = 2 := rfl

theorem sanity_cyclicMaxExpLen_neg : cyclicMaxExpLen .w ≠ 0 := by
  unfold cyclicMaxExpLen; norm_num

theorem sanity_cyclicVStar_pos : cyclicVStar .w = 0 := rfl

theorem sanity_cyclicVStar_neg : cyclicVStar .h1 ≠ 0 := by
  unfold cyclicVStar branchScale; norm_num

theorem sanity_cyclicQStar_pos : cyclicQStar .w false = 0 := by
  unfold cyclicQStar cyclicVStar; norm_num

theorem sanity_cyclicQStar_neg : cyclicQStar .x1 false ≠ 0 := by
  unfold cyclicQStar cyclicVStar branchScale; norm_num

theorem sanity_TwoActionUcbTrace_pos : Nonempty (TwoActionUcbTrace 0) :=
  ⟨zeroBonusTrace⟩

theorem sanity_TwoActionUcbTrace_neg : ¬ (∀ tr : TwoActionUcbTrace 0, tr.act 0 = tr.act 1) := by
  intro h
  exact zeroBonusTrace.init_distinct (h zeroBonusTrace)

theorem sanity_TwoActionUcbTrace_count_pos :
    TwoActionUcbTrace.count zeroBonusTrace 2 false = 1 := by
  dsimp only [TwoActionUcbTrace.count, zeroBonusTrace]
  exact zeroBonus_count_false 2 le_rfl

theorem sanity_TwoActionUcbTrace_count_neg :
    TwoActionUcbTrace.count zeroBonusTrace 2 false ≠ 0 := by
  rw [sanity_TwoActionUcbTrace_count_pos]; decide

theorem sanity_TwoActionUcbTrace_sumRet_pos :
    TwoActionUcbTrace.sumRet zeroBonusTrace 2 false = 1 := by
  dsimp only [TwoActionUcbTrace.sumRet, zeroBonusTrace]
  simpa using zeroBonus_sumRet_false 2 le_rfl

theorem sanity_TwoActionUcbTrace_sumRet_neg :
    TwoActionUcbTrace.sumRet zeroBonusTrace 2 false ≠ 0 := by
  rw [sanity_TwoActionUcbTrace_sumRet_pos]; norm_num

theorem sanity_TwoActionUcbTrace_mean_pos :
    TwoActionUcbTrace.mean zeroBonusTrace 2 false = 1 := by
  simp [TwoActionUcbTrace.mean, sanity_TwoActionUcbTrace_sumRet_pos,
    sanity_TwoActionUcbTrace_count_pos]

theorem sanity_TwoActionUcbTrace_mean_neg :
    TwoActionUcbTrace.mean zeroBonusTrace 2 false ≠ 0 := by
  rw [sanity_TwoActionUcbTrace_mean_pos]; norm_num

theorem sanity_ucbBonus_pos : ucbBonus 0 3 1 = 0 := by
  simp [ucbBonus]

theorem sanity_ucbBonus_neg : ucbBonus 1 3 1 ≠ 0 := by
  simp only [ucbBonus, one_mul, Nat.cast_ofNat, Nat.cast_one, div_one]
  exact ne_of_gt (Real.sqrt_pos.mpr (Real.log_pos (by norm_num)))

theorem sanity_ucbScore_pos : ucbScore 0 1 3 1 = 1 := by
  simp [ucbScore, ucbBonus]

theorem sanity_ucbScore_neg : ucbScore 0 1 3 1 ≠ 0 := by
  rw [sanity_ucbScore_pos]; norm_num

theorem sanity_initialPerm_pos :
    initialPerm zeroBonusTrace zeroBonusTrace false = false := rfl

theorem sanity_initialPerm_neg :
    initialPerm zeroBonusTrace zeroBonusTrace false ≠ true := by
  decide

theorem sanity_NoPostInitTie_pos : NoPostInitTie zeroBonusTrace :=
  zeroBonusTrace_noPostInitTie

theorem sanity_NoPostInitTie_neg : ¬ NoPostInitTie (greedyTrace tieConst 1) := by
  intro h
  have h3 := h 3 (by omega)
  have hf0 : (greedyTrace tieConst 1).count 3 false = 2 := by
    dsimp only [TwoActionUcbTrace.count, greedyTrace]
    have : (Finset.range 3).filter (fun j => greedyAct tieConst 1 j = false) = {0, 2} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro ⟨hj, hact⟩; interval_cases j
        · left; rfl
        · rw [greedyAct_one] at hact; cases hact
        · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨by omega, greedyAct_zero _ _⟩
        · exact ⟨by omega, greedyAct_tieConst_two⟩
    rw [this, Finset.card_pair (by decide)]
  have hf1 : (greedyTrace tieConst 1).count 3 true = 1 := by
    dsimp only [TwoActionUcbTrace.count, greedyTrace]
    have : (Finset.range 3).filter (fun j => greedyAct tieConst 1 j = true) = {1} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro ⟨hj, hact⟩; interval_cases j
        · rw [greedyAct_zero] at hact; cases hact
        · rfl
        · rw [greedyAct_tieConst_two] at hact; cases hact
      · rintro rfl; exact ⟨by omega, greedyAct_one _ _⟩
    rw [this, Finset.card_singleton]
  have hm0 : (greedyTrace tieConst 1).mean 3 false = 1 := greedyTrace_mean_false tieConst 1 3 (by omega)
  have hm1 : (greedyTrace tieConst 1).mean 3 true = 0 := by
    dsimp only [TwoActionUcbTrace.mean, TwoActionUcbTrace.sumRet, TwoActionUcbTrace.count,
      greedyTrace]
    rw [greedy_sumRet_true, zero_div]
  rw [hf0, hf1, hm0, hm1] at h3
  simp only [ucbScore, zero_add] at h3
  exact h3 two_step_tie_witness

theorem sanity_HasScoreTie_pos : HasScoreTie tieConst 1 := by
  refine ⟨2, 1, 1, by omega, by omega, le_rfl, by norm_num, ?_⟩
  simpa [tieConst] using two_step_tie_witness

theorem sanity_HasScoreTie_neg : ¬ HasScoreTie 0 1 := by
  rintro ⟨m, k, q, _, _, hq1, _, heq⟩
  simp only [ucbBonus, zero_mul, add_zero, one_mul] at heq
  have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  linarith

/-- Affirmative sanity test for `fairCoin`. -/
theorem sanity_fairCoin_pos :
    fairCoin Set.univ = 1 :=
  MeasureTheory.measure_univ

/-- Negative sanity test for `fairCoin`. -/
theorem sanity_fairCoin_neg :
    fairCoin Set.univ ≠ 0 := by
  rw [MeasureTheory.measure_univ]
  exact one_ne_zero

/-- Affirmative sanity test for `fairCoinSeq`. -/
theorem sanity_fairCoinSeq_pos :
    fairCoinSeq Set.univ = 1 :=
  MeasureTheory.measure_univ

/-- Negative sanity test for `fairCoinSeq`. -/
theorem sanity_fairCoinSeq_neg :
    fairCoinSeq Set.univ ≠ 0 := by
  rw [MeasureTheory.measure_univ]
  exact one_ne_zero

/-- Affirmative sanity test for `cyclicCoinMeasure`. -/
theorem sanity_cyclicCoinMeasure_pos :
    cyclicCoinMeasure Set.univ = 1 :=
  MeasureTheory.measure_univ

/-- Negative sanity test for `cyclicCoinMeasure`. -/
theorem sanity_cyclicCoinMeasure_neg :
    cyclicCoinMeasure Set.univ ≠ 0 := by
  rw [MeasureTheory.measure_univ]
  exact one_ne_zero

/-- Affirmative sanity test for `uncappedBudget`. -/
theorem sanity_uncappedBudget_pos :
    uncappedBudget (fun _ => false) = 5 := by
  simp [uncappedBudget]

/-- Negative sanity test for `uncappedBudget`. -/
theorem sanity_uncappedBudget_neg :
    uncappedBudget (fun _ => true) ≠ 5 := by
  have h : ∃ step, (fun _ : ℕ => true) step = true := ⟨0, rfl⟩
  simp [uncappedBudget, h]

/-- Affirmative sanity test for `episodeBudget`. -/
theorem sanity_episodeBudget_pos :
    episodeBudget (some 7) (fun _ => true) = 7 := rfl

/-- Negative sanity test for `episodeBudget`. -/
theorem sanity_episodeBudget_neg :
    episodeBudget (some 7) (fun _ => true) ≠ 5 := by
  decide

/-- Affirmative sanity test for `cyclicReward`. -/
theorem sanity_cyclicReward_pos :
    cyclicReward .x1 false = 1 := rfl

/-- Negative sanity test for `cyclicReward`. -/
theorem sanity_cyclicReward_neg :
    cyclicReward .x1 true ≠ 1 := by
  simp [cyclicReward]

/-- Affirmative sanity test for `applyMcUpdatesAux`. -/
theorem sanity_applyMcUpdatesAux_pos :
    (applyMcUpdatesAux .firstVisit [] [(.x1, false, 1)] EpisodeTable.init).N .x1 false = 1 := rfl

/-- Negative sanity test for `applyMcUpdatesAux`. -/
theorem sanity_applyMcUpdatesAux_neg :
    (applyMcUpdatesAux .firstVisit [] [(.x1, false, 1)] EpisodeTable.init).N .x2 false ≠ 1 := by
  decide

/-- Affirmative sanity test for `EpisodeTable.init`. -/
theorem sanity_EpisodeTable_init_pos :
    EpisodeTable.init.N .s false = 0 := rfl

/-- Negative sanity test for `EpisodeTable.init`. -/
theorem sanity_EpisodeTable_init_neg :
    EpisodeTable.init.N .s false ≠ 1 := by
  decide

/-- Affirmative sanity test for `EpisodeTable.Ntot`. -/
theorem sanity_EpisodeTable_Ntot_pos :
    EpisodeTable.init.Ntot .s = 0 := rfl

/-- Negative sanity test for `EpisodeTable.Ntot`. -/
theorem sanity_EpisodeTable_Ntot_neg :
    (addSample EpisodeTable.init .s false 1).Ntot .s ≠ 0 := by
  decide

/-- Affirmative sanity test for `EpisodeTable.mean`. -/
theorem sanity_EpisodeTable_mean_pos :
    (addSample EpisodeTable.init .s false 3).mean .s false = 3 := by
  simp [EpisodeTable.mean, addSample, EpisodeTable.init]

/-- Negative sanity test for `EpisodeTable.mean`. -/
theorem sanity_EpisodeTable_mean_neg :
    (addSample EpisodeTable.init .s false 3).mean .s false ≠ 0 := by
  simp [EpisodeTable.mean, addSample, EpisodeTable.init]

/-- Affirmative sanity test for `traceTotalReward`. -/
theorem sanity_traceTotalReward_pos :
    traceTotalReward [(.x1, false, 1), (.y1, false, 1)] = 2 := by
  simp [traceTotalReward]; norm_num

/-- Negative sanity test for `traceTotalReward`. -/
theorem sanity_traceTotalReward_neg :
    traceTotalReward [(.x1, false, 1)] ≠ 0 := by
  simp [traceTotalReward]

/-- Affirmative sanity test for `addSample`. -/
theorem sanity_addSample_pos :
    (addSample EpisodeTable.init .x1 false 2).N .x1 false = 1 := rfl

/-- Negative sanity test for `addSample`. -/
theorem sanity_addSample_neg :
    (addSample EpisodeTable.init .x1 false 2).N .x1 true ≠ 1 := by
  decide

/-- Affirmative sanity test for `applyMcUpdates`. -/
theorem sanity_applyMcUpdates_pos :
    (applyMcUpdates .firstVisit [(.x1, false, 1)] EpisodeTable.init).N .x1 false = 1 := rfl

/-- Negative sanity test for `applyMcUpdates`. -/
theorem sanity_applyMcUpdates_neg :
    (applyMcUpdates .firstVisit [(.x1, false, 1)] EpisodeTable.init).N .x2 false ≠ 1 := by
  decide

/-- Affirmative sanity test for `cyclicTrans`. -/
theorem sanity_cyclicTrans_pos :
    cyclicTrans .s false (some .x1) = 1 / 2 := rfl

/-- Negative sanity test for `cyclicTrans`. -/
theorem sanity_cyclicTrans_neg :
    cyclicTrans .s false (some .x1) ≠ 0 := by
  simp [cyclicTrans]

/-- Affirmative sanity test for `cyclicExpected`. -/
theorem sanity_cyclicExpected_pos :
    cyclicExpected (fun _ => 0) .s false = 0 := by
  simp [cyclicExpected]

/-- Negative sanity test for `cyclicExpected`. -/
theorem sanity_cyclicExpected_neg :
    cyclicExpected (fun _ => 1) .s false ≠ 0 := by
  simp [cyclicExpected, cyclicTrans]

/-- Affirmative sanity test for `policyValFin`. -/
theorem sanity_policyValFin_pos :
    policyValFin optHistPolicy 0 [] .s = 0 := rfl

/-- Negative sanity test for `policyValFin`. -/
theorem sanity_policyValFin_neg :
    policyValFin optHistPolicy 1 [] .x1 ≠ 0 := by
  simp [policyValFin, optHistPolicy, cyclicReward, cyclicExpected]

/-- Affirmative sanity test for `policyLenFin`. -/
theorem sanity_policyLenFin_pos :
    policyLenFin optHistPolicy 0 [] .s = 0 := rfl

/-- Negative sanity test for `policyLenFin`. -/
theorem sanity_policyLenFin_neg :
    policyLenFin optHistPolicy 1 [] .s ≠ 0 := by
  simp [policyLenFin, optHistPolicy, cyclicExpected]

/-- Affirmative sanity test for `policyVal`. -/
theorem sanity_policyVal_pos :
    policyVal optHistPolicy .w = 0 := by
  have hle : policyVal optHistPolicy .w ≤ 0 := by
    have := (cyclicVStar_optimal_histRandPolicy .w).1.2 ⟨optHistPolicy, rfl⟩
    simpa [cyclicVStar] using this
  have hge : 0 ≤ policyVal optHistPolicy .w := by
    unfold policyVal
    exact le_ciSup_of_le ⟨cyclicVStar .w, by rintro _ ⟨k, rfl⟩; exact policyValFin_le_vStar optHistPolicy k [] .w⟩ 0 (by simp [policyValFin])
  linarith

/-- Negative sanity test for `policyVal`. -/
theorem sanity_policyVal_neg :
    policyVal optHistPolicy .x1 ≠ 0 := by
  intro h0
  have hle : policyValFin optHistPolicy 1 [] .x1 ≤ policyVal optHistPolicy .x1 := by
    unfold policyVal
    exact le_ciSup_of_le ⟨cyclicVStar .x1, by rintro _ ⟨k, rfl⟩; exact policyValFin_le_vStar optHistPolicy k [] .x1⟩ 1 le_rfl
  have h1 : policyValFin optHistPolicy 1 [] .x1 = 1 := by
    simp [policyValFin, optHistPolicy, cyclicReward, cyclicExpected]
  linarith

/-- Affirmative sanity test for `policyLen`. -/
theorem sanity_policyLen_pos :
    0 ≤ policyLen optHistPolicy .s := by
  unfold policyLen
  exact le_ciSup_of_le ⟨cyclicMaxExpLen .s, by rintro _ ⟨k, rfl⟩; exact policyLenFin_le_maxExpLen optHistPolicy k [] .s⟩ 0 (by simp [policyLenFin])

/-- Negative sanity test for `policyLen`. -/
theorem sanity_policyLen_neg :
    policyLen optHistPolicy .s ≠ 0 := by
  intro h0
  have h1 : policyLenFin optHistPolicy 1 [] .s ≤ policyLen optHistPolicy .s := by
    unfold policyLen
    exact le_ciSup_of_le ⟨cyclicMaxExpLen .s, by rintro _ ⟨k, rfl⟩; exact policyLenFin_le_maxExpLen optHistPolicy k [] .s⟩ 1 le_rfl
  have hval : policyLenFin optHistPolicy 1 [] .s = 1 := by
    simp [policyLenFin, optHistPolicy, cyclicExpected]
  linarith

/-- Affirmative sanity test for `optHistPolicy`. -/
theorem sanity_optHistPolicy_pos :
    optHistPolicy.probFalse [] .s = 1 := rfl

/-- Negative sanity test for `optHistPolicy`. -/
theorem sanity_optHistPolicy_neg :
    optHistPolicy.probFalse [] .s ≠ 0 := by
  simp [optHistPolicy]

/-- Affirmative sanity test for `singleBranchCoinMeasure`. -/
theorem sanity_singleBranchCoinMeasure_pos :
    singleBranchCoinMeasure Set.univ = 1 :=
  MeasureTheory.measure_univ

/-- Negative sanity test for `singleBranchCoinMeasure`. -/
theorem sanity_singleBranchCoinMeasure_neg :
    singleBranchCoinMeasure Set.univ ≠ 0 := by
  rw [MeasureTheory.measure_univ]
  exact one_ne_zero

/-- Affirmative sanity test for `certainExitCoinMeasure`. -/
theorem sanity_certainExitCoinMeasure_pos :
    certainExitCoinMeasure Set.univ = 1 :=
  MeasureTheory.measure_univ

/-- Negative sanity test for `certainExitCoinMeasure`. -/
theorem sanity_certainExitCoinMeasure_neg :
    certainExitCoinMeasure Set.univ ≠ 0 := by
  rw [MeasureTheory.measure_univ]
  exact one_ne_zero

/-! ### Hypothesis-satisfiability witnesses and definition sanity tests for R1–R3 additions -/

theorem fairCoinSeq_next_indep_prefix_nonvacuous :
    ∃ (n : ℕ) (_ : Set (Fin n → Bool)) (_ : Bool), True :=
  ⟨1, Set.univ, true, trivial⟩

private lemma exists_pos_no_unit_tie :
    ∃ b : ℝ, 0 < b ∧ ∀ (m k : ℕ), 1 ≤ m → 1 ≤ k →
      1 + ucbBonus b (m + k) m ≠ ucbBonus b (m + k) k := by
  let bad : Set ℝ :=
    ⋃ (p : ℕ × ℕ), {b : ℝ | 1 + ucbBonus b (p.1 + p.2) p.1 = ucbBonus b (p.1 + p.2) p.2}
  have hcount : bad.Countable := by
    refine Set.countable_iUnion (fun p => ?_)
    let c : ℝ := Real.sqrt (Real.log ((p.1 + p.2 : ℕ) : ℝ) / (p.2 : ℝ)) -
      Real.sqrt (Real.log ((p.1 + p.2 : ℕ) : ℝ) / (p.1 : ℝ))
    by_cases hc : c = 0
    · have hempty : {b : ℝ | 1 + ucbBonus b (p.1 + p.2) p.1 = ucbBonus b (p.1 + p.2) p.2} = ∅ := by
        ext b; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        have h1 : b * c = 1 := by
          dsimp only [c]; unfold ucbBonus at h; linarith
        rw [hc, mul_zero] at h1; norm_num at h1
      rw [hempty]; exact Set.countable_empty
    · have hsub : {b : ℝ | 1 + ucbBonus b (p.1 + p.2) p.1 = ucbBonus b (p.1 + p.2) p.2} ⊆ {1 / c} := by
        intro b hb
        simp only [Set.mem_setOf_eq] at hb
        simp only [Set.mem_singleton_iff]
        have h1 : b * c = 1 := by
          dsimp only [c]; unfold ucbBonus at hb; linarith
        exact eq_div_of_mul_eq hc h1
      exact (Set.countable_singleton _).mono hsub
  have hdiff : (Set.Ioi (0 : ℝ) \ bad).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hle : MeasureTheory.volume (Set.Ioi (0 : ℝ)) ≤ MeasureTheory.volume bad :=
      MeasureTheory.measure_mono hempty
    rw [Real.volume_Ioi, hcount.measure_zero] at hle
    exact not_le_of_gt (by simp : (0 : ENNReal) < ⊤) hle
  rcases hdiff with ⟨b, hbpos, hbnot⟩
  refine ⟨b, hbpos, fun m k _ _ heq => hbnot ?_⟩
  exact Set.mem_iUnion.mpr ⟨(m, k), heq⟩

theorem pairing_persistence_of_no_ties_full_nonvacuous :
    ∃ (b : ℝ) (shift : ℝ) (μ : ℝ) (_ : 0 < b) (_ : 0 < μ)
      (x : TwoActionUcbTrace b) (y : TwoActionUcbTrace b)
      (_ : ∀ t, x.ret t = shift + y.ret t)
      (_ : ∀ t, y.act t = true → y.ret t = 0)
      (_ : NoPostInitTie y)
      (_ : Filter.Tendsto (fun n => y.mean n false) Filter.atTop (nhds μ))
      (_ : Filter.Tendsto (fun n => y.count n false) Filter.atTop Filter.atTop)
      (_ : Filter.Tendsto (fun n => y.count n true) Filter.atTop Filter.atTop)
      (a : Bool) (_ : initialPerm x y a = true), True := by
  rcases exists_pos_no_unit_tie with ⟨b, hb, hnotie_b⟩
  have hbdd : ∀ t, |(greedyTrace b 1).ret t| ≤ 1 := by
    intro t; simp only [greedyTrace, greedyRet]; split_ifs <;> norm_num
  have hd0 := twoActionUcbTrace_count_tendsto_atTop hb (by norm_num) (greedyTrace b 1) hbdd false
  have hd1 := twoActionUcbTrace_count_tendsto_atTop hb (by norm_num) (greedyTrace b 1) hbdd true
  refine ⟨b, 0, 1, hb, by norm_num, greedyTrace b 1, greedyTrace b 1,
    fun _ => by simp, ?_, ?_, ?_, hd0, hd1, true, ?_, trivial⟩
  · intro t ht; simp [greedyTrace, greedyRet] at ht ⊢; exact ht
  · intro t ht heq
    have hm0 := greedyTrace_mean_false b 1 t ht
    have hm1 : (greedyTrace b 1).mean t true = 0 := by
      dsimp only [TwoActionUcbTrace.mean, TwoActionUcbTrace.sumRet, TwoActionUcbTrace.count,
        greedyTrace]
      rw [greedy_sumRet_true, zero_div]
    rw [hm0, hm1] at heq
    have hadd : (greedyTrace b 1).count t false + (greedyTrace b 1).count t true = t :=
      greedyTrace_count_add b 1 t
    have hc0 : 1 ≤ (greedyTrace b 1).count t false := greedy_count_false_pos b 1 t ht
    have hc1 : 1 ≤ (greedyTrace b 1).count t true := by
      dsimp only [TwoActionUcbTrace.count, greedyTrace]
      exact Finset.card_pos.mpr
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), greedyAct_one b 1⟩⟩
    set m := (greedyTrace b 1).count t false
    set k := (greedyTrace b 1).count t true
    have hmk : t = m + k := hadd.symm
    simp only [ucbScore, zero_add] at heq
    rw [hmk] at heq
    exact hnotie_b m k hc0 hc1 heq
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    exact (greedyTrace_mean_false b 1 n hn).symm
  · simp [initialPerm, greedyTrace, greedyAct_zero, greedyAct_one]

theorem storedCyclicRun_all_pairs_diverge_nonvacuous :
    ∃ (_ : UpdateRule) (M : Option ℕ) (_ : ∀ m, M = some m → 5 ≤ m) (b : ℝ) (_ : 0 < b), True :=
  ⟨.firstVisit, none, (fun _ h => by cases h), 1, by norm_num, trivial⟩

theorem storedCyclicRun_ae_nonconvergence_nonvacuous :
    ∃ (_ : UpdateRule) (M : Option ℕ) (_ : ∀ m, M = some m → 5 ≤ m) (b : ℝ) (_ : 0 < b), True :=
  ⟨.firstVisit, none, (fun _ h => by cases h), 1, by norm_num, trivial⟩

theorem storedCyclicRun_ae_nonconvergence_algebraic_nonvacuous :
    ∃ (_ : UpdateRule) (M : Option ℕ) (_ : ∀ m, M = some m → 5 ≤ m) (b : ℝ) (_ : 0 < b)
      (_ : IsAlgebraic ℚ b), True :=
  ⟨.everyVisit, some 5, fun _ h => by cases h; exact le_rfl, 1, by norm_num, isAlgebraic_one, trivial⟩

theorem storedSingleBranchRun_ae_full_nonvacuous :
    ∃ (_ : UpdateRule) (M : Option ℕ) (_ : ∀ m, M = some m → 4 ≤ m) (b : ℝ) (_ : 0 < b)
      (_ : IsAlgebraic ℚ b), True :=
  ⟨.firstVisit, some 4, fun _ h => by cases h; exact le_rfl, 1, by norm_num, isAlgebraic_one, trivial⟩

theorem storedCertainExitRun_ae_full_nonvacuous :
    ∃ (_ : UpdateRule) (M : Option ℕ) (_ : ∀ m, M = some m → 6 ≤ m) (b : ℝ) (_ : 0 < b), True :=
  ⟨.firstVisit, some 6, fun _ h => by cases h; exact le_rfl, 1, by norm_num, trivial⟩

theorem sanity_policySurviveProb_pos :
    policySurviveProb optHistPolicy 1 [] .w = 1 / 2 := by
  simpa using policySurviveProb_w optHistPolicy 1 []

theorem sanity_policySurviveProb_neg :
    policySurviveProb optHistPolicy 1 [] .w ≠ 0 := by
  rw [sanity_policySurviveProb_pos]; norm_num

theorem sanity_policyReachWProb_pos :
    policyReachWProb optHistPolicy 5 [] .s = 1 :=
  policyReachWProb_ge_five optHistPolicy 0 [] .s

theorem sanity_policyReachWProb_neg :
    policyReachWProb optHistPolicy 0 [] .s ≠ 1 := by
  simp [policyReachWProb]

theorem sanity_policyRevisitWProb_pos :
    policyRevisitWProb optHistPolicy 6 [] .s = 1 / 2 :=
  policyRevisitWProb_ge_six optHistPolicy 0 [] .s

theorem sanity_policyRevisitWProb_neg :
    policyRevisitWProb optHistPolicy 0 [] .s ≠ 1 / 2 := by
  simp [policyRevisitWProb]

theorem sanity_isBranch1State_pos : isBranch1State .x1 := trivial

theorem sanity_isBranch1State_neg : ¬ isBranch1State .x2 := fun h => h

theorem sanity_preWRank_pos : preWRank .s = 5 := rfl

theorem sanity_preWRank_neg : preWRank .w ≠ 5 := by decide

theorem sanity_McUcbState_init_pos :
    (McUcbState.init (fun _ => false)).pol .s = false := rfl

theorem sanity_McUcbState_init_neg :
    (McUcbState.init (fun _ => false)).pol .s ≠ true := by decide

theorem sanity_updateVisitedPolicy_pos :
    updateVisitedPolicy 1 EpisodeTable.init true .s = false := by
  simp [updateVisitedPolicy, EpisodeTable.init]

theorem sanity_updateVisitedPolicy_neg :
    updateVisitedPolicy 1 EpisodeTable.init true .s ≠ true := by
  simp [updateVisitedPolicy, EpisodeTable.init]

theorem sanity_nextStoredStep_pos :
    (nextStoredStep (fun _ => false) none EpisodeTable.init
      false (fun _ => false) (fun _ => false) (fun _ => true) [] .s 0).2 = some (.x1, 0) := rfl

theorem sanity_nextStoredStep_neg :
    (nextStoredStep (fun _ => false) none EpisodeTable.init
      false (fun _ => false) (fun _ => false) (fun _ => true) [] .s 0).2 ≠ none := by decide

theorem sanity_generateStoredTraceAux_pos :
    generateStoredTraceAux (fun _ => false) none EpisodeTable.init
      false (fun _ => false) (fun _ => false) (fun _ => true) 0 [] .s 0 = [] := rfl

theorem sanity_generateStoredTraceAux_neg :
    generateStoredTraceAux (fun _ => false) none EpisodeTable.init
      false (fun _ => false) (fun _ => false) (fun _ => true) 1 [] .s 0 ≠ [] := by
  simp [generateStoredTraceAux, nextStoredStep]

theorem sanity_runStoredEpisode_pos :
    (runStoredEpisode .firstVisit (some 5) 1 (fun _ _ _ => false) none
      (McUcbState.init (fun _ => false))
      false (fun _ => false) (fun _ => false) (fun _ => true)).tbl.N .x1 false = 1 := by
  simp [runStoredEpisode, episodeBudget, generateStoredTraceAux, nextStoredStep,
    McUcbState.init, EpisodeTable.init, applyMcUpdates, applyMcUpdatesAux, addSample]

theorem sanity_runStoredEpisode_neg :
    (runStoredEpisode .firstVisit (some 5) 1 (fun _ _ _ => false) none
      (McUcbState.init (fun _ => false))
      false (fun _ => false) (fun _ => false) (fun _ => true)).tbl.N .x2 false ≠ 1 := by
  simp [runStoredEpisode, episodeBudget, generateStoredTraceAux, nextStoredStep,
    McUcbState.init, EpisodeTable.init, applyMcUpdates, applyMcUpdatesAux, addSample]

theorem sanity_storedCyclicRun_pos :
    (storedCyclicRun .firstVisit (some 5) 1 (fun _ => false) (fun _ _ _ => false) none
      (fun _ => false, fun _ => false, fun _ => false, fun _ _ => true) 0).tbl.N .s false = 0 := rfl

theorem sanity_storedCyclicRun_neg :
    (storedCyclicRun .firstVisit (some 5) 1 (fun _ => false) (fun _ _ _ => false) none
      (fun _ => false, fun _ => false, fun _ => false, fun _ _ => true) 1).tbl.N .s false ≠ 0 := by
  simp [storedCyclicRun, runStoredEpisode, episodeBudget, generateStoredTraceAux, nextStoredStep,
    McUcbState.init, EpisodeTable.init, applyMcUpdates, applyMcUpdatesAux, addSample]

theorem sanity_runStoredSingleBranchEpisode_pos :
    (runStoredSingleBranchEpisode .firstVisit (some 4) 1 (fun _ _ _ => false) none
      (McUcbState.init (fun _ => false)) (fun _ => false) (fun _ => true)).tbl.N .x1 false = 1 := by
  simp [runStoredSingleBranchEpisode, episodeBudget, generateStoredTraceAux, nextStoredStep,
    McUcbState.init, EpisodeTable.init, applyMcUpdates, applyMcUpdatesAux, addSample]

theorem sanity_runStoredSingleBranchEpisode_neg :
    (runStoredSingleBranchEpisode .firstVisit (some 4) 1 (fun _ _ _ => false) none
      (McUcbState.init (fun _ => false)) (fun _ => false) (fun _ => true)).tbl.N .x2 false ≠ 1 := by
  simp [runStoredSingleBranchEpisode, episodeBudget, generateStoredTraceAux, nextStoredStep,
    McUcbState.init, EpisodeTable.init, applyMcUpdates, applyMcUpdatesAux, addSample]

theorem sanity_storedSingleBranchRun_pos :
    (storedSingleBranchRun .firstVisit (some 4) 1 (fun _ => false) (fun _ _ _ => false) none
      (fun _ => false, fun _ _ => true) 0).tbl.N .x1 false = 0 := rfl

theorem sanity_storedSingleBranchRun_neg :
    (storedSingleBranchRun .firstVisit (some 4) 1 (fun _ => false) (fun _ _ _ => false) none
      (fun _ => false, fun _ _ => true) 1).tbl.N .x1 false ≠ 0 := by
  simp [storedSingleBranchRun, runStoredSingleBranchEpisode, episodeBudget, generateStoredTraceAux,
    nextStoredStep, McUcbState.init, EpisodeTable.init, applyMcUpdates, applyMcUpdatesAux, addSample]

theorem sanity_certainExitTrans_pos :
    certainExitTrans .w false none = 1 := rfl

theorem sanity_certainExitTrans_neg :
    certainExitTrans .w false (some .w) ≠ 1 := by
  simp [certainExitTrans]

theorem sanity_certainExitExpected_pos :
    certainExitExpected (fun _ => 1) .w false = 0 := by
  simp [certainExitExpected, certainExitTrans]

theorem sanity_certainExitExpected_neg :
    certainExitExpected (fun _ => 1) .s false ≠ 0 := by
  simp [certainExitExpected, certainExitTrans, cyclicTrans]

theorem sanity_certainExitPolicyValFin_pos :
    certainExitPolicyValFin optHistPolicy 0 [] .s = 0 := rfl

theorem sanity_certainExitPolicyValFin_neg :
    certainExitPolicyValFin optHistPolicy 1 [] .x1 ≠ 0 := by
  simp [certainExitPolicyValFin, optHistPolicy, cyclicReward, certainExitExpected]

theorem sanity_certainExitPolicyLenFin_pos :
    certainExitPolicyLenFin optHistPolicy 0 [] .s = 0 := rfl

theorem sanity_certainExitPolicyLenFin_neg :
    certainExitPolicyLenFin optHistPolicy 1 [] .s ≠ 0 := by
  simp [certainExitPolicyLenFin, optHistPolicy, certainExitExpected]

theorem sanity_certainExitPolicyVal_pos :
    certainExitPolicyVal optHistPolicy .w = 0 := by
  have h := (certainExit_mdp_properties.2.2.2.2.1 .w).1
  have hle : certainExitPolicyVal optHistPolicy .w ≤ 0 := by
    simpa [cyclicVStar] using h.2 ⟨optHistPolicy, rfl⟩
  have hge : 0 ≤ certainExitPolicyVal optHistPolicy .w := by
    unfold certainExitPolicyVal
    have hbdd : BddAbove (Set.range (fun k : ℕ => certainExitPolicyValFin optHistPolicy k [] .w)) := by
      refine ⟨0, ?_⟩; rintro _ ⟨k, rfl⟩
      cases k <;> simp [certainExitPolicyValFin, cyclicReward, certainExitExpected, certainExitTrans]
    exact le_ciSup_of_le hbdd 0 (by simp [certainExitPolicyValFin])
  linarith

theorem sanity_certainExitPolicyVal_neg :
    certainExitPolicyVal optHistPolicy .x1 ≠ 0 := by
  intro h0
  have hbdd : BddAbove (Set.range (fun k : ℕ => certainExitPolicyValFin optHistPolicy k [] .x1)) := by
    refine ⟨cyclicVStar .x1, ?_⟩; rintro _ ⟨k, rfl⟩
    dsimp only
    rw [certainExitPolicyValFin_eq_cyclic]
    exact policyValFin_le_vStar optHistPolicy k [] .x1
  have h1 : certainExitPolicyValFin optHistPolicy 1 [] .x1 ≤ certainExitPolicyVal optHistPolicy .x1 :=
    le_ciSup_of_le hbdd 1 le_rfl
  have hval : certainExitPolicyValFin optHistPolicy 1 [] .x1 = 1 := by
    simp [certainExitPolicyValFin, optHistPolicy, cyclicReward, certainExitExpected]
  linarith

theorem sanity_certainExitPolicyLen_pos :
    certainExitPolicyLen optHistPolicy .s ≤ 6 :=
  ((certainExit_mdp_properties.2.2.2.2.1 .s).2.2.2 optHistPolicy).1

theorem sanity_certainExitPolicyLen_neg :
    certainExitPolicyLen optHistPolicy .s ≠ 0 := by
  intro h0
  have hbdd : BddAbove (Set.range (fun k : ℕ => certainExitPolicyLenFin optHistPolicy k [] .s)) := by
    refine ⟨6, ?_⟩; rintro _ ⟨k, rfl⟩
    dsimp only
    have h := certainExitPolicyLenFin_le_rank optHistPolicy k [] .s
    simp only [preWRank] at h
    norm_num at h
    exact h
  have h1 : certainExitPolicyLenFin optHistPolicy 1 [] .s ≤ certainExitPolicyLen optHistPolicy .s :=
    le_ciSup_of_le hbdd 1 le_rfl
  have hval : certainExitPolicyLenFin optHistPolicy 1 [] .s = 1 := by
    simp [certainExitPolicyLenFin, optHistPolicy, certainExitExpected]
  linarith

theorem sanity_certainExitPolicySurviveProb_pos :
    certainExitPolicySurviveProb optHistPolicy 6 [] .s = 0 :=
  ((certainExit_mdp_properties.2.2.2.2.1 .s).2.2.2 optHistPolicy).2 0

theorem sanity_certainExitPolicySurviveProb_neg :
    certainExitPolicySurviveProb optHistPolicy 0 [] .s ≠ 0 := by
  simp [certainExitPolicySurviveProb]

theorem sanity_storedCertainExitRun_pos :
    (storedCertainExitRun .firstVisit (some 6) 1 (fun _ => false) (fun _ _ _ => false) none
      (fun _ => false, fun _ => false, fun _ => false) 0).tbl.N .s false = 0 := rfl

theorem sanity_storedCertainExitRun_neg :
    (storedCertainExitRun .firstVisit (some 6) 1 (fun _ => false) (fun _ _ _ => false) none
      (fun _ => false, fun _ => false, fun _ => false) 1).tbl.N .s false ≠ 0 := by
  simp [storedCertainExitRun, storedCyclicRun, runStoredEpisode, episodeBudget,
    generateStoredTraceAux, nextStoredStep, McUcbState.init, EpisodeTable.init,
    applyMcUpdates, applyMcUpdatesAux, addSample]

end McUcbCounterexample
