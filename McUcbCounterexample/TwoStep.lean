/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import McUcbCounterexample.Asymptotics
public import McUcbCounterexample.Pairing
public import McUcbCounterexample.Transcendence

set_option autoImplicit false

@[expose] public section

namespace McUcbCounterexample

lemma mean_bounds_of_ret_bounds {b d : ℝ} (tr : TwoActionUcbTrace b)
    (hret : ∀ t, 0 ≤ tr.ret t ∧ tr.ret t ≤ d) {t : ℕ} (ht : 2 ≤ t) (a : Bool) :
    0 ≤ tr.mean t a ∧ tr.mean t a ≤ d := by
  unfold TwoActionUcbTrace.mean TwoActionUcbTrace.sumRet
  have hpos : (0 : ℝ) < (tr.count t a : ℝ) := Nat.cast_pos.mpr (count_pos_of_two_le tr ht a)
  constructor
  · apply div_nonneg _ (le_of_lt hpos)
    exact Finset.sum_nonneg (fun j _ => (hret j).1)
  · rw [div_le_iff₀ hpos]
    calc ∑ j ∈ (Finset.range t).filter (fun j => tr.act j = a), tr.ret j
        ≤ ∑ _j ∈ (Finset.range t).filter (fun j => tr.act j = a), d :=
          Finset.sum_le_sum (fun j _ => (hret j).2)
      _ = d * (tr.count t a : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

lemma count_tendsto_atTop_of_bounded {b d : ℝ} (hb : 0 < b)
    (tr : TwoActionUcbTrace b) (hret : ∀ t, 0 ≤ tr.ret t ∧ tr.ret t ≤ d) (a : Bool) :
    Filter.Tendsto (fun n => tr.count n a) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  by_contra hnot
  push Not at hnot
  have hbdd : ∀ n, tr.count n a ≤ M := by
    intro n
    rcases hnot n with ⟨k, hnk, hk⟩
    exact le_trans (count_mono tr a hnk) (le_of_lt hk)
  have hmax : ∃ N ≥ 2, ∀ t ≥ N, tr.count t a = tr.count N a := by
    have hset : (Set.range (fun n => tr.count n a)).Finite :=
      Set.Finite.subset (Set.finite_le_nat M) (by rintro _ ⟨n, rfl⟩; exact hbdd n)
    have hne : (Set.range (fun n => tr.count n a)).Nonempty := ⟨tr.count 0 a, 0, rfl⟩
    let K := hset.toFinset.max' (hset.toFinset_nonempty.mpr hne)
    have hK_mem : K ∈ Set.range (fun n => tr.count n a) :=
      hset.mem_toFinset.mp (Finset.max'_mem _ _)
    rcases hK_mem with ⟨N₀, hN₀⟩
    refine ⟨max 2 N₀, le_max_left _ _, fun t ht => ?_⟩
    have h1 : K ≤ tr.count (max 2 N₀) a := hN₀ ▸ count_mono tr a (le_max_right _ _)
    have h2 : tr.count (max 2 N₀) a ≤ tr.count t a := count_mono tr a ht
    have h3 : tr.count t a ≤ K :=
      Finset.le_max' _ _ (hset.mem_toFinset.mpr ⟨t, rfl⟩)
    omega
  rcases hmax with ⟨N, hN2, hconst⟩
  set K := tr.count N a
  have hKpos : 0 < K := count_pos_of_two_le tr hN2 a
  have hKpos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hdiv_top : Filter.Tendsto (fun t : ℕ => b * Real.sqrt (Real.log (t : ℝ) / (K : ℝ)))
      Filter.atTop Filter.atTop := by
    apply Filter.Tendsto.const_mul_atTop hb
    apply Filter.Tendsto.comp Real.tendsto_sqrt_atTop
    exact Filter.Tendsto.atTop_div_const hKpos_r
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsmall : Filter.Tendsto (fun t : ℕ => b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2)))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun t : ℕ => Real.log (t : ℝ) / ((t : ℝ) / 2))
        Filter.atTop (nhds 0) := by
      have : (fun t : ℕ => Real.log (t : ℝ) / ((t : ℝ) / 2)) =
          (fun t : ℕ => 2 * (Real.log (t : ℝ) / (t : ℝ))) := by ext t; ring
      rw [this]
      simpa using tendsto_log_div_nat.const_mul 2
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h0
    simp only [Real.sqrt_zero] at hsqrt
    simpa using hsqrt.const_mul b
  have hev1 := hdiv_top.eventually (Filter.eventually_gt_atTop (d + 1))
  have hev2 := hsmall.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hev := (hev1.and hev2).and (Filter.eventually_ge_atTop (max N (2 * K + 2)))
  rcases hev.exists with ⟨t, ⟨h1, h2⟩, ht_ge⟩
  have htN : N ≤ t := le_trans (le_max_left _ _) ht_ge
  have ht2 : 2 ≤ t := le_trans hN2 htN
  have hcnt_a : tr.count t a = K := hconst t htN
  have hact_na : tr.act t = !a := by
    have hsucc := hconst (t + 1) (by omega)
    rw [count_succ, hcnt_a] at hsucc
    by_cases h : tr.act t = a
    · simp [h] at hsucc
    · cases ha : a <;> cases ht' : tr.act t <;> simp_all
  have hucb := tr.ucb_rule t ht2
  change ucbScore b (tr.mean t (!(tr.act t))) t (tr.count t (!(tr.act t))) ≤
    ucbScore b (tr.mean t (tr.act t)) t (tr.count t (tr.act t)) at hucb
  rw [hact_na, Bool.not_not, hcnt_a] at hucb
  unfold ucbScore ucbBonus at hucb
  have hmb_a := mean_bounds_of_ret_bounds tr hret ht2 a
  have hmb_na := mean_bounds_of_ret_bounds tr hret ht2 (!a)
  have hcnt_na : (t : ℝ) / 2 ≤ (tr.count t (!a) : ℝ) := by
    have hsum := count_add_count tr t
    have h2K : 2 * K + 2 ≤ t := le_trans (le_max_right _ _) ht_ge
    have hna_nat : t - K = tr.count t (!a) := by
      cases a <;> simp at hcnt_a ⊢ <;> omega
    have : (t : ℝ) / 2 ≤ ((t - K : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : 2 * (K : ℝ) + 2 ≤ (t : ℝ) := by exact_mod_cast h2K
      linarith
    rwa [hna_nat] at this
  have hlogt_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
  have hbon_le : b * Real.sqrt (Real.log (t : ℝ) / (tr.count t (!a) : ℝ)) ≤
      b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2)) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hb)
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_left hlogt_nn (by positivity) hcnt_na
  linarith

lemma two_step_y_asymp {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (y : TwoActionUcbTrace b)
    (hy0 : ∀ t, y.act t = false → y.ret t = d)
    (hy1 : ∀ t, y.act t = true → y.ret t = 0) :
    Filter.Tendsto (fun n => (y.count n true : ℝ) / ((b / d) ^ 2 * Real.log (n : ℝ)))
      Filter.atTop (nhds 1) := by
  have hy_ret_bounds : ∀ t, 0 ≤ y.ret t ∧ y.ret t ≤ d := by
    intro t
    cases h : y.act t
    · rw [hy0 t h]; exact ⟨le_of_lt hd, le_refl d⟩
    · rw [hy1 t h]; exact ⟨le_refl 0, le_of_lt hd⟩
  have hmean0 : Filter.Tendsto (fun n => y.mean n false) Filter.atTop (nhds d) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    unfold TwoActionUcbTrace.mean TwoActionUcbTrace.sumRet
    have hsum : ∑ j ∈ (Finset.range n).filter (fun j => y.act j = false), y.ret j =
        (y.count n false : ℝ) * d := by
      have : ∑ j ∈ (Finset.range n).filter (fun j => y.act j = false), y.ret j =
          ∑ _j ∈ (Finset.range n).filter (fun j => y.act j = false), d :=
        Finset.sum_congr rfl (fun j hj => hy0 j (Finset.mem_filter.mp hj).2)
      rw [this, Finset.sum_const, nsmul_eq_mul]; rfl
    rw [hsum]
    have hne : (y.count n false : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (count_pos_of_two_le y hn false))
    field_simp
  exact zero_action_asymptotic_count hb hd y hy1 hmean0
    (count_tendsto_atTop_of_bounded hb y hy_ret_bounds false)
    (count_tendsto_atTop_of_bounded hb y hy_ret_bounds true)

/-- Section 5 (C5, persistent branch): under persistent pairing in the two-step setup,
the action `a` paired with action `true` at `y` has constant empirical mean `0` whenever
`0 < x.count t a` and asymptotic pull count `(b / d)^2 log n`. -/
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
  constructor
  · exact paired_zero_action_mean_const x y (fun t => by rw [zero_add]; exact hret t) hy1 hp a ha
  · have hcnt : ∀ n, x.count n a = y.count n true := fun n => by
      rw [count_eq_of_paired x y n (fun j _ => hp j) a, ha]
    simp_rw [hcnt]
    exact two_step_y_asymp hb hd y hy0 hy1

/-- Section 5 (C5, tie witness): exact post-initialization score tie at round `n = 3`
with counts `m = 2, k = 1` and `d = 1`. -/
theorem two_step_tie_witness :
    let c : ℝ := 1 / ((1 - 1 / Real.sqrt 2) * Real.sqrt (Real.log 3))
    1 + ucbBonus c 3 2 = ucbBonus c 3 1 := by
  intro c
  unfold ucbBonus
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hsqlog3 : Real.sqrt (Real.log (3 : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlog3)
  have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := by linarith
  have hsub_ne : 1 - 1 / Real.sqrt 2 ≠ 0 := by
    intro h
    have : 1 / Real.sqrt 2 = 1 := by linarith
    rw [div_eq_one_iff_eq hsq2_ne] at this
    linarith
  norm_num
  dsimp only [c]
  field_simp
  ring

/-- Number of rounds `< t` where `x` chose `a` and `y` chose `false` (return `d`). -/
def goodCount {b : ℝ} (x y : TwoActionUcbTrace b) (t : ℕ) (a : Bool) : ℕ :=
  ((Finset.range t).filter (fun j => x.act j = a ∧ y.act j = false)).card

/-- Number of rounds `< t` where `x` chose `a` and `y` chose `true` (return `0`). -/
def zeroCount {b : ℝ} (x y : TwoActionUcbTrace b) (t : ℕ) (a : Bool) : ℕ :=
  ((Finset.range t).filter (fun j => x.act j = a ∧ y.act j = true)).card

lemma goodCount_add_zeroCount {b : ℝ} (x y : TwoActionUcbTrace b) (t : ℕ) (a : Bool) :
    goodCount x y t a + zeroCount x y t a = x.count t a := by
  unfold goodCount zeroCount TwoActionUcbTrace.count
  have hdisj : Disjoint ((Finset.range t).filter (fun j => x.act j = a ∧ y.act j = false))
      ((Finset.range t).filter (fun j => x.act j = a ∧ y.act j = true)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact Bool.false_ne_true (h1.2.symm.trans h2.2)
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext j
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro (⟨hj, ha, _⟩ | ⟨hj, ha, _⟩) <;> exact ⟨hj, ha⟩
  · rintro ⟨hj, ha⟩
    cases hy : y.act j
    · exact Or.inl ⟨hj, ha, rfl⟩
    · exact Or.inr ⟨hj, ha, rfl⟩

lemma zeroCount_le_y_count {b : ℝ} (x y : TwoActionUcbTrace b) (t : ℕ) (a : Bool) :
    zeroCount x y t a ≤ y.count t true := by
  unfold zeroCount TwoActionUcbTrace.count
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, hj.2.2⟩

lemma goodCount_mono {b : ℝ} (x y : TwoActionUcbTrace b) (a : Bool) :
    Monotone (fun t => goodCount x y t a) := by
  intro m n hmn
  unfold goodCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmn))

lemma goodCount_succ {b : ℝ} (x y : TwoActionUcbTrace b) (t : ℕ) (a : Bool) :
    goodCount x y (t + 1) a = goodCount x y t a + if x.act t = a ∧ y.act t = false then 1 else 0 := by
  unfold goodCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp
  · simp

lemma x_mean_eq_sub_zeroCount {b d : ℝ} (x y : TwoActionUcbTrace b)
    (hret : ∀ t, x.ret t = y.ret t)
    (hy0 : ∀ t, y.act t = false → y.ret t = d)
    (hy1 : ∀ t, y.act t = true → y.ret t = 0)
    {t : ℕ} (ht : 2 ≤ t) (a : Bool) :
    x.mean t a = d - d * (zeroCount x y t a : ℝ) / (x.count t a : ℝ) := by
  unfold TwoActionUcbTrace.mean TwoActionUcbTrace.sumRet
  have hsum : ∑ j ∈ (Finset.range t).filter (fun j => x.act j = a), x.ret j =
      d * (goodCount x y t a : ℝ) := by
    have hsplit : (Finset.range t).filter (fun j => x.act j = a) =
        (Finset.range t).filter (fun j => x.act j = a ∧ y.act j = false) ∪
        (Finset.range t).filter (fun j => x.act j = a ∧ y.act j = true) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hj, ha⟩; cases hy : y.act j
        · exact Or.inl ⟨hj, ha, rfl⟩
        · exact Or.inr ⟨hj, ha, rfl⟩
      · rintro (⟨hj, ha, _⟩ | ⟨hj, ha, _⟩) <;> exact ⟨hj, ha⟩
    have hdisj : Disjoint ((Finset.range t).filter (fun j => x.act j = a ∧ y.act j = false))
        ((Finset.range t).filter (fun j => x.act j = a ∧ y.act j = true)) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; exact Bool.false_ne_true (h1.2.symm.trans h2.2)
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : ∑ j ∈ (Finset.range t).filter (fun j => x.act j = a ∧ y.act j = false), x.ret j =
        d * (goodCount x y t a : ℝ) := by
      have : ∑ j ∈ (Finset.range t).filter (fun j => x.act j = a ∧ y.act j = false), x.ret j =
          ∑ _j ∈ (Finset.range t).filter (fun j => x.act j = a ∧ y.act j = false), d :=
        Finset.sum_congr rfl (fun j hj => by rw [hret j, hy0 j (Finset.mem_filter.mp hj).2.2])
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
    have h2 : ∑ j ∈ (Finset.range t).filter (fun j => x.act j = a ∧ y.act j = true), x.ret j = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [hret j, hy1 j (Finset.mem_filter.mp hj).2.2])
    rw [h1, h2, add_zero]
  rw [hsum]
  have hadd : (goodCount x y t a : ℝ) + (zeroCount x y t a : ℝ) = (x.count t a : ℝ) := by
    exact_mod_cast goodCount_add_zeroCount x y t a
  have hpos : (x.count t a : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (count_pos_of_two_le x ht a))
  have hgood : (goodCount x y t a : ℝ) = (x.count t a : ℝ) - (zeroCount x y t a : ℝ) := by linarith
  rw [hgood]
  field_simp

lemma tendsto_log_sq_div_sqrt :
    Filter.Tendsto (fun t : ℕ => (Real.log (t : ℝ)) ^ 2 / Real.sqrt (t : ℝ))
      Filter.atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero
  have h2 : Filter.Tendsto (fun x : ℝ => (Real.log x / x ^ ((1 : ℝ) / 4)) * (Real.log x / x ^ ((1 : ℝ) / 4)))
      Filter.atTop (nhds 0) := by simpa using h.mul h
  apply (h2.comp tendsto_natCast_atTop_atTop).congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hrpow : (t : ℝ) ^ ((1 : ℝ) / 4) * (t : ℝ) ^ ((1 : ℝ) / 4) = (t : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add ht_pos]; norm_num
  show (Real.log (t : ℝ) / (t : ℝ) ^ ((1 : ℝ) / 4)) * (Real.log (t : ℝ) / (t : ℝ) ^ ((1 : ℝ) / 4)) =
    (Real.log (t : ℝ)) ^ 2 / Real.sqrt (t : ℝ)
  rw [div_mul_div_comm, ← sq, hrpow, Real.sqrt_eq_rpow]

lemma tendsto_log_cube_div_sqrt :
    Filter.Tendsto (fun t : ℕ => (Real.log (t : ℝ)) ^ 3 / Real.sqrt (t : ℝ))
      Filter.atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).tendsto_div_nhds_zero
  have h3 : Filter.Tendsto (fun x : ℝ =>
      (Real.log x / x ^ ((1 : ℝ) / 6)) * (Real.log x / x ^ ((1 : ℝ) / 6)) * (Real.log x / x ^ ((1 : ℝ) / 6)))
      Filter.atTop (nhds 0) := by simpa using (h.mul h).mul h
  apply (h3.comp tendsto_natCast_atTop_atTop).congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hrpow : (t : ℝ) ^ ((1 : ℝ) / 6) * (t : ℝ) ^ ((1 : ℝ) / 6) * (t : ℝ) ^ ((1 : ℝ) / 6) =
      (t : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; norm_num
  show (Real.log (t : ℝ) / (t : ℝ) ^ ((1 : ℝ) / 6)) * (Real.log (t : ℝ) / (t : ℝ) ^ ((1 : ℝ) / 6)) *
    (Real.log (t : ℝ) / (t : ℝ) ^ ((1 : ℝ) / 6)) = (Real.log (t : ℝ)) ^ 3 / Real.sqrt (t : ℝ)
  rw [div_mul_div_comm, div_mul_div_comm, hrpow, Real.sqrt_eq_rpow]
  ring

lemma tendsto_sqrt_log_div_half_mul_log :
    Filter.Tendsto (fun t : ℕ => Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2)) * Real.log (t : ℝ))
      Filter.atTop (nhds 0) := by
  have hlog1_ev : ∀ᶠ t : ℕ in Filter.atTop, 1 ≤ Real.log (t : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop 1)
  apply squeeze_zero' (g := fun t : ℕ => Real.sqrt 2 * ((Real.log (t : ℝ)) ^ 2 / Real.sqrt (t : ℝ)))
  · filter_upwards [Filter.eventually_ge_atTop 2] with t ht
    exact mul_nonneg (Real.sqrt_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega)))
  · filter_upwards [hlog1_ev, Filter.eventually_ge_atTop 3] with t hge1 ht
    have hlog : 0 ≤ Real.log (t : ℝ) := by linarith
    have hsq : Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2)) =
        Real.sqrt 2 * Real.sqrt (Real.log (t : ℝ)) / Real.sqrt (t : ℝ) := by
      have : Real.log (t : ℝ) / ((t : ℝ) / 2) = 2 * Real.log (t : ℝ) / (t : ℝ) := by ring
      rw [this, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
    rw [hsq]
    have hlog1 : Real.sqrt (Real.log (t : ℝ)) ≤ Real.log (t : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    calc Real.sqrt 2 * Real.sqrt (Real.log (t : ℝ)) / Real.sqrt (t : ℝ) * Real.log (t : ℝ)
        ≤ Real.sqrt 2 * Real.log (t : ℝ) / Real.sqrt (t : ℝ) * Real.log (t : ℝ) := by gcongr
      _ = Real.sqrt 2 * ((Real.log (t : ℝ)) ^ 2 / Real.sqrt (t : ℝ)) := by ring
  · simpa using tendsto_log_sq_div_sqrt.const_mul (Real.sqrt 2)

lemma tendsto_log_div_half_mul_log :
    Filter.Tendsto (fun t : ℕ => (Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))) ^ 2 * Real.log (t : ℝ))
      Filter.atTop (nhds 0) := by
  apply squeeze_zero' (g := fun t : ℕ => 2 * ((Real.log (t : ℝ)) ^ 2 / Real.sqrt (t : ℝ)))
  · filter_upwards [Filter.eventually_ge_atTop 2] with t ht
    exact mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega)))
  · filter_upwards [Filter.eventually_ge_atTop 3] with t ht
    have hlog : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
    rw [Real.sq_sqrt (by positivity)]
    have ht_ge_sq : Real.sqrt (t : ℝ) ≤ (t : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
      nlinarith
    have hsqt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < t by omega))
    calc Real.log (t : ℝ) / ((t : ℝ) / 2) * Real.log (t : ℝ)
        = 2 * ((Real.log (t : ℝ)) ^ 2 / (t : ℝ)) := by ring
      _ ≤ 2 * ((Real.log (t : ℝ)) ^ 2 / Real.sqrt (t : ℝ)) := by gcongr
  · simpa using tendsto_log_sq_div_sqrt.const_mul 2

/-- Under a departure from initial pairing, both actions at `x` eventually receive at least
one `d`-return. -/
lemma exists_good_of_departure {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (x y : TwoActionUcbTrace b)
    (hret : ∀ t, x.ret t = y.ret t)
    (hy0 : ∀ t, y.act t = false → y.ret t = d)
    (hy1 : ∀ t, y.act t = true → y.ret t = 0)
    (hdep : ∃ t, initialPerm x y (x.act t) ≠ y.act t) :
    ∀ a : Bool, ∃ t₁, 1 ≤ goodCount x y t₁ a := by
  intro a
  by_cases ha : initialPerm x y a = false
  · refine ⟨2, ?_⟩
    unfold goodCount
    apply Finset.card_pos.mpr
    by_cases h0 : x.act 0 = a
    · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0, ?_⟩⟩
      rw [← initialPerm_act_zero x y, h0, ha]
    · have h1 : x.act 1 = a := by
        cases a <;> cases hx0 : x.act 0 <;> cases hx1 : x.act 1 <;>
          have := x.init_distinct <;> simp_all
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1, ?_⟩⟩
      rw [← initialPerm_act_one x y, h1, ha]
  · have ha_true : initialPerm x y a = true := by cases h : initialPerm x y a <;> simp_all
    by_contra hno
    push Not at hno
    have hgood0 : ∀ t, goodCount x y t a = 0 := fun t => Nat.lt_one_iff.mp (hno t)
    have hx_imp_y : ∀ t, x.act t = a → y.act t = true := by
      intro t hxt
      by_contra hyt
      have hyt_f : y.act t = false := by cases h : y.act t <;> simp_all
      have hpos : 1 ≤ goodCount x y (t + 1) a := by
        rw [goodCount_succ]; simp [hxt, hyt_f]
      have := hgood0 (t + 1); omega
    rcases hdep with ⟨t₀, ht₀⟩
    have ht₀_x : x.act t₀ = !a := by
      by_contra hne
      have hxa : x.act t₀ = a := by cases a <;> cases h : x.act t₀ <;> simp_all
      exact ht₀ (by rw [hxa, ha_true, hx_imp_y t₀ hxa])
    have ht₀_y : y.act t₀ = true := by
      have hna : initialPerm x y (!a) = false := by rw [initialPerm_not, ha_true]; rfl
      rw [ht₀_x, hna] at ht₀
      cases h : y.act t₀ <;> simp_all
    have hcnt_lt : ∀ t > t₀, x.count t a + 1 ≤ y.count t true := by
      intro t ht
      have hsub : insert t₀ ((Finset.range t).filter (fun j => x.act j = a)) ⊆
          (Finset.range t).filter (fun j => y.act j = true) := by
        intro j hj
        rw [Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht₀_y⟩
        · rw [Finset.mem_filter] at hj ⊢
          exact ⟨hj.1, hx_imp_y j hj.2⟩
      have hnotmem : t₀ ∉ (Finset.range t).filter (fun j => x.act j = a) := by
        rw [Finset.mem_filter]; intro h; rw [ht₀_x] at h; cases a <;> simp at h
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotmem] at hcard
      exact hcard
    have hy_ret : ∀ t, 0 ≤ y.ret t ∧ y.ret t ≤ d := fun t => by
      cases h : y.act t
      · rw [hy0 t h]; exact ⟨le_of_lt hd, le_refl d⟩
      · rw [hy1 t h]; exact ⟨le_refl 0, le_of_lt hd⟩
    have hy_asymp := two_step_y_asymp hb hd y hy0 hy1
    have hy_div0 := count_tendsto_atTop_of_bounded hb y hy_ret false
    have hy_div1 := count_tendsto_atTop_of_bounded hb y hy_ret true
    have hy_ub : ∀ᶠ t : ℕ in Filter.atTop,
        (y.count t true : ℝ) ≤ 2 * (b / d) ^ 2 * Real.log (t : ℝ) := by
      have hev := hy_asymp.eventually (Iic_mem_nhds (show (1 : ℝ) < 2 by norm_num))
      filter_upwards [hev, Filter.eventually_ge_atTop 3] with t ht ht3
      have hlog : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
      have hden : 0 < (b / d) ^ 2 * Real.log (t : ℝ) := by positivity
      rw [div_le_iff₀ hden] at ht
      linarith
    have herr : ∀ᶠ t : ℕ in Filter.atTop,
        (2 * d * (b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))) +
          (b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))) ^ 2) *
          (2 * (b / d) ^ 2 * Real.log (t : ℝ)) + b ^ 2 / (t : ℝ) < d ^ 2 := by
      have h3 : Filter.Tendsto (fun t : ℕ => b ^ 2 / (t : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hcomb : Filter.Tendsto (fun t : ℕ =>
          (2 * d * (b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))) +
            (b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))) ^ 2) *
            (2 * (b / d) ^ 2 * Real.log (t : ℝ)) + b ^ 2 / (t : ℝ))
          Filter.atTop (nhds 0) := by
        have h_eq : (fun t : ℕ =>
            (2 * d * (b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))) +
              (b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))) ^ 2) *
              (2 * (b / d) ^ 2 * Real.log (t : ℝ)) + b ^ 2 / (t : ℝ)) =
            (fun t : ℕ =>
              (4 * d * b * (b / d) ^ 2) *
                (Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2)) * Real.log (t : ℝ)) +
              (2 * b ^ 2 * (b / d) ^ 2) *
                ((Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))) ^ 2 * Real.log (t : ℝ)) +
              b ^ 2 / (t : ℝ)) := by ext t; ring
        rw [h_eq]
        have := ((tendsto_sqrt_log_div_half_mul_log.const_mul (4 * d * b * (b / d) ^ 2)).add
          (tendsto_log_div_half_mul_log.const_mul (2 * b ^ 2 * (b / d) ^ 2))).add h3
        simpa using this
      exact hcomb.eventually (Iio_mem_nhds (by positivity))
    have hy_half : ∀ᶠ t : ℕ in Filter.atTop, (y.count t true : ℝ) ≤ (t : ℝ) / 2 := by
      have h0 : Filter.Tendsto (fun t : ℕ => 2 * (b / d) ^ 2 * (Real.log (t : ℝ) / (t : ℝ)))
          Filter.atTop (nhds 0) := by simpa using tendsto_log_div_nat.const_mul (2 * (b / d) ^ 2)
      filter_upwards [hy_ub, h0.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
        Filter.eventually_ge_atTop 3] with t h1 h2 ht3
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_right h2 (le_of_lt ht_pos)
      have heq : 2 * (b / d) ^ 2 * (Real.log (t : ℝ) / (t : ℝ)) * (t : ℝ) =
          2 * (b / d) ^ 2 * Real.log (t : ℝ) := by field_simp
      rw [heq] at this
      linarith
    have hev_all := ((hy_ub.and herr).and hy_half).and (Filter.eventually_ge_atTop (max (t₀ + 2) 3))
    rw [Filter.eventually_atTop] at hev_all
    rcases hev_all with ⟨N, hN⟩
    have hex_f : ∃ t₁ ≥ N, y.act t₁ = false := by
      have h := (Filter.tendsto_atTop_atTop.mp hy_div0) (y.count N false + 1)
      rcases h with ⟨M, hM⟩
      have hlt : y.count N false < y.count (max N M) false := by
        have := hM (max N M) (le_max_right _ _); omega
      by_contra hnone; push Not at hnone
      have heq : y.count (max N M) false = y.count N false := by
        have hstep : ∀ k ≥ N, y.count k false = y.count N false := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => rfl
          | succ m hm ih => rw [count_succ]; simp [hnone m hm, ih]
        exact hstep (max N M) (le_max_left _ _)
      omega
    rcases hex_f with ⟨t₁, ht₁N, ht₁_f⟩
    have hex_t : ∃ s > t₁, y.act s = true := by
      have h := (Filter.tendsto_atTop_atTop.mp hy_div1) (y.count (t₁ + 1) true + 1)
      rcases h with ⟨M, hM⟩
      have hlt : y.count (t₁ + 1) true < y.count (max (t₁ + 1) M) true := by
        have := hM (max (t₁ + 1) M) (le_max_right _ _); omega
      by_contra hnone; push Not at hnone
      have heq : y.count (max (t₁ + 1) M) true = y.count (t₁ + 1) true := by
        have hstep : ∀ k ≥ t₁ + 1, y.count k true = y.count (t₁ + 1) true := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => rfl
          | succ m hm ih => rw [count_succ]; simp [hnone m (by omega), ih]
        exact hstep (max (t₁ + 1) M) (le_max_left _ _)
      omega
    let s := Nat.find hex_t
    have hs_spec : s > t₁ ∧ y.act s = true := Nat.find_spec hex_t
    have hs_min : ∀ j, t₁ < j → j < s → y.act j ≠ true := fun j hj1 hjs hjt =>
      Nat.find_min hex_t hjs ⟨hj1, hjt⟩
    set t := s - 1
    have ht_ge : t₁ ≤ t := by omega
    have ht_succ : t + 1 = s := by omega
    have ht_f : y.act t = false := by
      by_cases hteq : t = t₁
      · rw [hteq]; exact ht₁_f
      · have hne := hs_min t (by omega) (by omega)
        cases h : y.act t <;> simp_all
    have ht1_t : y.act (t + 1) = true := by rw [ht_succ]; exact hs_spec.2
    have htN : N ≤ t := le_trans ht₁N ht_ge
    rcases hN t htN with ⟨⟨⟨hy_ub_t, herr_t⟩, hy_half_t⟩, ht_big⟩
    have ht2 : 2 ≤ t := by omega
    have ht_gt_t0 : t > t₀ := by omega
    set k := y.count t true
    have hk_eq : y.count (t + 1) true = k := by
      rw [count_succ, ht_f]; rfl
    have hk_ge2 : 2 ≤ k := by
      have h1 := count_pos_of_two_le x ht2 a
      have h2 := hcnt_lt t ht_gt_t0
      omega
    have hy_ucb := y.ucb_rule (t + 1) (by omega)
    change ucbScore b (y.mean (t + 1) (!(y.act (t + 1)))) (t + 1) (y.count (t + 1) (!(y.act (t + 1)))) ≤
      ucbScore b (y.mean (t + 1) (y.act (t + 1))) (t + 1) (y.count (t + 1) (y.act (t + 1))) at hy_ucb
    rw [ht1_t, Bool.not_true, hk_eq, mean_true_eq_zero y hy1 (t + 1)] at hy_ucb
    have hy_mean_f : y.mean (t + 1) false = d := by
      unfold TwoActionUcbTrace.mean TwoActionUcbTrace.sumRet
      have hsum : ∑ j ∈ (Finset.range (t + 1)).filter (fun j => y.act j = false), y.ret j =
          (y.count (t + 1) false : ℝ) * d := by
        have : ∑ j ∈ (Finset.range (t + 1)).filter (fun j => y.act j = false), y.ret j =
            ∑ _j ∈ (Finset.range (t + 1)).filter (fun j => y.act j = false), d :=
          Finset.sum_congr rfl (fun j hj => hy0 j (Finset.mem_filter.mp hj).2)
        rw [this, Finset.sum_const, nsmul_eq_mul]; rfl
      rw [hsum]
      have hne : (y.count (t + 1) false : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (count_pos_of_two_le y (by omega) false))
      field_simp
    rw [hy_mean_f] at hy_ucb
    unfold ucbScore ucbBonus at hy_ucb
    have hbon_y_nn : 0 ≤ b * Real.sqrt (Real.log ((t + 1 : ℕ) : ℝ) / (y.count (t + 1) false : ℝ)) := by
      positivity
    have hd_le_bon : d ≤ b * Real.sqrt (Real.log ((t + 1 : ℕ) : ℝ) / (k : ℝ)) := by linarith
    have hlogt1_nn : 0 ≤ Real.log ((t + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ t + 1 by omega))
    have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hineq1 : d ^ 2 * (k : ℝ) ≤ b ^ 2 * Real.log ((t + 1 : ℕ) : ℝ) := by
      have hsq : d ^ 2 ≤ (b * Real.sqrt (Real.log ((t + 1 : ℕ) : ℝ) / (k : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hd) hd_le_bon 2
      rw [mul_pow, Real.sq_sqrt (div_nonneg hlogt1_nn (le_of_lt hk_pos_r)),
        mul_div_assoc', le_div_iff₀ hk_pos_r] at hsq
      linarith
    have hxt_na : x.act t = !a := by
      by_contra hne
      have hxa : x.act t = a := by cases a <;> cases h : x.act t <;> simp_all
      have := hx_imp_y t hxa
      rw [ht_f] at this; exact Bool.false_ne_true this
    have hx_ucb := x.ucb_rule t ht2
    change ucbScore b (x.mean t (!(x.act t))) t (x.count t (!(x.act t))) ≤
      ucbScore b (x.mean t (x.act t)) t (x.count t (x.act t)) at hx_ucb
    rw [hxt_na, Bool.not_not] at hx_ucb
    unfold ucbScore ucbBonus at hx_ucb
    have hx_mean_a : x.mean t a = 0 := by
      have := x_mean_eq_sub_zeroCount x y hret hy0 hy1 ht2 a
      have hadd := goodCount_add_zeroCount x y t a
      rw [hgood0 t, zero_add] at hadd
      rw [this, hadd]
      have hne : (x.count t a : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (count_pos_of_two_le x ht2 a))
      field_simp; ring
    have hx_mean_na : x.mean t (!a) ≤ d :=
      (mean_bounds_of_ret_bounds x (fun j => by rw [hret j]; exact hy_ret j) (t := t) ht2 (!a)).2
    have hx_cnt_a_le : (x.count t a : ℝ) ≤ (k : ℝ) - 1 := by
      have := hcnt_lt t ht_gt_t0
      have : (x.count t a : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hx_cnt_na_ge : (t : ℝ) / 2 ≤ (x.count t (!a) : ℝ) := by
      have hsum : (x.count t false : ℝ) + (x.count t true : ℝ) = (t : ℝ) := by
        exact_mod_cast count_add_count x t
      have hx_le_k : (x.count t a : ℝ) ≤ (k : ℝ) := by linarith
      cases a <;> simp at hx_le_k ⊢ <;> linarith
    have hlogt_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
    have hbon_a_ge : b * Real.sqrt (Real.log (t : ℝ) / ((k : ℝ) - 1)) ≤
        b * Real.sqrt (Real.log (t : ℝ) / (x.count t a : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hb)
      apply Real.sqrt_le_sqrt
      exact div_le_div_of_nonneg_left hlogt_nn
        (Nat.cast_pos.mpr (count_pos_of_two_le x ht2 a)) hx_cnt_a_le
    have hbon_na_le : b * Real.sqrt (Real.log (t : ℝ) / (x.count t (!a) : ℝ)) ≤
        b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hb)
      apply Real.sqrt_le_sqrt
      exact div_le_div_of_nonneg_left hlogt_nn (by positivity) hx_cnt_na_ge
    set εt := b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))
    have hbon_ub : b * Real.sqrt (Real.log (t : ℝ) / ((k : ℝ) - 1)) ≤ d + εt := by
      rw [hx_mean_a, zero_add] at hx_ucb
      linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
      linarith
    have hineq2 : b ^ 2 * Real.log (t : ℝ) ≤ (d + εt) ^ 2 * ((k : ℝ) - 1) := by
      have hsq : (b * Real.sqrt (Real.log (t : ℝ) / ((k : ℝ) - 1))) ^ 2 ≤ (d + εt) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hbon_ub 2
      rw [mul_pow, Real.sq_sqrt (div_nonneg hlogt_nn (le_of_lt hk1_pos)),
        mul_div_assoc', div_le_iff₀ hk1_pos] at hsq
      exact hsq
    have hlog_step : Real.log ((t + 1 : ℕ) : ℝ) ≤ Real.log (t : ℝ) + 1 / (t : ℝ) := by
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have hdiv : Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) =
          Real.log (((t + 1 : ℕ) : ℝ) / (t : ℝ)) := by
        rw [Real.log_div (by positivity) (ne_of_gt ht_pos)]
      have hle := Real.log_le_sub_one_of_pos (show 0 < ((t + 1 : ℕ) : ℝ) / (t : ℝ) by positivity)
      have hsub : ((t + 1 : ℕ) : ℝ) / (t : ℝ) - 1 = 1 / (t : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; field_simp; ring
      linarith
    have hcomb : d ^ 2 ≤ (2 * d * εt + εt ^ 2) * ((k : ℝ) - 1) + b ^ 2 / (t : ℝ) := by
      have h1 : b ^ 2 * Real.log ((t + 1 : ℕ) : ℝ) ≤ b ^ 2 * Real.log (t : ℝ) + b ^ 2 / (t : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog_step (sq_nonneg b)
        rw [mul_add, mul_one_div] at this
        exact this
      nlinarith
    have hk1_le : (k : ℝ) - 1 ≤ 2 * (b / d) ^ 2 * Real.log (t : ℝ) := by linarith
    have hεt_nn : 0 ≤ 2 * d * εt + εt ^ 2 := by positivity
    have hfinal : (2 * d * εt + εt ^ 2) * ((k : ℝ) - 1) + b ^ 2 / (t : ℝ) ≤
        (2 * d * εt + εt ^ 2) * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) + b ^ 2 / (t : ℝ) := by
      gcongr
    linarith

/-- Eventually `y` never plays `true` twice in a row after a `false` round. -/
lemma y_no_consec_true {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (y : TwoActionUcbTrace b)
    (hy0 : ∀ t, y.act t = false → y.ret t = d)
    (hy1 : ∀ t, y.act t = true → y.ret t = 0) :
    ∀ᶠ t : ℕ in Filter.atTop,
      y.act t = false → y.act (t + 1) = true → y.act (t + 2) = false := by
  have hy_asymp := two_step_y_asymp hb hd y hy0 hy1
  have hy_ub : ∀ᶠ t : ℕ in Filter.atTop,
      (y.count t true : ℝ) ≤ 2 * (b / d) ^ 2 * Real.log (t : ℝ) := by
    have hev := hy_asymp.eventually (Iic_mem_nhds (show (1 : ℝ) < 2 by norm_num))
    filter_upwards [hev, Filter.eventually_ge_atTop 3] with t ht ht3
    have hlog : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
    have hden : 0 < (b / d) ^ 2 * Real.log (t : ℝ) := by positivity
    rw [div_le_iff₀ hden] at ht; linarith
  have hlog_half : ∀ᶠ t : ℕ in Filter.atTop,
      2 * (b / d) ^ 2 * Real.log (t : ℝ) ≤ (t : ℝ) / 2 := by
    have h0 : Filter.Tendsto (fun t : ℕ => 2 * (b / d) ^ 2 * (Real.log (t : ℝ) / (t : ℝ)))
        Filter.atTop (nhds 0) := by simpa using tendsto_log_div_nat.const_mul (2 * (b / d) ^ 2)
    filter_upwards [h0.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      Filter.eventually_ge_atTop 1] with t ht ht1
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_right ht (le_of_lt ht_pos)
    have heq : 2 * (b / d) ^ 2 * (Real.log (t : ℝ) / (t : ℝ)) * (t : ℝ) =
        2 * (b / d) ^ 2 * Real.log (t : ℝ) := by field_simp
    rw [heq] at this; linarith
  have herr_c : ∀ᶠ t : ℕ in Filter.atTop,
      (2 * d * (b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))) +
        (b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))) ^ 2) *
        (2 * (b / d) ^ 2 * Real.log (t : ℝ)) + 2 * b ^ 2 / (t : ℝ) < d ^ 2 := by
    have h3 : Filter.Tendsto (fun t : ℕ => 2 * b ^ 2 / (t : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hcomb : Filter.Tendsto (fun t : ℕ =>
        (2 * d * (b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))) +
          (b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))) ^ 2) *
          (2 * (b / d) ^ 2 * Real.log (t : ℝ)) + 2 * b ^ 2 / (t : ℝ))
        Filter.atTop (nhds 0) := by
      have h_eq : (fun t : ℕ =>
          (2 * d * (b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))) +
            (b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))) ^ 2) *
            (2 * (b / d) ^ 2 * Real.log (t : ℝ)) + 2 * b ^ 2 / (t : ℝ)) =
          (fun t : ℕ =>
            (4 * d * b * (b / d) ^ 2) *
              (Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2)) * Real.log (t : ℝ)) +
            (2 * b ^ 2 * (b / d) ^ 2) *
              ((Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))) ^ 2 * Real.log (t : ℝ)) +
            2 * b ^ 2 / (t : ℝ)) := by ext t; ring
      rw [h_eq]
      simpa using ((tendsto_sqrt_log_div_half_mul_log.const_mul (4 * d * b * (b / d) ^ 2)).add
        (tendsto_log_div_half_mul_log.const_mul (2 * b ^ 2 * (b / d) ^ 2))).add h3
    exact hcomb.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [herr_c, hy_ub, hlog_half, Filter.eventually_ge_atTop 3] with
    t herr_t hyu hhalf ht3 hyt_f hyt1_t
  by_contra hne
  have hyt2_t : y.act (t + 2) = true := by cases h : y.act (t + 2) <;> simp_all
  set k := y.count t true
  have hk_t2 : y.count (t + 2) true = k + 1 := by
    rw [count_succ, hyt1_t, count_succ, hyt_f]; rfl
  have hy_mean_f : ∀ s ≥ 2, y.mean s false = d := by
    intro s hs
    unfold TwoActionUcbTrace.mean TwoActionUcbTrace.sumRet
    have hsum : ∑ j ∈ (Finset.range s).filter (fun j => y.act j = false), y.ret j =
        (y.count s false : ℝ) * d := by
      have : ∑ j ∈ (Finset.range s).filter (fun j => y.act j = false), y.ret j =
          ∑ _j ∈ (Finset.range s).filter (fun j => y.act j = false), d :=
        Finset.sum_congr rfl (fun j hj => hy0 j (Finset.mem_filter.mp hj).2)
      rw [this, Finset.sum_const, nsmul_eq_mul]; rfl
    rw [hsum]
    have hne0 : (y.count s false : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (count_pos_of_two_le y hs false))
    field_simp
  have hucb_t := y.ucb_rule t (by omega)
  change ucbScore b (y.mean t (!(y.act t))) t (y.count t (!(y.act t))) ≤
    ucbScore b (y.mean t (y.act t)) t (y.count t (y.act t)) at hucb_t
  rw [hyt_f, Bool.not_false, mean_true_eq_zero y hy1 t, hy_mean_f t (by omega)] at hucb_t
  unfold ucbScore ucbBonus at hucb_t
  have hy_cnt0 : (t : ℝ) / 2 ≤ (y.count t false : ℝ) := by
    have hsum : (y.count t false : ℝ) + (y.count t true : ℝ) = (t : ℝ) := by
      exact_mod_cast count_add_count y t
    linarith
  have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
  set εt := b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))
  have hbon_le : b * Real.sqrt (Real.log (t : ℝ) / (y.count t false : ℝ)) ≤ εt := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hb)
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_left hlog_nn (by positivity) hy_cnt0
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (count_pos_of_two_le y (by omega) true)
  have hineq_t : b ^ 2 * Real.log (t : ℝ) ≤ (d + εt) ^ 2 * (k : ℝ) := by
    have h1 : b * Real.sqrt (Real.log (t : ℝ) / (k : ℝ)) ≤ d + εt := by linarith
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (le_of_lt hk_pos)),
      mul_div_assoc', div_le_iff₀ hk_pos] at hsq
    exact hsq
  have hucb_t2 := y.ucb_rule (t + 2) (by omega)
  change ucbScore b (y.mean (t + 2) (!(y.act (t + 2)))) (t + 2) (y.count (t + 2) (!(y.act (t + 2)))) ≤
    ucbScore b (y.mean (t + 2) (y.act (t + 2))) (t + 2) (y.count (t + 2) (y.act (t + 2))) at hucb_t2
  rw [hyt2_t, Bool.not_true, hk_t2, mean_true_eq_zero y hy1 (t + 2), hy_mean_f (t + 2) (by omega)] at hucb_t2
  unfold ucbScore ucbBonus at hucb_t2
  have hd_le : d ≤ b * Real.sqrt (Real.log ((t + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    have : 0 ≤ b * Real.sqrt (Real.log ((t + 2 : ℕ) : ℝ) / (y.count (t + 2) false : ℝ)) := by positivity
    linarith
  have hlogt2_nn : 0 ≤ Real.log ((t + 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ t + 2 by omega))
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hineq_t2 : d ^ 2 * ((k : ℝ) + 1) ≤ b ^ 2 * Real.log ((t + 2 : ℕ) : ℝ) := by
    have hsq := pow_le_pow_left₀ (le_of_lt hd) hd_le 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg hlogt2_nn (le_of_lt hk1_pos)),
      mul_div_assoc', le_div_iff₀ hk1_pos, Nat.cast_add, Nat.cast_one] at hsq
    linarith
  have hlog_step2 : Real.log ((t + 2 : ℕ) : ℝ) ≤ Real.log (t : ℝ) + 2 / (t : ℝ) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hdiv : Real.log ((t + 2 : ℕ) : ℝ) - Real.log (t : ℝ) =
        Real.log (((t + 2 : ℕ) : ℝ) / (t : ℝ)) := by
      rw [Real.log_div (by positivity) (ne_of_gt ht_pos)]
    have hle := Real.log_le_sub_one_of_pos (show 0 < ((t + 2 : ℕ) : ℝ) / (t : ℝ) by positivity)
    have hsub : ((t + 2 : ℕ) : ℝ) / (t : ℝ) - 1 = 2 / (t : ℝ) := by
      rw [Nat.cast_add, Nat.cast_ofNat]; field_simp; ring
    linarith
  have hcomb : d ^ 2 ≤ (2 * d * εt + εt ^ 2) * (k : ℝ) + 2 * b ^ 2 / (t : ℝ) := by
    have h1 : b ^ 2 * Real.log ((t + 2 : ℕ) : ℝ) ≤ b ^ 2 * Real.log (t : ℝ) + 2 * b ^ 2 / (t : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_step2 (sq_nonneg b)
      have heq : b ^ 2 * (Real.log (t : ℝ) + 2 / (t : ℝ)) = b ^ 2 * Real.log (t : ℝ) + 2 * b ^ 2 / (t : ℝ) := by ring
      linarith
    have hexp : (d + εt) ^ 2 * (k : ℝ) = d ^ 2 * (k : ℝ) + (2 * d * εt + εt ^ 2) * (k : ℝ) := by ring
    have hdk : d ^ 2 * ((k : ℝ) + 1) = d ^ 2 * (k : ℝ) + d ^ 2 := by ring
    linarith [hineq_t, hineq_t2, h1, hexp, hdk]
  have hk_le : (k : ℝ) ≤ 2 * (b / d) ^ 2 * Real.log (t : ℝ) := hyu
  have hεt_nn : 0 ≤ 2 * d * εt + εt ^ 2 := by positivity
  have hfinal : (2 * d * εt + εt ^ 2) * (k : ℝ) + 2 * b ^ 2 / (t : ℝ) ≤
      (2 * d * εt + εt ^ 2) * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) + 2 * b ^ 2 / (t : ℝ) := by
    gcongr
  linarith [hcomb, hfinal, herr_t]

set_option maxHeartbeats 800000 in
/-- For large `t` with `y.act t = false` and `y.act (t + 1) = true`, if `goodCount x y t a ≥ 1`
and `x.count t a ≤ 2 * (b/d)^2 * log t`, then `x.act t = a`. -/
lemma force_jump_of_good {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (x y : TwoActionUcbTrace b)
    (hret : ∀ t, x.ret t = y.ret t)
    (hy0 : ∀ t, y.act t = false → y.ret t = d)
    (hy1 : ∀ t, y.act t = true → y.ret t = 0)
    (a : Bool) {t₁ : ℕ} (ht₁_good : 1 ≤ goodCount x y t₁ a) :
    ∀ᶠ t : ℕ in Filter.atTop,
      y.act t = false → y.act (t + 1) = true →
      (x.count t a : ℝ) ≤ 2 * (b / d) ^ 2 * Real.log (t : ℝ) → x.act t = a := by
  have hy_ret : ∀ t, 0 ≤ y.ret t ∧ y.ret t ≤ d := fun t => by
    cases h : y.act t
    · rw [hy0 t h]; exact ⟨le_of_lt hd, le_refl d⟩
    · rw [hy1 t h]; exact ⟨le_refl 0, le_of_lt hd⟩
  have hy_asymp := two_step_y_asymp hb hd y hy0 hy1
  have hy_ub : ∀ᶠ t : ℕ in Filter.atTop,
      (y.count t true : ℝ) ≤ 2 * (b / d) ^ 2 * Real.log (t : ℝ) := by
    have hev := hy_asymp.eventually (Iic_mem_nhds (show (1 : ℝ) < 2 by norm_num))
    filter_upwards [hev, Filter.eventually_ge_atTop 3] with t ht ht3
    have hlog : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
    have hden : 0 < (b / d) ^ 2 * Real.log (t : ℝ) := by positivity
    rw [div_le_iff₀ hden] at ht; linarith
  have hlog1_ev : ∀ᶠ t : ℕ in Filter.atTop, 1 ≤ Real.log (t : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop 1)
  have herr_j : ∀ᶠ t : ℕ in Filter.atTop,
      let η := b * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) *
        Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))
      2 * d * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) * η + η ^ 2 +
        (2 * (b / d) ^ 2 * Real.log (t : ℝ)) * (b ^ 2 / (t : ℝ)) < d ^ 2 := by
    have hη_le : ∀ᶠ t : ℕ in Filter.atTop,
        b * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) *
          Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2)) ≤
        2 * b * (b / d) ^ 2 * Real.sqrt 2 * ((Real.log (t : ℝ)) ^ 2 / Real.sqrt (t : ℝ)) := by
      filter_upwards [hlog1_ev, Filter.eventually_ge_atTop 3] with t hge1 ht
      have hlog_nn : 0 ≤ Real.log (t : ℝ) := by linarith
      have hlog1 : Real.sqrt (Real.log (t : ℝ)) ≤ Real.log (t : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      have hsq : Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2)) =
          Real.sqrt 2 * Real.sqrt (Real.log (t : ℝ)) / Real.sqrt (t : ℝ) := by
        have : Real.log (t : ℝ) / ((t : ℝ) / 2) = 2 * Real.log (t : ℝ) / (t : ℝ) := by ring
        rw [this, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
      rw [hsq]
      calc b * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) *
            (Real.sqrt 2 * Real.sqrt (Real.log (t : ℝ)) / Real.sqrt (t : ℝ))
          ≤ b * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) *
            (Real.sqrt 2 * Real.log (t : ℝ) / Real.sqrt (t : ℝ)) := by gcongr
        _ = 2 * b * (b / d) ^ 2 * Real.sqrt 2 * ((Real.log (t : ℝ)) ^ 2 / Real.sqrt (t : ℝ)) := by
            ring
    have hterm1 : Filter.Tendsto (fun t : ℕ =>
        2 * d * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) *
          (2 * b * (b / d) ^ 2 * Real.sqrt 2 * ((Real.log (t : ℝ)) ^ 2 / Real.sqrt (t : ℝ))))
        Filter.atTop (nhds 0) := by
      have : (fun t : ℕ =>
          2 * d * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) *
            (2 * b * (b / d) ^ 2 * Real.sqrt 2 * ((Real.log (t : ℝ)) ^ 2 / Real.sqrt (t : ℝ)))) =
          (fun t : ℕ => (8 * d * b * (b / d) ^ 4 * Real.sqrt 2) *
            ((Real.log (t : ℝ)) ^ 3 / Real.sqrt (t : ℝ))) := by ext t; ring
      rw [this]
      simpa using tendsto_log_cube_div_sqrt.const_mul (8 * d * b * (b / d) ^ 4 * Real.sqrt 2)
    have hterm2 : Filter.Tendsto (fun t : ℕ =>
        (2 * b * (b / d) ^ 2 * Real.sqrt 2 * ((Real.log (t : ℝ)) ^ 2 / Real.sqrt (t : ℝ))) ^ 2)
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun t : ℕ =>
          2 * b * (b / d) ^ 2 * Real.sqrt 2 * ((Real.log (t : ℝ)) ^ 2 / Real.sqrt (t : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa using tendsto_log_sq_div_sqrt.const_mul (2 * b * (b / d) ^ 2 * Real.sqrt 2)
      simpa using h0.pow 2
    have hterm3 : Filter.Tendsto (fun t : ℕ =>
        (2 * (b / d) ^ 2 * Real.log (t : ℝ)) * (b ^ 2 / (t : ℝ)))
        Filter.atTop (nhds 0) := by
      have : (fun t : ℕ => (2 * (b / d) ^ 2 * Real.log (t : ℝ)) * (b ^ 2 / (t : ℝ))) =
          (fun t : ℕ => (2 * (b / d) ^ 2 * b ^ 2) * (Real.log (t : ℝ) / (t : ℝ))) := by ext t; ring
      rw [this]
      simpa using tendsto_log_div_nat.const_mul (2 * (b / d) ^ 2 * b ^ 2)
    have hsum_ev := ((hterm1.add hterm2).add hterm3).eventually
      (Iio_mem_nhds (a := d ^ 2) (by simp; positivity))
    filter_upwards [hη_le, hsum_ev, Filter.eventually_ge_atTop 3] with t hη hsum ht3
    have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
    have hη_nn : 0 ≤ b * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) *
        Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2)) := by positivity
    have hsq_le : (b * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) *
        Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))) ^ 2 ≤
        (2 * b * (b / d) ^ 2 * Real.sqrt 2 * ((Real.log (t : ℝ)) ^ 2 / Real.sqrt (t : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hη_nn hη 2
    have hm_le : 2 * d * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) *
        (b * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) *
          Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))) ≤
        2 * d * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) *
          (2 * b * (b / d) ^ 2 * Real.sqrt 2 * ((Real.log (t : ℝ)) ^ 2 / Real.sqrt (t : ℝ))) := by
      gcongr
    dsimp only
    linarith [hsum, hsq_le, hm_le]
  have hlog_half : ∀ᶠ t : ℕ in Filter.atTop,
      2 * (b / d) ^ 2 * Real.log (t : ℝ) ≤ (t : ℝ) / 2 := by
    have h0 : Filter.Tendsto (fun t : ℕ => 2 * (b / d) ^ 2 * (Real.log (t : ℝ) / (t : ℝ)))
        Filter.atTop (nhds 0) := by simpa using tendsto_log_div_nat.const_mul (2 * (b / d) ^ 2)
    filter_upwards [h0.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      Filter.eventually_ge_atTop 1] with t ht ht1
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_right ht (le_of_lt ht_pos)
    have heq : 2 * (b / d) ^ 2 * (Real.log (t : ℝ) / (t : ℝ)) * (t : ℝ) =
        2 * (b / d) ^ 2 * Real.log (t : ℝ) := by field_simp
    rw [heq] at this; linarith
  filter_upwards [herr_j, hlog_half, hy_ub, Filter.eventually_ge_atTop (max t₁ 3)] with
    t herr_t hhalf hy_ub_t ht_ge hyt_f hyt1_t hcnt_le
  have ht3 : 3 ≤ t := le_trans (le_max_right _ _) ht_ge
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  by_contra hne
  have hxt : x.act t = !a := by cases a <;> cases h : x.act t <;> simp_all
  have hgt1 : 1 ≤ goodCount x y t a := le_trans ht₁_good (goodCount_mono x y a (le_trans (le_max_left _ _) ht_ge))
  have hk_eq : y.count (t + 1) true = y.count t true := by
    rw [count_succ]; simp [hyt_f]
  have hy_ucb := y.ucb_rule (t + 1) (by omega)
  change ucbScore b (y.mean (t + 1) (!(y.act (t + 1)))) (t + 1) (y.count (t + 1) (!(y.act (t + 1)))) ≤
    ucbScore b (y.mean (t + 1) (y.act (t + 1))) (t + 1) (y.count (t + 1) (y.act (t + 1))) at hy_ucb
  rw [hyt1_t, Bool.not_true, hk_eq, mean_true_eq_zero y hy1 (t + 1)] at hy_ucb
  have hy_mean_f : y.mean (t + 1) false = d := by
    unfold TwoActionUcbTrace.mean TwoActionUcbTrace.sumRet
    have hsum : ∑ j ∈ (Finset.range (t + 1)).filter (fun j => y.act j = false), y.ret j =
        (y.count (t + 1) false : ℝ) * d := by
      have : ∑ j ∈ (Finset.range (t + 1)).filter (fun j => y.act j = false), y.ret j =
          ∑ _j ∈ (Finset.range (t + 1)).filter (fun j => y.act j = false), d :=
        Finset.sum_congr rfl (fun j hj => hy0 j (Finset.mem_filter.mp hj).2)
      rw [this, Finset.sum_const, nsmul_eq_mul]; rfl
    rw [hsum]
    have hne0 : (y.count (t + 1) false : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (count_pos_of_two_le y (by omega) false))
    field_simp
  rw [hy_mean_f] at hy_ucb
  unfold ucbScore ucbBonus at hy_ucb
  have hk_pos : (0 : ℝ) < (y.count t true : ℝ) :=
    Nat.cast_pos.mpr (count_pos_of_two_le y (by omega) true)
  have hlogt1_nn : 0 ≤ Real.log ((t + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ t + 1 by omega))
  have hd_le_bon : d ≤ b * Real.sqrt (Real.log ((t + 1 : ℕ) : ℝ) / (y.count t true : ℝ)) := by
    have : 0 ≤ b * Real.sqrt (Real.log ((t + 1 : ℕ) : ℝ) / (y.count (t + 1) false : ℝ)) := by positivity
    linarith
  have hy_ineq : d ^ 2 * (y.count t true : ℝ) ≤ b ^ 2 * Real.log ((t + 1 : ℕ) : ℝ) := by
    have hsq := pow_le_pow_left₀ (le_of_lt hd) hd_le_bon 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg hlogt1_nn (le_of_lt hk_pos)),
      mul_div_assoc', le_div_iff₀ hk_pos] at hsq
    linarith
  have hlog_step : Real.log ((t + 1 : ℕ) : ℝ) ≤ Real.log (t : ℝ) + 1 / (t : ℝ) := by
    have hdiv : Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) =
        Real.log (((t + 1 : ℕ) : ℝ) / (t : ℝ)) := by
      rw [Real.log_div (by positivity) (ne_of_gt ht_pos)]
    have hle := Real.log_le_sub_one_of_pos (show 0 < ((t + 1 : ℕ) : ℝ) / (t : ℝ) by positivity)
    have hsub : ((t + 1 : ℕ) : ℝ) / (t : ℝ) - 1 = 1 / (t : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; field_simp; ring
    linarith
  have hx_ucb := x.ucb_rule t (by omega)
  change ucbScore b (x.mean t (!(x.act t))) t (x.count t (!(x.act t))) ≤
    ucbScore b (x.mean t (x.act t)) t (x.count t (x.act t)) at hx_ucb
  rw [hxt, Bool.not_not] at hx_ucb
  unfold ucbScore ucbBonus at hx_ucb
  rw [x_mean_eq_sub_zeroCount x y hret hy0 hy1 (by omega) a] at hx_ucb
  have hm_na := (mean_bounds_of_ret_bounds x
    (fun j => by rw [hret j]; exact hy_ret j) (t := t) (by omega) (!a)).2
  have hNna_ge : (t : ℝ) / 2 ≤ (x.count t (!a) : ℝ) := by
    have hsum : (x.count t false : ℝ) + (x.count t true : ℝ) = (t : ℝ) := by
      exact_mod_cast count_add_count x t
    cases a <;> simp at hcnt_le ⊢ <;> linarith
  have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
  have hbon_na_le : b * Real.sqrt (Real.log (t : ℝ) / (x.count t (!a) : ℝ)) ≤
      b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2)) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hb)
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_left hlog_nn (by positivity) hNna_ge
  set η := b * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) *
    Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))
  have hNa_pos : (0 : ℝ) < (x.count t a : ℝ) := Nat.cast_pos.mpr (count_pos_of_two_le x (by omega) a)
  have hx_mul : b * Real.sqrt ((x.count t a : ℝ) * Real.log (t : ℝ)) ≤
      d * (zeroCount x y t a : ℝ) + η := by
    have h1 : b * Real.sqrt (Real.log (t : ℝ) / (x.count t a : ℝ)) ≤
        d * (zeroCount x y t a : ℝ) / (x.count t a : ℝ) +
        b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2)) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hNa_pos)
    have hl : b * Real.sqrt (Real.log (t : ℝ) / (x.count t a : ℝ)) * (x.count t a : ℝ) =
        b * Real.sqrt ((x.count t a : ℝ) * Real.log (t : ℝ)) := by
      rw [Real.sqrt_div hlog_nn, Real.sqrt_mul (le_of_lt hNa_pos)]
      have hsqN : Real.sqrt (x.count t a : ℝ) * Real.sqrt (x.count t a : ℝ) = (x.count t a : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hNa_pos)
      have hne0 : Real.sqrt (x.count t a : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNa_pos)
      calc b * (Real.sqrt (Real.log (t : ℝ)) / Real.sqrt (x.count t a : ℝ)) * (x.count t a : ℝ)
          = b * (Real.sqrt (Real.log (t : ℝ)) / Real.sqrt (x.count t a : ℝ)) *
            (Real.sqrt (x.count t a : ℝ) * Real.sqrt (x.count t a : ℝ)) := by rw [hsqN]
        _ = b * (Real.sqrt (x.count t a : ℝ) * Real.sqrt (Real.log (t : ℝ))) := by field_simp
    have hr : (d * (zeroCount x y t a : ℝ) / (x.count t a : ℝ) +
        b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2))) * (x.count t a : ℝ) ≤
        d * (zeroCount x y t a : ℝ) + η := by
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hNa_pos)]
      have : b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2)) * (x.count t a : ℝ) ≤ η := by
        dsimp only [η]
        have : 0 ≤ b * Real.sqrt (Real.log (t : ℝ) / ((t : ℝ) / 2)) := by positivity
        nlinarith
      linarith
    linarith
  have hx_sq : b ^ 2 * ((x.count t a : ℝ) * Real.log (t : ℝ)) ≤
      (d * (zeroCount x y t a : ℝ) + η) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hx_mul 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    exact hsq
  have hZ_le_y : (zeroCount x y t a : ℝ) ≤ (y.count t true : ℝ) :=
    Nat.cast_le.mpr (zeroCount_le_y_count x y t a)
  have hNa_eq : (x.count t a : ℝ) = (goodCount x y t a : ℝ) + (zeroCount x y t a : ℝ) := by
    exact_mod_cast (goodCount_add_zeroCount x y t a).symm
  have hgt1_r : (1 : ℝ) ≤ (goodCount x y t a : ℝ) := by exact_mod_cast hgt1
  have hZ_le_2L : (zeroCount x y t a : ℝ) ≤ 2 * (b / d) ^ 2 * Real.log (t : ℝ) := by linarith
  have h_lhs : d ^ 2 * (zeroCount x y t a : ℝ) ^ 2 + d ^ 2 ≤
      (x.count t a : ℝ) * (d ^ 2 * (y.count t true : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (y.count t true : ℝ) := by exact_mod_cast count_pos_of_two_le y (by omega) true
    have hZ_nn : (0 : ℝ) ≤ (zeroCount x y t a : ℝ) := Nat.cast_nonneg _
    have hZ1 : (zeroCount x y t a : ℝ) ^ 2 + 1 ≤ (x.count t a : ℝ) * (y.count t true : ℝ) := by
      nlinarith [hNa_eq, hgt1_r, hZ_le_y, h1, hZ_nn]
    have hmul := mul_le_mul_of_nonneg_left hZ1 (sq_nonneg d)
    have heq1 : d ^ 2 * ((zeroCount x y t a : ℝ) ^ 2 + 1) = d ^ 2 * (zeroCount x y t a : ℝ) ^ 2 + d ^ 2 := by ring
    have heq2 : d ^ 2 * ((x.count t a : ℝ) * (y.count t true : ℝ)) = (x.count t a : ℝ) * (d ^ 2 * (y.count t true : ℝ)) := by ring
    linarith [hmul, heq1, heq2]
  have h_mid : (x.count t a : ℝ) * (d ^ 2 * (y.count t true : ℝ)) ≤
      b ^ 2 * ((x.count t a : ℝ) * Real.log (t : ℝ)) + (x.count t a : ℝ) * (b ^ 2 / (t : ℝ)) := by
    have h1 : b ^ 2 * Real.log ((t + 1 : ℕ) : ℝ) ≤ b ^ 2 * Real.log (t : ℝ) + b ^ 2 / (t : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_step (sq_nonneg b)
      rw [mul_add, mul_one_div] at this
      exact this
    have h2 : d ^ 2 * (y.count t true : ℝ) ≤ b ^ 2 * Real.log (t : ℝ) + b ^ 2 / (t : ℝ) :=
      le_trans hy_ineq h1
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hNa_pos)
    have h4 : (x.count t a : ℝ) * (b ^ 2 * Real.log (t : ℝ) + b ^ 2 / (t : ℝ)) =
        b ^ 2 * ((x.count t a : ℝ) * Real.log (t : ℝ)) + (x.count t a : ℝ) * (b ^ 2 / (t : ℝ)) := by ring
    linarith [h3, h4]
  have h_err_le : (x.count t a : ℝ) * (b ^ 2 / (t : ℝ)) ≤
      (2 * (b / d) ^ 2 * Real.log (t : ℝ)) * (b ^ 2 / (t : ℝ)) := by
    gcongr
  have hη_nn : 0 ≤ η := by positivity
  have h_cross : 2 * d * (zeroCount x y t a : ℝ) * η ≤
      2 * d * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) * η := by gcongr
  have h_sq_exp : (d * (zeroCount x y t a : ℝ) + η) ^ 2 =
      d ^ 2 * (zeroCount x y t a : ℝ) ^ 2 + 2 * d * (zeroCount x y t a : ℝ) * η + η ^ 2 := by ring
  have herr_t' : 2 * d * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) * η + η ^ 2 +
      (2 * (b / d) ^ 2 * Real.log (t : ℝ)) * (b ^ 2 / (t : ℝ)) < d ^ 2 := herr_t
  have h_le : d ^ 2 ≤ 2 * d * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) * η + η ^ 2 +
      (2 * (b / d) ^ 2 * Real.log (t : ℝ)) * (b ^ 2 / (t : ℝ)) := by
    linarith [h_lhs, h_mid, hx_sq, h_err_le, h_cross, h_sq_exp]
  exact not_lt_of_ge h_le herr_t'

set_option maxHeartbeats 800000 in
/-- Once action `a` at `x` has received at least one `d`-return, its count eventually
exceeds `t / 200`. -/
lemma count_ge_linear_of_good {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (x y : TwoActionUcbTrace b)
    (hret : ∀ t, x.ret t = y.ret t)
    (hy0 : ∀ t, y.act t = false → y.ret t = d)
    (hy1 : ∀ t, y.act t = true → y.ret t = 0)
    (a : Bool) (hgood : ∃ t₁, 1 ≤ goodCount x y t₁ a) :
    ∀ᶠ t : ℕ in Filter.atTop, (t : ℝ) / 200 ≤ (x.count t a : ℝ) := by
  rcases hgood with ⟨t₁, ht₁_good⟩
  have hy_ret : ∀ t, 0 ≤ y.ret t ∧ y.ret t ≤ d := fun t => by
    cases h : y.act t
    · rw [hy0 t h]; exact ⟨le_of_lt hd, le_refl d⟩
    · rw [hy1 t h]; exact ⟨le_refl 0, le_of_lt hd⟩
  have hy_asymp := two_step_y_asymp hb hd y hy0 hy1
  have hy_ub : ∀ᶠ t : ℕ in Filter.atTop,
      (y.count t true : ℝ) ≤ (21 / 20 : ℝ) * (b / d) ^ 2 * Real.log (t : ℝ) := by
    have hev := hy_asymp.eventually (Iic_mem_nhds (show (1 : ℝ) < 21 / 20 by norm_num))
    filter_upwards [hev, Filter.eventually_ge_atTop 3] with t ht ht3
    have hlog : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
    have hden : 0 < (b / d) ^ 2 * Real.log (t : ℝ) := by positivity
    rw [div_le_iff₀ hden] at ht; linarith
  have hy_lb : ∀ᶠ t : ℕ in Filter.atTop,
      (9 / 10 : ℝ) * (b / d) ^ 2 * Real.log (t : ℝ) ≤ (y.count t true : ℝ) := by
    have hev := hy_asymp.eventually (Ici_mem_nhds (show (9 / 10 : ℝ) < 1 by norm_num))
    filter_upwards [hev, Filter.eventually_ge_atTop 3] with t ht ht3
    have hlog : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
    have hden : 0 < (b / d) ^ 2 * Real.log (t : ℝ) := by positivity
    rw [le_div_iff₀ hden] at ht; linarith
  have hforce_high : ∀ᶠ t : ℕ in Filter.atTop,
      (1 / 2 : ℝ) * (b / d) ^ 2 * Real.log (t : ℝ) ≤ (goodCount x y t a : ℝ) →
      (x.count t a : ℝ) ≤ (t : ℝ) / 100 → x.act t = a := by
    filter_upwards [hy_ub, Filter.eventually_ge_atTop 3] with t hyt ht3 hgt hct
    by_contra hne
    have hxt : x.act t = !a := by cases a <;> cases h : x.act t <;> simp_all
    have hucb := x.ucb_rule t (by omega)
    change ucbScore b (x.mean t (!(x.act t))) t (x.count t (!(x.act t))) ≤
      ucbScore b (x.mean t (x.act t)) t (x.count t (x.act t)) at hucb
    rw [hxt, Bool.not_not] at hucb
    unfold ucbScore ucbBonus at hucb
    have hm_a := x_mean_eq_sub_zeroCount x y hret hy0 hy1 (t := t) (by omega) a
    have hm_na := (mean_bounds_of_ret_bounds x
      (fun j => by rw [hret j]; exact hy_ret j) (t := t) (by omega) (!a)).2
    rw [hm_a] at hucb
    have hNa_pos : (0 : ℝ) < (x.count t a : ℝ) := Nat.cast_pos.mpr (count_pos_of_two_le x (t := t) (by omega) a)
    have hNna_ge : (99 / 100 : ℝ) * (t : ℝ) ≤ (x.count t (!a) : ℝ) := by
      have hsum : (x.count t false : ℝ) + (x.count t true : ℝ) = (t : ℝ) := by
        exact_mod_cast count_add_count x t
      cases a <;> simp at hct ⊢ <;> linarith
    have hbon_le : b * Real.sqrt (Real.log (t : ℝ) / (x.count t (!a) : ℝ)) ≤
        (1 / 9 : ℝ) * (b * Real.sqrt (Real.log (t : ℝ) / (x.count t a : ℝ))) := by
      have hlog : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
      have h1 : Real.log (t : ℝ) / (x.count t (!a) : ℝ) ≤
          (1 / 81 : ℝ) * (Real.log (t : ℝ) / (x.count t a : ℝ)) := by
        have h99 : (x.count t a : ℝ) ≤ (1 / 81 : ℝ) * (x.count t (!a) : ℝ) := by linarith
        have hNna_pos : (0 : ℝ) < (x.count t (!a) : ℝ) :=
          Nat.cast_pos.mpr (count_pos_of_two_le x (t := t) (by omega) (!a))
        rw [div_le_iff₀ hNna_pos]
        calc Real.log (t : ℝ)
            = Real.log (t : ℝ) / (x.count t a : ℝ) * (x.count t a : ℝ) := by field_simp
          _ ≤ Real.log (t : ℝ) / (x.count t a : ℝ) * ((1 / 81 : ℝ) * (x.count t (!a) : ℝ)) := by
              gcongr
          _ = (1 / 81 : ℝ) * (Real.log (t : ℝ) / (x.count t a : ℝ)) * (x.count t (!a) : ℝ) := by ring
      have hsq := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by norm_num)] at hsq
      have h81 : Real.sqrt (1 / 81 : ℝ) = 1 / 9 := by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
      rw [h81] at hsq
      nlinarith
    have hmain : (8 / 9 : ℝ) * (b * Real.sqrt (Real.log (t : ℝ) / (x.count t a : ℝ))) ≤
        d * (zeroCount x y t a : ℝ) / (x.count t a : ℝ) := by linarith
    have hlog : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
    have hmul : (8 / 9 : ℝ) * b * Real.sqrt ((x.count t a : ℝ) * Real.log (t : ℝ)) ≤
        d * (zeroCount x y t a : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hmain (le_of_lt hNa_pos)
      have hr : d * (zeroCount x y t a : ℝ) / (x.count t a : ℝ) * (x.count t a : ℝ) =
          d * (zeroCount x y t a : ℝ) := by field_simp
      rw [hr] at h1
      have hl : Real.sqrt (Real.log (t : ℝ) / (x.count t a : ℝ)) * (x.count t a : ℝ) =
          Real.sqrt ((x.count t a : ℝ) * Real.log (t : ℝ)) := by
        rw [Real.sqrt_div (le_of_lt hlog), Real.sqrt_mul (le_of_lt hNa_pos)]
        have hsqN : Real.sqrt (x.count t a : ℝ) * Real.sqrt (x.count t a : ℝ) = (x.count t a : ℝ) :=
          Real.mul_self_sqrt (le_of_lt hNa_pos)
        have hne0 : Real.sqrt (x.count t a : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNa_pos)
        calc Real.sqrt (Real.log (t : ℝ)) / Real.sqrt (x.count t a : ℝ) * (x.count t a : ℝ)
            = Real.sqrt (Real.log (t : ℝ)) / Real.sqrt (x.count t a : ℝ) *
              (Real.sqrt (x.count t a : ℝ) * Real.sqrt (x.count t a : ℝ)) := by rw [hsqN]
          _ = Real.sqrt (x.count t a : ℝ) * Real.sqrt (Real.log (t : ℝ)) := by field_simp
      calc (8 / 9 : ℝ) * b * Real.sqrt ((x.count t a : ℝ) * Real.log (t : ℝ))
          = (8 / 9 : ℝ) * (b * (Real.sqrt (Real.log (t : ℝ) / (x.count t a : ℝ)) * (x.count t a : ℝ))) := by
            rw [hl]; ring
        _ = (8 / 9 : ℝ) * (b * Real.sqrt (Real.log (t : ℝ) / (x.count t a : ℝ))) * (x.count t a : ℝ) := by
            ring
        _ ≤ d * (zeroCount x y t a : ℝ) := h1
    set L := (b / d) ^ 2 * Real.log (t : ℝ)
    have hLpos : 0 < L := by positivity
    set u := (x.count t a : ℝ) / L
    have hZ_ub1 : (zeroCount x y t a : ℝ) ≤ (21 / 20 : ℝ) * L := by
      have h1 : (y.count t true : ℝ) ≤ (21 / 20 : ℝ) * L := by dsimp only [L]; linarith
      exact le_trans (Nat.cast_le.mpr (zeroCount_le_y_count x y t a)) h1
    have hZ_ub2 : (zeroCount x y t a : ℝ) ≤ (x.count t a : ℝ) - (1 / 2 : ℝ) * L := by
      have hadd : (goodCount x y t a : ℝ) + (zeroCount x y t a : ℝ) = (x.count t a : ℝ) := by
        exact_mod_cast goodCount_add_zeroCount x y t a
      linarith
    have hsq_ineq : (64 / 81 : ℝ) * b ^ 2 * ((x.count t a : ℝ) * Real.log (t : ℝ)) ≤
        d ^ 2 * (zeroCount x y t a : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hmul 2
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
      norm_num at h1 ⊢
      linarith
    have hu_ge : (1 / 2 : ℝ) ≤ u := by
      rw [le_div_iff₀ hLpos]
      have hadd : (goodCount x y t a : ℝ) + (zeroCount x y t a : ℝ) = (x.count t a : ℝ) := by
        exact_mod_cast goodCount_add_zeroCount x y t a
      have : (0 : ℝ) ≤ (zeroCount x y t a : ℝ) := Nat.cast_nonneg _
      linarith
    have hsq_u : (64 / 81 : ℝ) * u * L ^ 2 ≤ (zeroCount x y t a : ℝ) ^ 2 := by
      have hL2 : b ^ 2 * ((x.count t a : ℝ) * Real.log (t : ℝ)) = d ^ 2 * (u * L ^ 2) := by
        dsimp only [u, L]; field_simp
      rw [mul_assoc (64 / 81 : ℝ) (b ^ 2), hL2] at hsq_ineq
      have h1 : d ^ 2 * ((64 / 81 : ℝ) * u * L ^ 2) ≤ d ^ 2 * (zeroCount x y t a : ℝ) ^ 2 := by
        linarith [hsq_ineq]
      exact le_of_mul_le_mul_left h1 (sq_pos_of_pos hd)
    by_cases hu_big : (3 / 2 : ℝ) ≤ u
    · have h1 : (zeroCount x y t a : ℝ) ^ 2 ≤ ((21 / 20 : ℝ) * L) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_ub1 2
      have h2 : (64 / 81 : ℝ) * (3 / 2 : ℝ) * L ^ 2 ≤ (64 / 81 : ℝ) * u * L ^ 2 := by
        nlinarith [hu_big, sq_pos_of_pos hLpos]
      have h3 : ((21 / 20 : ℝ) * L) ^ 2 < (64 / 81 : ℝ) * (3 / 2 : ℝ) * L ^ 2 := by
        have hL2pos : 0 < L ^ 2 := sq_pos_of_pos hLpos
        nlinarith [hL2pos]
      linarith [hsq_u, h1, h2, h3]
    · push Not at hu_big
      have h1 : (zeroCount x y t a : ℝ) ≤ (u - 1 / 2) * L := by
        have hxL : (x.count t a : ℝ) = u * L := (div_mul_cancel₀ _ (ne_of_gt hLpos)).symm
        linarith
      have h2 : (zeroCount x y t a : ℝ) ^ 2 ≤ ((u - 1 / 2) * L) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      have hquad : (u - 1 / 2) ^ 2 < (64 / 81 : ℝ) * u := by nlinarith [hu_ge, hu_big]
      have h3 : ((u - 1 / 2) * L) ^ 2 < (64 / 81 : ℝ) * u * L ^ 2 := by
        have hL2pos : 0 < L ^ 2 := sq_pos_of_pos hLpos
        have heq : ((u - 1 / 2) * L) ^ 2 = (u - 1 / 2) ^ 2 * L ^ 2 := by ring
        rw [heq]
        exact mul_lt_mul_of_pos_right hquad hL2pos
      linarith [hsq_u, h2, h3]
  have hforce_jump := force_jump_of_good hb hd x y hret hy0 hy1 a ht₁_good
  have hno_consec := y_no_consec_true hb hd y hy0 hy1
  have hlog_vs_lin : ∀ᶠ t : ℕ in Filter.atTop,
      4 * (b / d) ^ 2 * Real.log (t : ℝ) ≤ (t : ℝ) / 100 := by
    have h0 : Filter.Tendsto (fun t : ℕ => 4 * (b / d) ^ 2 * (Real.log (t : ℝ) / (t : ℝ)))
        Filter.atTop (nhds 0) := by simpa using tendsto_log_div_nat.const_mul (4 * (b / d) ^ 2)
    filter_upwards [h0.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)),
      Filter.eventually_ge_atTop 1] with t ht ht1
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_right ht (le_of_lt ht_pos)
    have heq : 4 * (b / d) ^ 2 * (Real.log (t : ℝ) / (t : ℝ)) * (t : ℝ) =
        4 * (b / d) ^ 2 * Real.log (t : ℝ) := by field_simp
    rw [heq] at this; linarith
  have hev_all := (hno_consec.and (((hforce_high.and hforce_jump).and (hy_ub.and hy_lb)).and
    hlog_vs_lin)).and (Filter.eventually_ge_atTop 200)
  rw [Filter.eventually_atTop] at hev_all
  rcases hev_all with ⟨N₀, hN₀⟩
  have hy_div0 := count_tendsto_atTop_of_bounded hb y hy_ret false
  have hex_M : ∃ M ≥ N₀, y.act M = false := by
    have h := (Filter.tendsto_atTop_atTop.mp hy_div0) (y.count N₀ false + 1)
    rcases h with ⟨K, hK⟩
    have hlt : y.count N₀ false < y.count (max N₀ K) false := by
      have := hK (max N₀ K) (le_max_right _ _); omega
    by_contra hnone; push Not at hnone
    have heq : y.count (max N₀ K) false = y.count N₀ false := by
      have hstep : ∀ k ≥ N₀, y.count k false = y.count N₀ false := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => rfl
        | succ m hm ih => rw [count_succ, ite_eq_right_iff.mpr (fun h => absurd h (hnone m hm)), add_zero, ih]
      exact hstep (max N₀ K) (le_max_left _ _)
    omega
  rcases hex_M with ⟨M, hMN₀, hM_f⟩
  have hno_two_true : ∀ t ≥ M, y.act (t + 1) = true → y.act t = false := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; exact hM_f
    | succ m hm ih =>
      intro hm2
      by_contra hne
      have hm1 : y.act (m + 1) = true := by cases h : y.act (m + 1) <;> simp_all
      have hm0 : y.act m = false := ih hm1
      have hcf := (hN₀ m (le_trans hMN₀ hm)).1.1 hm0 hm1
      rw [hm2] at hcf; exact Bool.false_ne_true hcf.symm
  set M₁ := max M (Nat.ceil (Real.exp (2 * Real.log 2)) + 1)
  have hex_good_high : ∃ T ≥ M₁,
      (3 / 4 : ℝ) * (b / d) ^ 2 * Real.log (T : ℝ) ≤ (goodCount x y T a : ℝ) := by
    by_cases hbig : ∃ T ≥ M₁, 2 * (b / d) ^ 2 * Real.log (T : ℝ) < (x.count T a : ℝ)
    · rcases hbig with ⟨T, hTM₁, hT⟩
      have hy_ub_T := (hN₀ T (le_trans hMN₀ (le_trans (le_max_left _ _) hTM₁))).1.2.1.2.1
      refine ⟨T, hTM₁, ?_⟩
      have hadd : (goodCount x y T a : ℝ) + (zeroCount x y T a : ℝ) = (x.count T a : ℝ) := by
        exact_mod_cast goodCount_add_zeroCount x y T a
      have hZ : (zeroCount x y T a : ℝ) ≤ (21 / 20 : ℝ) * (b / d) ^ 2 * Real.log (T : ℝ) :=
        le_trans (Nat.cast_le.mpr (zeroCount_le_y_count x y T a)) hy_ub_T
      linarith
    · push Not at hbig
      have hgood_diff : ∀ T ≥ M₁ + 1,
          y.count T true - y.count (M₁ + 1) true ≤ goodCount x y T a := by
        intro T hT
        set S_y := ((Finset.range T).filter (fun j => y.act j = true)) \
          ((Finset.range (M₁ + 1)).filter (fun j => y.act j = true))
        set S_g := (Finset.range T).filter (fun j => x.act j = a ∧ y.act j = false)
        have hsub : (Finset.range (M₁ + 1)).filter (fun j => y.act j = true) ⊆
            (Finset.range T).filter (fun j => y.act j = true) :=
          Finset.filter_subset_filter _ (Finset.range_mono hT)
        have hcard_sy : S_y.card = y.count T true - y.count (M₁ + 1) true :=
          Finset.card_sdiff_of_subset hsub
        rw [← hcard_sy]
        change S_y.card ≤ S_g.card
        apply Finset.card_le_card_of_injOn (fun s => s - 1)
        · intro s hs
          rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range,
            Finset.mem_filter, Finset.mem_range] at hs
          have hs_ge : M₁ + 1 ≤ s := by
            by_contra hlt; exact hs.2 ⟨by omega, hs.1.2⟩
          have hs_lt : s < T := hs.1.1
          have hs_y : y.act s = true := hs.1.2
          have hpred : s - 1 + 1 = s := by omega
          have hs1_ge : M₁ ≤ s - 1 := by omega
          have hmy_prev : y.act (s - 1) = false := hno_two_true (s - 1)
            (le_trans (le_max_left _ _) hs1_ge) (by rwa [hpred])
          have hforce_s := (hN₀ (s - 1) (le_trans hMN₀ (le_trans (le_max_left _ _) hs1_ge))).1.2.1.1.2
          have hx_act : x.act (s - 1) = a := hforce_s hmy_prev (by rwa [hpred]) (hbig (s - 1) hs1_ge)
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), hx_act, hmy_prev⟩)
        · intro s₁ hs₁ s₂ hs₂ h
          rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range,
            Finset.mem_filter, Finset.mem_range] at hs₁ hs₂
          have hs₁_ge : M₁ + 1 ≤ s₁ := by by_contra hlt; exact hs₁.2 ⟨by omega, hs₁.1.2⟩
          have hs₂_ge : M₁ + 1 ≤ s₂ := by by_contra hlt; exact hs₂.2 ⟨by omega, hs₂.1.2⟩
          dsimp only at h
          omega
      have hlog_top : Filter.Tendsto (fun T : ℕ => (3 / 20 : ℝ) * (b / d) ^ 2 * Real.log (T : ℝ))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity)
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have hev_T := (hlog_top.eventually (Filter.eventually_ge_atTop (y.count (M₁ + 1) true : ℝ))).and
        (Filter.eventually_ge_atTop (M₁ + 1))
      rcases hev_T.exists with ⟨T, hT_log, hT_ge⟩
      have hTM₁ : M₁ ≤ T := by omega
      refine ⟨T, hTM₁, ?_⟩
      have hy_lb_T := (hN₀ T (le_trans hMN₀ (le_trans (le_max_left _ _) hTM₁))).1.2.1.2.2
      have hgd := hgood_diff T hT_ge
      have hgd_r : (y.count T true : ℝ) - (y.count (M₁ + 1) true : ℝ) ≤ (goodCount x y T a : ℝ) := by
        have hle : y.count (M₁ + 1) true ≤ y.count T true := count_mono y true hT_ge
        have : ((y.count T true - y.count (M₁ + 1) true : ℕ) : ℝ) ≤ (goodCount x y T a : ℝ) := by
          exact_mod_cast hgd
        rwa [Nat.cast_sub hle] at this
      linarith
  rcases hex_good_high with ⟨T, hTM₁, hT_good⟩
  have hlog2T : (1 / 2 : ℝ) * (b / d) ^ 2 * Real.log ((2 * T : ℕ) : ℝ) ≤ (goodCount x y T a : ℝ) := by
    have hT_exp : Real.exp (2 * Real.log 2) ≤ (T : ℝ) := by
      have h1 : Nat.ceil (Real.exp (2 * Real.log 2)) ≤ T := by
        have := le_trans (le_max_right _ _) hTM₁; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hlog2_le : 2 * Real.log 2 ≤ Real.log (T : ℝ) := by
      calc 2 * Real.log 2 = Real.log (Real.exp (2 * Real.log 2)) := (Real.log_exp _).symm
        _ ≤ Real.log (T : ℝ) := Real.log_le_log (Real.exp_pos _) hT_exp
    have hlog_mul : Real.log ((2 * T : ℕ) : ℝ) = Real.log 2 + Real.log (T : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by
        have : 1 ≤ T := by have := le_trans (le_max_right _ _) hTM₁; omega
        positivity)]
    rw [hlog_mul]
    have hCpos : 0 ≤ (b / d) ^ 2 := by positivity
    nlinarith
  have hex_S : ∃ S ≥ T, (S : ℝ) / 100 - 1 ≤ (x.count S a : ℝ) := by
    by_contra hnone; push Not at hnone
    have hgrow : ∀ k ≤ T, x.count (T + k) a = x.count T a + k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hlt := hnone (T + k) (by omega)
        have hgood_tk : (1 / 2 : ℝ) * (b / d) ^ 2 * Real.log ((T + k : ℕ) : ℝ) ≤
            (goodCount x y (T + k) a : ℝ) := by
          have hlog_le : Real.log ((T + k : ℕ) : ℝ) ≤ Real.log ((2 * T : ℕ) : ℝ) :=
            Real.log_le_log (by
              have : 1 ≤ T := by have := le_trans (le_max_right _ _) hTM₁; omega
              positivity) (by exact_mod_cast (show T + k ≤ 2 * T by omega))
          have hgm : (goodCount x y T a : ℝ) ≤ (goodCount x y (T + k) a : ℝ) :=
            Nat.cast_le.mpr (goodCount_mono x y a (by omega))
          have hCpos : 0 ≤ (b / d) ^ 2 := by positivity
          nlinarith
        have hforce_tk := (hN₀ (T + k) (by
          have := le_trans hMN₀ (le_trans (le_max_left _ _) hTM₁); omega)).1.2.1.1.1
        have hact := hforce_tk hgood_tk (by linarith)
        rw [← Nat.add_assoc, count_succ, ite_eq_left_iff.mpr (fun h => absurd hact h), ih (by omega)]; omega
    have hlt := hnone (T + T) (by omega)
    rw [hgrow T (le_refl T)] at hlt
    have hT200 : 200 ≤ T := (hN₀ T (le_trans hMN₀ (le_trans (le_max_left _ _) hTM₁))).2
    have hT200_r : (200 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT200
    have hcast1 : ((x.count T a + T : ℕ) : ℝ) = (x.count T a : ℝ) + (T : ℝ) := by push_cast; ring
    have hcast2 : ((T + T : ℕ) : ℝ) = 2 * (T : ℝ) := by push_cast; ring
    rw [hcast1, hcast2] at hlt
    have : (0 : ℝ) ≤ (x.count T a : ℝ) := Nat.cast_nonneg _
    linarith
  rcases hex_S with ⟨S, hST, hS⟩
  have hstay : ∀ t ≥ S, (t : ℝ) / 100 - 1 ≤ (x.count t a : ℝ) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hS
    | succ m hm ih =>
      by_cases hle : (x.count m a : ℝ) ≤ (m : ℝ) / 100
      · have hmN₀ : N₀ ≤ m := le_trans hMN₀ (le_trans (le_max_left _ _) (le_trans hTM₁ (le_trans hST hm)))
        have hforce_m := (hN₀ m hmN₀).1.2.1.1.1
        have hy_ub_m := (hN₀ m hmN₀).1.2.1.2.1
        have hlin_m := (hN₀ m hmN₀).1.2.2
        have hm200 : 200 ≤ m := (hN₀ m hmN₀).2
        have hgood_m : (1 / 2 : ℝ) * (b / d) ^ 2 * Real.log (m : ℝ) ≤ (goodCount x y m a : ℝ) := by
          have hadd : (goodCount x y m a : ℝ) + (zeroCount x y m a : ℝ) = (x.count m a : ℝ) := by
            exact_mod_cast goodCount_add_zeroCount x y m a
          have hZ : (zeroCount x y m a : ℝ) ≤ (21 / 20 : ℝ) * (b / d) ^ 2 * Real.log (m : ℝ) :=
            le_trans (Nat.cast_le.mpr (zeroCount_le_y_count x y m a)) hy_ub_m
          have hm_r : (200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm200
          linarith
        have hact := hforce_m hgood_m hle
        rw [count_succ]; simp [hact]; linarith
      · push Not at hle
        have hmono : (x.count m a : ℝ) ≤ (x.count (m + 1) a : ℝ) :=
          Nat.cast_le.mpr (count_mono x a (Nat.le_succ m))
        rw [Nat.cast_add, Nat.cast_one]
        linarith
  filter_upwards [Filter.eventually_ge_atTop (max S 200)] with t ht
  have hst := hstay t (le_trans (le_max_left _ _) ht)
  have ht200 : (200 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) ht)
  linarith

/-- Section 5 (C5, departure recovery): if the two-step trace ever departs from the initial
pairing, then both actions at `x` converge to empirical mean `d` and empirical frequency `1/2`,
while downstream `y` maintains `y.mean t false = d` and `y.mean t true = 0` for all `t ≥ 2`. -/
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
  have hgood_both := exists_good_of_departure hb hd x y hret hy0 hy1 hdep
  have hlin_both : ∀ a : Bool, ∀ᶠ t : ℕ in Filter.atTop, (t : ℝ) / 200 ≤ (x.count t a : ℝ) :=
    fun a => count_ge_linear_of_good hb hd x y hret hy0 hy1 a (hgood_both a)
  have hy_asymp := two_step_y_asymp hb hd y hy0 hy1
  have hy_ub : ∀ᶠ t : ℕ in Filter.atTop,
      (y.count t true : ℝ) ≤ 2 * (b / d) ^ 2 * Real.log (t : ℝ) := by
    have hev := hy_asymp.eventually (Iic_mem_nhds (show (1 : ℝ) < 2 by norm_num))
    filter_upwards [hev, Filter.eventually_ge_atTop 3] with t ht ht3
    have hlog : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
    have hden : 0 < (b / d) ^ 2 * Real.log (t : ℝ) := by positivity
    rw [div_le_iff₀ hden] at ht; linarith
  have hmean_both : ∀ a : Bool, Filter.Tendsto (fun n => x.mean n a) Filter.atTop (nhds d) := by
    intro a
    have hzero_ratio : Filter.Tendsto (fun n : ℕ => d * (zeroCount x y n a : ℝ) / (x.count n a : ℝ))
        Filter.atTop (nhds 0) := by
      apply squeeze_zero' (g := fun n : ℕ => (400 * d * (b / d) ^ 2) * (Real.log (n : ℝ) / (n : ℝ)))
      · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        positivity
      · filter_upwards [hlin_both a, hy_ub, Filter.eventually_ge_atTop 3] with n hlin hyu hn3
        have hZ : (zeroCount x y n a : ℝ) ≤ 2 * (b / d) ^ 2 * Real.log (n : ℝ) :=
          le_trans (Nat.cast_le.mpr (zeroCount_le_y_count x y n a)) hyu
        calc d * (zeroCount x y n a : ℝ) / (x.count n a : ℝ)
            ≤ d * (2 * (b / d) ^ 2 * Real.log (n : ℝ)) / ((n : ℝ) / 200) := by
              apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hlin
          _ = (400 * d * (b / d) ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
      · simpa using tendsto_log_div_nat.const_mul (400 * d * (b / d) ^ 2)
    have hsub : Filter.Tendsto (fun n : ℕ => d - d * (zeroCount x y n a : ℝ) / (x.count n a : ℝ))
        Filter.atTop (nhds (d - 0)) := tendsto_const_nhds.sub hzero_ratio
    rw [sub_zero] at hsub
    exact hsub.congr' (by filter_upwards [Filter.eventually_ge_atTop 2] with n hn; exact (x_mean_eq_sub_zeroCount x y hret hy0 hy1 hn a).symm)
  have hfreq_lb : ∀ a : Bool, ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ∀ᶠ n : ℕ in Filter.atTop, 1 / 2 - δ ≤ (x.count n a : ℝ) / (n : ℝ) := by
    intro a δ hδpos hδlt
    have hforce : ∀ᶠ t : ℕ in Filter.atTop,
        (x.count t a : ℝ) ≤ (1 / 2 - δ / 2) * (t : ℝ) → x.act t = a := by
      have hpos1 : (0 : ℝ) < 1 / 2 - δ / 2 := by linarith
      have hpos2 : (0 : ℝ) < 1 / 2 + δ / 2 := by linarith
      set c := 1 / Real.sqrt (1 / 2 - δ / 2) - 1 / Real.sqrt (1 / 2 + δ / 2)
      have hc_pos : 0 < c := by
        dsimp only [c]
        have hlt : Real.sqrt (1 / 2 - δ / 2) < Real.sqrt (1 / 2 + δ / 2) :=
          Real.sqrt_lt_sqrt (le_of_lt hpos1) (by linarith)
        have := one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hpos1) hlt
        linarith
      have hsmall : ∀ᶠ t : ℕ in Filter.atTop,
          400 * d * (b / d) ^ 2 * (Real.log (t : ℝ) / (t : ℝ)) <
          b * c * Real.sqrt (Real.log (t : ℝ) / (t : ℝ)) := by
        have h0 : Filter.Tendsto (fun t : ℕ => Real.sqrt (Real.log (t : ℝ) / (t : ℝ)))
            Filter.atTop (nhds 0) := by
          have h := (Real.continuous_sqrt.tendsto 0).comp tendsto_log_div_nat
          rw [Real.sqrt_zero] at h
          exact h
        have hev := h0.eventually (Iio_mem_nhds (show (0 : ℝ) < b * c / (400 * d * (b / d) ^ 2) by positivity))
        filter_upwards [hev, Filter.eventually_ge_atTop 3] with t ht ht3
        have hlog : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
        have hrat_pos : 0 < Real.log (t : ℝ) / (t : ℝ) := by positivity
        have hsq_pos : 0 < Real.sqrt (Real.log (t : ℝ) / (t : ℝ)) := Real.sqrt_pos.mpr hrat_pos
        rw [lt_div_iff₀ (by positivity)] at ht
        have hsq : Real.sqrt (Real.log (t : ℝ) / (t : ℝ)) * Real.sqrt (Real.log (t : ℝ) / (t : ℝ)) =
            Real.log (t : ℝ) / (t : ℝ) := Real.mul_self_sqrt (le_of_lt hrat_pos)
        calc 400 * d * (b / d) ^ 2 * (Real.log (t : ℝ) / (t : ℝ))
            = 400 * d * (b / d) ^ 2 * (Real.sqrt (Real.log (t : ℝ) / (t : ℝ)) *
              Real.sqrt (Real.log (t : ℝ) / (t : ℝ))) := by rw [hsq]
          _ = (Real.sqrt (Real.log (t : ℝ) / (t : ℝ)) * (400 * d * (b / d) ^ 2)) *
              Real.sqrt (Real.log (t : ℝ) / (t : ℝ)) := by ring
          _ < (b * c) * Real.sqrt (Real.log (t : ℝ) / (t : ℝ)) := by gcongr
      filter_upwards [hlin_both a, hy_ub, hsmall, Filter.eventually_ge_atTop 3] with
        t hlin hyu hsm ht3 hle
      by_contra hne
      have hxt : x.act t = !a := by cases a <;> cases h : x.act t <;> simp_all
      have hucb := x.ucb_rule t (by omega)
      change ucbScore b (x.mean t (!(x.act t))) t (x.count t (!(x.act t))) ≤
        ucbScore b (x.mean t (x.act t)) t (x.count t (x.act t)) at hucb
      rw [hxt, Bool.not_not] at hucb
      unfold ucbScore ucbBonus at hucb
      rw [x_mean_eq_sub_zeroCount x y hret hy0 hy1 (by omega) a] at hucb
      have hy_ret : ∀ j, 0 ≤ x.ret j ∧ x.ret j ≤ d := fun j => by
        rw [hret j]; cases h : y.act j
        · rw [hy0 j h]; exact ⟨le_of_lt hd, le_refl d⟩
        · rw [hy1 j h]; exact ⟨le_refl 0, le_of_lt hd⟩
      have hm_na := (mean_bounds_of_ret_bounds x hy_ret (t := t) (by omega) (!a)).2
      have hNna_ge : (1 / 2 + δ / 2) * (t : ℝ) ≤ (x.count t (!a) : ℝ) := by
        have hsum : (x.count t false : ℝ) + (x.count t true : ℝ) = (t : ℝ) := by
          exact_mod_cast count_add_count x t
        cases a <;> simp at hle ⊢ <;> linarith
      have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
      have hbon_a : (1 / Real.sqrt (1 / 2 - δ / 2)) * Real.sqrt (Real.log (t : ℝ) / (t : ℝ)) ≤
          Real.sqrt (Real.log (t : ℝ) / (x.count t a : ℝ)) := by
        have h1 : Real.log (t : ℝ) / ((1 / 2 - δ / 2) * (t : ℝ)) ≤
            Real.log (t : ℝ) / (x.count t a : ℝ) :=
          div_le_div_of_nonneg_left hlog_nn (Nat.cast_pos.mpr (count_pos_of_two_le x (by omega) a)) hle
        have h2 := Real.sqrt_le_sqrt h1
        have heq : Real.sqrt (Real.log (t : ℝ) / ((1 / 2 - δ / 2) * (t : ℝ))) =
            (1 / Real.sqrt (1 / 2 - δ / 2)) * Real.sqrt (Real.log (t : ℝ) / (t : ℝ)) := by
          rw [mul_comm (1 / 2 - δ / 2) (t : ℝ), ← div_div, Real.sqrt_div (by positivity),
            div_eq_mul_inv, mul_comm, ← one_div]
        linarith
      have hbon_na : Real.sqrt (Real.log (t : ℝ) / (x.count t (!a) : ℝ)) ≤
          (1 / Real.sqrt (1 / 2 + δ / 2)) * Real.sqrt (Real.log (t : ℝ) / (t : ℝ)) := by
        have h1 : Real.log (t : ℝ) / (x.count t (!a) : ℝ) ≤
            Real.log (t : ℝ) / ((1 / 2 + δ / 2) * (t : ℝ)) :=
          div_le_div_of_nonneg_left hlog_nn (by positivity) hNna_ge
        have h2 := Real.sqrt_le_sqrt h1
        have heq : Real.sqrt (Real.log (t : ℝ) / ((1 / 2 + δ / 2) * (t : ℝ))) =
            (1 / Real.sqrt (1 / 2 + δ / 2)) * Real.sqrt (Real.log (t : ℝ) / (t : ℝ)) := by
          rw [mul_comm (1 / 2 + δ / 2) (t : ℝ), ← div_div, Real.sqrt_div (by positivity),
            div_eq_mul_inv, mul_comm, ← one_div]
        linarith
      have hZ_ub : d * (zeroCount x y t a : ℝ) / (x.count t a : ℝ) ≤
          400 * d * (b / d) ^ 2 * (Real.log (t : ℝ) / (t : ℝ)) := by
        have hZ : (zeroCount x y t a : ℝ) ≤ 2 * (b / d) ^ 2 * Real.log (t : ℝ) :=
          le_trans (Nat.cast_le.mpr (zeroCount_le_y_count x y t a)) hyu
        calc d * (zeroCount x y t a : ℝ) / (x.count t a : ℝ)
            ≤ d * (2 * (b / d) ^ 2 * Real.log (t : ℝ)) / ((t : ℝ) / 200) := by
              apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hlin
          _ = 400 * d * (b / d) ^ 2 * (Real.log (t : ℝ) / (t : ℝ)) := by ring
      have hdiff : b * c * Real.sqrt (Real.log (t : ℝ) / (t : ℝ)) ≤
          b * Real.sqrt (Real.log (t : ℝ) / (x.count t a : ℝ)) -
          b * Real.sqrt (Real.log (t : ℝ) / (x.count t (!a) : ℝ)) := by
        dsimp only [c]; nlinarith
      linarith
    rw [Filter.eventually_atTop] at hforce
    rcases hforce with ⟨N, hN⟩
    have hex_cross : ∃ T ≥ N, (1 / 2 - δ / 2) * (T : ℝ) - 1 ≤ (x.count T a : ℝ) := by
      by_contra hnone
      push Not at hnone
      have hgrow : ∀ k : ℕ, x.count (N + k) a = x.count N a + k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hlt := hnone (N + k) (by omega)
          have hact := hN (N + k) (by omega) (by linarith)
          rw [← Nat.add_assoc, count_succ]; simp [hact, ih]; omega
      have hlt := hnone (N + N) (by omega)
      rw [hgrow N] at hlt
      have : (N : ℝ) ≤ (x.count N a : ℝ) + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (x.count N a)]
      have hcast : ((x.count N a + N : ℕ) : ℝ) = (x.count N a : ℝ) + (N : ℝ) := by push_cast; ring
      rw [hcast] at hlt
      have hcast2 : ((N + N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
      rw [hcast2] at hlt
      nlinarith
    rcases hex_cross with ⟨T, hTN, hT⟩
    have hstay : ∀ n ≥ T, (1 / 2 - δ / 2) * (n : ℝ) - 1 ≤ (x.count n a : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hT
      | succ m hm ih =>
        by_cases hle : (x.count m a : ℝ) ≤ (1 / 2 - δ / 2) * (m : ℝ)
        · have hact := hN m (le_trans hTN hm) hle
          rw [count_succ]; simp [hact]; linarith
        · push Not at hle
          have hmono : (x.count m a : ℝ) ≤ (x.count (m + 1) a : ℝ) :=
            Nat.cast_le.mpr (count_mono x a (Nat.le_succ m))
          rw [Nat.cast_add, Nat.cast_one]
          linarith
    filter_upwards [Filter.eventually_ge_atTop (max T (Nat.ceil (2 / δ) + 1))] with n hn
    have hnT : T ≤ n := le_trans (le_max_left _ _) hn
    have hst := hstay n hnT
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := by have := le_trans (le_max_right _ _) hn; omega
      positivity
    have h2δ : 2 / δ ≤ (n : ℝ) := by
      have h1 : Nat.ceil (2 / δ) ≤ n := by have := le_trans (le_max_right _ _) hn; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    rw [le_div_iff₀ hn_pos]
    have : 1 ≤ (δ / 2) * (n : ℝ) := by
      rw [div_le_iff₀ hδpos] at h2δ
      linarith
    linarith
  constructor
  · intro a
    refine ⟨hmean_both a, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [← Filter.eventually_atTop]
    set δ := min (ε / 2) (1 / 8)
    have hδpos : 0 < δ := by positivity
    have hδlt : δ < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hev := (hfreq_lb a δ hδpos hδlt).and (hfreq_lb (!a) δ hδpos hδlt)
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with n ⟨h1, h2⟩ hn1
    have hsum : (x.count n a : ℝ) / (n : ℝ) + (x.count n (!a) : ℝ) / (n : ℝ) = 1 := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      rw [← add_div]
      have hadd : (x.count n a : ℝ) + (x.count n (!a) : ℝ) = (n : ℝ) := by
        have h := count_add_count x n
        have hnat : x.count n a + x.count n (!a) = n := by cases a <;> simp <;> omega
        exact_mod_cast hnat
      rw [hadd, div_self hn_ne]
    rw [Real.dist_eq, abs_lt]
    have hδle : δ ≤ ε / 2 := min_le_left _ _
    constructor <;> linarith
  · intro t ht
    refine ⟨?_, mean_true_eq_zero y hy1 t⟩
    unfold TwoActionUcbTrace.mean TwoActionUcbTrace.sumRet
    have hsum : ∑ j ∈ (Finset.range t).filter (fun j => y.act j = false), y.ret j =
        (y.count t false : ℝ) * d := by
      have : ∑ j ∈ (Finset.range t).filter (fun j => y.act j = false), y.ret j =
          ∑ _j ∈ (Finset.range t).filter (fun j => y.act j = false), d :=
        Finset.sum_congr rfl (fun j hj => hy0 j (Finset.mem_filter.mp hj).2)
      rw [this, Finset.sum_const, nsmul_eq_mul]; rfl
    rw [hsum]
    have hne : (y.count t false : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (count_pos_of_two_le y ht false))
    field_simp

/-- Section 5 (C5c): under Hermite–Lindemann, if `b / d` is algebraic then no admissible
two-step trace pair can ever depart from its initial pairing. -/
theorem two_step_algebraic_persistent {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (halg : IsAlgebraic ℚ (b / d))
    (x y : TwoActionUcbTrace b)
    (hret : ∀ t, x.ret t = y.ret t)
    (hy0 : ∀ t, y.act t = false → y.ret t = d)
    (hy1 : ∀ t, y.act t = true → y.ret t = 0) :
    ¬ (HermiteLindemann ∧ ∃ t, initialPerm x y (x.act t) ≠ y.act t) := by
  rintro ⟨hHL, hdep⟩
  have hnotie : NoPostInitTie y := by
    intro t ht heq
    have hm0 : y.mean t false = d := by
      unfold TwoActionUcbTrace.mean TwoActionUcbTrace.sumRet
      have hsum : ∑ j ∈ (Finset.range t).filter (fun j => y.act j = false), y.ret j =
          (y.count t false : ℝ) * d := by
        have : ∑ j ∈ (Finset.range t).filter (fun j => y.act j = false), y.ret j =
            ∑ _j ∈ (Finset.range t).filter (fun j => y.act j = false), d :=
          Finset.sum_congr rfl (fun j hj => hy0 j (Finset.mem_filter.mp hj).2)
        rw [this, Finset.sum_const, nsmul_eq_mul]; rfl
      rw [hsum]
      have hne : (y.count t false : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (count_pos_of_two_le y ht false))
      field_simp
    have hm1 : y.mean t true = 0 := mean_true_eq_zero y hy1 t
    rw [hm0, hm1] at heq
    unfold ucbScore at heq
    rw [zero_add] at heq
    have hsum_cnt : y.count t false + y.count t true = t := count_add_count y t
    have htie : HasScoreTie b d := by
      refine ⟨y.count t false, y.count t true, 1,
        count_pos_of_two_le y ht false, count_pos_of_two_le y ht true,
        le_rfl, by norm_num, ?_⟩
      rw [hsum_cnt, Rat.cast_one, mul_one]
      exact heq
    exact no_tie_of_algebraic_ratio hb hd halg ⟨hHL, htie⟩
  have hp := pairing_persists_of_no_ties x y (fun t => by rw [zero_add]; exact hret t) hnotie
  rcases hdep with ⟨t, ht⟩
  exact ht (hp t)

private lemma card_attach_filter_ts {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.attach.filter (fun x => p x.1)).card = (s.filter p).card := by
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  congr 1
  ext x
  simp [and_comm]

private lemma sum_attach_filter_ts {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p]
    (g : α → ℝ) :
    ∑ x ∈ s.attach.filter (fun x => p x.1), g x.1 = ∑ x ∈ s.filter p, g x := by
  have h : (s.attach.filter (fun x => p x.1)).map ⟨Subtype.val, Subtype.val_injective⟩ =
      s.filter p := by
    ext x; simp [and_comm]
  rw [← h, Finset.sum_map]
  rfl

private noncomputable def tieConstTS : ℝ :=
  1 / ((1 - 1 / Real.sqrt 2) * Real.sqrt (Real.log 3))

private noncomputable def greedyActTS (b d : ℝ) : ℕ → Bool
  | 0 => false
  | 1 => true
  | t + 2 =>
    let c0 := ((Finset.range (t + 2)).attach.filter (fun j => greedyActTS b d j.1 = false)).card
    let c1 := ((Finset.range (t + 2)).attach.filter (fun j => greedyActTS b d j.1 = true)).card
    @ite _ (ucbScore b 0 (t + 2) c1 ≤ ucbScore b d (t + 2) c0) (Classical.propDecidable _)
      false true
termination_by t => t
decreasing_by all_goals exact Finset.mem_range.mp (Subtype.property _)

private lemma greedyActTS_zero (b d : ℝ) : greedyActTS b d 0 = false := by simp [greedyActTS]
private lemma greedyActTS_one (b d : ℝ) : greedyActTS b d 1 = true := by simp [greedyActTS]

private lemma greedyActTS_ge_two (b d : ℝ) (t : ℕ) (ht : 2 ≤ t) :
    greedyActTS b d t =
      let c0 := ((Finset.range t).filter (fun j => greedyActTS b d j = false)).card
      let c1 := ((Finset.range t).filter (fun j => greedyActTS b d j = true)).card
      @ite _ (ucbScore b 0 t c1 ≤ ucbScore b d t c0) (Classical.propDecidable _)
        false true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  conv_lhs => unfold greedyActTS
  dsimp only
  have hc0 := card_attach_filter_ts (Finset.range (k + 2)) (fun j => greedyActTS b d j = false)
  have hc1 := card_attach_filter_ts (Finset.range (k + 2)) (fun j => greedyActTS b d j = true)
  simp only [hc0, hc1]

private noncomputable def greedyRetTS (b d : ℝ) (t : ℕ) : ℝ :=
  if greedyActTS b d t = false then d else 0

private lemma greedyTS_count_false_pos (b d : ℝ) (t : ℕ) (ht : 2 ≤ t) :
    0 < ((Finset.range t).filter (fun j => greedyActTS b d j = false)).card :=
  Finset.card_pos.mpr
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), greedyActTS_zero b d⟩⟩

private lemma greedyTS_sumRet_false (b d : ℝ) (t : ℕ) :
    ∑ j ∈ (Finset.range t).filter (fun j => greedyActTS b d j = false), greedyRetTS b d j =
      (((Finset.range t).filter (fun j => greedyActTS b d j = false)).card : ℝ) * d := by
  have h : ∀ j ∈ (Finset.range t).filter (fun j => greedyActTS b d j = false),
      greedyRetTS b d j = d := by
    intro j hj; simp [greedyRetTS, (Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

private lemma greedyTS_sumRet_true (b d : ℝ) (t : ℕ) :
    ∑ j ∈ (Finset.range t).filter (fun j => greedyActTS b d j = true), greedyRetTS b d j = 0 := by
  have h : ∀ j ∈ (Finset.range t).filter (fun j => greedyActTS b d j = true),
      greedyRetTS b d j = 0 := by
    intro j hj; simp [greedyRetTS, (Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl h, Finset.sum_const_zero]

private noncomputable def greedyTraceTS (b d : ℝ) : TwoActionUcbTrace b where
  act := greedyActTS b d
  ret := greedyRetTS b d
  init_distinct := by rw [greedyActTS_zero, greedyActTS_one]; decide
  ucb_rule := by
    intro t ht
    dsimp only
    have hc0 : (((Finset.range t).filter (fun j => greedyActTS b d j = false)).card : ℝ) ≠ 0 := by
      exact_mod_cast (greedyTS_count_false_pos b d t ht).ne'
    have hm0 : (∑ j ∈ (Finset.range t).filter (fun j => greedyActTS b d j = false),
        greedyRetTS b d j) /
        (((Finset.range t).filter (fun j => greedyActTS b d j = false)).card : ℝ) = d := by
      rw [greedyTS_sumRet_false, mul_div_cancel_left₀ _ hc0]
    have hm1 : (∑ j ∈ (Finset.range t).filter (fun j => greedyActTS b d j = true),
        greedyRetTS b d j) /
        (((Finset.range t).filter (fun j => greedyActTS b d j = true)).card : ℝ) = 0 := by
      rw [greedyTS_sumRet_true, zero_div]
    rw [greedyActTS_ge_two b d t ht]
    dsimp only
    split_ifs with h
    · simp only [Bool.not_false]; rw [hm0, hm1]; exact h
    · simp only [Bool.not_true]; rw [hm0, hm1]; exact le_of_not_ge h

private lemma greedyActTS_tieConst_two : greedyActTS tieConstTS 1 2 = false := by
  rw [greedyActTS_ge_two tieConstTS 1 2 le_rfl]
  have hf0 : ((Finset.range 2).filter (fun j => greedyActTS tieConstTS 1 j = false)).card = 1 := by
    have : (Finset.range 2).filter (fun j => greedyActTS tieConstTS 1 j = false) = {0} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro ⟨hj, hact⟩; interval_cases j
        · rfl
        · rw [greedyActTS_one] at hact; cases hact
      · rintro rfl; exact ⟨by omega, greedyActTS_zero _ _⟩
    rw [this, Finset.card_singleton]
  have hf1 : ((Finset.range 2).filter (fun j => greedyActTS tieConstTS 1 j = true)).card = 1 := by
    have : (Finset.range 2).filter (fun j => greedyActTS tieConstTS 1 j = true) = {1} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro ⟨hj, hact⟩; interval_cases j
        · rw [greedyActTS_zero] at hact; cases hact
        · rfl
      · rintro rfl; exact ⟨by omega, greedyActTS_one _ _⟩
    rw [this, Finset.card_singleton]
  dsimp only
  rw [hf0, hf1]
  have hle : ucbScore tieConstTS 0 2 1 ≤ ucbScore tieConstTS 1 2 1 := by simp [ucbScore]
  simp [hle]

private lemma greedyActTS_tieConst_three : greedyActTS tieConstTS 1 3 = false := by
  rw [greedyActTS_ge_two tieConstTS 1 3 (by omega)]
  have hf0 : ((Finset.range 3).filter (fun j => greedyActTS tieConstTS 1 j = false)).card = 2 := by
    have : (Finset.range 3).filter (fun j => greedyActTS tieConstTS 1 j = false) = {0, 2} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro ⟨hj, hact⟩; interval_cases j
        · left; rfl
        · rw [greedyActTS_one] at hact; cases hact
        · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨by omega, greedyActTS_zero _ _⟩
        · exact ⟨by omega, greedyActTS_tieConst_two⟩
    rw [this, Finset.card_pair (by decide)]
  have hf1 : ((Finset.range 3).filter (fun j => greedyActTS tieConstTS 1 j = true)).card = 1 := by
    have : (Finset.range 3).filter (fun j => greedyActTS tieConstTS 1 j = true) = {1} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro ⟨hj, hact⟩; interval_cases j
        · rw [greedyActTS_zero] at hact; cases hact
        · rfl
        · rw [greedyActTS_tieConst_two] at hact; cases hact
      · rintro rfl; exact ⟨by omega, greedyActTS_one _ _⟩
    rw [this, Finset.card_singleton]
  dsimp only
  rw [hf0, hf1]
  have htie : ucbScore tieConstTS 0 3 1 = ucbScore tieConstTS 1 3 2 := by
    simp only [ucbScore, zero_add]
    exact two_step_tie_witness.symm
  simp [htie]

private noncomputable def flip3ActTS : ℕ → Bool
  | 0 => false
  | 1 => true
  | 2 => false
  | 3 => true
  | t + 4 =>
    let ret := greedyRetTS tieConstTS 1
    let f0 := (Finset.range (t + 4)).attach.filter (fun j => flip3ActTS j.1 = false)
    let f1 := (Finset.range (t + 4)).attach.filter (fun j => flip3ActTS j.1 = true)
    let m0 := (∑ j ∈ f0, ret j.1) / (f0.card : ℝ)
    let m1 := (∑ j ∈ f1, ret j.1) / (f1.card : ℝ)
    @ite _ (ucbScore tieConstTS m1 (t + 4) f1.card ≤ ucbScore tieConstTS m0 (t + 4) f0.card)
      (Classical.propDecidable _) false true
termination_by t => t
decreasing_by all_goals exact Finset.mem_range.mp (Subtype.property _)

private lemma flip3ActTS_0 : flip3ActTS 0 = false := by simp [flip3ActTS]
private lemma flip3ActTS_1 : flip3ActTS 1 = true := by simp [flip3ActTS]
private lemma flip3ActTS_2 : flip3ActTS 2 = false := by simp [flip3ActTS]
private lemma flip3ActTS_3 : flip3ActTS 3 = true := by simp [flip3ActTS]

private lemma flip3ActTS_ge_four (t : ℕ) (ht : 4 ≤ t) :
    flip3ActTS t =
      let ret := greedyRetTS tieConstTS 1
      let f0 := (Finset.range t).filter (fun j => flip3ActTS j = false)
      let f1 := (Finset.range t).filter (fun j => flip3ActTS j = true)
      let m0 := (∑ j ∈ f0, ret j) / (f0.card : ℝ)
      let m1 := (∑ j ∈ f1, ret j) / (f1.card : ℝ)
      @ite _ (ucbScore tieConstTS m1 t f1.card ≤ ucbScore tieConstTS m0 t f0.card)
        (Classical.propDecidable _) false true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  conv_lhs => unfold flip3ActTS
  dsimp only
  have hc0 := card_attach_filter_ts (Finset.range (k + 4)) (fun j => flip3ActTS j = false)
  have hc1 := card_attach_filter_ts (Finset.range (k + 4)) (fun j => flip3ActTS j = true)
  have hs0 := sum_attach_filter_ts (Finset.range (k + 4)) (fun j => flip3ActTS j = false)
    (greedyRetTS tieConstTS 1)
  have hs1 := sum_attach_filter_ts (Finset.range (k + 4)) (fun j => flip3ActTS j = true)
    (greedyRetTS tieConstTS 1)
  simp only [hc0, hc1, hs0, hs1]

private noncomputable def flip3TraceTS : TwoActionUcbTrace tieConstTS where
  act := flip3ActTS
  ret := greedyRetTS tieConstTS 1
  init_distinct := by rw [flip3ActTS_0, flip3ActTS_1]; decide
  ucb_rule := by
    intro t ht
    dsimp only
    by_cases h2 : t = 2
    · subst h2
      simp only [flip3ActTS_2, Bool.not_false]
      have hf0 : (Finset.range 2).filter (fun j => flip3ActTS j = false) = {0} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro ⟨hj, hact⟩; interval_cases j
          · rfl
          · rw [flip3ActTS_1] at hact; cases hact
        · rintro rfl; exact ⟨by omega, flip3ActTS_0⟩
      have hf1 : (Finset.range 2).filter (fun j => flip3ActTS j = true) = {1} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro ⟨hj, hact⟩; interval_cases j
          · rw [flip3ActTS_0] at hact; cases hact
          · rfl
        · rintro rfl; exact ⟨by omega, flip3ActTS_1⟩
      rw [hf0, hf1, Finset.card_singleton, Finset.sum_singleton, Finset.sum_singleton]
      simp [greedyRetTS, greedyActTS_zero, greedyActTS_one, ucbScore]
    · by_cases h3 : t = 3
      · subst h3
        simp only [flip3ActTS_3, Bool.not_true]
        have hf0 : (Finset.range 3).filter (fun j => flip3ActTS j = false) = {0, 2} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro ⟨hj, hact⟩; interval_cases j
            · left; rfl
            · rw [flip3ActTS_1] at hact; cases hact
            · right; rfl
          · rintro (rfl | rfl)
            · exact ⟨by omega, flip3ActTS_0⟩
            · exact ⟨by omega, flip3ActTS_2⟩
        have hf1 : (Finset.range 3).filter (fun j => flip3ActTS j = true) = {1} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · intro ⟨hj, hact⟩; interval_cases j
            · rw [flip3ActTS_0] at hact; cases hact
            · rfl
            · rw [flip3ActTS_2] at hact; cases hact
          · rintro rfl; exact ⟨by omega, flip3ActTS_1⟩
        rw [hf0, hf1, Finset.card_pair (by decide), Finset.card_singleton,
          Finset.sum_pair (by decide), Finset.sum_singleton]
        have hr0 : greedyRetTS tieConstTS 1 0 = 1 := by simp [greedyRetTS, greedyActTS_zero]
        have hr1 : greedyRetTS tieConstTS 1 1 = 0 := by simp [greedyRetTS, greedyActTS_one]
        have hr2 : greedyRetTS tieConstTS 1 2 = 1 := by
          simp [greedyRetTS, greedyActTS_tieConst_two]
        rw [hr0, hr1, hr2]
        have hmean0 : ((1 : ℝ) + 1) / (2 : ℕ) = 1 := by norm_num
        have hmean1 : (0 : ℝ) / (1 : ℕ) = 0 := by norm_num
        rw [hmean0, hmean1]
        simp only [ucbScore, zero_add]
        exact le_of_eq two_step_tie_witness
      · have h4 : 4 ≤ t := by omega
        rw [flip3ActTS_ge_four t h4]
        dsimp only
        split_ifs with h
        · simp only [Bool.not_false]; exact h
        · simp only [Bool.not_true]; exact le_of_not_ge h

/-- Section 5 (C5d): at the explicit tie constant `c = 1 / ((1 - 1 / √2) * √(log 3))`
with `d = 1`, there exist both an admissible two-step trace pair whose pairing persists
forever and an admissible two-step trace pair whose pairing departs. -/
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
  dsimp only
  constructor
  · refine ⟨greedyTraceTS tieConstTS 1, greedyTraceTS tieConstTS 1, fun _ => rfl, ?_, ?_, ?_⟩
    · intro t ht; simp [greedyTraceTS, greedyRetTS] at ht ⊢; exact ht
    · intro t ht; simp [greedyTraceTS, greedyRetTS] at ht ⊢; exact ht
    · intro t
      simp only [initialPerm, greedyTraceTS, greedyActTS_zero, greedyActTS_one]
      cases greedyActTS tieConstTS 1 t <;> rfl
  · refine ⟨flip3TraceTS, greedyTraceTS tieConstTS 1, fun _ => rfl, ?_, ?_, ?_⟩
    · intro t ht; simp [greedyTraceTS, greedyRetTS] at ht ⊢; exact ht
    · intro t ht; simp [greedyTraceTS, greedyRetTS] at ht ⊢; exact ht
    · refine ⟨3, ?_⟩
      have hx0 : flip3TraceTS.act 0 = false := flip3ActTS_0
      have hx3 : flip3TraceTS.act 3 = true := flip3ActTS_3
      have hy0 : (greedyTraceTS tieConstTS 1).act 0 = false := greedyActTS_zero _ _
      have hy1 : (greedyTraceTS tieConstTS 1).act 1 = true := greedyActTS_one _ _
      have hy3 : (greedyTraceTS tieConstTS 1).act 3 = false := greedyActTS_tieConst_three
      simp [initialPerm, hx0, hx3, hy0, hy1, hy3]

/-- Section 6 (C5e / P6): in the two-step deterministic OPFF example with `b = d = 1`,
for any admissible two-action UCB traces `x, y` with `x.ret t = y.ret t`,
`y.act t = false → y.ret t = 1`, and `y.act t = true → y.ret t = 0`:
1. for every `n > 0`, the full average over ALL downstream visits at `y` equals
   `1 - (y.count n true : ℝ) / n`, and converges to `1` as `n → ∞`;
2. assuming `HermiteLindemann`, there exists an earlier action `a : Bool` paired with `true`
   (`initialPerm x y a = true`) such that `x.count n a → ∞`, infinitely many rounds `t` have
   `x.act t = a ∧ y.ret t = 0`, EVERY round `t` preceded by `x.act t = a` has downstream return
   `y.ret t = 0`, and `x.mean t a = 0` after every sample (`0 < x.count t a`). -/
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
  have hid : ∀ n : ℕ, 0 < n →
      (∑ j ∈ Finset.range n, y.ret j) / (n : ℝ) = 1 - (y.count n true : ℝ) / (n : ℝ) := by
    intro n hn
    have hsplit : ∑ j ∈ Finset.range n, y.ret j =
        (∑ j ∈ (Finset.range n).filter (fun j => y.act j = false), y.ret j) +
        (∑ j ∈ (Finset.range n).filter (fun j => ¬ y.act j = false), y.ret j) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun j => y.act j = false)
        (fun j => y.ret j)).symm
    have hsum0 : ∑ j ∈ (Finset.range n).filter (fun j => y.act j = false), y.ret j =
        (y.count n false : ℝ) := by
      have : ∑ j ∈ (Finset.range n).filter (fun j => y.act j = false), y.ret j =
          ∑ _j ∈ (Finset.range n).filter (fun j => y.act j = false), (1 : ℝ) :=
        Finset.sum_congr rfl (fun j hj => hy0 j (Finset.mem_filter.mp hj).2)
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    have hsum1 : ∑ j ∈ (Finset.range n).filter (fun j => ¬ y.act j = false), y.ret j = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hne : y.act j ≠ false := (Finset.mem_filter.mp hj).2
      have ht : y.act j = true := by cases h : y.act j <;> simp_all
      exact hy1 j ht
    have hadd : (y.count n false : ℝ) + (y.count n true : ℝ) = (n : ℝ) := by
      exact_mod_cast count_add_count y n
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    rw [hsplit, hsum0, hsum1, add_zero]
    field_simp
    linarith
  have hlim : Filter.Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, y.ret j) / (n : ℝ))
      Filter.atTop (nhds 1) := by
    have hasymp := two_step_y_asymp zero_lt_one zero_lt_one y hy0 hy1
    have hprod : Filter.Tendsto
        (fun n : ℕ => ((y.count n true : ℝ) / (((1 : ℝ) / 1) ^ 2 * Real.log (n : ℝ))) *
          (Real.log (n : ℝ) / (n : ℝ))) Filter.atTop (nhds 0) := by
      simpa using hasymp.mul tendsto_log_div_nat
    have hkn : Filter.Tendsto (fun n : ℕ => (y.count n true : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) := by
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hlog : Real.log (n : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - (y.count n true : ℝ) / (n : ℝ))
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hkn
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (hid n hn).symm
  refine ⟨hid, hlim, ?_⟩
  intro hHL
  have hpair : ∀ t : ℕ, initialPerm x y (x.act t) = y.act t := by
    by_contra h
    push_neg at h
    exact two_step_algebraic_persistent zero_lt_one zero_lt_one
      (by rw [div_one]; exact isAlgebraic_one) x y hret hy0 hy1 ⟨hHL, h⟩
  rcases (initialPerm_bijective x y).2 true with ⟨a, ha⟩
  have hcount_eq : ∀ n : ℕ, x.count n a = y.count n true := fun n => by
    rw [count_eq_of_paired x y n (fun j _ => hpair j) a, ha]
  have hy_div : Filter.Tendsto (fun n => y.count n true) Filter.atTop Filter.atTop :=
    count_tendsto_atTop_of_bounded (d := 1) zero_lt_one y
      (fun t => by
        cases h : y.act t with
        | false => rw [hy0 t h]; norm_num
        | true => rw [hy1 t h]; norm_num) true
  have hx_div : Filter.Tendsto (fun n => x.count n a) Filter.atTop Filter.atTop :=
    hy_div.congr (fun n => (hcount_eq n).symm)
  have hret0 : ∀ t : ℕ, x.act t = a → y.ret t = 0 := fun t ht =>
    hy1 t (by rw [← hpair t, ht, ha])
  have hinf : ∀ N : ℕ, ∃ t ≥ N, x.act t = a ∧ y.ret t = 0 := by
    intro N
    rcases Filter.eventually_atTop.mp
        (Filter.tendsto_atTop.mp hx_div (x.count N a + 1)) with ⟨M₀, hM₀⟩
    let M := max M₀ N
    have hgt : x.count N a < x.count M a := by
      have := hM₀ M (le_max_left M₀ N); omega
    have hex : ∃ t ∈ Finset.range M, N ≤ t ∧ x.act t = a := by
      by_contra hnone
      push_neg at hnone
      have hsub : (Finset.range M).filter (fun j => x.act j = a) ⊆
          (Finset.range N).filter (fun j => x.act j = a) := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
        refine ⟨?_, hj.2⟩
        by_contra hge
        exact hnone j (Finset.mem_range.mpr hj.1) (Nat.le_of_not_lt hge) hj.2
      have hle : x.count M a ≤ x.count N a := Finset.card_le_card hsub
      omega
    rcases hex with ⟨t, _, htN, hta⟩
    exact ⟨t, htN, hta, hret0 t hta⟩
  have hmean0 : ∀ t : ℕ, 0 < x.count t a → x.mean t a = 0 :=
    (two_step_persistent_branch zero_lt_one zero_lt_one x y hret hy0 hy1 hpair a ha).1
  exact ⟨a, ha, hx_div, hinf, hret0, hmean0⟩

end McUcbCounterexample
