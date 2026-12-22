/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import McUcbCounterexample.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

set_option autoImplicit false

@[expose] public section

namespace McUcbCounterexample

lemma count_add_count {b : ℝ} (tr : TwoActionUcbTrace b) (n : ℕ) :
    tr.count n false + tr.count n true = n := by
  unfold TwoActionUcbTrace.count
  have hdisj : Disjoint ((Finset.range n).filter (fun j => tr.act j = false))
      ((Finset.range n).filter (fun j => tr.act j = true)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    rw [h1] at h2
    exact Bool.false_ne_true h2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.range n).filter (fun j => tr.act j = false) ∪
      (Finset.range n).filter (fun j => tr.act j = true) = Finset.range n := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    · intro hj
      cases h : tr.act j
      · exact Or.inl ⟨hj, rfl⟩
      · exact Or.inr ⟨hj, rfl⟩
  rw [hunion, Finset.card_range]

lemma count_mono {b : ℝ} (tr : TwoActionUcbTrace b) (a : Bool) :
    Monotone (fun n => tr.count n a) := by
  intro m n hmn
  unfold TwoActionUcbTrace.count
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmn))

lemma count_succ {b : ℝ} (tr : TwoActionUcbTrace b) (n : ℕ) (a : Bool) :
    tr.count (n + 1) a = tr.count n a + if tr.act n = a then 1 else 0 := by
  unfold TwoActionUcbTrace.count
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

lemma count_le_self {b : ℝ} (tr : TwoActionUcbTrace b) (n : ℕ) (a : Bool) :
    tr.count n a ≤ n := by
  have := count_add_count tr n
  cases a <;> omega

lemma count_pos_of_two_le {b : ℝ} (tr : TwoActionUcbTrace b) {t : ℕ} (ht : 2 ≤ t) (a : Bool) :
    0 < tr.count t a := by
  unfold TwoActionUcbTrace.count
  apply Finset.card_pos.mpr
  by_cases h0 : tr.act 0 = a
  · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩⟩
  · have h1 : tr.act 1 = a := by
      cases a <;> cases h0' : tr.act 0 <;> cases h1' : tr.act 1 <;>
        have := tr.init_distinct <;> simp_all
    exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1⟩⟩

lemma mean_true_eq_zero {b : ℝ} (tr : TwoActionUcbTrace b)
    (hzero : ∀ t, tr.act t = true → tr.ret t = 0) (t : ℕ) :
    tr.mean t true = 0 := by
  unfold TwoActionUcbTrace.mean TwoActionUcbTrace.sumRet
  have hsum : ∑ j ∈ (Finset.range t).filter (fun j => tr.act j = true), tr.ret j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact hzero j (Finset.mem_filter.mp hj).2
  rw [hsum, zero_div]

lemma exists_last_act_lt {b : ℝ} (tr : TwoActionUcbTrace b) (a : Bool) {n : ℕ}
    (hpos : 0 < tr.count n a) :
    ∃ t < n, tr.act t = a ∧ ∀ j, t < j → j < n → tr.act j ≠ a := by
  unfold TwoActionUcbTrace.count at hpos
  set S := (Finset.range n).filter (fun j => tr.act j = a)
  have hne : S.Nonempty := Finset.card_pos.mp hpos
  refine ⟨S.max' hne, ?_, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.max'_mem S hne)).1 |> Finset.mem_range.mp
  · exact (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  · intro j htj hjn hact
    have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjn, hact⟩
    have hle := Finset.le_max' S j hj
    omega

lemma count_eq_of_last_act {b : ℝ} (tr : TwoActionUcbTrace b) (a : Bool) {t n : ℕ}
    (htn : t < n) (ht : tr.act t = a) (hlast : ∀ j, t < j → j < n → tr.act j ≠ a) :
    tr.count n a = tr.count t a + 1 := by
  have h1 : tr.count (t + 1) a = tr.count t a + 1 := by
    rw [count_succ, if_pos ht]
  rw [← h1]
  have hsub : ∀ k, t + 1 ≤ k → k ≤ n → tr.count k a = tr.count (t + 1) a := by
    intro k htk hkn
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = t
      · subst hm; rfl
      · have htm : t + 1 ≤ m := by omega
        rw [count_succ, if_neg (hlast m (by omega) (by omega)), add_zero]
        exact ih htm (by omega)
  exact hsub n (by omega) (le_refl n)

lemma tendsto_log_div_nat :
    Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  simp only [Real.rpow_one] at h
  exact h.comp tendsto_natCast_atTop_atTop

/-- Section 2 (C2): Asymptotic pull count of a zero-return action in a two-action UCB trace. -/
theorem zero_action_asymptotic_count {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ)
    (tr : TwoActionUcbTrace b)
    (hzero : ∀ t, tr.act t = true → tr.ret t = 0)
    (hmean : Filter.Tendsto (fun n => tr.mean n false) Filter.atTop (nhds μ))
    (hdiv0 : Filter.Tendsto (fun n => tr.count n false) Filter.atTop Filter.atTop)
    (hdiv1 : Filter.Tendsto (fun n => tr.count n true) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n => (tr.count n true : ℝ) / ((b / μ) ^ 2 * Real.log (n : ℝ)))
      Filter.atTop (nhds 1) := by
  have hCpos : 0 < (b / μ) ^ 2 := by positivity
  -- Step 1: Upper bound: for every ε > 0, eventually count n true / ((b/μ)^2 * log n) ≤ 1 + ε.
  have hupper : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      (tr.count n true : ℝ) / ((b / μ) ^ 2 * Real.log (n : ℝ)) ≤ 1 + ε := by
    intro ε hε
    -- Choose δ > 0 such that (μ / (μ - δ))^2 ≤ 1 + ε / 2
    have hδ_exists : ∃ δ : ℝ, 0 < δ ∧ δ < μ ∧ (μ / (μ - δ)) ^ 2 ≤ 1 + ε / 2 := by
      have hcont : ContinuousAt (fun x : ℝ => (μ / (μ - x)) ^ 2) 0 := by
        apply ContinuousAt.pow
        apply ContinuousAt.div continuousAt_const
        · exact continuousAt_const.sub continuousAt_id
        · simp [ne_of_gt hμ]
      have hval : (μ / (μ - 0)) ^ 2 = 1 := by simp [ne_of_gt hμ]
      have hmem : Set.Iio (1 + ε / 2) ∈ nhds ((μ / (μ - 0)) ^ 2) :=
        Iio_mem_nhds (by linarith)
      have hpre := hcont.preimage_mem_nhds hmem
      rw [Metric.mem_nhds_iff] at hpre
      rcases hpre with ⟨r, hr, hball⟩
      refine ⟨min (r / 2) (μ / 2), by positivity, lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_⟩
      have hdist : dist (min (r / 2) (μ / 2)) 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      exact le_of_lt (hball hdist)
    rcases hδ_exists with ⟨δ, hδpos, hδlt, hδsq⟩
    have hmean_ev : ∀ᶠ t : ℕ in Filter.atTop, μ - δ ≤ tr.mean t false := by
      have := hmean.eventually (Ici_mem_nhds (show μ - δ < μ by linarith))
      exact this
    rw [Filter.eventually_atTop] at hmean_ev
    rcases hmean_ev with ⟨T₀, hT₀⟩
    have hT : ∃ T : ℕ, max 2 T₀ ≤ T := ⟨max 2 T₀, le_refl _⟩
    rcases hT with ⟨T, hT⟩
    have hdiv1_ev : ∀ᶠ n : ℕ in Filter.atTop, T + 1 ≤ tr.count n true :=
      hdiv1.eventually (Filter.eventually_ge_atTop (T + 1))
    have hlog_ev : ∀ᶠ n : ℕ in Filter.atTop,
        1 / ((b / μ) ^ 2 * Real.log (n : ℝ)) ≤ ε / 2 := by
      have hlog_top : Filter.Tendsto (fun n : ℕ => (b / μ) ^ 2 * Real.log (n : ℝ))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hCpos
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have hinv : Filter.Tendsto (fun n : ℕ => 1 / ((b / μ) ^ 2 * Real.log (n : ℝ)))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hlog_top
      exact hinv.eventually (Iic_mem_nhds (by linarith))
    filter_upwards [hdiv1_ev, hlog_ev, Filter.eventually_ge_atTop 3] with n hn_div hn_log hn3
    have hpos1 : 0 < tr.count n true := by omega
    rcases exists_last_act_lt tr true hpos1 with ⟨t, htn, ht_act, hlast⟩
    have hcnt_eq : tr.count n true = tr.count t true + 1 :=
      count_eq_of_last_act tr true htn ht_act hlast
    have ht_ge_T : T ≤ t := by
      have hle : tr.count t true ≤ t := count_le_self tr t true
      omega
    have ht2 : 2 ≤ t := le_trans (le_trans (le_max_left 2 T₀) hT) ht_ge_T
    have htT₀ : T₀ ≤ t := le_trans (le_trans (le_max_right 2 T₀) hT) ht_ge_T
    have hucb := tr.ucb_rule t ht2
    change ucbScore b (tr.mean t (!(tr.act t))) t (tr.count t (!(tr.act t))) ≤
      ucbScore b (tr.mean t (tr.act t)) t (tr.count t (tr.act t)) at hucb
    rw [ht_act, Bool.not_true, mean_true_eq_zero tr hzero t] at hucb
    unfold ucbScore ucbBonus at hucb
    have hbonus0_nonneg : 0 ≤ b * Real.sqrt (Real.log (t : ℝ) / (tr.count t false : ℝ)) := by
      positivity
    have hmean_lb : μ - δ ≤ tr.mean t false := hT₀ t htT₀
    have hμδ_pos : 0 < μ - δ := by linarith
    have hsqrt_lb : μ - δ ≤ b * Real.sqrt (Real.log (t : ℝ) / (tr.count t true : ℝ)) := by
      linarith
    have hlogt_nonneg : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
    have hcntt_pos : (0 : ℝ) < (tr.count t true : ℝ) :=
      Nat.cast_pos.mpr (count_pos_of_two_le tr ht2 true)
    have hsq : (μ - δ) ^ 2 ≤ b ^ 2 * (Real.log (t : ℝ) / (tr.count t true : ℝ)) := by
      have h1 : (μ - δ) ^ 2 ≤ (b * Real.sqrt (Real.log (t : ℝ) / (tr.count t true : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hμδ_pos) hsqrt_lb 2
      rw [mul_pow, Real.sq_sqrt (div_nonneg hlogt_nonneg (le_of_lt hcntt_pos))] at h1
      exact h1
    have hcntt_ub : (tr.count t true : ℝ) ≤ (b / (μ - δ)) ^ 2 * Real.log (t : ℝ) := by
      rw [mul_div_assoc', le_div_iff₀ hcntt_pos] at hsq
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hlog_le : Real.log (t : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < t by omega)) (by exact_mod_cast (le_of_lt htn))
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hdenom_pos : 0 < (b / μ) ^ 2 * Real.log (n : ℝ) := mul_pos hCpos hlogn_pos
    have hcntn_ub : (tr.count n true : ℝ) ≤ (b / (μ - δ)) ^ 2 * Real.log (n : ℝ) + 1 := by
      rw [hcnt_eq, Nat.cast_add, Nat.cast_one]
      have : (b / (μ - δ)) ^ 2 * Real.log (t : ℝ) ≤ (b / (μ - δ)) ^ 2 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      linarith
    rw [div_le_iff₀ hdenom_pos]
    have hratio : (b / (μ - δ)) ^ 2 = (μ / (μ - δ)) ^ 2 * (b / μ) ^ 2 := by
      field_simp
    have h1 : (b / (μ - δ)) ^ 2 * Real.log (n : ℝ) ≤ (1 + ε / 2) * ((b / μ) ^ 2 * Real.log (n : ℝ)) := by
      rw [hratio, mul_assoc]
      exact mul_le_mul_of_nonneg_right hδsq (le_of_lt hdenom_pos)
    have h2 : (1 : ℝ) ≤ (ε / 2) * ((b / μ) ^ 2 * Real.log (n : ℝ)) := by
      rwa [div_le_iff₀ hdenom_pos] at hn_log
    linarith
  -- Step 2: From upper bound, count n true / n → 0, so eventually count n false ≥ n / 2.
  have hcount1_le_linear : ∀ᶠ n : ℕ in Filter.atTop, (tr.count n true : ℝ) ≤ (n : ℝ) / 2 := by
    have h2 := hupper 1 (by norm_num)
    have hlog_small : ∀ᶠ n : ℕ in Filter.atTop,
        2 * (b / μ) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
      have htend : Filter.Tendsto (fun n : ℕ => 2 * (b / μ) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa using tendsto_log_div_nat.const_mul (2 * (b / μ) ^ 2)
      exact htend.eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [h2, hlog_small, Filter.eventually_ge_atTop 3] with n hn2 hn_small hn3
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hdenom_pos : 0 < (b / μ) ^ 2 * Real.log (n : ℝ) := mul_pos hCpos hlogn_pos
    rw [div_le_iff₀ hdenom_pos] at hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hmul : 2 * (b / μ) ^ 2 * Real.log (n : ℝ) ≤ (n : ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_right hn_small (le_of_lt hn_pos)
      have heq : 2 * (b / μ) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) =
          2 * (b / μ) ^ 2 * Real.log (n : ℝ) := by field_simp
      rw [heq] at this
      linarith
    linarith
  -- Step 3: Bonus for action false tends to 0.
  have hbonus0_zero : Filter.Tendsto
      (fun t : ℕ => b * Real.sqrt (Real.log (t : ℝ) / (tr.count t false : ℝ)))
      Filter.atTop (nhds 0) := by
    have hsq_zero : Filter.Tendsto
        (fun t : ℕ => Real.log (t : ℝ) / (tr.count t false : ℝ)) Filter.atTop (nhds 0) := by
      apply squeeze_zero'
      · filter_upwards [Filter.eventually_ge_atTop 2] with t ht
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega)))
          (Nat.cast_nonneg _)
      · filter_upwards [hcount1_le_linear, Filter.eventually_ge_atTop 3] with t ht1 ht3
        have hsum : (tr.count t false : ℝ) + (tr.count t true : ℝ) = (t : ℝ) := by
          exact_mod_cast count_add_count tr t
        have hcnt0 : (t : ℝ) / 2 ≤ (tr.count t false : ℝ) := by linarith
        have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
        have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
        calc Real.log (t : ℝ) / (tr.count t false : ℝ)
            ≤ Real.log (t : ℝ) / ((t : ℝ) / 2) :=
              div_le_div_of_nonneg_left hlog_nn (by positivity) hcnt0
          _ = 2 * (Real.log (t : ℝ) / (t : ℝ)) := by ring
      · simpa using tendsto_log_div_nat.const_mul 2
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    simp only [Real.sqrt_zero] at hsqrt
    simpa using hsqrt.const_mul b
  -- Step 4: Lower bound: for every ε > 0, eventually 1 - ε ≤ count n true / ((b/μ)^2 * log n).
  have hlower : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      1 - ε ≤ (tr.count n true : ℝ) / ((b / μ) ^ 2 * Real.log (n : ℝ)) := by
    intro ε hε
    -- Choose δ > 0 such that (μ / (μ + δ))^2 * (1 - δ) ≥ 1 - ε
    have hδ_exists : ∃ δ : ℝ, 0 < δ ∧ 1 - ε ≤ (μ / (μ + δ)) ^ 2 * (1 - δ) := by
      have hcont : ContinuousAt (fun x : ℝ => (μ / (μ + x)) ^ 2 * (1 - x)) 0 := by
        apply ContinuousAt.mul
        · apply ContinuousAt.pow
          apply ContinuousAt.div continuousAt_const
          · exact continuousAt_const.add continuousAt_id
          · simp [ne_of_gt hμ]
        · exact continuousAt_const.sub continuousAt_id
      have hval : (μ / (μ + 0)) ^ 2 * (1 - 0) = 1 := by simp [ne_of_gt hμ]
      have hmem : Set.Ioi (1 - ε) ∈ nhds ((μ / (μ + 0)) ^ 2 * (1 - 0)) :=
        Ioi_mem_nhds (by linarith)
      have hpre := hcont.preimage_mem_nhds hmem
      rw [Metric.mem_nhds_iff] at hpre
      rcases hpre with ⟨r, hr, hball⟩
      refine ⟨r / 2, by positivity, ?_⟩
      have hdist : dist (r / 2) 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        linarith
      exact le_of_lt (hball hdist)
    rcases hδ_exists with ⟨δ, hδpos, hδbound⟩
    -- Eventually for t, tr.mean t false + bonus0 t ≤ μ + δ
    have hsum_ev : ∀ᶠ t : ℕ in Filter.atTop,
        tr.mean t false + b * Real.sqrt (Real.log (t : ℝ) / (tr.count t false : ℝ)) ≤ μ + δ := by
      have htend : Filter.Tendsto
          (fun t : ℕ => tr.mean t false + b * Real.sqrt (Real.log (t : ℝ) / (tr.count t false : ℝ)))
          Filter.atTop (nhds (μ + 0)) := hmean.add hbonus0_zero
      rw [add_zero] at htend
      exact htend.eventually (Iic_mem_nhds (by linarith))
    rw [Filter.eventually_atTop] at hsum_ev
    rcases hsum_ev with ⟨T₀, hT₀⟩
    -- Also eventually log 2 / log n ≤ δ (and log (n / 3) / log n ≥ 1 - δ)
    have hlog_ratio_ev : ∀ᶠ n : ℕ in Filter.atTop,
        1 - δ ≤ Real.log ((n : ℝ) / 3) / Real.log (n : ℝ) := by
      have hlog3 : Filter.Tendsto (fun n : ℕ => Real.log 3 / Real.log (n : ℝ))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have hev := hlog3.eventually (Iic_mem_nhds hδpos)
      filter_upwards [hev, Filter.eventually_ge_atTop 4] with n hn hn4
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hdiv : Real.log ((n : ℝ) / 3) = Real.log (n : ℝ) - Real.log 3 :=
        Real.log_div (by positivity) (by norm_num)
      rw [hdiv, sub_div, div_self (ne_of_gt hlogn_pos)]
      linarith
    filter_upwards [hcount1_le_linear, hlog_ratio_ev,
      Filter.eventually_ge_atTop (max 6 (3 * max 2 T₀))] with n hn_c1 hn_logr hn_big
    have hcnt0_pos : 0 < tr.count n false := count_pos_of_two_le tr (by omega) false
    rcases exists_last_act_lt tr false hcnt0_pos with ⟨t, htn, ht_act, hlast⟩
    -- Every j with t < j < n has tr.act j = true, so n - 1 - t ≤ tr.count n true
    have hgap : n - 1 - t ≤ tr.count n true := by
      have hsub : Finset.Ioo t n ⊆ (Finset.range n).filter (fun j => tr.act j = true) := by
        intro j hj
        rw [Finset.mem_Ioo] at hj
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨hj.2, ?_⟩
        have hne := hlast j hj.1 hj.2
        cases h : tr.act j <;> simp_all
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Ioo] at hcard
      change n - t - 1 ≤ tr.count n true at hcard
      omega
    have ht_lb_real : (n : ℝ) / 3 ≤ (t : ℝ) := by
      have h1 : (n : ℝ) - 1 - (t : ℝ) ≤ (tr.count n true : ℝ) := by
        have : n - 1 ≤ tr.count n true + t := by omega
        have : ((n - 1 : ℕ) : ℝ) ≤ (tr.count n true : ℝ) + (t : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub (by omega), Nat.cast_one] at this
        linarith
      have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hn_big)
      linarith
    have ht_ge_T : max 2 T₀ ≤ t := by
      have hbig : 3 * max 2 T₀ ≤ n := le_trans (le_max_right _ _) hn_big
      have hbig_r : 3 * (max 2 T₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbig
      have : (max 2 T₀ : ℝ) ≤ (t : ℝ) := by linarith
      exact_mod_cast this
    have ht2 : 2 ≤ t := le_trans (le_max_left 2 T₀) ht_ge_T
    have htT₀ : T₀ ≤ t := le_trans (le_max_right 2 T₀) ht_ge_T
    have hucb := tr.ucb_rule t ht2
    change ucbScore b (tr.mean t (!(tr.act t))) t (tr.count t (!(tr.act t))) ≤
      ucbScore b (tr.mean t (tr.act t)) t (tr.count t (tr.act t)) at hucb
    rw [ht_act, Bool.not_false, mean_true_eq_zero tr hzero t] at hucb
    unfold ucbScore ucbBonus at hucb
    have hsum_le : tr.mean t false + b * Real.sqrt (Real.log (t : ℝ) / (tr.count t false : ℝ)) ≤
        μ + δ := hT₀ t htT₀
    have hsqrt_ub : b * Real.sqrt (Real.log (t : ℝ) / (tr.count t true : ℝ)) ≤ μ + δ := by
      linarith
    have hlogt_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
    have hcntt_pos : (0 : ℝ) < (tr.count t true : ℝ) :=
      Nat.cast_pos.mpr (count_pos_of_two_le tr ht2 true)
    have hsq : b ^ 2 * (Real.log (t : ℝ) / (tr.count t true : ℝ)) ≤ (μ + δ) ^ 2 := by
      have h1 : (b * Real.sqrt (Real.log (t : ℝ) / (tr.count t true : ℝ))) ^ 2 ≤ (μ + δ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsqrt_ub 2
      rw [mul_pow, Real.sq_sqrt (div_nonneg hlogt_nn (le_of_lt hcntt_pos))] at h1
      exact h1
    have hcntt_lb : (b / (μ + δ)) ^ 2 * Real.log (t : ℝ) ≤ (tr.count t true : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hcntt_pos] at hsq
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have hcnt_mono : (tr.count t true : ℝ) ≤ (tr.count n true : ℝ) :=
      Nat.cast_le.mpr (count_mono tr true (le_of_lt htn))
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hdenom_pos : 0 < (b / μ) ^ 2 * Real.log (n : ℝ) := mul_pos hCpos hlogn_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_ge : Real.log ((n : ℝ) / 3) ≤ Real.log (t : ℝ) :=
      Real.log_le_log (by positivity) ht_lb_real
    have hratio : (b / (μ + δ)) ^ 2 = (μ / (μ + δ)) ^ 2 * (b / μ) ^ 2 := by
      field_simp
    calc 1 - ε
        ≤ (μ / (μ + δ)) ^ 2 * (1 - δ) := hδbound
      _ ≤ (μ / (μ + δ)) ^ 2 * (Real.log ((n : ℝ) / 3) / Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hn_logr (by positivity)
      _ ≤ (μ / (μ + δ)) ^ 2 * (Real.log (t : ℝ) / Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_ge (le_of_lt hlogn_pos))
            (by positivity)
      _ = ((b / (μ + δ)) ^ 2 * Real.log (t : ℝ)) / ((b / μ) ^ 2 * Real.log (n : ℝ)) := by
          rw [hratio]
          field_simp
      _ ≤ (tr.count t true : ℝ) / ((b / μ) ^ 2 * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right hcntt_lb (le_of_lt hdenom_pos)
      _ ≤ (tr.count n true : ℝ) / ((b / μ) ^ 2 * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right hcnt_mono (le_of_lt hdenom_pos)
  -- Step 5: Combine upper and lower bounds into Tendsto to 1.
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := (hupper (ε / 2) (by linarith)).and (hlower (ε / 2) (by linarith))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hu, hl⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end McUcbCounterexample
