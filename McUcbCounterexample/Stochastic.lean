/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import McUcbCounterexample.Pairing
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace McUcbCounterexample

/-- Fair Bernoulli(`1/2`) probability measure on `Bool`. -/
noncomputable def fairCoin : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

instance instIsProbabilityMeasureFairCoin : IsProbabilityMeasure fairCoin where
  measure_univ := by
    simp only [fairCoin, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

/-- Infinite product measure of i.i.d. fair coins on `ℕ → Bool`. -/
noncomputable def fairCoinSeq : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => fairCoin)

instance instIsProbabilityMeasureFairCoinSeq : IsProbabilityMeasure fairCoinSeq := by
  unfold fairCoinSeq
  infer_instance

/-- Canonical product probability space for the 10-state cyclic MDP:
- `ω.1 t` is the branch coin at `s` in episode `t` (`false` = branch 1, `true` = branch 2);
- `ω.2.1 k` is the `k`-th good-action coin at `y₁` (`true` = `h₁`, `false` = `w`);
- `ω.2.2.1 k` is the `k`-th good-action coin at `y₂` (`true` = `h₂`, `false` = `w`);
- `ω.2.2.2 (t, step)` is the termination coin at `w` in episode `t` at step `step`. -/
abbrev CyclicCoinSpace : Type :=
  (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool) × (ℕ → ℕ → Bool)

/-- Canonical product probability measure on `CyclicCoinSpace`. -/
noncomputable def cyclicCoinMeasure : Measure CyclicCoinSpace :=
  fairCoinSeq.prod (fairCoinSeq.prod (fairCoinSeq.prod
    (Measure.infinitePi (fun _ : ℕ => fairCoinSeq))))

instance instIsProbabilityMeasureCyclicCoinMeasure : IsProbabilityMeasure cyclicCoinMeasure := by
  unfold cyclicCoinMeasure
  infer_instance

/-- Indicator of `true` as a real random variable on `ℕ → Bool`. -/
def coinIndicator (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω k then 1 else 0

lemma measurable_coinIndicator (k : ℕ) : Measurable (coinIndicator k) := by
  unfold coinIndicator
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply k) measurable_const)
    measurable_const measurable_const

lemma integral_fairCoin_ite :
    ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂fairCoin = 1 / 2 := by
  haveI : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac true) := ⟨by simp⟩
  haveI : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac false) := ⟨by simp⟩
  unfold fairCoin
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

lemma integral_coinIndicator (k : ℕ) :
    ∫ ω, coinIndicator k ω ∂fairCoinSeq = 1 / 2 := by
  have hmp : MeasurePreserving (Function.eval k) fairCoinSeq fairCoin :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => fairCoin) k
  have h : ∫ ω, coinIndicator k ω ∂fairCoinSeq =
      ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂(Measure.map (Function.eval k) fairCoinSeq) := by
    rw [integral_map (measurable_pi_apply k).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    rfl
  rw [h, hmp.map_eq]
  exact integral_fairCoin_ite

/-- Strong Law of Large Numbers for i.i.d. fair coins: the empirical fraction of `true`
outcomes converges almost surely to `1 / 2`. -/
theorem fairCoinSeq_slln :
    ∀ᵐ ω ∂fairCoinSeq,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, coinIndicator k ω) / (n : ℝ))
        atTop (nhds (1 / 2 : ℝ)) := by
  have hind : Pairwise (fun i j => IndepFun (coinIndicator i) (coinIndicator j) fairCoinSeq) := by
    intro i j hij
    have hcoord : IndepFun (Function.eval i) (Function.eval j) fairCoinSeq :=
      (iIndepFun_infinitePi (P := fun _ : ℕ => fairCoin) (X := fun _ b => b)
        (fun _ => measurable_id)).indepFun hij
    exact hcoord.comp (measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else 0))
      (measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else 0))
  have hident : ∀ k, IdentDistrib (coinIndicator k) (coinIndicator 0) fairCoinSeq fairCoinSeq := by
    intro k
    have hmpk : MeasurePreserving (Function.eval k) fairCoinSeq fairCoin :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => fairCoin) k
    have hmp0 : MeasurePreserving (Function.eval 0) fairCoinSeq fairCoin :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => fairCoin) 0
    refine ⟨(measurable_coinIndicator k).aemeasurable, (measurable_coinIndicator 0).aemeasurable, ?_⟩
    have hf : Measurable (fun b : Bool => if b then (1 : ℝ) else 0) := measurable_of_countable _
    change Measure.map ((fun b : Bool => if b then (1 : ℝ) else 0) ∘ Function.eval k) fairCoinSeq =
      Measure.map ((fun b : Bool => if b then (1 : ℝ) else 0) ∘ Function.eval 0) fairCoinSeq
    rw [← Measure.map_map hf (measurable_pi_apply k),
      ← Measure.map_map hf (measurable_pi_apply 0),
      hmpk.map_eq, hmp0.map_eq]
  have hint : Integrable (coinIndicator 0) fairCoinSeq := by
    refine Integrable.of_bound (measurable_coinIndicator 0).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    unfold coinIndicator
    split_ifs <;> norm_num
  have hslln := strong_law_ae_real coinIndicator hint hind hident
  rw [integral_coinIndicator 0] at hslln
  exact hslln

/-- Almost surely, both `false` and `true` occur infinitely often in a fair coin sequence. -/
theorem fairCoinSeq_ae_infinitely_often :
    ∀ᵐ ω ∂fairCoinSeq,
      (∀ N : ℕ, ∃ n ≥ N, ω n = false) ∧ (∀ N : ℕ, ∃ n ≥ N, ω n = true) := by
  filter_upwards [fairCoinSeq_slln] with ω hlim
  constructor
  · intro N
    by_contra h
    push_neg at h
    have hconst : ∀ᶠ n : ℕ in atTop,
        (∑ k ∈ Finset.range n, coinIndicator k ω) / (n : ℝ) ≥ 1 - (N : ℝ) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (max N 1)] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum_ge : (n - N : ℝ) ≤ ∑ k ∈ Finset.range n, coinIndicator k ω := by
        have hsub : Finset.Ico N n ⊆ Finset.range n := by
          intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; exact hk.2
        have h1 : ∑ k ∈ Finset.Ico N n, coinIndicator k ω ≤ ∑ k ∈ Finset.range n, coinIndicator k ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by unfold coinIndicator; split_ifs <;> norm_num)
        have h2 : ∑ k ∈ Finset.Ico N n, coinIndicator k ω = (n - N : ℕ) := by
          have hval : ∀ k ∈ Finset.Ico N n, coinIndicator k ω = 1 := by
            intro k hk
            have hge : N ≤ k := (Finset.mem_Ico.mp hk).1
            have ht : ω k = true := by
              cases hb : ω k
              · exact absurd hb (h k hge)
              · rfl
            simp [coinIndicator, ht]
          rw [Finset.sum_congr rfl hval, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        rw [h2] at h1
        rwa [Nat.cast_sub hnN] at h1
      rw [ge_iff_le, ← div_self (ne_of_gt hpos), ← sub_div]
      exact (div_le_div_iff_of_pos_right hpos).mpr hsum_ge
    have hto1 : Tendsto (fun n : ℕ => 1 - (N : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - (N : ℝ) / (n : ℝ)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rwa [sub_zero] at hsub
    have hle : (1 : ℝ) ≤ 1 / 2 := le_of_tendsto_of_tendsto hto1 hlim hconst
    linarith
  · intro N
    by_contra h
    push_neg at h
    have hconst : ∀ᶠ n : ℕ in atTop,
        (∑ k ∈ Finset.range n, coinIndicator k ω) / (n : ℝ) ≤ (N : ℝ) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (max N 1)] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum_le : ∑ k ∈ Finset.range n, coinIndicator k ω ≤ (N : ℝ) := by
        have h1 : ∑ k ∈ Finset.range n, coinIndicator k ω =
            ∑ k ∈ Finset.range N, coinIndicator k ω + ∑ k ∈ Finset.Ico N n, coinIndicator k ω := by
          rw [← Finset.sum_range_add_sum_Ico _ hnN]
        have h2 : ∑ k ∈ Finset.Ico N n, coinIndicator k ω = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hge : N ≤ k := (Finset.mem_Ico.mp hk).1
          have hf : ω k = false := by
            cases hb : ω k
            · rfl
            · exact absurd hb (h k hge)
          simp [coinIndicator, hf]
        have h3 : ∑ k ∈ Finset.range N, coinIndicator k ω ≤ (N : ℝ) := by
          calc ∑ k ∈ Finset.range N, coinIndicator k ω
              ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) :=
                Finset.sum_le_sum (fun k _ => by unfold coinIndicator; split_ifs <;> norm_num)
            _ = (N : ℝ) := by simp
        linarith
      exact (div_le_div_iff_of_pos_right hpos).mpr hsum_le
    have hto0 : Tendsto (fun n : ℕ => (N : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hle : (1 / 2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hlim hto0 hconst
    linarith

/-- Almost-sure event on `CyclicCoinSpace`:
1. The start coin visits both branches infinitely often;
2. Both branch good-action coins satisfy the SLLN with limit `1 / 2` (so empirical good-action
   means converge to `3 d_i / 2` along any diverging good-action count);
3. Every episode `t : ℕ` eventually terminates at `w`. -/
theorem cyclicCoinMeasure_ae_good_event :
    ∀ᵐ ω ∂cyclicCoinMeasure,
      ((∀ N : ℕ, ∃ n ≥ N, ω.1 n = false) ∧ (∀ N : ℕ, ∃ n ≥ N, ω.1 n = true)) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, coinIndicator k ω.2.1) / (n : ℝ))
        atTop (nhds (1 / 2 : ℝ)) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, coinIndicator k ω.2.2.1) / (n : ℝ))
        atTop (nhds (1 / 2 : ℝ)) ∧
      (∀ t : ℕ, ∃ step : ℕ, ω.2.2.2 t step = true) := by
  have h1 : ∀ᵐ ω ∂cyclicCoinMeasure,
      (∀ N : ℕ, ∃ n ≥ N, ω.1 n = false) ∧ (∀ N : ℕ, ∃ n ≥ N, ω.1 n = true) :=
    Measure.quasiMeasurePreserving_fst.ae fairCoinSeq_ae_infinitely_often
  have h2 : ∀ᵐ ω ∂cyclicCoinMeasure,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, coinIndicator k ω.2.1) / (n : ℝ))
        atTop (nhds (1 / 2 : ℝ)) :=
    (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae fairCoinSeq_slln
  have h3 : ∀ᵐ ω ∂cyclicCoinMeasure,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, coinIndicator k ω.2.2.1) / (n : ℝ))
        atTop (nhds (1 / 2 : ℝ)) :=
    (Measure.quasiMeasurePreserving_fst.comp
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)).ae fairCoinSeq_slln
  have h4 : ∀ᵐ ω ∂cyclicCoinMeasure, ∀ t : ℕ, ∃ step : ℕ, ω.2.2.2 t step = true := by
    rw [ae_all_iff]
    intro t
    have hmp : MeasurePreserving (Function.eval t)
        (Measure.infinitePi (fun _ : ℕ => fairCoinSeq)) fairCoinSeq :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => fairCoinSeq) t
    have hqmp : QuasiMeasurePreserving
        (fun ω : CyclicCoinSpace => ω.2.2.2 t)
        cyclicCoinMeasure fairCoinSeq :=
      hmp.quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_snd.comp
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd))
    have hsome : ∀ᵐ s ∂fairCoinSeq, ∃ step : ℕ, s step = true := by
      filter_upwards [fairCoinSeq_ae_infinitely_often] with s hs
      rcases hs.2 0 with ⟨step, _, hstep⟩
      exact ⟨step, hstep⟩
    exact hqmp.ae hsome
  filter_upwards [h1, h2, h3, h4] with ω hω1 hω2 hω3 hω4
  exact ⟨hω1, hω2, hω3, hω4⟩

/-- Almost-sure non-convergence theorem for the 10-state cyclic MDP on `CyclicCoinSpace`:
almost surely under `cyclicCoinMeasure`, both branches are visited infinitely often by the
start coin, every episode terminates at `w`, and for any `b > 0` (assuming `GelfondSchneider`)
and any synchronized branch traces `(x1, y1)` and `(x2, y2)` coupled to `ω`'s good-action coins
with diverging counts, at least one branch `i ∈ {1, 2}` has an optimal action `a` at `x_i` with
`Q*(x_i, a) = 1 + 3 d_i / 2 ≥ 5 / 2`, permanent estimate `1` after its first sample, and
asymptotic count `x_i.count n a / ((b / μ_i)^2 * log n) → 1`. -/
theorem cyclic_mdp_ae_nonconvergence :
    ∀ᵐ ω ∂cyclicCoinMeasure,
      ((∀ N : ℕ, ∃ n ≥ N, ω.1 n = false) ∧ (∀ N : ℕ, ∃ n ≥ N, ω.1 n = true)) ∧
      (∀ t : ℕ, ∃ step : ℕ, ω.2.2.2 t step = true) ∧
      ∀ {b : ℝ}, 0 < b → GelfondSchneider →
        ∀ (x1 y1 x2 y2 : TwoActionUcbTrace b),
          (∀ t, x1.ret t = 1 + y1.ret t) →
          (∀ t, x2.ret t = 1 + y2.ret t) →
          (∀ t, y1.act t = false → y1.ret t = branchScale false ∨ y1.ret t = 2 * branchScale false) →
          (∀ t, y2.act t = false → y2.ret t = branchScale true ∨ y2.ret t = 2 * branchScale true) →
          (∀ t, y1.act t = true → y1.ret t = 0) →
          (∀ t, y2.act t = true → y2.ret t = 0) →
          (∀ n, 0 < y1.count n false →
            y1.mean n false = branchScale false *
              (1 + (∑ k ∈ Finset.range (y1.count n false), coinIndicator k ω.2.1) / (y1.count n false : ℝ))) →
          (∀ n, 0 < y2.count n false →
            y2.mean n false = branchScale true *
              (1 + (∑ k ∈ Finset.range (y2.count n false), coinIndicator k ω.2.2.1) / (y2.count n false : ℝ))) →
          Tendsto (fun n => y1.count n false) atTop atTop →
          Tendsto (fun n => y1.count n true) atTop atTop →
          Tendsto (fun n => y2.count n false) atTop atTop →
          Tendsto (fun n => y2.count n true) atTop atTop →
          (∃ a : Bool,
            cyclicQStar .x1 a = 1 + (3 / 2 : ℝ) * branchScale false ∧
            (5 / 2 : ℝ) ≤ cyclicQStar .x1 a ∧
            (∀ t : ℕ, 0 < x1.count t a → x1.mean t a = 1) ∧
            Tendsto (fun n => (x1.count n a : ℝ) / ((b / ((3 / 2 : ℝ) * branchScale false)) ^ 2 * Real.log (n : ℝ)))
              atTop (nhds 1)) ∨
          (∃ a : Bool,
            cyclicQStar .x2 a = 1 + (3 / 2 : ℝ) * branchScale true ∧
            (5 / 2 : ℝ) ≤ cyclicQStar .x2 a ∧
            (∀ t : ℕ, 0 < x2.count t a → x2.mean t a = 1) ∧
            Tendsto (fun n => (x2.count n a : ℝ) / ((b / ((3 / 2 : ℝ) * branchScale true)) ^ 2 * Real.log (n : ℝ)))
              atTop (nhds 1)) := by
  filter_upwards [cyclicCoinMeasure_ae_good_event] with ω ⟨hbr, hslln1, hslln2, hterm⟩
  refine ⟨hbr, hterm, ?_⟩
  intro b hb hGS x1 y1 x2 y2 hsh1 hsh2 hg1 hg2 hz1 hz2 hcoup1 hcoup2 hd10 hd11 hd20 hd21
  have hmean1 : Tendsto (fun n => y1.mean n false) atTop (nhds ((3 / 2 : ℝ) * branchScale false)) := by
    have hcomp := hslln1.comp hd10
    have hlim : Tendsto
        (fun n => branchScale false *
          (1 + (∑ k ∈ Finset.range (y1.count n false), coinIndicator k ω.2.1) / (y1.count n false : ℝ)))
        atTop (nhds (branchScale false * (1 + 1 / 2))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hcomp)
    have hEq : branchScale false * (1 + 1 / 2 : ℝ) = (3 / 2 : ℝ) * branchScale false := by ring
    rw [hEq] at hlim
    refine hlim.congr' ?_
    filter_upwards [hd10.eventually (eventually_ge_atTop 1)] with n hn
    exact (hcoup1 n (by omega)).symm
  have hmean2 : Tendsto (fun n => y2.mean n false) atTop (nhds ((3 / 2 : ℝ) * branchScale true)) := by
    have hcomp := hslln2.comp hd20
    have hlim : Tendsto
        (fun n => branchScale true *
          (1 + (∑ k ∈ Finset.range (y2.count n false), coinIndicator k ω.2.2.1) / (y2.count n false : ℝ)))
        atTop (nhds (branchScale true * (1 + 1 / 2))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hcomp)
    have hEq : branchScale true * (1 + 1 / 2 : ℝ) = (3 / 2 : ℝ) * branchScale true := by ring
    rw [hEq] at hlim
    refine hlim.congr' ?_
    filter_upwards [hd20.eventually (eventually_ge_atTop 1)] with n hn
    exact (hcoup2 n (by omega)).symm
  exact cyclic_mdp_mc_ucb_nonconvergence hb hGS x1 y1 x2 y2
    hsh1 hsh2 hg1 hg2 hz1 hz2 hmean1 hmean2 hd10 hd11 hd20 hd21

/-- Exact `j`-step survival probability at `w` under `fairCoinSeq`:
the event that the first `j` termination coins are all `false` has probability `(1 / 2)^j > 0`,
and the probability of revisiting `w` at least once (`j = 1`) is `1 / 2`. -/
theorem fairCoinSeq_w_survival_prob (j : ℕ) :
    fairCoinSeq {s : ℕ → Bool | ∀ k < j, s k = false} = (1 / 2 : ENNReal) ^ j := by
  have hset : {s : ℕ → Bool | ∀ k < j, s k = false} =
      (Finset.range j : Set ℕ).pi (fun _ => ({false} : Set Bool)) := by
    ext s
    simp [Set.mem_pi, Finset.mem_range]
  rw [hset]
  have hpi := Measure.infinitePi_pi (μ := fun _ : ℕ => fairCoin) (s := Finset.range j)
    (t := fun _ => ({false} : Set Bool)) (fun _ => by measurability)
  change (Measure.infinitePi (fun _ : ℕ => fairCoin))
    ((Finset.range j : Set ℕ).pi (fun _ => ({false} : Set Bool))) = (1 / 2 : ENNReal) ^ j
  rw [hpi]
  have hfalse : fairCoin ({false} : Set Bool) = (1 / 2 : ENNReal) := by
    simp [fairCoin]
  simp [hfalse]

/-- Exact expected number of steps spent at `w` under `fairCoinSeq`:
`∑' j : ℕ, (1 / 2 : ℝ) ^ j = 2`. -/
theorem cyclic_w_expected_steps :
    (∑' j : ℕ, (1 / 2 : ℝ) ^ j) = 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma fairCoin_singleton (v : Bool) : fairCoin ({v} : Set Bool) = (1 / 2 : ENNReal) := by
  cases v <;> simp [fairCoin]

private lemma fairCoinSeq_prefix_singleton (n : ℕ) (f : Fin n → Bool) :
    fairCoinSeq {s : ℕ → Bool | (fun i : Fin n => s i.1) = f} = (1 / 2 : ENNReal) ^ n := by
  have hset : {s : ℕ → Bool | (fun i : Fin n => s i.1) = f} =
      (Finset.range n : Set ℕ).pi (fun k => if hk : k < n then ({f ⟨k, hk⟩} : Set Bool) else Set.univ) := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · intro h k hk
      simp only [hk, ↓reduceDIte, Set.mem_singleton_iff]
      exact congrFun h ⟨k, hk⟩
    · intro h
      funext ⟨k, hk⟩
      have := h k hk
      simpa [hk] using this
  rw [hset]
  have hpi := Measure.infinitePi_pi (μ := fun _ : ℕ => fairCoin) (s := Finset.range n)
    (t := fun k => if hk : k < n then ({f ⟨k, hk⟩} : Set Bool) else Set.univ)
    (fun k => by split_ifs <;> measurability)
  change (Measure.infinitePi (fun _ : ℕ => fairCoin))
    ((Finset.range n : Set ℕ).pi _) = (1 / 2 : ENNReal) ^ n
  rw [hpi]
  have hprod : ∏ k ∈ Finset.range n,
      fairCoin (if hk : k < n then ({f ⟨k, hk⟩} : Set Bool) else Set.univ) =
      ∏ _k ∈ Finset.range n, (1 / 2 : ENNReal) := by
    refine Finset.prod_congr rfl (fun k hk => ?_)
    have hlt : k < n := Finset.mem_range.mp hk
    simp only [hlt, ↓reduceDIte]
    exact fairCoin_singleton _
  rw [hprod, Finset.prod_const, Finset.card_range]

private lemma fairCoinSeq_prefix_singleton_inter_next (n : ℕ) (f : Fin n → Bool) (v : Bool) :
    fairCoinSeq ({s : ℕ → Bool | (fun i : Fin n => s i.1) = f} ∩ {s : ℕ → Bool | s n = v}) =
      (1 / 2 : ENNReal) ^ n * (1 / 2 : ENNReal) := by
  have hset : {s : ℕ → Bool | (fun i : Fin n => s i.1) = f} ∩ {s : ℕ → Bool | s n = v} =
      (Finset.range (n + 1) : Set ℕ).pi
        (fun k => if hk : k < n then ({f ⟨k, hk⟩} : Set Bool) else ({v} : Set Bool)) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨hf, hv⟩ k hk
      by_cases hlt : k < n
      · simp only [hlt, ↓reduceDIte, Set.mem_singleton_iff]
        exact congrFun hf ⟨k, hlt⟩
      · have heq : k = n := by omega
        subst heq
        simp only [hlt, ↓reduceDIte, Set.mem_singleton_iff]
        exact hv
    · intro h
      refine ⟨?_, ?_⟩
      · funext ⟨k, hk⟩
        have := h k (by omega)
        simpa [hk] using this
      · have := h n (by omega)
        simpa using this
  rw [hset]
  have hpi := Measure.infinitePi_pi (μ := fun _ : ℕ => fairCoin) (s := Finset.range (n + 1))
    (t := fun k => if hk : k < n then ({f ⟨k, hk⟩} : Set Bool) else ({v} : Set Bool))
    (fun k => by split_ifs <;> measurability)
  change (Measure.infinitePi (fun _ : ℕ => fairCoin))
    ((Finset.range (n + 1) : Set ℕ).pi _) = (1 / 2 : ENNReal) ^ n * (1 / 2 : ENNReal)
  rw [hpi]
  have hprod : ∏ k ∈ Finset.range (n + 1),
      fairCoin (if hk : k < n then ({f ⟨k, hk⟩} : Set Bool) else ({v} : Set Bool)) =
      ∏ _k ∈ Finset.range (n + 1), (1 / 2 : ENNReal) := by
    refine Finset.prod_congr rfl (fun k _ => ?_)
    split_ifs <;> exact fairCoin_singleton _
  rw [hprod, Finset.prod_const, Finset.card_range, pow_succ]

/-- Fresh-coin transition law for preassigned i.i.d. fair coins: for any number `n` of
previously consumed coins, any event `E` determined by the exposed prefix `(s 0, ..., s (n - 1))`,
and any outcome `v : Bool`, the next unused coin `s n` is independent of the exposed prefix and
has exact probability `1 / 2` of taking value `v`. -/
theorem fairCoinSeq_next_indep_prefix (n : ℕ) (E : Set (Fin n → Bool)) (v : Bool) :
    fairCoinSeq ({s : ℕ → Bool | (fun i : Fin n => s i.1) ∈ E} ∩ {s : ℕ → Bool | s n = v}) =
      fairCoinSeq {s : ℕ → Bool | (fun i : Fin n => s i.1) ∈ E} * (1 / 2 : ENNReal) ∧
    fairCoinSeq {s : ℕ → Bool | s n = v} = (1 / 2 : ENNReal) := by
  classical
  have hmeas_cyl : ∀ f : Fin n → Bool,
      MeasurableSet {s : ℕ → Bool | (fun i : Fin n => s i.1) = f} := by
    intro f
    have hset : {s : ℕ → Bool | (fun i : Fin n => s i.1) = f} =
        (Finset.range n : Set ℕ).pi
          (fun k => if hk : k < n then ({f ⟨k, hk⟩} : Set Bool) else Set.univ) := by
      ext s; simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      constructor
      · intro h k hk; simp only [hk, ↓reduceDIte, Set.mem_singleton_iff]; exact congrFun h ⟨k, hk⟩
      · intro h; funext ⟨k, hk⟩; have := h k hk; simpa [hk] using this
    rw [hset]
    exact MeasurableSet.pi (Finset.countable_toSet _) (fun k _ => by split_ifs <;> measurability)
  have hmeas_next : MeasurableSet {s : ℕ → Bool | s n = v} :=
    measurableSet_eq_fun (measurable_pi_apply n) measurable_const
  let F : Finset (Fin n → Bool) := Finset.univ.filter (fun f => f ∈ E)
  have hU1 : {s : ℕ → Bool | (fun i : Fin n => s i.1) ∈ E} =
      ⋃ f ∈ F, {s : ℕ → Bool | (fun i : Fin n => s i.1) = f} := by
    ext s; simp [F]
  have hU2 : {s : ℕ → Bool | (fun i : Fin n => s i.1) ∈ E} ∩ {s : ℕ → Bool | s n = v} =
      ⋃ f ∈ F, ({s : ℕ → Bool | (fun i : Fin n => s i.1) = f} ∩ {s : ℕ → Bool | s n = v}) := by
    ext s; simp [F]
  have hdisj1 : (F : Set (Fin n → Bool)).PairwiseDisjoint
      (fun f => {s : ℕ → Bool | (fun i : Fin n => s i.1) = f}) := by
    intro f _ g _ hfg
    rw [Function.onFun, Set.disjoint_left]
    intro s hs1 hs2
    exact hfg (hs1.symm.trans hs2)
  have hdisj2 : (F : Set (Fin n → Bool)).PairwiseDisjoint
      (fun f => {s : ℕ → Bool | (fun i : Fin n => s i.1) = f} ∩ {s : ℕ → Bool | s n = v}) := by
    intro f hf g hg hfg
    exact (hdisj1 hf hg hfg).mono Set.inter_subset_left Set.inter_subset_left
  constructor
  · rw [hU2, hU1, measure_biUnion_finset hdisj1 (fun f _ => hmeas_cyl f),
      measure_biUnion_finset hdisj2 (fun f _ => (hmeas_cyl f).inter hmeas_next)]
    simp_rw [fairCoinSeq_prefix_singleton, fairCoinSeq_prefix_singleton_inter_next, Finset.sum_mul]
  · have hset : {s : ℕ → Bool | s n = v} =
        (({n} : Finset ℕ) : Set ℕ).pi (fun _ => ({v} : Set Bool)) := by
      ext s; simp [Set.mem_pi]
    rw [hset]
    have hpi := Measure.infinitePi_pi (μ := fun _ : ℕ => fairCoin) (s := ({n} : Finset ℕ))
      (t := fun _ => ({v} : Set Bool)) (fun _ => by measurability)
    change (Measure.infinitePi (fun _ : ℕ => fairCoin))
      ((({n} : Finset ℕ) : Set ℕ).pi _) = (1 / 2 : ENNReal)
    rw [hpi, Finset.prod_singleton]
    exact fairCoin_singleton v

end McUcbCounterexample
