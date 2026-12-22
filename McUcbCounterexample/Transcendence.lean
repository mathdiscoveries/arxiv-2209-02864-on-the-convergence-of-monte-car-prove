/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import McUcbCounterexample.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Push

set_option autoImplicit false

@[expose] public section

namespace McUcbCounterexample

private lemma isAlgebraic_natCast (n : ℕ) : IsAlgebraic ℚ (n : ℝ) := by
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (n : ℚ))

private lemma isAlgebraic_ratCast (q : ℚ) : IsAlgebraic ℚ (q : ℝ) := by
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q)

private lemma isAlgebraic_sqrt_natCast (n : ℕ) : IsAlgebraic ℚ (Real.sqrt (n : ℝ)) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (n : ℚ), ?_, ?_⟩
  · intro h
    have hcoeff := congrArg (fun p => p.coeff 2) h
    simp [Polynomial.coeff_X_pow] at hcoeff
  · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_natCast]
    rw [Real.sq_sqrt (Nat.cast_nonneg n), sub_self]

private lemma isAlgebraic_rpow_two_thirds : IsAlgebraic ℚ ((2 : ℝ) ^ ((2 : ℝ) / 3)) := by
  refine ⟨Polynomial.X ^ 3 - Polynomial.C (4 : ℚ), ?_, ?_⟩
  · intro h
    have hcoeff := congrArg (fun p => p.coeff 3) h
    simp [Polynomial.coeff_X_pow] at hcoeff
  · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_ofNat]
    have hpow : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hpow, sub_self]

private lemma tie_eq_mul_sqrt_log {b d : ℝ} {m k : ℕ} {q : ℚ}
    (hb : 0 < b) (hd : 0 < d) (hm : 1 ≤ m) (hk : 1 ≤ k) (hq : (1 : ℚ) ≤ q)
    (htie : d * (q : ℝ) + ucbBonus b (m + k) m = ucbBonus b (m + k) k) :
    let c : ℝ := (Real.sqrt (k : ℝ))⁻¹ - (Real.sqrt (m : ℝ))⁻¹
    0 < c ∧ 0 < Real.log ((m + k : ℕ) : ℝ) ∧
      d * (q : ℝ) = b * Real.sqrt (Real.log ((m + k : ℕ) : ℝ)) * c := by
  intro c
  have hmk_gt1 : (1 : ℝ) < ((m + k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 < m + k)
  have hlog_pos : 0 < Real.log ((m + k : ℕ) : ℝ) := Real.log_pos hmk_gt1
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log ((m + k : ℕ) : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have heq : d * (q : ℝ) = b * Real.sqrt (Real.log ((m + k : ℕ) : ℝ)) * c := by
    have h1 : ucbBonus b (m + k) m =
        b * Real.sqrt (Real.log ((m + k : ℕ) : ℝ)) * (Real.sqrt (m : ℝ))⁻¹ := by
      unfold ucbBonus
      rw [Real.sqrt_div (le_of_lt hlog_pos), div_eq_mul_inv, mul_assoc]
    have h2 : ucbBonus b (m + k) k =
        b * Real.sqrt (Real.log ((m + k : ℕ) : ℝ)) * (Real.sqrt (k : ℝ))⁻¹ := by
      unfold ucbBonus
      rw [Real.sqrt_div (le_of_lt hlog_pos), div_eq_mul_inv, mul_assoc]
    rw [h1, h2] at htie
    dsimp only [c]
    linarith
  have hdq_pos : 0 < d * (q : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) hq)
    exact mul_pos hd hq_pos
  have hc_pos : 0 < c := by
    by_contra hc_le
    push Not at hc_le
    have hle : b * Real.sqrt (Real.log ((m + k : ℕ) : ℝ)) * c ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos hb hsqrt_log_pos)) hc_le
    linarith
  exact ⟨hc_pos, hlog_pos, heq⟩

theorem no_tie_of_algebraic_ratio {b d : ℝ}
    (hb : 0 < b) (hd : 0 < d) (halg : IsAlgebraic ℚ (b / d)) :
    ¬ (HermiteLindemann ∧ HasScoreTie b d) := by
  rintro ⟨hHL, ⟨m, k, q, hm, hk, hq1, _, htie⟩⟩
  obtain ⟨hc_pos, hlog_pos, heq⟩ := tie_eq_mul_sqrt_log hb hd hm hk hq1 htie
  set c : ℝ := (Real.sqrt (k : ℝ))⁻¹ - (Real.sqrt (m : ℝ))⁻¹
  set u : ℝ := Real.log ((m + k : ℕ) : ℝ)
  have hu_ne : u ≠ 0 := ne_of_gt hlog_pos
  have hbd_ne : b / d ≠ 0 := ne_of_gt (div_pos hb hd)
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hsqrt_u : Real.sqrt u = (q : ℝ) / ((b / d) * c) := by
    rw [eq_div_iff (mul_ne_zero hbd_ne hc_ne)]
    have hd_ne : d ≠ 0 := ne_of_gt hd
    have hdiv : (q : ℝ) = (b / d) * Real.sqrt u * c := by
      field_simp [hd_ne]
      linarith
    linarith
  have hu_eq : u = ((q : ℝ) / ((b / d) * c)) ^ 2 := by
    rw [← hsqrt_u, Real.sq_sqrt (le_of_lt hlog_pos)]
  have hc_alg : IsAlgebraic ℚ c := by
    exact (isAlgebraic_sqrt_natCast k).inv.sub (isAlgebraic_sqrt_natCast m).inv
  have hu_alg : IsAlgebraic ℚ u := by
    rw [hu_eq, div_eq_mul_inv]
    exact ((isAlgebraic_ratCast q).mul (halg.mul hc_alg).inv).pow 2
  have hexp_alg : IsAlgebraic ℚ (Real.exp u) := by
    have hmk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < m + k)
    rw [Real.exp_log hmk_pos]
    exact isAlgebraic_natCast (m + k)
  exact hHL u hu_ne hu_alg hexp_alg

private lemma no_rat_cube_eq_four (x : ℚ) : x ^ 3 ≠ 4 := by
  intro hx
  have hnum : (x.num : ℚ) ^ 3 = 4 * (x.den : ℚ) ^ 3 := by
    have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hx' : (x.num : ℚ) / (x.den : ℚ) = x := Rat.num_div_den x
    rw [← hx', div_pow] at hx
    field_simp [hden_ne] at hx
    linarith
  have hint : x.num ^ 3 = 4 * (x.den : ℤ) ^ 3 := by
    exact_mod_cast hnum
  have hnat : x.num.natAbs ^ 3 = 4 * x.den ^ 3 := by
    have h1 := congrArg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h1
  have h2a3 : 2 ∣ x.num.natAbs ^ 3 := by
    rw [hnat]
    exact ⟨2 * x.den ^ 3, by ring⟩
  have h2a : 2 ∣ x.num.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2a3
  rcases h2a with ⟨a, ha⟩
  have h2b3 : 2 ∣ x.den ^ 3 := by
    rw [ha] at hnat
    have h' : x.den ^ 3 = 2 * a ^ 3 := by linarith
    exact ⟨a ^ 3, h'⟩
  have h2b : 2 ∣ x.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2b3
  have hgcd : 2 ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd ⟨a, ha⟩ h2b
  rw [x.reduced] at hgcd
  norm_num at hgcd

private lemma irreducible_X_cube_sub_four :
    Irreducible (Polynomial.X ^ 3 - Polynomial.C (4 : ℚ)) := by
  set p : Polynomial ℚ := Polynomial.X ^ 3 - Polynomial.C (4 : ℚ)
  have hdeg : p.natDegree = 3 := Polynomial.natDegree_X_pow_sub_C
  have hp_ne : p ≠ 0 := (Polynomial.monic_X_pow_sub_C _ (by norm_num)).ne_zero
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro q r hqr
    have hq_ne : q ≠ 0 := fun h => hp_ne (by simp [hqr, h])
    have hr_ne : r ≠ 0 := fun h => hp_ne (by simp [hqr, h])
    have hsum : q.natDegree + r.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hq_ne hr_ne, ← hqr, hdeg]
    by_cases hq0 : q.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hq_ne, hq0]; rfl)
    · by_cases hr0 : r.natDegree = 0
      · right
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hr_ne, hr0]; rfl)
      · exfalso
        have hlin : q.natDegree = 1 ∨ r.natDegree = 1 := by omega
        rcases hlin with hq1 | hr1
        · obtain ⟨x, hx⟩ := Polynomial.exists_root_of_degree_eq_one
            (by rw [Polynomial.degree_eq_natDegree hq_ne, hq1]; rfl)
          have hpx : p.eval x = 0 := by rw [hqr, Polynomial.eval_mul, hx, zero_mul]
          simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C, sub_eq_zero] at hpx
          exact no_rat_cube_eq_four x hpx
        · obtain ⟨x, hx⟩ := Polynomial.exists_root_of_degree_eq_one
            (by rw [Polynomial.degree_eq_natDegree hr_ne, hr1]; rfl)
          have hpx : p.eval x = 0 := by rw [hqr, Polynomial.eval_mul, hx, mul_zero]
          simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C, sub_eq_zero] at hpx
          exact no_rat_cube_eq_four x hpx

private lemma finrank_adjoin_sqrt_step (F : IntermediateField ℚ ℝ) [FiniteDimensional ℚ F]
    (n : ℕ) :
    let G := (IntermediateField.adjoin F ({Real.sqrt (n : ℝ)} : Set ℝ)).restrictScalars ℚ
    FiniteDimensional ℚ G ∧
      Module.finrank ℚ G ∣ Module.finrank ℚ F * 2 := by
  intro G
  set α : ℝ := Real.sqrt (n : ℝ)
  have hint : IsIntegral F α := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ((n : ℚ) : F), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      change α ^ 2 - ((n : ℚ) : ℝ) = 0
      simp only [Rat.cast_natCast, α, Real.sq_sqrt (Nat.cast_nonneg n), sub_self]
  have hdeg_le : (minpoly F α).natDegree ≤ 2 := by
    have hdvd : minpoly F α ∣ Polynomial.X ^ 2 - Polynomial.C ((n : ℚ) : F) := by
      apply minpoly.dvd
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change α ^ 2 - ((n : ℚ) : ℝ) = 0
      simp only [Rat.cast_natCast, α, Real.sq_sqrt (Nat.cast_nonneg n), sub_self]
    have hne : (Polynomial.X ^ 2 - Polynomial.C ((n : ℚ) : F)) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C _ (by norm_num)).ne_zero
    calc (minpoly F α).natDegree
        ≤ (Polynomial.X ^ 2 - Polynomial.C ((n : ℚ) : F)).natDegree :=
          Polynomial.natDegree_le_of_dvd hdvd hne
      _ = 2 := Polynomial.natDegree_X_pow_sub_C
  have hfin : Module.finrank F (IntermediateField.adjoin F ({α} : Set ℝ)) =
      (minpoly F α).natDegree :=
    IntermediateField.adjoin.finrank hint
  have hpos : 0 < (minpoly F α).natDegree := minpoly.natDegree_pos hint
  have hdvd2 : Module.finrank F (IntermediateField.adjoin F ({α} : Set ℝ)) ∣ 2 := by
    rw [hfin]
    interval_cases (minpoly F α).natDegree <;> decide
  have hle : F ≤ G := fun x hx =>
    (IntermediateField.adjoin F ({α} : Set ℝ)).algebraMap_mem ⟨x, hx⟩
  let : Algebra F G := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower ℚ F G := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e : G ≃ₗ[F] IntermediateField.adjoin F ({α} : Set ℝ) :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfd_FG : FiniteDimensional F (IntermediateField.adjoin F ({α} : Set ℝ)) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional F G := Module.Finite.equiv e.symm
  have hfd_QG : FiniteDimensional ℚ G := Module.Finite.trans F G
  refine ⟨hfd_QG, ?_⟩
  have hmul : Module.finrank ℚ F * Module.finrank F G = Module.finrank ℚ G :=
    Module.finrank_mul_finrank ℚ F G
  rw [← hmul, LinearEquiv.finrank_eq e]
  exact mul_dvd_mul_left (Module.finrank ℚ F) hdvd2

private lemma rpow_two_thirds_not_mem_of_finrank_dvd_sixteen
    (F : IntermediateField ℚ ℝ) [FiniteDimensional ℚ F]
    (h16 : Module.finrank ℚ F ∣ 16) :
    ((2 : ℝ) ^ ((2 : ℝ) / 3)) ∉ F := by
  intro hmem
  set α : ℝ := (2 : ℝ) ^ ((2 : ℝ) / 3)
  set E : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({α} : Set ℝ)
  have hle : E ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    rwa [hx]
  have hmin : minpoly ℚ α = Polynomial.X ^ 3 - Polynomial.C (4 : ℚ) := by
    symm
    apply minpoly.eq_of_irreducible_of_monic irreducible_X_cube_sub_four
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_ofNat]
      have hpow : α ^ (3 : ℕ) = 4 := by
        dsimp only [α]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [hpow, sub_self]
    · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have hint : IsIntegral ℚ α := isAlgebraic_rpow_two_thirds.isIntegral
  have hfinE : Module.finrank ℚ E = 3 := by
    rw [IntermediateField.adjoin.finrank hint, hmin, Polynomial.natDegree_X_pow_sub_C]
  have hdvd : Module.finrank ℚ E ∣ Module.finrank ℚ F := by
    let : Algebra E F := IntermediateField.inclusion hle |>.toAlgebra
    have : IsScalarTower ℚ E F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact ⟨Module.finrank E F, (Module.finrank_mul_finrank ℚ E F).symm⟩
  rw [hfinE] at hdvd
  have h3_16 : 3 ∣ 16 := dvd_trans hdvd h16
  norm_num at h3_16

theorem no_simultaneous_branch_ties {b : ℝ} (hb : 0 < b) :
    ¬ (GelfondSchneider ∧ HasScoreTie b (branchScale false) ∧ HasScoreTie b (branchScale true)) := by
  rintro ⟨hGS, ⟨m₁, k₁, q₁, hm₁, hk₁, hq₁, _, htie₁⟩, ⟨m₂, k₂, q₂, hm₂, hk₂, hq₂, _, htie₂⟩⟩
  have hd1 : (0 : ℝ) < branchScale false := by simp [branchScale]
  have hd2 : (0 : ℝ) < branchScale true := by
    simp only [branchScale]
    positivity
  obtain ⟨hc1_pos, hlog1_pos, heq1⟩ := tie_eq_mul_sqrt_log hb hd1 hm₁ hk₁ hq₁ htie₁
  obtain ⟨hc2_pos, hlog2_pos, heq2⟩ := tie_eq_mul_sqrt_log hb hd2 hm₂ hk₂ hq₂ htie₂
  set c₁ : ℝ := (Real.sqrt (k₁ : ℝ))⁻¹ - (Real.sqrt (m₁ : ℝ))⁻¹
  set c₂ : ℝ := (Real.sqrt (k₂ : ℝ))⁻¹ - (Real.sqrt (m₂ : ℝ))⁻¹
  set A : ℝ := ((m₁ + k₁ : ℕ) : ℝ)
  set B : ℝ := ((m₂ + k₂ : ℕ) : ℝ)
  set v : ℝ := Real.log B / Real.log A
  have hA_gt1 : 1 < A := by
    dsimp only [A]
    exact_mod_cast (by omega : 1 < m₁ + k₁)
  have hA_pos : 0 < A := lt_trans zero_lt_one hA_gt1
  have hB_pos : 0 < B := by
    dsimp only [B]
    exact_mod_cast (by omega : 0 < m₂ + k₂)
  have hA_alg : IsAlgebraic ℚ A := isAlgebraic_natCast (m₁ + k₁)
  have hB_alg : IsAlgebraic ℚ B := isAlgebraic_natCast (m₂ + k₂)
  have hAv : A ^ v = B := by
    rw [Real.rpow_def_of_pos hA_pos]
    have hmul : Real.log A * v = Real.log B := by
      dsimp only [v]
      exact mul_div_cancel₀ _ (ne_of_gt hlog1_pos)
    rw [hmul, Real.exp_log hB_pos]
  have hv_eq : v = (2 : ℝ) ^ ((2 : ℝ) / 3) * (((q₂ : ℝ) * c₁) / ((q₁ : ℝ) * c₂)) ^ 2 := by
    have hsq1 : ((q₁ : ℝ)) ^ 2 = b ^ 2 * Real.log A * c₁ ^ 2 := by
      have h1' : (q₁ : ℝ) = b * Real.sqrt (Real.log A) * c₁ := by
        simpa [branchScale] using heq1
      calc ((q₁ : ℝ)) ^ 2 = (b * Real.sqrt (Real.log A) * c₁) ^ 2 := by rw [h1']
        _ = b ^ 2 * (Real.sqrt (Real.log A)) ^ 2 * c₁ ^ 2 := by ring
        _ = b ^ 2 * Real.log A * c₁ ^ 2 := by rw [Real.sq_sqrt (le_of_lt hlog1_pos)]
    have hsq2 : ((2 : ℝ) ^ ((2 : ℝ) / 3)) * ((q₂ : ℝ)) ^ 2 = b ^ 2 * Real.log B * c₂ ^ 2 := by
      have h2' : (2 : ℝ) ^ ((1 : ℝ) / 3) * (q₂ : ℝ) = b * Real.sqrt (Real.log B) * c₂ := by
        simpa [branchScale] using heq2
      have h23 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      calc ((2 : ℝ) ^ ((2 : ℝ) / 3)) * ((q₂ : ℝ)) ^ 2
          = ((2 : ℝ) ^ ((1 : ℝ) / 3) * (q₂ : ℝ)) ^ 2 := by rw [mul_pow, h23]
        _ = (b * Real.sqrt (Real.log B) * c₂) ^ 2 := by rw [h2']
        _ = b ^ 2 * (Real.sqrt (Real.log B)) ^ 2 * c₂ ^ 2 := by ring
        _ = b ^ 2 * Real.log B * c₂ ^ 2 := by rw [Real.sq_sqrt (le_of_lt hlog2_pos)]
    have hq1_ne : (q₁ : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) hq₁))
    have hc2_ne : c₂ ≠ 0 := ne_of_gt hc2_pos
    have hb_ne : b ≠ 0 := ne_of_gt hb
    have hlog1_ne : Real.log A ≠ 0 := ne_of_gt hlog1_pos
    dsimp only [v]
    field_simp [hq1_ne, hc2_ne, hlog1_ne]
    apply mul_left_cancel₀ (pow_ne_zero 2 hb_ne)
    calc b ^ 2 * (Real.log B * (q₁ : ℝ) ^ 2 * c₂ ^ 2)
        = (b ^ 2 * Real.log B * c₂ ^ 2) * (q₁ : ℝ) ^ 2 := by ring
      _ = ((2 : ℝ) ^ ((2 : ℝ) / 3) * (q₂ : ℝ) ^ 2) * (b ^ 2 * Real.log A * c₁ ^ 2) := by
          rw [← hsq2, hsq1]
      _ = b ^ 2 * (Real.log A * (2 : ℝ) ^ ((2 : ℝ) / 3) * (q₂ : ℝ) ^ 2 * c₁ ^ 2) := by ring
  have hv_alg : IsAlgebraic ℚ v := by
    rw [hv_eq, div_eq_mul_inv]
    have hc1_alg : IsAlgebraic ℚ c₁ :=
      (isAlgebraic_sqrt_natCast k₁).inv.sub (isAlgebraic_sqrt_natCast m₁).inv
    have hc2_alg : IsAlgebraic ℚ c₂ :=
      (isAlgebraic_sqrt_natCast k₂).inv.sub (isAlgebraic_sqrt_natCast m₂).inv
    exact isAlgebraic_rpow_two_thirds.mul
      ((((isAlgebraic_ratCast q₂).mul hc1_alg).mul
        ((isAlgebraic_ratCast q₁).mul hc2_alg).inv).pow 2)
  have hv_irrat : ¬ ∃ r : ℚ, (r : ℝ) = v := by
    rintro ⟨r, hr⟩
    set F0 : IntermediateField ℚ ℝ := ⊥
    have : FiniteDimensional ℚ F0 := by
      change FiniteDimensional ℚ (⊥ : IntermediateField ℚ ℝ)
      infer_instance
    have h0 : Module.finrank ℚ F0 ∣ 1 := by
      change Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ) ∣ 1
      rw [IntermediateField.finrank_bot]
    set F1 := (IntermediateField.adjoin F0 ({Real.sqrt (k₁ : ℝ)} : Set ℝ)).restrictScalars ℚ
    obtain ⟨hfd1, hdvd1⟩ := finrank_adjoin_sqrt_step F0 k₁
    have : FiniteDimensional ℚ F1 := hfd1
    have h1 : Module.finrank ℚ F1 ∣ 2 := dvd_trans hdvd1 (mul_dvd_mul_right h0 2)
    set F2 := (IntermediateField.adjoin F1 ({Real.sqrt (m₁ : ℝ)} : Set ℝ)).restrictScalars ℚ
    obtain ⟨hfd2, hdvd2⟩ := finrank_adjoin_sqrt_step F1 m₁
    have : FiniteDimensional ℚ F2 := hfd2
    have h2 : Module.finrank ℚ F2 ∣ 4 := dvd_trans hdvd2 (mul_dvd_mul_right h1 2)
    set F3 := (IntermediateField.adjoin F2 ({Real.sqrt (k₂ : ℝ)} : Set ℝ)).restrictScalars ℚ
    obtain ⟨hfd3, hdvd3⟩ := finrank_adjoin_sqrt_step F2 k₂
    have : FiniteDimensional ℚ F3 := hfd3
    have h3 : Module.finrank ℚ F3 ∣ 8 := dvd_trans hdvd3 (mul_dvd_mul_right h2 2)
    set F4 := (IntermediateField.adjoin F3 ({Real.sqrt (m₂ : ℝ)} : Set ℝ)).restrictScalars ℚ
    obtain ⟨hfd4, hdvd4⟩ := finrank_adjoin_sqrt_step F3 m₂
    have : FiniteDimensional ℚ F4 := hfd4
    have h4 : Module.finrank ℚ F4 ∣ 16 := dvd_trans hdvd4 (mul_dvd_mul_right h3 2)
    have hle12 : F1 ≤ F2 := fun x hx =>
      (IntermediateField.adjoin F1 ({Real.sqrt (m₁ : ℝ)} : Set ℝ)).algebraMap_mem ⟨x, hx⟩
    have hle23 : F2 ≤ F3 := fun x hx =>
      (IntermediateField.adjoin F2 ({Real.sqrt (k₂ : ℝ)} : Set ℝ)).algebraMap_mem ⟨x, hx⟩
    have hle34 : F3 ≤ F4 := fun x hx =>
      (IntermediateField.adjoin F3 ({Real.sqrt (m₂ : ℝ)} : Set ℝ)).algebraMap_mem ⟨x, hx⟩
    have hmem_k1 : Real.sqrt (k₁ : ℝ) ∈ F4 :=
      hle34 (hle23 (hle12 (IntermediateField.subset_adjoin F0 _ (Set.mem_singleton _))))
    have hmem_m1 : Real.sqrt (m₁ : ℝ) ∈ F4 :=
      hle34 (hle23 (IntermediateField.subset_adjoin F1 _ (Set.mem_singleton _)))
    have hmem_k2 : Real.sqrt (k₂ : ℝ) ∈ F4 :=
      hle34 (IntermediateField.subset_adjoin F2 _ (Set.mem_singleton _))
    have hmem_m2 : Real.sqrt (m₂ : ℝ) ∈ F4 :=
      IntermediateField.subset_adjoin F3 _ (Set.mem_singleton _)
    have hmem_c1 : c₁ ∈ F4 := F4.sub_mem (F4.inv_mem hmem_k1) (F4.inv_mem hmem_m1)
    have hmem_c2 : c₂ ∈ F4 := F4.sub_mem (F4.inv_mem hmem_k2) (F4.inv_mem hmem_m2)
    have hmem_r : (r : ℝ) ∈ F4 := by simp
    have hmem_q1 : (q₁ : ℝ) ∈ F4 := by simp
    have hmem_q2 : (q₂ : ℝ) ∈ F4 := by simp
    have hratio_ne : (((q₂ : ℝ) * c₁) / ((q₁ : ℝ) * c₂)) ^ 2 ≠ 0 := by
      have hq1_ne : (q₁ : ℝ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) hq₁))
      have hq2_ne : (q₂ : ℝ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) hq₂))
      exact pow_ne_zero 2 (div_ne_zero (mul_ne_zero hq2_ne (ne_of_gt hc1_pos))
        (mul_ne_zero hq1_ne (ne_of_gt hc2_pos)))
    have hmem_23 : (2 : ℝ) ^ ((2 : ℝ) / 3) ∈ F4 := by
      have heq23 : (2 : ℝ) ^ ((2 : ℝ) / 3) =
          (r : ℝ) / (((q₂ : ℝ) * c₁) / ((q₁ : ℝ) * c₂)) ^ 2 := by
        rw [hr, hv_eq, mul_div_cancel_right₀ _ hratio_ne]
      rw [heq23]
      exact F4.div_mem hmem_r
        (F4.pow_mem (F4.div_mem (F4.mul_mem hmem_q2 hmem_c1) (F4.mul_mem hmem_q1 hmem_c2)) 2)
    exact rpow_two_thirds_not_mem_of_finrank_dvd_sixteen F4 h4 hmem_23
  have htrans := hGS A v hA_gt1 hA_alg hv_alg hv_irrat
  rw [hAv] at htrans
  exact htrans hB_alg

end McUcbCounterexample
