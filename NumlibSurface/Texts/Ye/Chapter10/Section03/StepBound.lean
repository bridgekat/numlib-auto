/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter10.Section03.CurveRemainder

/-!
# Ye, Section 10.3.2: Admissible steps of the high-order method

This module bounds the step of Algorithm 10.1 of [ye1997interior] from below. The wide neighborhood
gives a positive linear margin in every coordinate, and a dimension-dependent bound on the remainder
of the curve preserves that margin over the whole trial segment
$[0, \theta]$, for $\theta$ of order $n^{-(r+1)/(2r)}$.
-/

namespace Ye

open Matrix Set

variable {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]

/-- The dimension-dependent base of the exponential coefficient bound. -/
noncomputable def higherOrderCoefficientScale (N : ℕ) (η γ : ℝ) : ℝ :=
  4 * ((1 + γ / η) * Real.sqrt (N / η))

/-- The guaranteed step, written in terms of the coefficient bound and order. -/
noncomputable def higherOrderGuaranteedStep (M : ℝ) (r : ℕ) (η γ : ℝ) : ℝ :=
  min 1 (γ * (1 - η) / η) / (4 * M * M ^ (r : ℝ)⁻¹)

/-- The coefficient scale is at least one for a nonempty wide neighborhood. -/
theorem one_le_higherOrderCoefficientScale {N : ℕ} (hN : 1 ≤ N) {η γ : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hγ : 0 ≤ γ) :
    1 ≤ higherOrderCoefficientScale N η γ := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : 1 ≤ Real.sqrt (N / η) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hη).mpr (by simpa using hη₁.trans hn))
  have hc : 1 ≤ 1 + γ / η := le_add_of_nonneg_right (div_nonneg hγ hη.le)
  calc
    1 ≤ (1 + γ / η) * Real.sqrt (N / η) :=
      by simpa only [one_mul] using mul_le_mul hc hs zero_le_one (zero_le_one.trans hc)
    _ ≤ higherOrderCoefficientScale N η γ :=
        le_mul_of_one_le_left (by positivity) (by norm_num)

/-- Both the centering margin and the guaranteed step are positive. -/
theorem higherOrderGuaranteedStep_pos {M : ℝ} (hM : 0 < M) (r : ℕ) {η γ : ℝ}
    (hη : η ∈ Ioo 0 1) (hγ : 0 < γ) : 0 < higherOrderGuaranteedStep M r η γ :=
  div_pos (lt_min zero_lt_one (div_pos (mul_pos hγ (sub_pos.mpr hη.2)) hη.1)) (by positivity)

private theorem guaranteedStep_parameter_bounds {M η γ t : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hM : 1 ≤ M) (hη : η ∈ Ioo 0 1) (hγ : 0 < γ)
    (ht : t ∈ Icc 0 (higherOrderGuaranteedStep M r η γ)) :
    M * t ≤ 1 / 4 ∧ (r : ℝ) ^ 2 * (M * t) ^ (r + 1) ≤ t * (γ * (1 - η) / η) := by
  let c := min 1 (γ * (1 - η) / η)
  let D := M ^ (r : ℝ)⁻¹
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hD : 1 ≤ D := Real.one_le_rpow hM (by positivity)
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hc : 0 ≤ c := le_min zero_le_one
    (div_nonneg (mul_nonneg hγ.le (sub_nonneg.mpr hη.2.le)) hη.1.le)
  have hc₁ : c ≤ 1 := min_le_left _ _
  have hdiv : M * t ≤ c / (4 * D) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * D)).mpr
    have hp := (le_div_iff₀ (by positivity : 0 < 4 * M * D)).mp ht.2
    convert hp using 1; ring
  have hquarter : M * t ≤ 1 / 4 := hdiv.trans (calc
    _ ≤ 1 / (4 * D) := div_le_div_of_nonneg_right hc₁ (by positivity)
    _ ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hD]))
  have hDpow : D ^ r = M := by
    have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
    rw [← Real.rpow_natCast]
    change (M ^ (r : ℝ)⁻¹) ^ (r : ℝ) = M
    rw [← Real.rpow_mul hMpos.le, inv_mul_cancel₀ hrpos.ne', Real.rpow_one]
  have hp : (M * t) ^ r ≤ c / (4 ^ r * M) := calc
    _ ≤ (c / (4 * D)) ^ r := pow_le_pow_left₀ (mul_nonneg hMpos.le ht.1) hdiv _
    _ = c ^ r / (4 ^ r * M) := by rw [div_pow, mul_pow, hDpow]
    _ ≤ _ := div_le_div_of_nonneg_right
      ((pow_le_pow_of_le_one hc hc₁ hr).trans_eq (pow_one c)) (by positivity)
  have hnat : r ^ 2 ≤ 4 ^ r := by
    have h := Nat.two_mul_sq_add_one_le_two_pow_two_mul r
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide] at h
    omega
  have hR : (r : ℝ) ^ 2 ≤ 4 ^ r := by exact_mod_cast hnat
  have hmain : M * ((r : ℝ) ^ 2 * (M * t) ^ r) ≤ c := calc
    _ ≤ M * ((4 : ℝ) ^ r * (c / (4 ^ r * M))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hR hp (pow_nonneg (mul_nonneg hMpos.le ht.1) _) (by positivity)) hMpos.le
    _ = _ := by field_simp
  refine ⟨hquarter, ?_⟩
  rw [pow_succ]
  calc
    _ = t * (M * ((r : ℝ) ^ 2 * (M * t) ^ r)) := by ring
    _ ≤ t * c := mul_le_mul_of_nonneg_left hmain ht.1
    _ ≤ _ := mul_le_mul_of_nonneg_left (min_le_right _ _) ht.1

/-- The guaranteed step consumes at most a quarter of a unit parameter. -/
theorem higherOrderGuaranteedStep_le_quarter {M η γ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hM : 1 ≤ M) (hη : η ∈ Ioo 0 1) (hγ : 0 < γ) :
    higherOrderGuaranteedStep M r η γ ≤ 1 / 4 := by
  have hp := (higherOrderGuaranteedStep_pos (zero_lt_one.trans_le hM) r hη hγ).le
  have hT := (guaranteedStep_parameter_bounds hr hM hη hγ ⟨hp, le_rfl⟩).1
  exact (le_mul_of_one_le_left hp hM).trans hT

private theorem positive_of_continuous_nonvanishing_on {f : ℝ → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : 0 ≤ t) (h₀ : 0 < f 0) (hn : ∀ u ∈ Icc 0 t, f u ≠ 0) : 0 < f t := by
  by_contra! h
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' ht hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f t) (f 0) from ⟨h, h₀.le⟩)
  exact hn u hu he

/-- The finite remainder bound preserves the one-sided wide neighborhood
across the guaranteed step interval, including its endpoint. -/
theorem higherOrderGuaranteedStep_mem_admissible_of_coefficients {P : LinearProgram m n}
    {q : HigherOrderLPDirection m n} {η γ M : ℝ} (hη : η ∈ Ioo 0 1) (hγ : γ ∈ Ioo 0 1)
    (hstart : higherOrderWideNeighborhood P η q) (hM : 1 ≤ M) {r : ℕ} (hr : 1 ≤ r)
    {d : ℕ → HigherOrderLPDirection m n} (hd : higherOrderCoefficients P q.x q.s r γ d)
    (hcoeff : ∀ j ∈ Finset.Icc 1 r,
      let τ := η * ((q.x ⬝ᵥ q.s) / Fintype.card n)
      let p := higherOrderScaledCoefficients q.x q.s τ d j
      max ‖p.1‖ ‖p.2‖ ≤ M ^ j) :
    higherOrderGuaranteedStep M r η γ ∈ higherOrderAdmissible P η q.x (q.y, q.s) r d := by
  let T := higherOrderGuaranteedStep M r η γ
  let N : ℝ := Fintype.card n
  let μ := (q.x ⬝ᵥ q.s) / N
  let τ := η * μ
  let C := higherOrderCurve q.x (q.y, q.s) r d
  have hN : 0 < N := by positivity
  obtain ⟨hAx, hx⟩ := P.mem_primalInterior.mp hstart.1
  obtain ⟨hAy, hs⟩ := P.mem_dualInterior.mp hstart.2.1
  have hg : 0 < q.x ⬝ᵥ q.s :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hx i) (hs i)) Finset.univ_nonempty
  have hμ : 0 < μ := div_pos hg hN
  have hτ : 0 < τ := mul_pos hη.1 hμ
  have hM₀ := zero_le_one.trans hM
  have hT : 0 < T := higherOrderGuaranteedStep_pos (zero_lt_one.trans_le hM) r hη hγ.1
  have hmuC {u : ℝ} : ((C u).x ⬝ᵥ (C u).s) / N = (1 + (γ - 1) * u) * μ := by
    have hgap := higherOrderCurve_gap (ys := (q.y, q.s)) hr hd u
    change (C u).x ⬝ᵥ (C u).s = (1 + (γ - 1) * u) * (q.x ⬝ᵥ q.s) at hgap
    rw [hgap, mul_div_assoc]
  have hu₁ {u : ℝ} (hu : u ∈ Icc 0 T) : u < 1 := by
    have hm := (guaranteedStep_parameter_bounds hr hM hη hγ.1 hu).1
    have hu' := (le_mul_of_one_le_left hu.1 hM).trans hm
    linarith only [hu']
  have hprod {u : ℝ} (hu : u ∈ Icc 0 T) (i : n) :
      η * (((C u).x ⬝ᵥ (C u).s) / N) ≤ (C u).x i * (C u).s i := by
    obtain ⟨hm, hrem⟩ := guaranteedStep_parameter_bounds hr hM hη hγ.1 hu
    have hrabs := higherOrderComplementarityRemainder_abs_le hτ hx hs hM₀ hu.1
      (hm.trans (by norm_num)) hcoeff i
    have herr : |higherOrderComplementarityRemainder r d u i| ≤ u * (γ * (1 - η) * μ) := by
      calc
        _ ≤ τ * ((r : ℝ) ^ 2 * (M * u) ^ (r + 1)) := by rwa [← mul_assoc]
        _ ≤ τ * (u * (γ * (1 - η) / η)) := mul_le_mul_of_nonneg_left hrem hτ.le
        _ = _ := by dsimp [τ]; field_simp [hη.1.ne']
    have hbase := mul_le_mul_of_nonneg_left (hstart.2.2 i) (sub_nonneg.mpr (hu₁ hu).le)
    change (1 - u) * (η * μ) ≤ (1 - u) * (q.x i * q.s i) at hbase
    have hcue := higherOrderCurve_coordinateProduct (ys := (q.y, q.s)) hr hd u i
    change (C u).x i * (C u).s i = (1 - u) * (q.x i * q.s i) + u * (γ * μ) +
      higherOrderComplementarityRemainder r d u i at hcue
    rw [hmuC, hcue]
    nlinarith only [hbase, (abs_le.mp herr).1]
  have hprod_pos {u : ℝ} (hu : u ∈ Icc 0 T) (i : n) : 0 < (C u).x i * (C u).s i := by
    have hpos : 0 < 1 + (γ - 1) * u := by
      have hdiv := mul_nonneg hγ.1.le hu.1
      nlinarith only [hu₁ hu, hdiv]
    have hpositive : 0 < η * (((C u).x ⬝ᵥ (C u).s) / N) := by
      rw [hmuC]
      exact mul_pos hη.1 (mul_pos hpos hμ)
    exact hpositive.trans_le (hprod hu i)
  refine ⟨hT.le, fun u hu ↦ ?_⟩
  have hAff := higherOrderCurve_affine hAx hAy hd u
  refine ⟨P.mem_primalInterior.mpr ⟨hAff.1, ?_⟩,
    P.mem_dualInterior.mpr ⟨hAff.2, ?_⟩, hprod hu⟩
  · intro i
    refine positive_of_continuous_nonvanishing_on (f := fun v ↦ (C v).x i) ?_ hu.1 ?_ ?_
    · simp only [C, higherOrderCurve, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    · simpa only [C, higherOrderCurve_zero] using hx i
    · intro v hv he
      change (C v).x i = 0 at he
      have hp := hprod_pos ⟨hv.1, hv.2.trans hu.2⟩ i
      rw [he, zero_mul] at hp
      exact (lt_irrefl _ hp)
  · intro i
    refine positive_of_continuous_nonvanishing_on (f := fun v ↦ (C v).s i) ?_ hu.1 ?_ ?_
    · simp only [C, higherOrderCurve, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    · simpa only [C, higherOrderCurve_zero] using hs i
    · intro v hv he
      change (C v).s i = 0 at he
      have hp := hprod_pos ⟨hv.1, hv.2.trans hu.2⟩ i
      rw [he, mul_zero] at hp
      exact (lt_irrefl _ hp)

/-- The higher-order line search always admits the dimension-dependent step
obtained by combining the coefficient and remainder bounds. -/
theorem higherOrderGuaranteedStep_mem_admissible {P : LinearProgram m n}
    {q : HigherOrderLPDirection m n} {η γ : ℝ} (hη : η ∈ Ioo 0 1) (hγ : γ ∈ Ioo 0 1)
    (hstart : higherOrderWideNeighborhood P η q) {r : ℕ} (hr : 1 ≤ r)
    {d : ℕ → HigherOrderLPDirection m n} (hd : higherOrderCoefficients P q.x q.s r γ d) :
    higherOrderGuaranteedStep (higherOrderCoefficientScale (Fintype.card n) η γ) r η γ ∈
      higherOrderAdmissible P η q.x (q.y, q.s) r d := by
  let B := (1 + γ / η) * Real.sqrt (Fintype.card n / η)
  let μ := (q.x ⬝ᵥ q.s) / (Fintype.card n : ℝ)
  let τ := η * μ
  have hx := (P.mem_primalInterior.mp hstart.1).2
  have hs := (P.mem_dualInterior.mp hstart.2.1).2
  have hg : 0 < q.x ⬝ᵥ q.s :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hx i) (hs i)) Finset.univ_nonempty
  have hμ : 0 < μ := div_pos hg (by positivity)
  have hτ : 0 < τ := mul_pos hη.1 hμ
  have hB : 0 ≤ B := mul_nonneg (add_nonneg zero_le_one (div_nonneg hγ.1.le hη.1.le))
    (Real.sqrt_nonneg _)
  have hM := one_le_higherOrderCoefficientScale (Fintype.card_pos (α := n)) hη.1 hη.2.le hγ.1.le
  apply higherOrderGuaranteedStep_mem_admissible_of_coefficients hη hγ hstart hM hr hd
  intro j hj
  have hres := higherOrderFirstResidual_norm_le hη.1 hγ.1.le hstart
  have hb := higherOrderScaledCoefficients_le_pow hτ hx hs hstart.2.2 hB hd hres hj
  exact hb.trans (div_le_self (pow_nonneg (mul_nonneg (by norm_num) hB) _) (by norm_num))

end Ye
