/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Triangulation
import NumlibSurface.ElmanSilvesterWathen.Chapter08.BlasiusSimilarity
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Fixed-degree approximation across a Blasius similarity layer -/

namespace ElmanSilvesterWathen.Chapter08

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Pointwise Topology

noncomputable section

local notation "μ[" a "," b "]" => volume.restrict (Ioo a b)

/-- Evaluation of a fixed-degree transverse polynomial from its coefficients. -/
def blasiusTransversePolynomial {k : ℕ} (c : Fin (k + 1) → ℝ) (y : ℝ) : ℝ :=
  ∑ i, c i * y ^ (i : ℕ)

private theorem continuous_blasiusTransversePolynomial {k : ℕ} (c : Fin (k + 1) → ℝ) :
    Continuous (blasiusTransversePolynomial c) := by
  unfold blasiusTransversePolynomial
  fun_prop

private theorem continuous_memLp_Ioo {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 μ[a,b] := by
  let O : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  exact hf.memLp_restrict_of_isBounded (Ω := O) (μ := volume)
    (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self) 2

private def transverseMonomial (a b : ℝ) (n : ℕ) : Lp ℝ 2 μ[a,b] :=
  (continuous_memLp_Ioo (continuous_id.pow n)).toLp (fun y => y ^ n)

private def transversePolynomialMap (a b : ℝ) (k : ℕ) :
    (Fin (k + 1) → ℝ) →ₗ[ℝ] Lp ℝ 2 μ[a,b] where
  toFun c := ∑ i, c i • transverseMonomial a b (i : ℕ)
  map_add' c d := by
    change (∑ i : Fin (k + 1), (c i + d i) • transverseMonomial a b (i : ℕ)) = _
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    change (∑ i : Fin (k + 1), (r * c i) • transverseMonomial a b (i : ℕ)) =
      r • ∑ i : Fin (k + 1), c i • transverseMonomial a b (i : ℕ)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

private theorem transversePolynomialMap_ae {a b : ℝ} {k : ℕ} (c : Fin (k + 1) → ℝ) :
    (transversePolynomialMap a b k c : ℝ → ℝ) =ᵐ[μ[a,b]] blasiusTransversePolynomial c := by
  change ((∑ i : Fin (k + 1), c i • transverseMonomial a b (i : ℕ) : Lp ℝ 2 μ[a,b]) :
      ℝ → ℝ) =ᵐ[μ[a,b]] blasiusTransversePolynomial c
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have he (i : Fin (k + 1)) :
      ((c i • transverseMonomial a b (i : ℕ) : Lp ℝ 2 μ[a,b]) : ℝ → ℝ) =ᵐ[μ[a,b]]
        (fun y : ℝ => c i * y ^ (i : ℕ)) := by
    refine (Lp.coeFn_smul _ _).trans ?_
    have h := (continuous_memLp_Ioo (a := a) (b := b) (continuous_id.pow (i : ℕ))).coeFn_toLp
    exact h.mono fun y hy => by
      rw [Pi.smul_apply, smul_eq_mul, show transverseMonomial a b (i : ℕ) y = y ^ (i : ℕ) from hy]
  exact (eventuallyEq_sum fun i (_ : i ∈ Finset.univ) => he i).trans
    (Eventually.of_forall fun y => by simp only [Finset.sum_apply, blasiusTransversePolynomial])

set_option maxHeartbeats 5600000 in
-- Use the open similarity interval to turn equality of continuous L² representatives into equality.
private theorem transversePolynomial_sq_error_lower {a b : ℝ} {k : ℕ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ)
    (hnot : ∀ c : Fin (k + 1) → ℝ, ¬ EqOn ψ (blasiusTransversePolynomial c) (Ioo a b)) :
    ∃ C > 0, ∀ c : Fin (k + 1) → ℝ,
      C ≤ ∫ y in Ioo a b, (ψ y - blasiusTransversePolynomial c y) ^ 2 := by
  let P := LinearMap.range (transversePolynomialMap a b k)
  let f := (continuous_memLp_Ioo (a := a) (b := b) hψ).toLp ψ
  have : FiniteDimensional ℝ P := Module.Finite.range _
  have hclosed : IsClosed (P : Set (Lp ℝ 2 μ[a,b])) := P.closed_of_finiteDimensional
  have hf : f ∉ P := by
    rintro ⟨c, hc⟩
    apply hnot c
    have hfit : (f : ℝ → ℝ) =ᵐ[μ[a,b]] blasiusTransversePolynomial c := by
      rw [← hc]
      exact transversePolynomialMap_ae c
    have hEq : ψ =ᵐ[μ[a,b]] blasiusTransversePolynomial c :=
      (continuous_memLp_Ioo (a := a) (b := b) hψ).coeFn_toLp.symm.trans hfit
    exact Measure.eqOn_open_of_ae_eq hEq isOpen_Ioo hψ.continuousOn
      (continuous_blasiusTransversePolynomial c).continuousOn
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl f hf
  refine ⟨δ ^ 2, sq_pos_of_pos hδ, fun c => ?_⟩
  let v := transversePolynomialMap a b k c
  have hv : v ∈ P := ⟨c, rfl⟩
  have hb : δ ≤ ‖f - v‖ := le_of_not_gt fun hlt => by
    apply (hball ?_) hv
    rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
  have hnorm : ‖f - v‖ ^ 2 = ∫ y in Ioo a b, (ψ y - blasiusTransversePolynomial c y) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
    apply integral_congr_ae
    have h := (Lp.coeFn_sub f v).trans
      ((continuous_memLp_Ioo (a := a) (b := b) hψ).coeFn_toLp.sub (transversePolynomialMap_ae c))
    exact h.mono fun y hy => by
      change (f - v) y * (f - v) y = (ψ y - blasiusTransversePolynomial c y) ^ 2
      rw [hy, Pi.sub_apply, pow_two]
  rw [← hnorm]
  exact (sq_le_sq₀ hδ.le (norm_nonneg _)).mpr hb

private def scaledTransverseCoefficients {k : ℕ} (s : ℝ) (c : Fin (k + 1) → ℝ)
    (i : Fin (k + 1)) : ℝ := s * c i * s ^ (i : ℕ)

private theorem scaledTransversePolynomial_apply {k : ℕ} (s : ℝ) (c : Fin (k + 1) → ℝ)
    (y : ℝ) :
    blasiusTransversePolynomial (scaledTransverseCoefficients s c) y =
      s * blasiusTransversePolynomial c (s * y) := by
  simp only [blasiusTransversePolynomial, Finset.mul_sum, mul_pow]
  exact Finset.sum_congr rfl fun _ _ => by dsimp only [scaledTransverseCoefficients]; ring

private theorem scaled_transverse_error_integral {a b s : ℝ} {k : ℕ} (hs : 0 < s)
    (f : ℝ → ℝ) (c : Fin (k + 1) → ℝ) :
    (∫ y in Ioo (s * a) (s * b), (f y - blasiusTransversePolynomial c y) ^ 2) =
      s⁻¹ * ∫ y in Ioo a b,
        (s * f (s * y) - blasiusTransversePolynomial (scaledTransverseCoefficients s c) y) ^ 2 := by
  let E (y : ℝ) := (f y - blasiusTransversePolynomial c y) ^ 2
  have hscale (y : ℝ) : E (s • y) = s⁻¹ ^ 2 *
      (s * f (s * y) - blasiusTransversePolynomial (scaledTransverseCoefficients s c) y) ^ 2 := by
    change (f (s * y) - blasiusTransversePolynomial c (s * y)) ^ 2 = _
    rw [scaledTransversePolynomial_apply, ← mul_pow, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hsubst := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ) E (Ioo a b) hs
  rw [LinearOrderedField.smul_Ioo hs, Module.finrank_self, pow_one, smul_eq_mul] at hsubst
  simp only [hscale, integral_const_mul] at hsubst
  change (∫ y in Ioo (s * a) (s * b), E y) = _
  apply (mul_right_inj' (inv_ne_zero hs.ne')).mp
  simpa only [pow_two, mul_assoc] using hsubst.symm

set_option maxHeartbeats 4700000 in
-- The trial coefficients rescale together with the physical transverse derivative.
/-- On a transverse element spanning a fixed similarity band, the squared
gradient error of every fixed-degree polynomial derivative is at least
a positive reference constant divided by the physical layer thickness.
The hypothesis excludes an exact polynomial fit on that band. -/
theorem blasiusSimilarity_transverse_polynomial_error_lower {a b : ℝ} {k : ℕ}
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hnot : ∀ c : Fin (k + 1) → ℝ, ¬ EqOn (deriv g) (blasiusTransversePolynomial c) (Ioo a b)) :
    ∃ C > 0, ∀ {ν x : ℝ}, 0 < ν → 0 < x → ∀ c : Fin (k + 1) → ℝ,
      let s := blasiusLayerScale ν x
      C / s ≤ ∫ y in Ioo (s * a) (s * b),
        (deriv (blasiusSimilarityHorizontal g ν x) y - blasiusTransversePolynomial c y) ^ 2 := by
  obtain ⟨C, hC, hlow⟩ := transversePolynomial_sq_error_lower (hg.continuous_deriv le_rfl) hnot
  refine ⟨C, hC, ?_⟩
  intro ν x hν hx c
  let s := blasiusLayerScale ν x
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hν hx)
  have hgscale (y : ℝ) : s * deriv (blasiusSimilarityHorizontal g ν x) (s * y) = deriv g y := by
    have hd := iteratedDeriv_blasiusSimilarityHorizontal hg ν x (s * y)
    rw [iteratedDeriv_one, iteratedDeriv_one, pow_one] at hd
    change deriv (blasiusSimilarityHorizontal g ν x) (s * y) =
      s⁻¹ * deriv g (s⁻¹ * (s * y)) at hd
    rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at hd
    rw [hd, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  change C / s ≤ ∫ y in Ioo (s * a) (s * b),
    (deriv (blasiusSimilarityHorizontal g ν x) y - blasiusTransversePolynomial c y) ^ 2
  rw [scaled_transverse_error_integral hs, div_eq_mul_inv, mul_comm C]
  simp only [hgscale]
  exact mul_le_mul_of_nonneg_left (hlow (scaledTransverseCoefficients s c)) (inv_nonneg.mpr hs.le)


/-- As viscosity decreases, the squared transverse error across a fixed
similarity band diverges for every choice of fixed-degree coefficients,
including coefficients that change with viscosity. -/
theorem blasiusSimilarity_transverse_polynomial_error_tendsto_atTop {a b x : ℝ} {k : ℕ}
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hx : 0 < x)
    (hnot : ∀ c : Fin (k + 1) → ℝ, ¬ EqOn (deriv g) (blasiusTransversePolynomial c) (Ioo a b))
    (c : ℝ → Fin (k + 1) → ℝ) :
    Tendsto (fun ν : ℝ =>
      let s := blasiusLayerScale ν x
      ∫ y in Ioo (s * a) (s * b),
        (deriv (blasiusSimilarityHorizontal g ν x) y - blasiusTransversePolynomial (c ν) y) ^ 2)
      (𝓝[>] 0) atTop := by
  obtain ⟨C, hC, hlow⟩ := blasiusSimilarity_transverse_polynomial_error_lower hg hnot
  have hcoef : 0 < C * x ^ (-(1 / 2) : ℝ) := mul_pos hC (Real.rpow_pos_of_pos hx _)
  have hT := Tendsto.atTop_mul_const hcoef
    (tendsto_rpow_neg_nhdsGT_zero (show (-(1 / 2) : ℝ) < 0 by norm_num))
  refine tendsto_atTop_mono' _ ?_ hT
  filter_upwards [self_mem_nhdsWithin] with ν hν
  change 0 < ν at hν
  have he : ν ^ (-(1 / 2) : ℝ) * (C * x ^ (-(1 / 2) : ℝ)) = C / blasiusLayerScale ν x := by
    rw [blasiusLayerScale, div_eq_mul_inv C, Real.sqrt_eq_rpow,
      ← Real.rpow_neg (mul_nonneg hν.le hx.le), Real.mul_rpow hν.le hx.le]
    ring
  exact he.le.trans (hlow hν hx (c ν))

set_option maxHeartbeats 6200000 in
-- A normalized L² perturbation cannot remove the reference best-approximation distance.
/-- For a family of physical transverse derivatives, convergence after
similarity rescaling transfers the fixed-degree approximation obstruction.
The derivatives need only be square integrable on the rescaled band.
The physical squared gradient error grows at least as a positive
constant divided by the layer thickness. -/
theorem blasius_transverse_error_eventually_lower_of_rescaledL2
    {a b x : ℝ} {k : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hx : 0 < x)
    (hnot : ∀ c : Fin (k + 1) → ℝ, ¬ EqOn (deriv g) (blasiusTransversePolynomial c) (Ioo a b))
    (d : ℝ → ℝ → ℝ)
    (hmem : ∀ᶠ ν : ℝ in 𝓝[>] 0,
      MemLp (fun y => blasiusLayerScale ν x * d ν (blasiusLayerScale ν x * y)) 2 μ[a,b])
    (hconv : Tendsto (fun ν : ℝ =>
      ∫ y in Ioo a b, (blasiusLayerScale ν x * d ν (blasiusLayerScale ν x * y) - deriv g y) ^ 2)
      (𝓝[>] 0) (𝓝 0)) :
    ∃ C > 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ c : Fin (k + 1) → ℝ,
      let s := blasiusLayerScale ν x
      C / s ≤ ∫ y in Ioo (s * a) (s * b), (d ν y - blasiusTransversePolynomial c y) ^ 2 := by
  obtain ⟨C, hC, hCpoly⟩ := transversePolynomial_sq_error_lower (hg.continuous_deriv le_rfl) hnot
  refine ⟨C / 4, by positivity, ?_⟩
  have hsmall := hconv.eventually (gt_mem_nhds (show 0 < C / 4 by positivity))
  filter_upwards [self_mem_nhdsWithin, hmem, hsmall] with ν hν hmemν hsmallν
  intro c
  change 0 < ν at hν
  let s := blasiusLayerScale ν x
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hν hx)
  let f (y : ℝ) := s * d ν (s * y)
  let p := blasiusTransversePolynomial (scaledTransverseCoefficients s c)
  let E (y : ℝ) := (deriv g y - p y) ^ 2
  let A (y : ℝ) := (f y - deriv g y) ^ 2
  let B (y : ℝ) := (f y - p y) ^ 2
  have hgMem : MemLp (deriv g) 2 μ[a,b] := continuous_memLp_Ioo (hg.continuous_deriv le_rfl)
  have hpMem : MemLp p 2 μ[a,b] :=
    continuous_memLp_Ioo (continuous_blasiusTransversePolynomial _)
  have hE : Integrable E μ[a,b] := (hgMem.sub hpMem).integrable_sq
  have hA : Integrable A μ[a,b] := (hmemν.sub hgMem).integrable_sq
  have hB : Integrable B μ[a,b] := (hmemν.sub hpMem).integrable_sq
  have hmono : (∫ y, E y ∂μ[a,b]) ≤ (∫ y, 2 * A y + 2 * B y ∂μ[a,b]) := by
    apply integral_mono hE ((hA.const_mul 2).add (hB.const_mul 2))
    intro y
    change (deriv g y - p y) ^ 2 ≤ 2 * (f y - deriv g y) ^ 2 + 2 * (f y - p y) ^ 2
    nlinarith [sq_nonneg (2 * f y - deriv g y - p y)]
  rw [integral_add (hA.const_mul 2) (hB.const_mul 2), integral_const_mul,
    integral_const_mul] at hmono
  have hlow := hCpoly (scaledTransverseCoefficients s c)
  change C ≤ ∫ y, E y ∂μ[a,b] at hlow
  change (∫ y, A y ∂μ[a,b]) < C / 4 at hsmallν
  have hBbound : C / 4 ≤ ∫ y, B y ∂μ[a,b] := by linarith [hlow.trans hmono]
  change C / 4 / s ≤ ∫ y in Ioo (s * a) (s * b), (d ν y - blasiusTransversePolynomial c y) ^ 2
  rw [scaled_transverse_error_integral hs (a := a) (b := b) (d ν) c, div_eq_mul_inv,
    mul_comm (C / 4)]
  exact mul_le_mul_of_nonneg_left hBbound (inv_nonneg.mpr hs.le)

/-- The rescaled $L^2$ convergence assumption forces divergence of the
physical transverse error for every viscosity-dependent choice of the
fixed-degree trial coefficients. -/
theorem blasius_transverse_error_tendsto_atTop_of_rescaledL2
    {a b x : ℝ} {k : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hx : 0 < x)
    (hnot : ∀ c : Fin (k + 1) → ℝ, ¬ EqOn (deriv g) (blasiusTransversePolynomial c) (Ioo a b))
    (d : ℝ → ℝ → ℝ)
    (hmem : ∀ᶠ ν : ℝ in 𝓝[>] 0,
      MemLp (fun y => blasiusLayerScale ν x * d ν (blasiusLayerScale ν x * y)) 2 μ[a,b])
    (hconv : Tendsto (fun ν : ℝ =>
      ∫ y in Ioo a b, (blasiusLayerScale ν x * d ν (blasiusLayerScale ν x * y) - deriv g y) ^ 2)
      (𝓝[>] 0) (𝓝 0))
    (c : ℝ → Fin (k + 1) → ℝ) :
    Tendsto (fun ν : ℝ =>
      let s := blasiusLayerScale ν x
      ∫ y in Ioo (s * a) (s * b), (d ν y - blasiusTransversePolynomial (c ν) y) ^ 2)
      (𝓝[>] 0) atTop := by
  obtain ⟨C, hC, hlow⟩ :=
    blasius_transverse_error_eventually_lower_of_rescaledL2 hg hx hnot d hmem hconv
  have hcoef : 0 < C * x ^ (-(1 / 2) : ℝ) := mul_pos hC (Real.rpow_pos_of_pos hx _)
  have hT := Tendsto.atTop_mul_const hcoef
    (tendsto_rpow_neg_nhdsGT_zero (show (-(1 / 2) : ℝ) < 0 by norm_num))
  refine tendsto_atTop_mono' _ ?_ hT
  filter_upwards [self_mem_nhdsWithin, hlow] with ν hν hlowν
  change 0 < ν at hν
  have he : ν ^ (-(1 / 2) : ℝ) * (C * x ^ (-(1 / 2) : ℝ)) = C / blasiusLayerScale ν x := by
    rw [blasiusLayerScale, div_eq_mul_inv C, Real.sqrt_eq_rpow,
      ← Real.rpow_neg (mul_nonneg hν.le hx.le), Real.mul_rpow hν.le hx.le]
    ring
  exact he.le.trans (hlowν (c ν))

end

end ElmanSilvesterWathen.Chapter08
