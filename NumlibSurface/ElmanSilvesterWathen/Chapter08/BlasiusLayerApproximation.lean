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
  let d (i : Fin (k + 1)) := s * c i * s ^ (i : ℕ)
  have hp (y : ℝ) :
      blasiusTransversePolynomial d y = s * blasiusTransversePolynomial c (s * y) := by
    simp only [blasiusTransversePolynomial, Finset.mul_sum, mul_pow]
    exact Finset.sum_congr rfl fun _ _ => by dsimp only [d]; ring
  let E (y : ℝ) := (deriv (blasiusSimilarityHorizontal g ν x) y -
    blasiusTransversePolynomial c y) ^ 2
  have hscale (y : ℝ) : E (s • y) =
      s⁻¹ ^ 2 * (deriv g y - blasiusTransversePolynomial d y) ^ 2 := by
    have hd := iteratedDeriv_blasiusSimilarityHorizontal hg ν x (s * y)
    rw [iteratedDeriv_one, iteratedDeriv_one, pow_one] at hd
    change deriv (blasiusSimilarityHorizontal g ν x) (s * y) =
      s⁻¹ * deriv g (s⁻¹ * (s * y)) at hd
    rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at hd
    change (deriv (blasiusSimilarityHorizontal g ν x) (s * y) -
      blasiusTransversePolynomial c (s * y)) ^ 2 = _
    rw [hd, hp, ← mul_pow, mul_sub, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hsubst := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ) E (Ioo a b) hs
  rw [LinearOrderedField.smul_Ioo hs, Module.finrank_self, pow_one, smul_eq_mul] at hsubst
  simp only [hscale, integral_const_mul] at hsubst
  have he : (∫ y in Ioo (s * a) (s * b), E y) =
      s⁻¹ * (∫ y in Ioo a b, (deriv g y - blasiusTransversePolynomial d y) ^ 2) := by
    apply (mul_right_inj' (inv_ne_zero hs.ne')).mp
    simpa only [pow_two, mul_assoc] using hsubst.symm
  change C / s ≤ ∫ y in Ioo (s * a) (s * b), E y
  rw [he, div_eq_mul_inv, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hlow d) (inv_nonneg.mpr hs.le)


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

end

end ElmanSilvesterWathen.Chapter08
