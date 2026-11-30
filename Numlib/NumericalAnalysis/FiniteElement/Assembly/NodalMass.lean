/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.FiniteElement.Interpolation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Reference and affine finite element mass estimates
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace FiniteElement

open Approximation

noncomputable section

/-- The squared $L^2$ norm on a fixed reference finite element is uniformly
equivalent to the squared Euclidean norm of its nodal coefficients. -/
theorem referenceNodalMass_bounds {d : ℕ}
    {K : Opens (EuclideanSpace ℝ (Fin d))} {I : Type*} [Fintype I]
    (node : I → EuclideanSpace ℝ (Fin d)) (shape : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (hN : IsNodalBasis node shape) (hn : ∀ i, node i ∈ closure (K : Set _))
    (hφ : ∀ i, Continuous (shape i))
    (hm : ∀ i, MemLp (shape i) 2 (volume.restrict (K : Set _))) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ a : I → ℝ,
      c * (∑ i, a i ^ 2) ≤ (∫ x in (K : Set _), (∑ i, a i * shape i x) ^ 2) ∧
      (∫ x in (K : Set _), (∑ i, a i * shape i x) ^ 2) ≤ C * ∑ i, a i ^ 2 := by
  let V := EuclideanSpace ℝ (Fin d)
  let μ := volume.restrict (K : Set V)
  let φ (i : I) : Lp ℝ 2 μ := (hm i).toLp _
  let F := (Fintype.linearCombination ℝ φ).comp (WithLp.linearEquiv 2 ℝ (I → ℝ)).toLinearMap
  let rep (a : EuclideanSpace ℝ I) (x : V) := ∑ i, a i * shape i x
  have hrep (a : EuclideanSpace ℝ I) : (F a : V → ℝ) =ᵐ[μ] rep a := by
    change (Fintype.linearCombination ℝ φ a.ofLp : V → ℝ) =ᵐ[μ] _
    rw [Fintype.linearCombination_apply]
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have h (i : I) : (↑(a i • φ i) : V → ℝ) =ᵐ[μ] (a i) • shape i :=
      (Lp.coeFn_smul (a i) (φ i)).trans (((hm i).coeFn_toLp).const_smul (a i))
    filter_upwards [ae_all_iff.2 h] with y hy
    simp only [Finset.sum_apply, rep]
    exact Finset.sum_congr rfl fun i _ => hy i
  have hc (a : EuclideanSpace ℝ I) : Continuous (rep a) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (hφ i)
  have hval (a : EuclideanSpace ℝ I) (i : I) : rep a (node i) = a i := by
    simp only [rep, mul_comm]
    exact hN.sum_smul_apply_node (fun i => a i) i
  have hinj : Function.Injective F := by
    intro a b hab
    have he := (hrep a).symm.trans (hab ▸ hrep b)
    have h := (hc a).continuousOn.eqOn_closure_of_ae_eq K.isOpen (hc b).continuousOn he
    ext i
    rw [← hval a i, ← hval b i]
    exact h (hn i)
  obtain ⟨K₀, hK₀, hlow⟩ := F.injective_iff_antilipschitz.mp hinj
  let G := F.toContinuousLinearMap
  let c := ((K₀ : ℝ) ^ 2)⁻¹
  let C := ‖G‖ ^ 2
  have hK : 0 < (K₀ : ℝ) := by exact_mod_cast hK₀
  refine ⟨c, C, by positivity, by positivity, fun a => ?_⟩
  let x : EuclideanSpace ℝ I := WithLp.toLp 2 a
  have he : ‖x‖ ^ 2 = ∑ i, a i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_inner_eq_sum]
    simp only [x, pow_two]
  have hf : ‖F x‖ ^ 2 = ∫ y in (K : Set V), (∑ i, a i * shape i y) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [hrep x] with y hy
    rw [hy]
    simp only [rep, x, pow_two]
  rw [← he, ← hf]
  constructor
  · have hl : ‖x‖ ≤ (K₀ : ℝ) * ‖F x‖ := by
      simpa only [map_zero, dist_zero_right] using hlow.le_mul_dist x 0
    dsimp only [c]
    rw [← div_eq_inv_mul]
    refine (div_le_iff₀ (by positivity)).2 ?_
    simpa only [mul_pow, mul_comm] using pow_le_pow_left₀ (norm_nonneg _) hl 2
  · have hu : ‖F x‖ ≤ ‖G‖ * ‖x‖ := G.le_opNorm _
    simpa only [mul_pow, C] using pow_le_pow_left₀ (norm_nonneg _) hu 2

/-- Physical $L^2$ mass bounds transport from a fixed reference element.
The constants multiply the actual cell volume and depend only on the
reference element and its nodal family. -/
theorem affineNodalMass_bounds {d : ℕ}
    {Kref : Opens (EuclideanSpace ℝ (Fin d))} {I : Type*} [Fintype I]
    (node : I → EuclideanSpace ℝ (Fin d)) (shape : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (hN : IsNodalBasis node shape)
    (hn : ∀ i, node i ∈ closure (Kref : Set (EuclideanSpace ℝ (Fin d))))
    (hφ : ∀ i, Continuous (shape i))
    (hm : ∀ i, MemLp (shape i) 2 (volume.restrict (Kref : Set (EuclideanSpace ℝ (Fin d)))))
    (hvol : 0 < (volume (Kref : Set (EuclideanSpace ℝ (Fin d)))).toReal) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ (T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
        (b : EuclideanSpace ℝ (Fin d)) (K : Opens (EuclideanSpace ℝ (Fin d))),
        (fun x => T x + b) '' (Kref : Set (EuclideanSpace ℝ (Fin d))) = K → ∀ a : I → ℝ,
        c * (volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * (∑ i, a i ^ 2) ≤
          (∫ x in (K : Set (EuclideanSpace ℝ (Fin d))), (∑ i, a i * shape i (T.symm (x - b))) ^ 2) ∧
        (∫ x in (K : Set (EuclideanSpace ℝ (Fin d))),
          (∑ i, a i * shape i (T.symm (x - b))) ^ 2) ≤
          C * (volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * ∑ i, a i ^ 2 := by
  obtain ⟨c, C, hc, hC, hbounds⟩ := referenceNodalMass_bounds node shape hN hn hφ hm
  let V := EuclideanSpace ℝ (Fin d)
  let v₀ := (volume (Kref : Set V)).toReal
  refine ⟨c / v₀, C / v₀, div_pos hc hvol, div_nonneg hC hvol.le, ?_⟩
  intro T b K hK a
  let J := (ENNReal.ofReal |(LinearMap.det (T.symm : V →ₗ[ℝ] V))⁻¹|).toReal
  have hJ : 0 ≤ J := ENNReal.toReal_nonneg
  have heq : (fun x => T.symm x + -T.symm b) ⁻¹' (Kref : Set V) = (K : Set V) :=
    (affine_image_eq_affine_symm_preimage T b _).symm.trans hK
  let f (x : V) : ℝ := (∑ i, a i * shape i x) ^ 2
  have hL (g : V → ℝ) :
      (∫ x in (K : Set V), g (T.symm (x - b))) = J * ∫ x in (Kref : Set V), g x := by
    have h := setIntegral_comp_affine (μ := volume) T.symm (-T.symm b) g (Kref : Set V)
    rw [heq] at h
    simpa only [J, sub_eq_add_neg, map_add, map_neg, smul_eq_mul] using h
  have hV : (volume (K : Set V)).toReal = J * v₀ := by
    have h := hL (fun _ => (1 : ℝ))
    simpa only [setIntegral_const, Measure.real_def, smul_eq_mul, mul_one, v₀] using h
  have hf : (∫ x in (K : Set V), (∑ i, a i * shape i (T.symm (x - b))) ^ 2) =
      J * ∫ x in (Kref : Set V), f x := hL f
  rw [hf, hV]
  obtain ⟨hlo, hhi⟩ := hbounds a
  have h0 : v₀ ≠ 0 := hvol.ne'
  constructor
  · calc
      _ = J * (c * ∑ i, a i ^ 2) := by field_simp [h0]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hJ
  · calc
      _ ≤ J * (C * ∑ i, a i ^ 2) := mul_le_mul_of_nonneg_left hhi hJ
      _ = _ := by field_simp [h0]

end
end FiniteElement
