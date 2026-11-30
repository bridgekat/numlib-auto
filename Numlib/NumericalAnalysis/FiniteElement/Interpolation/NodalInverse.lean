/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Inequality.FirstOrderSeminorm
import Numlib.NumericalAnalysis.FiniteElement.Interpolation.PolynomialInverse
import Numlib.NumericalAnalysis.FiniteElement.Interpolation
import Numlib.NumericalAnalysis.FiniteElement.Interpolation.AffinePartitionInterpolation

/-!
# Inverse estimates for affine nodal spans
-/

open MeasureTheory Set TopologicalSpace SobolevMultiIndex
open scoped ContDiff ENNReal

namespace FiniteElement

noncomputable section

variable {d : ℕ} {I : Type*} [Fintype I]
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "B" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin d) ℝ)

/-- The reference gradient seminorm of a finite shape expansion is bounded
by its volume norm, with a constant common to all coefficient vectors. -/
theorem referenceNodalSpan_inverse {K : Opens V} (φ : I → V → ℝ)
    (hφ : ∀ i, MemSobolev (φ i) 1 2 K volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : I → ℝ,
      let g := fun x => ∑ i, a i * φ i x
      sobolevSeminorm g 1 2 K volume ≤ ENNReal.ofReal C * sobolevSeminorm g 0 2 K volume := by
  let μ := volume.restrict (K : Set V)
  choose z hz using fun i => ((hφ i).memSobolevMultiIndex
    (b := B)).exists_sobolevMultiIndex
  let L := Fintype.linearCombination ℝ z
  let S := LinearMap.range L
  obtain ⟨C, hC, hInv⟩ := SobolevEuclidean.exists_gradNorm_le_norm_fnL_of_finiteDimensional S
  refine ⟨C, hC, ?_⟩
  intro a g
  let u : S := ⟨L a, ⟨a, rfl⟩⟩
  have hRep : fn u.val =ᵐ[μ] g := by
    change (↑(fnL ℝ B 1 2 K volume (L a)) : V → ℝ) =ᵐ[μ] g
    rw [Fintype.linearCombination_apply]
    simp only [map_sum]
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have h (i : I) : (↑(fnL ℝ B 1 2 K volume (a i • z i)) : V → ℝ)
        =ᵐ[μ] a i • φ i :=
      (fn_smul (a i) (z i)).trans ((hz i).const_smul (a i))
    filter_upwards [ae_all_iff.2 h] with x hx
    simp only [Finset.sum_apply, g]
    exact Finset.sum_congr rfl fun i _ => hx i
  rw [← sobolevSeminorm_congr_ae (k := 1) hRep, ← sobolevSeminorm_congr_ae (k := 0) hRep]
  have hMem := memSobolev_fn u.val
  have hZero := hMem.mono_order (by decide : (0 : ℕ∞) ≤ 1)
  apply (ENNReal.toReal_le_toReal hMem.sobolevSeminorm_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZero.sobolevSeminorm_ne_top)).1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm,
    SobolevEuclidean.sobolevSeminorm_fn_zero_toReal_eq_norm]
  exact hInv u

/-- An affine shape span has the inverse estimate with the physical
inscribed diameter. The constant depends only on the reference span. -/
theorem affineNodalSpan_inverse {Kref : Opens V} (φ : I → V → ℝ)
    (hφ : ∀ i, ContDiff ℝ 1 (φ i))
    (hRef : Bornology.IsBounded (Kref : Set V))
    {z₀ : V} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball₀ : Metric.closedBall z₀ (r₀ / 2) ⊆ Kref) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : V ≃L[ℝ] V) (b : V) (K : Opens V),
      (fun x => T x + b) '' (Kref : Set V) = K →
      Bornology.IsBounded (K : Set V) →
      ∀ {z : V} {ρ : ℝ}, 0 < ρ → Metric.closedBall z (ρ / 2) ⊆ K →
      ∀ a : I → ℝ,
        let g := fun x => ∑ j, a j * φ j (T.symm (x - b))
        sobolevSeminorm g 1 2 K volume ≤
          ENNReal.ofReal (C / ρ) * sobolevSeminorm g 0 2 K volume := by
  obtain ⟨C, hC, hBounds⟩ := referenceNodalSpan_inverse φ
    (fun i => (hφ i).memSobolev_of_isBounded hRef 2)
  refine ⟨C * Metric.diam (Kref : Set V), mul_nonneg hC Metric.diam_nonneg, ?_⟩
  intro T b K himage hK z ρ hρ hball a g
  have hSmooth : ContDiff ℝ 1 g := by
    dsimp only [g]
    exact ContDiff.sum fun j _ => contDiff_const.mul
      ((hφ j).comp (T.symm.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hMem : MemSobolev g 1 2 K volume := hSmooth.memSobolev_of_isBounded hK 2
  have he : (fun x => g (T x + b)) = fun x => ∑ j, a j * φ j x := by
    funext x
    simp only [g, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  have hLocal := sobolevSeminorm_one_le_of_affine_reference T b himage hMem hC
    (by rw [he]; exact hBounds a)
  have hT := (opNorm_le_diam_div_of_image hr₀ hρ hRef hK hball₀ hball himage).2
  refine hLocal.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hT hC

end
end FiniteElement

namespace AffineCellPartition

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

universe u v

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- The squared gradient norm inherits a local inverse estimate on every cell. -/
theorem gradient_sq_le_of_cell_inverse {Ω : Opens V} {I S : Type*} [Finite I] [Finite S]
    (P : AffineCellPartition Ω I S) {g : V → ℝ} (hg : MemSobolev g 1 2 Ω volume)
    {A : ℝ} (hA : 0 ≤ A)
    (hlocal : ∀ i, sobolevSeminorm g 1 2 (P.cell i) volume ≤
      ENNReal.ofReal A * sobolevSeminorm g 0 2 (P.cell i) volume) :
    (sobolevSeminorm g 1 2 Ω volume).toReal ^ 2 ≤
      A ^ 2 * (sobolevSeminorm g 0 2 Ω volume).toReal ^ 2 := by
  let _ := Fintype.ofFinite I
  have hg₀ := hg.mono_order (by decide : (0 : ℕ∞) ≤ 1)
  rw [P.sobolevSeminorm_sq_eq_sum hg, P.sobolevSeminorm_sq_eq_sum hg₀, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (hg₀.mono_set (P.cell_le i)).sobolevSeminorm_ne_top) (hlocal i)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA] at h
  simpa only [mul_pow] using pow_le_pow_left₀ ENNReal.toReal_nonneg h 2

/-- An inverse estimate for a fixed reference nodal span holds uniformly
on a partition of affine cells that share an inscribed diameter fraction. -/
theorem gradient_sq_le_of_affine_nodalSpan {Kref : Opens V} {J : Type*} [Fintype J]
    (φ : J → V → ℝ) (hφ : ∀ j, ContDiff ℝ 1 (φ j))
    (hRef : Bornology.IsBounded (Kref : Set V))
    {z₀ : V} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball₀ : Metric.closedBall z₀ (r₀ / 2) ⊆ Kref)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens V} {I : Type u} {S : Type v}
      (P : AffineCellPartition Ω I S) [Finite I] [Finite S]
      (T : I → V ≃L[ℝ] V) (b : I → V),
      (∀ i, (fun x => T i x + b i) '' (Kref : Set V) = P.cell i) →
      ∀ {h : ℝ}, 0 < h →
        (∀ i, ∃ z : V, Metric.closedBall z (θ * h / 2) ⊆ P.cell i) →
        ∀ {g : V → ℝ}, MemSobolev g 1 2 Ω volume →
        (∀ i, ∃ a : J → ℝ, g =ᵐ[volume.restrict (P.cell i : Set V)]
          fun x => ∑ j, a j * φ j ((T i).symm (x - b i))) →
        (sobolevSeminorm g 1 2 Ω volume).toReal ^ 2 ≤
          (C / h) ^ 2 * (sobolevSeminorm g 0 2 Ω volume).toReal ^ 2 := by
  obtain ⟨C, hC, hi⟩ := FiniteElement.affineNodalSpan_inverse φ hφ hRef hr₀ hball₀
  refine ⟨C / θ, div_nonneg hC hθ.le, ?_⟩
  intro Ω I S P _ _ T b hImage h hh hball g hg hRep
  apply P.gradient_sq_le_of_cell_inverse hg (by positivity)
  intro i
  obtain ⟨z, hzi⟩ := hball i
  obtain ⟨a, ha⟩ := hRep i
  rw [sobolevSeminorm_congr_ae (k := 1) ha, sobolevSeminorm_congr_ae (k := 0) ha, div_div]
  exact hi (T i) (b i) (P.cell i) (hImage i)
    (P.bounded.subset (SetLike.coe_subset_coe.2 (P.cell_le i))) (mul_pos hθ hh) hzi a

end
end AffineCellPartition
