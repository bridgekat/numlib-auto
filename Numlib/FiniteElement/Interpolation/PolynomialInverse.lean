/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Domain.Affine
import Numlib.Analysis.Sobolev.Inequality.DenyLions

/-!
# Sobolev inverse estimates for affine cells

The gradient seminorm is controlled by the volume norm on a fixed
finite-dimensional Sobolev subspace. In an affine transfer the two
Jacobian factors cancel and the inverse derivative controls the scaling.
-/

open MeasureTheory TopologicalSpace SobolevMultiIndex
open scoped ENNReal

namespace SobolevEuclidean

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "B" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin n) ℝ)

/-- The gradient seminorm on a fixed finite-dimensional Sobolev subspace is
controlled by its volume L² norm. -/
theorem exists_gradNorm_le_norm_fnL_of_finiteDimensional {Ω : Opens V}
    (S : Submodule ℝ (SobolevEuclidean n 1 2 Ω)) [FiniteDimensional ℝ S] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : S, gradNorm u.val ≤ C * ‖fnL ℝ B 1 2 Ω volume u.val‖ := by
  let J : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set V)) :=
    fnL ℝ B 1 2 Ω volume
  have hJ : Function.Injective J := fnL_injective
  let A := J.toLinearMap.comp S.subtype
  let e := LinearEquiv.ofInjective A (hJ.comp Subtype.val_injective)
  let T : LinearMap.range A →L[ℝ] S := e.symm.toLinearMap.toContinuousLinearMap
  refine ⟨‖T‖, norm_nonneg _, fun u => ?_⟩
  have hu : T (e u) = u := e.symm_apply_apply u
  have h := T.le_opNorm (e u)
  rw [hu] at h
  exact (gradNorm_le_norm u.val).trans h

/-- On a bounded open set, the restrictions of polynomials of fixed total
degree form a finite-dimensional subspace of H¹. -/
theorem exists_polynomialSubspace {Ω : Opens V} (hΩ : Bornology.IsBounded (Ω : Set V))
    (k : ℕ) :
    ∃ S : Submodule ℝ (SobolevEuclidean n 1 2 Ω), FiniteDimensional ℝ S ∧
      ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ k →
        ∃ u : S, fn u.val =ᵐ[volume.restrict (Ω : Set V)]
          fun x => MvPolynomial.eval (fun i => x i) p := by
  let I : MvPolynomial (Fin n) ℝ →ₗ[ℝ] SobolevEuclidean n 1 2 Ω :=
    { toFun := ofPolynomial (k := 1) (p := 2) hΩ
      map_add' := ofPolynomial_add (k := 1) (p := 2) hΩ
      map_smul' := ofPolynomial_smul (k := 1) (p := 2) hΩ }
  let S := (MvPolynomial.restrictTotalDegree (Fin n) ℝ k).map I
  refine ⟨S, inferInstance, fun p hp => ?_⟩
  refine ⟨⟨I p, ?_⟩, fn_ofPolynomial (k := 1) (p := 2) hΩ p⟩
  exact Submodule.mem_map.mpr ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp, rfl⟩

end SobolevEuclidean

open MeasureTheory TopologicalSpace
open scoped ENNReal

/-- In an affine change of variables, the two volume factors cancel when a
reference gradient estimate is divided by the volume L² norm. -/
theorem sobolevSeminorm_one_le_of_affine_reference {n : ℕ}
    {Khat K : Opens (EuclideanSpace ℝ (Fin n))}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n))
    (hK : (fun x => T x + c) '' (Khat : Set (EuclideanSpace ℝ (Fin n))) = K)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemSobolev u 1 2 K volume)
    {C : ℝ} (hC : 0 ≤ C)
    (href : sobolevSeminorm (fun x => u (T x + c)) 1 2 Khat volume ≤
      ENNReal.ofReal C * sobolevSeminorm (fun x => u (T x + c)) 0 2 Khat volume) :
    sobolevSeminorm u 1 2 K volume ≤
      ENNReal.ofReal (C * ‖(T.symm : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n))‖) * sobolevSeminorm u 0 2 K volume := by
  let d := |LinearMap.det T.toLinearEquiv.toLinearMap|
  let M := ‖(T.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖
  let v := fun x => u (T x + c)
  have hd : 0 < d := abs_pos.mpr (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  have hM : 0 ≤ M := norm_nonneg _
  have hgrad : sobolevSeminorm u 1 2 K volume ≤
      ENNReal.ofReal (M * Real.sqrt d) * sobolevSeminorm v 1 2 Khat volume := by
    simpa only [pow_one, ← Real.sqrt_eq_rpow] using
      (sobolevSeminorm_le_comp_affine_of_image T c hK hu)
  have hvol : sobolevSeminorm v 0 2 Khat volume ≤
      ENNReal.ofReal (Real.sqrt d)⁻¹ * sobolevSeminorm u 0 2 K volume := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hd.le]
    simpa only [pow_zero, one_mul] using
      (sobolevSeminorm_comp_affine_le_of_image T c hK (hu.mono_order (by decide : (0 : ℕ∞) ≤ 1)))
  calc
    _ ≤ ENNReal.ofReal (M * Real.sqrt d) * sobolevSeminorm v 1 2 Khat volume := hgrad
    _ ≤ ENNReal.ofReal (M * Real.sqrt d) *
        (ENNReal.ofReal C * sobolevSeminorm v 0 2 Khat volume) :=
      mul_le_mul_of_nonneg_left href (zero_le)
    _ ≤ ENNReal.ofReal (M * Real.sqrt d) *
        (ENNReal.ofReal C * (ENNReal.ofReal (Real.sqrt d)⁻¹ * sobolevSeminorm u 0 2 K volume)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol (zero_le)) (zero_le)
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp [(Real.sqrt_pos_of_pos hd).ne']
      ring
