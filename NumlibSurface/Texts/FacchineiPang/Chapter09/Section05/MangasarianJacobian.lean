/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section05.Mangasarian
import Numlib.LinearAlgebra.Matrix.PrincipalSchur

/-!
# Nonsingularity of the Mangasarian Jacobian

Source: [facchinei2003finite], Volume II, Exercise 9.5.1(b).
-/

open Complementarity Matrix Topology

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem fderiv_mangasarian_row {ζ : ℝ → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (h0 : deriv ζ 0 = 0) {F : E → E} (hF : ContDiff ℝ 1 F)
    {x : E} {i : Fin n} (hi : (0 < x i ∧ F x i = 0) ∨ (x i = 0 ∧ 0 < F x i))
    (w : E) :
    fderiv ℝ (euclideanResidual (mangasarian ζ) F) x w i =
      if 0 < x i then -deriv ζ (x i) * fderiv ℝ F x w i else -deriv ζ (F x i) * w i := by
  let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
  let D := fderiv ℝ F x
  have hD := (hF.differentiable one_ne_zero x).hasFDerivAt
  have hX : HasFDerivAt (fun y : E ↦ y i) P x := P.hasFDerivAt
  have hY : HasFDerivAt (fun y : E ↦ F y i) (P.comp D) x := P.hasFDerivAt.comp x hD
  have hgen (r : ℝ) : HasDerivAt ζ (deriv ζ r) r :=
    (hζ.differentiable one_ne_zero r).hasDerivAt
  have hζX := (hgen (x i)).comp_hasFDerivAt x hX
  have hζY := (hgen (F x i)).comp_hasFDerivAt x hY
  let H := fderiv ℝ (euclideanResidual (mangasarian ζ) F) x
  have hrow : HasFDerivAt (fun y ↦ mangasarian ζ (y i, F y i)) (P.comp H) x :=
    P.hasFDerivAt.comp x (((exercise_9_5_1_a hζ h0 hF).differentiable one_ne_zero x).hasFDerivAt)
  rcases hi with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hζabs := (hgen (x i - F x i)).comp_hasFDerivAt x (hX.sub hY)
    have h := (hζabs.sub hζY).sub hζX
    have hn : ∀ᶠ y in 𝓝 x, F y i < y i := (hY.continuousAt.eventually_lt hX.continuousAt)
      (by simpa only [hy] using hx)
    have he := h.congr_of_eventuallyEq (f₁ := fun y ↦ mangasarian ζ (y i, F y i)) (by
      filter_upwards [hn] with y hny
      simp only [mangasarian, abs_of_pos (sub_pos.mpr hny), Function.comp_apply, Pi.sub_apply])
    have hw := congrArg (fun L : E →L[ℝ] ℝ ↦ L w) (hrow.unique he)
    rw [ite_eq_left hx]
    change _ = -deriv ζ (x i) * D w i
    have hw' : H w i = deriv ζ (x i) * (w i - D w i) - deriv ζ (x i) * w i := by
      simpa [P, H, D, hy, h0] using hw
    rw [hw']
    ring
  · have hζabs := (hgen (F x i - x i)).comp_hasFDerivAt x (hY.sub hX)
    have h := (hζabs.sub hζY).sub hζX
    have hn : ∀ᶠ y in 𝓝 x, y i < F y i := (hX.continuousAt.eventually_lt hY.continuousAt)
      (by simpa only [hx] using hy)
    have he := h.congr_of_eventuallyEq (f₁ := fun y ↦ mangasarian ζ (y i, F y i)) (by
      filter_upwards [hn] with y hny
      simp only [mangasarian, abs_sub_comm (y i) (F y i), abs_of_pos (sub_pos.mpr hny),
        Function.comp_apply, Pi.sub_apply])
    have hw := congrArg (fun L : E →L[ℝ] ℝ ↦ L w) (hrow.unique he)
    rw [ite_eq_right (by simp [hx])]
    have hw' : H w i = deriv ζ (F x i) * (D w i - w i) - deriv ζ (F x i) * D w i := by
      simpa [P, H, D, hx, h0] using hw
    rw [hw']
    ring

/-- Exercise 9.5.1(b). The Mangasarian Jacobian is nonsingular at a
nondegenerate solution when the field Jacobian has nonsingular principal
submatrices. The proof only requires the principal block on the positive
primal coordinates. -/
theorem exercise_9_5_1_b {ζ : ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (h0 : deriv ζ 0 = 0)
    (hpos : ∀ t > 0, 0 < deriv ζ t) {F : E → E} (hF : ContDiff ℝ 1 F) {x : E}
    (hx : ∀ i, (0 < x i ∧ F x i = 0) ∨ (x i = 0 ∧ 0 < F x i))
    (hM : ∀ s : Finset (Fin n),
      IsUnit ((Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap).submatrix
        Subtype.val Subtype.val : Matrix s s ℝ)) :
    IsUnit (fderiv ℝ (euclideanResidual (mangasarian ζ) F) x) := by
  let D := fderiv ℝ F x
  let H := fderiv ℝ (euclideanResidual (mangasarian ζ) F) x
  let M := Matrix.toEuclideanLin.symm D.toLinearMap
  let g := Finset.univ.filter (fun i ↦ 0 < x i)
  let a (i : Fin n) := if 0 < x i then 0 else deriv ζ (F x i)
  let b (i : Fin n) := if 0 < x i then deriv ζ (x i) else 0
  let N := Matrix.diagonal a + Matrix.diagonal b * M
  have hapos (i : Fin n) : 0 < a i ↔ i ∉ g := by
    rcases hx i with ⟨hi, _⟩ | ⟨hi, hj⟩
    · simp [a, g, hi]
    · simp [a, g, hi, hpos _ hj]
  have hbpos (i : Fin n) : 0 < b i ↔ i ∈ g := by
    by_cases hi : 0 < x i
    · simp [b, g, hi, hpos _ hi]
    · simp [b, g, hi]
  have ha (i : Fin n) : 0 ≤ a i := by
    by_cases hi : i ∈ g
    · have hxi : 0 < x i := (Finset.mem_filter.mp hi).2
      simp [a, hxi]
    · exact ((hapos i).mpr hi).le
  have hb (i : Fin n) : 0 ≤ b i := by
    by_cases hi : i ∈ g
    · exact ((hbpos i).mpr hi).le
    · have hn : ¬ 0 < x i := by simpa [g] using hi
      simp [b, hn]
  have hu : IsUnit N := by
    apply Matrix.isUnit_diagonal_add_diagonal_mul_of_principalSigns M a b g ha hb
    · intro s hs ht
      have he : s = g := Finset.Subset.antisymm
        (fun i hi ↦ (hbpos i).mp (hs i hi)) (fun i hi ↦ by
          by_contra hh
          exact (hapos i).mp (ht i hh) hi)
      subst s
      exact mul_self_nonneg _
    · refine ⟨g, fun i hi ↦ (hbpos i).mpr hi, fun i hi ↦ (hapos i).mpr hi, ?_⟩
      exact mul_self_pos.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hM g)))
  have he (w : E) : M *ᵥ WithLp.ofLp w = WithLp.ofLp (D w) :=
    congrArg WithLp.ofLp (LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply _) w)
  have hN : Matrix.toEuclideanLin N = (-H).toLinearMap := by
    ext w i
    change (N *ᵥ WithLp.ofLp w) i = -H w i
    rw [show N = Matrix.diagonal a + Matrix.diagonal b * M from rfl, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, he, show H w i = _ from fderiv_mangasarian_row hζ h0 hF (hx i) w]
    by_cases hi : 0 < x i <;> simp [a, b, hi, D, Matrix.mulVec_diagonal]
  have hAlg : Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis N =
      (-H).toLinearMap := hN
  have hEnd : IsUnit (-H).toLinearMap := hAlg ▸ hu.map
    (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).toRingEquiv
  exact (IsUnit.neg_iff H).mp (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr hEnd)

end FacchineiPang.Chapter09
