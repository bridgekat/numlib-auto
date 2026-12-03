/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.AsymmetricMetric
import Numlib.Analysis.Variational.Inequality.ProjectionIteration.CocoercivityCriteria

/-!
# Section 12.5.1. Cocoercivity of the transformed field
-/

open Set
open scoped InnerProductSpace Matrix

namespace FacchineiPang.Chapter12

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Set (EuclideanSpace ℝ ι)} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {D : Matrix ι ι ℝ}

/-- **Proposition 12.5.3(a)** of [facchinei2003finite]. The printed contraction
criterion alone yields a cocoercivity modulus exceeding one half. -/
theorem proposition_12_5_3_a (hD : (Matrix.hermitianPart D).PosDef) {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1)
    (h : let T := Matrix.asymmetricProjectionFactor D hD
      ∀ x ∈ T '' K, ∀ y ∈ T '' K, ‖linearChangeVIField T F x - linearChangeVIField T F y -
        (T.symm : EuclideanSpace ℝ ι →L[ℝ] _).adjoint
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) D (T.symm (x - y)))‖ ≤ q * ‖x - y‖) :
    let T := Matrix.asymmetricProjectionFactor D hD
    ∃ c > (1 / 2 : ℝ), IsCocoerciveOnWith (fun z ↦ linearChangeVIField T F z -
        normalizedSkewPart T (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) D) z) (T '' K) c := by
  dsimp only
  let T := Matrix.asymmetricProjectionFactor D hD
  let H := fun z ↦ linearChangeVIField T F z -
    normalizedSkewPart T (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) D) z
  apply exists_cocoerciveOnWith_of_contracting_id_sub ⟨hq.1.le, hq.2⟩
  intro x hx y hy
  change ‖(x - y) - (H x - H y)‖ ≤ _
  have he : (x - y) - (H x - H y) =
      -(linearChangeVIField T F x - linearChangeVIField T F y -
        (T.symm : EuclideanSpace ℝ ι →L[ℝ] _).adjoint
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) D (T.symm (x - y)))) := by
    simp only [H, normalizedSkewPart, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.id_apply, map_sub]
    abel
  rw [he, norm_neg]
  exact h x hx y hy

/-- The linear part of the transformed affine forward field in
Proposition 12.5.3(b). -/
noncomputable def asymmetricAffineForwardLinearPart
    (D E' : Matrix ι ι ℝ) (hD : (Matrix.hermitianPart D).PosDef) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  let T := Matrix.asymmetricProjectionFactor D hD
  let U : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := T.symm
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) +
    U.adjoint.comp ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) E').comp U)

/-- **Proposition 12.5.3(b)** of [facchinei2003finite]. For an affine field,
the symmetric transformed linear part with norm below two is sufficiently
cocoercive. The zero linear part also satisfies the conclusion. -/
theorem proposition_12_5_3_b (hD : (Matrix.hermitianPart D).PosDef)
    (E' : Matrix ι ι ℝ) (hE : E'.IsHermitian) (q : EuclideanSpace ℝ ι)
    (hM : ∀ x, 0 ≤ inner ℝ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (D + E') x) x)
    (hbound : ‖asymmetricAffineForwardLinearPart D E' hD‖ < 2) :
    let T := Matrix.asymmetricProjectionFactor D hD
    let F := fun x ↦ q + Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (D + E') x
    ∃ c > (1 / 2 : ℝ), IsCocoerciveOnWith (fun z ↦ linearChangeVIField T F z -
        normalizedSkewPart T (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) D) z) (T '' K) c := by
  dsimp only
  let T := Matrix.asymmetricProjectionFactor D hD
  let U : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := T.symm
  let A := asymmetricAffineForwardLinearPart D E' hD
  let L := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) E'
  let Q := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) D
  have hL : L.adjoint = L := by
    apply LinearMap.IsSymmetric.clm_adjoint_eq
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hE
  have hA : A.IsPositive := by
    apply (ContinuousLinearMap.isPositive_iff A).mpr
    constructor
    · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      change A.adjoint = A
      change (ContinuousLinearMap.id ℝ _ + U.adjoint.comp (L.comp U)).adjoint =
        ContinuousLinearMap.id ℝ _ + U.adjoint.comp (L.comp U)
      rw [map_add, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint, hL]
      rfl
    · intro z
      change 0 ≤ inner ℝ (z + U.adjoint (L (U z))) z
      rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      have hz := Matrix.asymmetricProjectionFactor_quadratic D hD (U z)
      change inner ℝ (Q (U z)) (U z) = ‖T (T.symm z)‖ ^ 2 at hz
      rw [T.apply_symm_apply] at hz
      rw [← hz, ← inner_add_left]
      simpa only [map_add, add_apply, Q, L] using hM (U z)
  have hfield (z : EuclideanSpace ℝ ι) :
      linearChangeVIField T (fun x ↦ q + Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (D + E') x) z -
        normalizedSkewPart T Q z = U.adjoint q + A z := by
    simp only [linearChangeVIField, normalizedSkewPart, asymmetricAffineForwardLinearPart,
      U, A, Q, map_add, add_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    abel
  obtain ⟨c, hc, hco⟩ :=
    exists_cocoerciveOnWith_affine_of_isPositive (K := T '' K) (U.adjoint q) hA hbound
  refine ⟨c, hc, ?_⟩
  intro x hx y hy
  let H (z : EuclideanSpace ℝ ι) := linearChangeVIField T
    (fun x ↦ q + Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (D + E') x) z -
    normalizedSkewPart T Q z
  change c * ‖H x - H y‖ ^ 2 ≤ inner ℝ (H x - H y) (x - y)
  rw [show H x = _ from hfield x, show H y = _ from hfield y]
  exact hco hx hy

end FacchineiPang.Chapter12
