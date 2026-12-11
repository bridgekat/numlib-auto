/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.Polyhedral
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section05.Semistability

/-!
# Polyhedral multifunctions and affine VI semistability
-/

open ConvexAnalysis Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter05

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin m)

/-- The definition of a polyhedral multifunction in §5.5 of
[facchinei2003finite]. -/
abbrev polyhedralMultifunction (Φ : E → Set V) : Prop := IsPolyhedralMultifunction Φ

/-- **Proposition 5.5.7** of [facchinei2003finite]. The inverse multifunction
of the normal map of a nonempty polyhedron has a piecewise polyhedral graph. -/
theorem proposition_5_5_7 {K : Set E} (hK : Polyhedral K) (hne : K.Nonempty)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    polyhedralMultifunction
      (fun q => (variationalInequalityNormalMap K M.toEuclideanLin) ⁻¹' {q}) := by
  simpa only [zero_add] using
    hK.isPolyhedralMultifunction_normalMap_preimage_singleton M.toEuclideanLin 0 hne

/-- The inverse of a piecewise affine map is a polyhedral multifunction,
as observed before Theorem 5.5.8 of [facchinei2003finite]. -/
theorem polyhedralMultifunction_inverse_piecewiseAffine {f : E → V} (hf : IsPiecewiseAffine f) :
    polyhedralMultifunction (fun q => f ⁻¹' {q}) :=
  hf.isPolyhedralMultifunction_preimage_singleton

/-- **Theorem 5.5.8** of [facchinei2003finite]. A polyhedral multifunction is
pointwise upper Lipschitz continuous at every parameter. The witness form
also applies at empty fibers and at zero displacement. -/
theorem theorem_5_5_8 {Φ : E → Set V} (hΦ : polyhedralMultifunction Φ) (q : E) :
    ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ q', ‖q' - q‖ < ε → ∀ x ∈ Φ q',
      ∃ y ∈ Φ q, ‖x - y‖ ≤ c * ‖q' - q‖ := by
  simpa only [dist_eq_norm] using hΦ.exists_local_upper_bound q

/-- **Corollary 5.5.9** of [facchinei2003finite]. Every affine VI over a
polyhedron is semistable. -/
theorem corollary_5_5_9 {K : Set E} (hK : Polyhedral K)
    (q : E) (M : Matrix (Fin n) (Fin n) ℝ) :
    definition_5_5_1_semistable K (equation_1_1_6 q M) := by
  by_cases hne : K.Nonempty
  · exact hK.isVariationalInequalitySemistable_affine M.toEuclideanLin q hne
  · refine fun _ _ _ => ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ x _ hx => ?_⟩
    exact (hne ⟨x, (isVariationalInequalitySolution_zero_zero_iff.mp hx).1⟩).elim

end FacchineiPang.Chapter05
