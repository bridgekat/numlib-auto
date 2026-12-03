/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.Polyhedral
import Numlib.Analysis.Convex.Polyhedral.Multifunction

/-!
# Polyhedral inverse graphs of piecewise affine maps
-/

open ConvexAnalysis Set

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The inverse of a piecewise affine map is a polyhedral multifunction. -/
theorem IsPiecewiseAffine.isPolyhedralMultifunction_preimage_singleton
    {f : E → F} (hf : IsPiecewiseAffine f) :
    IsPolyhedralMultifunction (fun q => f ⁻¹' {q}) := by
  obtain ⟨P, S, hP, hpiece⟩ := (isPiecewiseAffine_iff_exists_polyhedralSubdivision hf.1).mp hf
  have hA (C : P) : ∃ g : E →ᴬ[ℝ] F, EqOn f g C.1 := by
    obtain ⟨g, _, hg⟩ := hpiece C C.2
    exact ⟨g, hg⟩
  choose g hg using hA
  let W (C : P) := {p : F × E | p.2 ∈ C.1 ∧ g C p.2 = p.1}
  have hW (C : P) : Polyhedral (W C) := by
    let L := LinearMap.fst ℝ F E - (g C).toAffineMap.linear.comp (LinearMap.snd ℝ F E)
    let b := -g C 0
    have he : W C = ((LinearMap.snd ℝ F E) ⁻¹' C.1) ∩ (fun p => L p + b) ⁻¹' ({0} : Set F) := by
      ext p
      have hL : L p + b = p.1 - g C p.2 := by
        simp only [L, b, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.fst_apply, LinearMap.snd_apply]
        have hdecomp : (g C).toAffineMap.linear p.2 + g C 0 = g C p.2 := by
          exact (congrFun (g C).decomp p.2).symm
        rw [← hdecomp]
        abel
      change p.2 ∈ C.1 ∧ g C p.2 = p.1 ↔ p.2 ∈ C.1 ∧ L p + b = 0
      rw [hL, sub_eq_zero, eq_comm (a := p.1)]
    rw [he]
    exact ((hP.2.1 C C.2).1.comap _).inter ((polyhedral_singleton (0 : F)).comap_affine L b)
  have he : {p : F × E | p.2 ∈ f ⁻¹' {p.1}} = ⋃ C : P, W C := by
    ext p
    change f p.2 = p.1 ↔ p ∈ ⋃ C : P, W C
    rw [mem_iUnion]
    constructor
    · intro hp
      obtain ⟨C, hC, hpC⟩ := hP.1 p.2
      exact ⟨⟨C, hC⟩, hpC, (hg ⟨C, hC⟩ hpC).symm.trans hp⟩
    · rintro ⟨C, hpC, he⟩
      exact (hg C hpC).trans he
  rw [IsPolyhedralMultifunction, he]
  exact piecewisePolyhedral_iUnion hW
