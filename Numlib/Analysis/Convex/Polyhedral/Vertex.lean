import Numlib.Analysis.Convex.Function.Representation
import Numlib.Analysis.Convex.Polyhedral.ActiveFace

/-!
# Vertices of finite halfspace intersections

The active normals of a vertex span the space. If all constraint normals span
the space, an attained linear maximum is attained at a vertex.
-/

open Set
open scoped RealInnerProductSpace

namespace ConvexAnalysis

/-- At a vertex of a finite halfspace intersection, the normals of its tight
constraints span the ambient space. -/
theorem span_activeNormals_eq_top_of_mem_extremePoints
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] {a : ι → E} {b : ι → ℝ} {y : E}
    (hy : y ∈ ({z | ∀ i, ⟪z, a i⟫ ≤ b i} : Set E).extremePoints ℝ) :
    Submodule.span ℝ (a '' {j | ⟪y, a j⟫ = b j}) = ⊤ := by
  let I := {j | ⟪y, a j⟫ = b j}
  have hfy : IsFace {z | ∀ j, ⟪z, a j⟫ ≤ b j} {y} := isFace_singleton.mpr hy
  have hI : {y} = halfspaceFace a b I :=
    hfy.eq_halfspaceFace_of_mem_intrinsicInterior (by simp)
  have hmem : y ∈ halfspaceFace a b I := ⟨hy.1, fun j hj ↦ hj⟩
  have hspan := direction_affineSpan_halfspaceFace hmem
    (fun j hj ↦ lt_of_le_of_ne (hy.1 j) hj)
  rw [← hI, AffineSubspace.affineSpan_singleton, AffineSubspace.direction_singleton] at hspan
  exact Submodule.orthogonal_eq_bot_iff.mp hspan.symm

/-- If the halfspace normals span the ambient space and the maximum of a
linear functional is attained, some maximizer has spanning active normals. -/
theorem exists_maximizer_with_spanning_activeNormals
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] {a : ι → E} {b : ι → ℝ} (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (g : E →ₗ[ℝ] ℝ) {y : E} (hy : ∀ i, ⟪y, a i⟫ ≤ b i)
    (hmax : ∀ z, (∀ i, ⟪z, a i⟫ ≤ b i) → g z ≤ g y) :
    ∃ z, (∀ i, ⟪z, a i⟫ ≤ b i) ∧ g z = g y ∧
      Submodule.span ℝ (a '' {i | ⟪z, a i⟫ = b i}) = ⊤ := by
  let C : Set E := {z | ∀ i, ⟪z, a i⟫ ≤ b i}
  have hCeq : C = ⋂ i, {z | ⟪z, a i⟫ ≤ b i} := by ext z; simp [C]
  have hC : Convex ℝ C := by
    rw [hCeq]
    exact convex_iInter fun i ↦ convex_halfSpace_le ((innerₗ E).flip (a i)).isLinear (b i)
  have hclosed : IsClosed C := by
    rw [hCeq]
    exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const
  have hnoline : ContainsNoLine C := by
    intro w d hd
    have hnonzero : ∃ i, ⟪d, a i⟫ ≠ 0 := by
      by_contra! h
      have hle : Submodule.span ℝ (Set.range a) ≤ LinearMap.ker (innerₗ E d) :=
        Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
      rw [hspan] at hle
      have he : ⟪d, d⟫ = 0 := hle (Submodule.mem_top (x := d))
      exact hd (inner_self_eq_zero.mp he)
    obtain ⟨i, hi⟩ := hnonzero
    let t := (b i + 1 - ⟪w, a i⟫) / ⟪d, a i⟫
    refine ⟨t, fun h ↦ ?_⟩
    have hh := h i
    rw [inner_add_left, real_inner_smul_left, div_mul_cancel₀ _ hi] at hh
    linarith only [hh]
  let F := C ∩ {z | g z = g y}
  have hF : IsFace C F := hC.isFace_inter_setOf_eq hmax
  have hFnoline : ContainsNoLine F := fun w d hd ↦
    (hnoline w d hd).imp fun _ ht hf ↦ ht hf.1
  obtain ⟨z, hz⟩ := extremePoints_nonempty_of_containsNoLine hF.convex
    (hclosed.inter (isClosed_eq g.continuous_of_finiteDimensional continuous_const))
    hFnoline ⟨y, hy, rfl⟩
  have hz' : z ∈ C.extremePoints ℝ := isFace_singleton.mp (hF.trans (isFace_singleton.mpr hz))
  exact ⟨z, hz.1.1, hz.1.2, span_activeNormals_eq_top_of_mem_extremePoints hz'⟩

end ConvexAnalysis
