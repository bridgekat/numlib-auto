/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Duality.Pairing
import Numlib.Analysis.Convex.Polyhedral.NormalCone
import Numlib.Analysis.Convex.Polyhedral.Tangent
import Numlib.Analysis.Convex.Set.Face

/-!
# Faces of finite halfspace intersections

A feasible point defines an active set of constraints and belongs to the relative interior
of the corresponding face. A relative interior point is strict on every constraint outside
that active set.
-/

open Set Filter
open scoped Topology RealInnerProductSpace

namespace ConvexAnalysis

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a : ι → E} {b : ι → ℝ} {I : Set ι}

/-- The **halfspace face** for a set $I$ of constraints contains precisely the feasible
points at which every constraint indexed by $I$ is tight. -/
def halfspaceFace (a : ι → E) (b : ι → ℝ) (I : Set ι) : Set E :=
  {x | (∀ i, inner ℝ x (a i) ≤ b i) ∧ ∀ i ∈ I, inner ℝ x (a i) = b i}

private theorem halfspaces_convex (a : ι → E) (b : ι → ℝ) :
    Convex ℝ {x | ∀ i, inner ℝ x (a i) ≤ b i} := by
  rw [show {x : E | ∀ i, inner ℝ x (a i) ≤ b i} =
      ⋂ i, {x : E | inner ℝ x (a i) ≤ b i} by ext x; simp]
  exact convex_iInter fun i ↦ convex_halfSpace_le ((innerₗ E).flip (a i)).isLinear (b i)

/-- The points in a halfspace intersection where specified inequalities are tight form a
face of that intersection. -/
theorem isFace_halfspaceFace (a : ι → E) (b : ι → ℝ) (I : Set ι) :
    IsFace {x | ∀ i, inner ℝ x (a i) ≤ b i} (halfspaceFace a b I) := by
  let K : Set E := {x | ∀ i, inner ℝ x (a i) ≤ b i}
  have hc := halfspaces_convex a b
  let F (i : ι) := K ∩ {x | innerₗ E x (a i) = b i}
  have hF (i : ι) : IsFace K (F i) :=
    hc.isFace_inter_setOf_eq (g := (innerₗ E).flip (a i)) (fun _ hy ↦ hy i)
  let S := insert K (F '' I)
  have hS : IsFace K (⋂₀ S) := isFace_sInter ⟨K, mem_insert _ _⟩ (by
    rintro C (rfl | ⟨i, _, rfl⟩)
    · exact hc.isFace_self
    · exact hF i)
  have he : ⋂₀ S = halfspaceFace a b I := by
    ext x
    constructor
    · intro hx
      have hx' := mem_sInter.1 hx
      exact ⟨hx' K (mem_insert _ _), fun i hi ↦ (hx' (F i) (mem_insert_of_mem _
        (mem_image_of_mem F hi))).2⟩
    · intro hx
      refine mem_sInter.2 ?_
      rintro C (rfl | ⟨i, hi, rfl⟩)
      · exact hx.1
      · exact ⟨hx.1, hx.2 i hi⟩
  exact he ▸ hS

private theorem eventually_inactive_constraints_le [Finite ι] {p : E}
    (hstrict : ∀ i ∉ I, inner ℝ p (a i) < b i) :
    ∀ᶠ y in 𝓝 p, ∀ i ∉ I, inner ℝ y (a i) ≤ b i := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ I
    · exact Eventually.of_forall fun _ h ↦ (h hi).elim
    · have hc : ContinuousAt (fun y : E ↦ inner ℝ y (a i)) p := by fun_prop
      filter_upwards [hc.eventually_lt continuousAt_const (hstrict i hi)] with y hy _
      exact hy.le

private theorem inner_eq_of_mem_affineSpan_halfspaceFace {y : E}
    (hy : y ∈ affineSpan ℝ (halfspaceFace a b I)) {i : ι} (hi : i ∈ I) :
    inner ℝ y (a i) = b i := by
  refine affineSpan_induction (p := fun z ↦ inner ℝ z (a i) = b i) hy
    (fun z hz ↦ hz.2 i hi) ?_
  intro c u v w hu hv hw
  change inner ℝ (c • (u - v) + w) (a i) = b i
  rw [inner_add_left, real_inner_smul_left, inner_sub_left, hu, hv, hw, sub_self,
    mul_zero, zero_add]

/-- At a relative interior point of a halfspace face, every inequality outside the specified
set is strict whenever some point of the face satisfies all these inequalities strictly. -/
theorem intrinsicInterior_halfspaceFace [Finite ι] {p : E} (hp : p ∈ halfspaceFace a b I)
    (hstrict : ∀ i ∉ I, inner ℝ p (a i) < b i) :
    intrinsicInterior ℝ (halfspaceFace a b I) =
      {x ∈ halfspaceFace a b I | ∀ i ∉ I, inner ℝ x (a i) < b i} := by
  ext x
  constructor
  · intro hx
    have hxF := intrinsicInterior_subset hx
    refine ⟨hxF, fun i hi ↦ lt_of_le_of_ne (hxF.1 i) fun hx' ↦ ?_⟩
    have hp' := eq_of_isMaxOn_of_mem_relint (φ := (innerₗ E).flip (a i)) hx
      (fun _ hy ↦ (hy.1 i).trans_eq hx'.symm) p hp
    exact (hstrict i hi).ne (hp'.trans hx')
  · rintro ⟨hx, hxlt⟩
    have hxa := subset_affineSpan ℝ _ hx
    have hn := eventually_inactive_constraints_le hxlt
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hn
    refine mem_intrinsicInterior_iff.2 ⟨hxa, ε, hε, fun y hya hy ↦ ?_⟩
    have he (i : ι) (hi : i ∈ I) := inner_eq_of_mem_affineSpan_halfspaceFace hya hi
    refine ⟨fun i ↦ ?_, he⟩
    by_cases hi : i ∈ I
    · exact (he i hi).le
    · exact hball hy i hi

/-- A feasible point belongs to the relative interior of the face defined by its active
constraints. -/
theorem mem_intrinsicInterior_halfspaceFace_active [Finite ι] {p : E}
    (hp : ∀ i, inner ℝ p (a i) ≤ b i) :
    p ∈ intrinsicInterior ℝ (halfspaceFace a b {i | inner ℝ p (a i) = b i}) := by
  have hpF : p ∈ halfspaceFace a b {i | inner ℝ p (a i) = b i} := ⟨hp, fun _ hi ↦ hi⟩
  have hlt (i : ι) (hi : i ∉ {i | inner ℝ p (a i) = b i}) : inner ℝ p (a i) < b i :=
    lt_of_le_of_ne (hp i) hi
  rw [intrinsicInterior_halfspaceFace hpF hlt]
  exact ⟨hpF, hlt⟩

/-- Every nonempty face of a finite halfspace intersection is the halfspace face associated
with the active constraints at any point of its relative interior. -/
theorem IsFace.eq_halfspaceFace_of_mem_intrinsicInterior [Finite ι] {F : Set E} {p : E}
    (hF : IsFace {x | ∀ i, inner ℝ x (a i) ≤ b i} F)
    (hp : p ∈ intrinsicInterior ℝ F) :
    F = halfspaceFace a b {i | inner ℝ p (a i) = b i} :=
  hF.eq_of_relint_inter_nonempty (isFace_halfspaceFace a b _)
    ⟨p, hp, mem_intrinsicInterior_halfspaceFace_active (hF.subset (intrinsicInterior_subset hp))⟩

/-- The affine hull of a halfspace face with a strict witness is exactly the affine space
obtained by keeping its active constraints as equalities. -/
theorem affineSpan_halfspaceFace [Finite ι] {p : E} (hp : p ∈ halfspaceFace a b I)
    (hstrict : ∀ i ∉ I, inner ℝ p (a i) < b i) :
    (affineSpan ℝ (halfspaceFace a b I) : Set E) =
      {y | ∀ i ∈ I, inner ℝ y (a i) = b i} := by
  ext y
  refine ⟨fun hy i hi ↦ inner_eq_of_mem_affineSpan_halfspaceFace hy hi, fun hy ↦ ?_⟩
  let q (t : ℝ) := p + t • (y - p)
  have hq : ContinuousAt q 0 := by fun_prop
  have hq₀ : q 0 = p := by simp [q]
  have h₀ := eventually_inactive_constraints_le hstrict
  have hq₁ : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∉ I, inner ℝ (q t) (a i) ≤ b i :=
    hq.tendsto.eventually (hq₀.symm ▸ h₀)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hq₁
  let t := ε / 2
  have ht : 0 < t := half_pos hε
  have htε : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact half_lt_self hε
  have he (i : ι) (hi : i ∈ I) : inner ℝ (q t) (a i) = b i := by
    change inner ℝ (p + t • (y - p)) (a i) = b i
    rw [inner_add_left, real_inner_smul_left, inner_sub_left, hp.2 i hi,
      show inner ℝ y (a i) = b i from hy i hi, sub_self, mul_zero, add_zero]
  have hqF : q t ∈ halfspaceFace a b I := by
    refine ⟨fun i ↦ ?_, he⟩
    by_cases hi : i ∈ I
    · exact (he i hi).le
    · exact hball htε i hi
  have ha := subset_affineSpan ℝ _ hp
  have hb := subset_affineSpan ℝ _ hqF
  have hc := (affineSpan ℝ (halfspaceFace a b I)).smul_vsub_vadd_mem t⁻¹ hb ha ha
  change t⁻¹ • (q t - p) + p ∈ affineSpan ℝ (halfspaceFace a b I) at hc
  rwa [show q t - p = t • (y - p) from add_sub_cancel_left p _, smul_smul,
    inv_mul_cancel₀ ht.ne', one_smul, sub_add_cancel] at hc

/-- The directions of the affine hull are the orthogonal complement of the span of the
active constraint normals. -/
theorem direction_affineSpan_halfspaceFace [Finite ι] {p : E}
    (hp : p ∈ halfspaceFace a b I) (hstrict : ∀ i ∉ I, inner ℝ p (a i) < b i) :
    (affineSpan ℝ (halfspaceFace a b I)).direction = (Submodule.span ℝ (a '' I))ᗮ := by
  let A := affineSpan ℝ (halfspaceFace a b I)
  have hpA : p ∈ A := subset_affineSpan ℝ _ hp
  ext d
  rw [← AffineSubspace.vadd_mem_iff_mem_direction d hpA]
  change d + p ∈ (A : Set E) ↔ d ∈ (Submodule.span ℝ (a '' I))ᗮ
  rw [show (A : Set E) = _ from affineSpan_halfspaceFace hp hstrict, Submodule.mem_orthogonal']
  have he : (∀ i ∈ I, inner ℝ (d + p) (a i) = b i) ↔ ∀ i ∈ I, inner ℝ d (a i) = 0 := by
    refine forall₂_congr fun i hi ↦ ?_
    rw [inner_add_left, hp.2 i hi, add_eq_right]
  refine he.trans ⟨fun h y hy ↦ ?_, fun h i hi ↦ h _ (Submodule.subset_span ⟨i, hi, rfl⟩)⟩
  change (innerₗ E d) y = 0
  have hspan : Submodule.span ℝ (a '' I) ≤ LinearMap.ker (innerₗ E d) :=
    Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact h i hi)
  exact LinearMap.mem_ker.1 (hspan hy)

/-- The normal cone at a point of the relative interior of a halfspace face is generated
by the normals of the active inequalities. -/
theorem normalCone_halfspaceFace_eq_hull [Finite ι] [FiniteDimensional ℝ E] {p : E}
    (hp : p ∈ halfspaceFace a b I) (hstrict : ∀ i ∉ I, inner ℝ p (a i) < b i) :
    normalCone (innerₗ E) {y | ∀ i, inner ℝ y (a i) ≤ b i} p =
      (PointedCone.hull ℝ (a '' I) : Set E) := by
  classical
  let := FiniteDimensional.completeSpace ℝ E
  let := Fintype.ofFinite ι
  have : IsCompatiblePairing (innerₗ E).flip := by rw [flip_innerₗ]; infer_instance
  let N := PointedCone.hull ℝ (a '' I)
  ext v
  constructor
  · intro hv
    obtain ⟨l, hl, he, hc⟩ := (mem_normalCone_halfspaces_iff (B := innerₗ E) hp.1).1 hv
    rw [← he]
    refine N.sum_mem fun i _ ↦ ?_
    by_cases hi : i ∈ I
    · exact N.smul_mem (hl i) (PointedCone.subset_hull ⟨i, hi, rfl⟩)
    · have hs : b i - innerₗ E p (a i) ≠ 0 := sub_ne_zero.mpr (hstrict i hi).ne'
      have hz := (mul_eq_zero.mp (hc i)).resolve_right hs
      rw [hz, zero_smul]
      exact N.zero_mem
  · intro hv
    obtain ⟨c, hc, hc₀, rfl⟩ := PointedCone.mem_hull_set.1 hv
    refine mem_normalCone.2 fun q hq ↦ ?_
    change inner ℝ (q - p) (c.sum fun u r ↦ r • u) ≤ 0
    rw [Finsupp.sum, inner_sum]
    refine Finset.sum_nonpos fun u hu ↦ ?_
    obtain ⟨i, hi, rfl⟩ := hc hu
    have hqi : inner ℝ q (a i) ≤ b i := hq i
    rw [real_inner_smul_right, inner_sub_left, hp.2 i hi]
    exact mul_nonpos_of_nonneg_of_nonpos (hc₀ _) (sub_nonpos.mpr hqi)

end ConvexAnalysis
