/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Cone.InnerDual
import Numlib.Analysis.Variational.Inequality.AffineUniqueSolvability

/-!
# Orthogonal reductions for normal maps of cones

Compression to the span of the cone, or elimination of a fixed lineality
space by a Schur complement, preserves openness of the normal map.
Injectivity of the reduced normal map implies injectivity of the original.
-/

open Set ConvexAnalysis

namespace AffineVI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem isOpenMap_of_open_quotient {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {p q : X → Y} {f : X → X} {g : Y → Y}
    (hp : Continuous p) (hps : Function.Surjective p) (hq : IsOpenMap q)
    (hf : IsOpenMap f) (he : ∀ x, q (f x) = g (p x)) : IsOpenMap g := by
  intro U hU
  have h : g '' U = q '' (f '' (p ⁻¹' U)) := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨x, rfl⟩ := hps v
      exact ⟨f x, ⟨x, hv, rfl⟩, he x⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨p x, hx, (he x).symm⟩
  rw [h]
  exact hq _ (hf _ (hU.preimage hp))

private theorem orthogonalProjectionOnto_surjective (S : Submodule ℝ E) :
    Function.Surjective S.orthogonalProjectionOnto := fun u =>
  ⟨u, by simp⟩

private theorem project_submodule_eq {S : Submodule ℝ E} {C : PointedCone ℝ E}
    (hC : IsClosed (C : Set E)) (hCS : (C : Set E) ⊆ S) (x : E) :
    bestApprox (C : Set E) x =
      ((bestApprox (C.comap S.subtype : Set S) (S.orthogonalProjectionOnto x) : S) : E) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  let D := C.comap S.subtype
  have hD : IsClosed (D : Set S) := hC.preimage continuous_subtypeVal
  let p := bestApprox (D : Set S) (S.orthogonalProjectionOnto x)
  obtain ⟨hp, hi⟩ := (bestApprox_eq_iff ⟨0, D.zero_mem⟩ hD D.convex).mp
    (rfl : bestApprox (D : Set S) (S.orthogonalProjectionOnto x) = p)
  refine (bestApprox_eq_iff ⟨0, C.zero_mem⟩ hC C.convex).mpr ⟨hp, fun z hz => ?_⟩
  let u : S := ⟨z, hCS hz⟩
  have hu : u ∈ D := hz
  have hsub : z - (p : E) ∈ S := S.sub_mem (hCS hz) p.property
  have hort := Submodule.inner_left_of_mem_orthogonal hsub
    (S.sub_starProjection_mem_orthogonal x)
  have he : x - (p : E) = (x - S.starProjection x) +
      ((S.orthogonalProjectionOnto x - p : S) : E) := by
    change x - (p : E) = (x - S.starProjection x) + (S.starProjection x - (p : E))
    abel
  rw [he, inner_add_left, hort, zero_add]
  exact hi u hu

private noncomputable def compress (S : Submodule ℝ E) (A : E →ₗ[ℝ] E) : S →ₗ[ℝ] S :=
  S.orthogonalProjectionOnto.toLinearMap ∘ₗ A ∘ₗ S.subtype

private theorem normalMap_span_eq {S : Submodule ℝ E} {C : PointedCone ℝ E}
    (hC : IsClosed (C : Set E)) (hCS : (C : Set E) ⊆ S) (A : E →ₗ[ℝ] E) (x : E) :
    S.orthogonalProjectionOnto (variationalInequalityNormalMap (C : Set E) A x) =
      variationalInequalityNormalMap (C.comap S.subtype : Set S) (compress S A)
        (S.orthogonalProjectionOnto x) := by
  simp only [variationalInequalityNormalMap, project_submodule_eq hC hCS x, map_add,
    map_sub, compress, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    Submodule.subtype_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- The compression of a normal map to a subspace containing its cone is open
if the original normal map is open. -/
theorem isOpenMap_normalMap_span_restriction {C : PointedCone ℝ E}
    (hC : IsClosed (C : Set E)) {S : Submodule ℝ E} (hCS : (C : Set E) ⊆ S)
    (A : E →ₗ[ℝ] E) (ho : IsOpenMap (variationalInequalityNormalMap (C : Set E) A)) :
    IsOpenMap (variationalInequalityNormalMap (C.comap S.subtype : Set S) (compress S A)) :=
  isOpenMap_of_open_quotient S.orthogonalProjectionOnto.continuous
    (orthogonalProjectionOnto_surjective S)
    (S.orthogonalProjectionOnto.isOpenMap (orthogonalProjectionOnto_surjective S))
    ho (normalMap_span_eq hC hCS A)

/-- Injectivity of the compressed normal map implies injectivity of the full
map. Projection onto the cone depends only on the input's component in the
subspace, and the normal map is a translation on each complementary fiber. -/
theorem injective_normalMap_of_span_restriction {C : PointedCone ℝ E}
    (hC : IsClosed (C : Set E)) {S : Submodule ℝ E} (hCS : (C : Set E) ⊆ S)
    (A : E →ₗ[ℝ] E)
    (hi : Function.Injective
      (variationalInequalityNormalMap (C.comap S.subtype : Set S) (compress S A))) :
    Function.Injective (variationalInequalityNormalMap (C : Set E) A) := by
  intro x y he
  have hq := hi ((normalMap_span_eq hC hCS A x).symm.trans
    ((congrArg S.orthogonalProjectionOnto he).trans (normalMap_span_eq hC hCS A y)))
  have hP : bestApprox (C : Set E) x = bestApprox (C : Set E) y := by
    rw [project_submodule_eq hC hCS x, project_submodule_eq hC hCS y, hq]
  simp only [variationalInequalityNormalMap, hP] at he
  exact add_left_cancel (sub_left_injective he)

private theorem lineal_decomposition_mem {C : PointedCone ℝ E} (z : E) :
    z ∈ C ↔ (C.linealᗮ.starProjection z) ∈ C := by
  have he := C.lineal.starProjection_add_starProjection_orthogonal z
  have hL : C.lineal.starProjection z ∈ C.lineal := C.lineal.starProjection_apply_mem z
  constructor
  · intro hz
    have hd : -(C.lineal.starProjection z) + z ∈ C :=
      C.add_mem (PointedCone.mem_lineal.mp hL).2 hz
    have h : -C.lineal.starProjection z + z = C.linealᗮ.starProjection z := by
      calc
        _ = -C.lineal.starProjection z +
            (C.lineal.starProjection z + C.linealᗮ.starProjection z) := congrArg _ he.symm
        _ = _ := by abel
    exact h ▸ hd
  · intro hz
    exact he ▸ C.add_mem (PointedCone.mem_lineal.mp hL).1 hz

private theorem bestApprox_lineal_decomposition (C : PointedCone ℝ E)
    (hC : IsClosed (C : Set E)) (z : E) :
    let L := C.lineal
    let R := Lᗮ
    let D := C.comap R.subtype
    bestApprox (C : Set E) z = L.starProjection z +
      ((bestApprox (D : Set R) (R.orthogonalProjectionOnto z) : R) : E) := by
  dsimp only
  let L := C.lineal
  let R := Lᗮ
  let D := C.comap R.subtype
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  let q := L.starProjection z
  let r := R.orthogonalProjectionOnto z
  let p := bestApprox (D : Set R) r
  have hqr : q + (r : E) = z := L.starProjection_add_starProjection_orthogonal z
  have hqC : q ∈ C := (PointedCone.mem_lineal.mp (L.starProjection_apply_mem _)).1
  have hD : IsClosed (D : Set R) := hC.preimage continuous_subtypeVal
  obtain ⟨hp, hi⟩ := (bestApprox_eq_iff ⟨0, D.zero_mem⟩ hD D.convex).mp
    (rfl : bestApprox (D : Set R) r = p)
  change bestApprox (C : Set E) z = q + (p : E)
  refine (bestApprox_eq_iff ⟨0, C.zero_mem⟩ hC C.convex).mpr
    ⟨C.add_mem hqC hp, fun w hw => ?_⟩
  let q' := L.starProjection w
  let r' := R.orthogonalProjectionOnto w
  have hqr' : q' + (r' : E) = w := L.starProjection_add_starProjection_orthogonal w
  have hr'D : r' ∈ D := (lineal_decomposition_mem w).mp hw
  have he1 : z - (q + (p : E)) = ((r - p : R) : E) := by
    change z - (q + (p : E)) = (r : E) - (p : E)
    rw [← hqr]
    abel
  have he2 : w - (q + (p : E)) = (q' - q) + ((r' - p : R) : E) := by
    change w - (q + (p : E)) = (q' - q) + ((r' : E) - (p : E))
    rw [← hqr']
    abel
  have horth := Submodule.inner_right_of_mem_orthogonal
    (L.sub_mem (L.starProjection_apply_mem w) (L.starProjection_apply_mem z))
    (r - p).property
  rw [he1, he2, inner_add_right, real_inner_comm (q' - q) ((r - p : R) : E), horth, zero_add]
  exact hi r' hr'D

omit [FiniteDimensional ℝ E] in
private theorem lineal_comap_orthogonal_eq_bot (C : PointedCone ℝ E) :
    (C.comap C.linealᗮ.subtype).lineal = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [PointedCone.mem_lineal] at hx
  have hL : (x : E) ∈ C.lineal := PointedCone.mem_lineal.mpr hx
  have hE : (x : E) = 0 := by
    have h := Submodule.inner_left_of_mem_orthogonal hL x.property
    exact inner_self_eq_zero.mp h
  rw [Submodule.mem_bot]
  exact Subtype.ext (by simpa using hE)

private theorem exists_open_projection_zero_orthogonal_lineal (C : PointedCone ℝ E)
    (hC : IsClosed (C : Set E)) :
    let R := C.linealᗮ
    let D := C.comap R.subtype
    ∃ U : Set R, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U, bestApprox (D : Set R) z = 0 := by
  dsimp only
  let R := C.linealᗮ
  let D := C.comap R.subtype
  let : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  have hD : IsClosed (D : Set R) := hC.preimage continuous_subtypeVal
  have hsalient : (D : ConvexCone ℝ R).Salient :=
    (PointedCone.salient_iff_lineal_eq_bot D).mpr (lineal_comap_orthogonal_eq_bot C)
  let V := interior (PointedCone.dual (innerₗ R) (D : Set R) : Set R)
  have hV : V.Nonempty := (PointedCone.salient_iff_interior_nonempty_innerDual D hD).mp hsalient
  refine ⟨(fun z : R => -z) ⁻¹' V, isOpen_interior.preimage continuous_neg, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hV
    exact ⟨-v, by simpa using hv⟩
  · intro z hz
    have hd : -z ∈ PointedCone.dual (innerₗ R) (D : Set R) := interior_subset hz
    refine (bestApprox_eq_iff ⟨0, D.zero_mem⟩ hD D.convex).mpr
      ⟨D.zero_mem, fun w hw => ?_⟩
    have hi := PointedCone.mem_dual.mp hd hw
    change 0 ≤ inner ℝ w (-z) at hi
    simpa only [inner_neg_right, neg_nonneg, sub_zero, real_inner_comm z w] using hi

/-- The lineality space can be eliminated from an open normal map by a Schur
complement. The remaining normal map is open, and its injectivity implies
injectivity of the original. -/
theorem exists_openMap_normalMap_lineal_reduction (C : PointedCone ℝ E)
    (hC : IsClosed (C : Set E)) (A : E →ₗ[ℝ] E)
    (ho : IsOpenMap (variationalInequalityNormalMap (C : Set E) A)) :
    let R := C.linealᗮ
    let D := C.comap R.subtype
    ∃ B : R →ₗ[ℝ] R,
      IsOpenMap (variationalInequalityNormalMap (D : Set R) B) ∧
      (Function.Injective (variationalInequalityNormalMap (D : Set R) B) →
        Function.Injective (variationalInequalityNormalMap (C : Set E) A)) := by
  dsimp only
  let L := C.lineal
  let R := Lᗮ
  let D := C.comap R.subtype
  let F := variationalInequalityNormalMap (C : Set E) A
  let l := L.orthogonalProjectionOnto
  let r := R.orthogonalProjectionOnto
  let A₁₁ := compress L A
  let A₁₂ := l.toLinearMap ∘ₗ A ∘ₗ R.subtype
  let A₂₁ := r.toLinearMap ∘ₗ A ∘ₗ L.subtype
  let A₂₂ := compress R A
  let P := bestApprox (D : Set R)
  have hblockL (x : E) : l (F x) = A₁₁ (l x) + A₁₂ (P (r x)) := by
    simp only [F, variationalInequalityNormalMap, bestApprox_lineal_decomposition C hC x]
    change l (A ((l x : E) + (P (r x) : E)) + x - ((l x : E) + (P (r x) : E))) = _
    simp only [map_add, map_sub, l, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      show ∀ y : R, L.orthogonalProjectionOnto (y : E) = 0 from
        fun y => Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal y.property,
      add_zero]
    dsimp [A₁₁, A₁₂, compress, l]
    abel
  have hblockR (x : E) : r (F x) = A₂₁ (l x) + A₂₂ (P (r x)) + r x - P (r x) := by
    simp only [F, variationalInequalityNormalMap, bestApprox_lineal_decomposition C hC x]
    change r (A ((l x : E) + (P (r x) : E)) + x - ((l x : E) + (P (r x) : E))) = _
    simp only [map_add, map_sub, r, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      show ∀ y : L, R.orthogonalProjectionOnto (y : E) = 0 from
        fun y => Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
          (L.le_orthogonal_orthogonal y.property), zero_add]
    rfl
  obtain ⟨U, hU, hUne, hUP⟩ := exists_open_projection_zero_orthogonal_lineal C hC
  have hA₁₁ : Function.Surjective A₁₁ := by
    have hl : IsOpenMap l := l.isOpenMap (orthogonalProjectionOnto_surjective L)
    have hsub : l '' (F '' (r ⁻¹' U)) ⊆ A₁₁.range := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨l x, ?_⟩
      have hz : P (r x) = 0 := hUP _ hx
      rw [hblockL, hz, map_zero, add_zero]
    have hne := ((hUne.preimage (orthogonalProjectionOnto_surjective R)).image F).image l
    exact LinearMap.range_eq_top.mp (A₁₁.range.eq_top_of_nonempty_interior'
      (hne.mono (interior_maximal hsub (hl _ (ho _ (hU.preimage r.continuous))))))
  let e := LinearEquiv.ofBijective A₁₁ ⟨LinearMap.injective_iff_surjective.mpr hA₁₁, hA₁₁⟩
  let H := A₂₁ ∘ₗ e.symm.toLinearMap
  let B := A₂₂ - H ∘ₗ A₁₂
  let Q := r.toLinearMap - H ∘ₗ l.toLinearMap
  have hQ (x : E) : Q (F x) = variationalInequalityNormalMap (D : Set R) B (r x) := by
    change r (F x) - H (l (F x)) = _
    rw [hblockR, hblockL, map_add]
    have hCancel : H (A₁₁ (l x)) = A₂₁ (l x) := by
      change A₂₁ (e.symm (e (l x))) = _
      rw [e.symm_apply_apply]
    rw [hCancel]
    simp only [variationalInequalityNormalMap, B, LinearMap.sub_apply, LinearMap.comp_apply, P]
    abel
  have hQs : Function.Surjective Q := by
    intro y
    refine ⟨(y : E), ?_⟩
    change R.orthogonalProjectionOnto (y : E) - H (L.orthogonalProjectionOnto (y : E)) = _
    rw [R.orthogonalProjectionOnto_mem_subspace_eq_self,
      L.orthogonalProjectionOnto_apply_of_mem_orthogonal y.property, map_zero, sub_zero]
  refine ⟨B, isOpenMap_of_open_quotient r.continuous (orthogonalProjectionOnto_surjective R)
    (Q.toContinuousLinearMap.isOpenMap hQs) ho hQ, fun hi x y he => ?_⟩
  have hr := hi ((hQ x).symm.trans ((congrArg Q he).trans (hQ y)))
  have hL := congrArg l he
  rw [hblockL, hblockL, hr] at hL
  have hL' := e.injective (add_right_cancel hL)
  have hx := L.starProjection_add_starProjection_orthogonal x
  have hy := L.starProjection_add_starProjection_orthogonal y
  change (l x : E) + (r x : E) = x at hx
  change (l y : E) + (r y : E) = y at hy
  rw [← hx, ← hy, hr, hL']

end AffineVI
