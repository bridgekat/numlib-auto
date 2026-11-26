/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularRedMacroelement
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularFortinTransfer
import NumlibSurface.ElmanSilvesterWathen.Chapter03.UniformPressureStabilization

/-!
# A red-refined affine velocity preserving coarse triangle flux

Resampling the quadratic velocity at the coarse vertices and correcting
its coarse midpoint values gives a conforming fine affine velocity.
The coarse edge fluxes and the coarse cell divergence integrals agree.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V} (C : Triangulation D)

private theorem midpoint_local_ne_vertex (K : C.elems) (a b : Fin 3) :
    midpoint ℝ (K.val a) (K.val (a + 1)) ≠ K.val b := by
  have h := ne_vertex_of_mem_openSegment (C.li_rot K a)
    (midpoint_mem_openSegment (𝕜 := ℝ) (K.val a) (K.val (a + 1))) (b - a)
  rwa [← C.vertex_eq_vecCons_rot K a b] at h

private theorem endpoints_of_midpoint_mem (K L : C.elems) (a : Fin 3)
    (h : midpoint ℝ (K.val a) (K.val (a + 1)) ∈ C.closedK L) :
    ∃ i j : Fin 3, K.val a = L.val i ∧ K.val (a + 1) = L.val j := by
  by_cases hKL : L = K
  · subst L
    exact ⟨a, a + 1, rfl, rfl⟩
  · exact C.exists_eq_vertex_of_mem_closedK hKL (midpoint_mem_openSegment _ _) h

private theorem midpoint_ne_vertex (K L : C.elems) (a b : Fin 3) :
    midpoint ℝ (K.val a) (K.val (a + 1)) ≠ L.val b := by
  intro h
  have hx : midpoint ℝ (K.val a) (K.val (a + 1)) ∈ C.closedK L :=
    h ▸ C.vertex_mem_closedK L b
  obtain ⟨i, j, hi, hj⟩ := endpoints_of_midpoint_mem C K L a hx
  have hij : i ≠ j := fun e =>
    C.vertex_ne_vertex_add_one K a (hi.trans (e ▸ hj.symm))
  have hcases : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ i = j + 1 := by decide
  rw [hi, hj] at h
  rcases hcases i j hij with rfl | rfl
  · exact midpoint_local_ne_vertex C L i b h
  · rw [midpoint_comm] at h
    exact midpoint_local_ne_vertex C L j b h

private theorem midpoint_eq_imp_endpoint_sum (K L : C.elems) (a b : Fin 3) (g : V → ℝ)
    (h : midpoint ℝ (K.val a) (K.val (a + 1)) = midpoint ℝ (L.val b) (L.val (b + 1))) :
    g (K.val a) + g (K.val (a + 1)) = g (L.val b) + g (L.val (b + 1)) := by
  have hx := midpoint_mem_segment (𝕜 := ℝ) (L.val b) (L.val (b + 1))
  obtain ⟨i, j, hi, hj⟩ := endpoints_of_midpoint_mem C K L a
    (h ▸ C.segment_subset_closedK L b (b + 1) hx)
  have hij : i ≠ j := fun e =>
    C.vertex_ne_vertex_add_one K a (hi.trans (e ▸ hj.symm))
  have hseg : midpoint ℝ (L.val b) (L.val (b + 1)) ∈
      segment ℝ (![L.val b, L.val (b + 1), L.val (b + 2)] (i - b))
        (![L.val b, L.val (b + 1), L.val (b + 2)] (j - b)) := by
    rw [← C.vertex_eq_vecCons_rot L b i, ← C.vertex_eq_vecCons_rot L b j, ← hi, ← hj, ← h]
    exact midpoint_mem_segment _ _
  have he := eq_edge_of_mem_openSegment_of_mem_segment (C.li_rot L b)
    (midpoint_mem_openSegment (𝕜 := ℝ) (L.val b) (L.val (b + 1)))
    (fun e => hij (sub_left_injective e)) hseg
  rw [hi, hj, C.vertex_eq_vecCons_rot L b i, C.vertex_eq_vecCons_rot L b j]
  rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · change i - b = 0 at h₁
    change j - b = 1 at h₂
    rw [h₁, h₂]
    rfl
  · change i - b = 1 at h₁
    change j - b = 0 at h₂
    rw [h₁, h₂, add_comm]
    rfl

private def sideMidpoint (e : C.elems × Fin 3) : V :=
  midpoint ℝ (e.1.val e.2) (e.1.val (e.2 + 1))

/-- The red interpolation datum keeps the value at every coarse vertex.
At a coarse midpoint it applies the correction determined by the
arclength integrals of the quadratic and bisected linear traces. -/
def stokesTriangleRedVelocityData (g : V → ℝ) (x : V) : ℝ := by
  classical
  exact if h : ∃ e : C.elems × Fin 3, sideMidpoint C e = x then
    (4 / 3) * g x -
      (g (h.choose.1.val h.choose.2) + g (h.choose.1.val (h.choose.2 + 1))) / 6
    else g x

/-- Red resampling keeps each coarse vertex value. -/
theorem stokesTriangleRedVelocityData_vertex (g : V → ℝ) (K : C.elems) (a : Fin 3) :
    stokesTriangleRedVelocityData C g (K.val a) = g (K.val a) := by
  rw [stokesTriangleRedVelocityData, dite_eq_right]
  rintro ⟨⟨L, b⟩, h⟩
  exact midpoint_ne_vertex C L K b a h

/-- The corrected midpoint value is independent of the incidence used
to represent its physical side. -/
theorem stokesTriangleRedVelocityData_midpoint (g : V → ℝ) (K : C.elems) (a : Fin 3) :
    stokesTriangleRedVelocityData C g (midpoint ℝ (K.val a) (K.val (a + 1))) =
      (4 / 3) * g (midpoint ℝ (K.val a) (K.val (a + 1))) -
        (g (K.val a) + g (K.val (a + 1))) / 6 := by
  have h : ∃ e : C.elems × Fin 3,
      sideMidpoint C e = midpoint ℝ (K.val a) (K.val (a + 1)) := ⟨(K, a), rfl⟩
  rw [stokesTriangleRedVelocityData, dite_eq_left h,
    midpoint_eq_imp_endpoint_sum C h.choose.1 K h.choose.2 a g h.choose_spec]

/-- The corrected data vanish on the exterior when the original velocity
has zero exterior values. -/
theorem stokesTriangleRedVelocityData_boundary (hI : C.InteriorEdgesSubset)
    {g : V → ℝ} (hg : EqOn g 0 (frontier (D : Set V))) :
    EqOn (stokesTriangleRedVelocityData C g) 0 (frontier (D : Set V)) := by
  classical
  intro x hx
  by_cases hm : ∃ e : C.elems × Fin 3, sideMidpoint C e = x
  · obtain ⟨⟨K, a⟩, h⟩ := hm
    change midpoint ℝ (K.val a) (K.val (a + 1)) = x at h
    have hb : C.IsBoundaryEdge K a := by
      by_contra hn
      have hD := hI K a hn (midpoint_mem_openSegment _ _)
      exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr D.isOpen) hx (h ▸ hD)
    have hs := C.segment_subset_frontier_of_isBoundaryEdge hb
    rw [← h, stokesTriangleRedVelocityData_midpoint, h, hg hx,
      hg (hs (left_mem_segment ℝ _ _)), hg (hs (right_mem_segment ℝ _ _))]
    simp
  · rw [stokesTriangleRedVelocityData, dite_eq_right hm]
    exact hg hx

/-- An enclosed quadratic velocity has a nodal representative with zero exterior data. -/
theorem exists_stokesTriangleP2Velocity_rep (hfront : C.FrontierSubsetEdges)
    (u : stokesTriangleP2Velocity C hfront) :
    ∃ g : Fin 2 → V → ℝ, (∀ i, EqOn (g i) 0 (frontier (D : Set V))) ∧
      ∀ i, fn (u.val i) =ᵐ[volume.restrict (D : Set V)]
        C.globalInterp (conformingTriangleP2 C).node (conformingTriangleP2 C).shape (g i) := by
  let E := conformingTriangleP2 C
  have h (i : Fin 2) : ∃ g : V → ℝ, EqOn g 0 (frontier (D : Set V)) ∧
      fn (u.val i) =ᵐ[volume.restrict (D : Set V)] C.globalInterp E.node E.shape g := by
    obtain ⟨z, hz, hzu⟩ := (mem_stokesTriangleP2Velocity_iff C hfront u.val).mp u.property i
    obtain ⟨g, _, hg, hzero, hrep⟩ := (C.mem_polySpaceZero_iff 2).mp hz
    refine ⟨g, hzero, ?_⟩
    change z.val = u.val i at hzu
    rw [← hzu]
    exact hrep.trans <| (ae_restrict_mem D.isOpen.measurableSet).mono fun x hx =>
      (C.globalInterp_eqOn_closure_of_isPiecewisePoly E.conforming E.node_mem E.reproduce
        hg (subset_closure hx)).symm
  choose g hg hr using h
  exact ⟨g, hg, hr⟩

variable {C F : Triangulation D}

/-- The physical divergence integrals agree on every coarse cell for a
quadratic velocity and its corrected red affine interpolant. -/
theorem StokesTriangleRedRefinement.coarseDivergence_eq_of_redData
    (R : StokesTriangleRedRefinement C F) (u w : StokesVelocity D)
    (g : Fin 2 → V → ℝ)
    (hu : ∀ i, fn (u i) =ᵐ[volume.restrict (D : Set V)]
      C.globalInterp (conformingTriangleP2 C).node (conformingTriangleP2 C).shape (g i))
    (hw : ∀ i, fn (w i) =ᵐ[volume.restrict (D : Set V)]
      F.globalInterp referenceTriangleVertex baryCoord (stokesTriangleRedVelocityData C (g i)))
    (K : C.elems) :
    (∫ x in C.K K, stokesDivergence D w x) = ∫ x in C.K K, stokesDivergence D u x := by
  rw [stokesTriangle_integral_divergence_eq_incidenceFlux,
    stokesTriangle_integral_divergence_eq_incidenceFlux]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (R.bisectedSide K a).incidenceFlux_eq K a u w _ g hu hw
    (fun i => stokesTriangleRedVelocityData_vertex C (g i) K a)
    (fun i => stokesTriangleRedVelocityData_vertex C (g i) K (a + 1))
    (fun i => stokesTriangleRedVelocityData_midpoint C (g i) K a)

/-- For every enclosed coarse quadratic velocity there is a genuine fine
affine velocity preserving each coarse triangle's physical divergence mean. -/
theorem StokesTriangleRedRefinement.exists_flux_preserving_velocity
    (R : StokesTriangleRedRefinement C F) (hI : C.InteriorEdgesSubset)
    (hfrontC : C.FrontierSubsetEdges) (hfrontF : F.FrontierSubsetEdges)
    (u : stokesTriangleP2Velocity C hfrontC) :
    ∃ w : stokesTriangleP1Velocity F, ∀ K : C.elems,
      (∫ x in C.K K, stokesDivergence D w.val x) =
        ∫ x in C.K K, stokesDivergence D u.val x := by
  obtain ⟨g, hg, hu⟩ := exists_stokesTriangleP2Velocity_rep C hfrontC u
  let d := fun i => stokesTriangleRedVelocityData C (g i)
  obtain ⟨w, hw⟩ := exists_stokesTriangleP1Velocity_of_data F hfrontF d
    (fun i => stokesTriangleRedVelocityData_boundary C hI (hg i))
  exact ⟨w, R.coarseDivergence_eq_of_redData u.val w.val g hu hw⟩

variable [IsFiniteMeasure (volume.restrict (D : Set V))]

/-- The pressure space of the enclosed triangular piecewise constant pair. -/
def stokesTriangleP0MeanZero (F : Triangulation D) : Submodule ℝ (StokesPressure D) :=
  stokesTriangleMacroPressure F id ⊓ stokesMeanZeroPressure D

namespace StokesTriangleRedRefinement

omit [IsFiniteMeasure (volume.restrict (D : Set V))] in
/-- Preserving the four-child divergence integral of every coarse cell
preserves every physical macroelement pressure pairing. -/
theorem pressureForm_eq_of_coarseDivergence (R : StokesTriangleRedRefinement C F)
    (u w : StokesVelocity D)
    (h : ∀ K : C.elems, (∫ x in C.K K, stokesDivergence D w x) =
      ∫ x in C.K K, stokesDivergence D u x) (c : C.elems → ℝ) :
    stokesPressureForm D (stokesTriangleMacroExpansion F R.macroelements.owner c) w =
      stokesPressureForm D (stokesTriangleMacroExpansion C id c) u := by
  simp only [R.macroExpansion_eq_coarse, stokesPressureForm_triangleMacroExpansion, h]

/-- The volume projection onto coarse cell constants restricts to the
mean-zero fine pressure space. -/
def pressureProjection (R : StokesTriangleRedRefinement C F) :
    stokesTriangleP0MeanZero F →L[ℝ] stokesTriangleP0MeanZero F :=
  ((stokesTriangleMacroPressure F R.macroelements.owner).starProjection.comp
    (stokesTriangleP0MeanZero F).subtypeL).codRestrict _ (fun p => by
      let A := stokesTriangleMacroPressure F R.macroelements.owner
      have hp := stokesTriangleMacroPressure_project_meanZero F R.macroelements.owner
        ⟨p.val, p.property.2⟩
      obtain ⟨c, hc⟩ := A.starProjection_apply_mem p.val
      exact ⟨⟨c ∘ R.macroelements.owner,
        (R.macroelements.macroExpansion_eq_cellExpansion c).symm.trans hc⟩, hp⟩)

set_option maxHeartbeats 650000 in
-- The coarse and fine pressure witnesses have different subspace types.
/-- Every mean-zero coarse pressure has an exact test in the actual
red-refined affine velocity space. -/
theorem exists_coarsePressure_test_lipschitz (R : StokesTriangleRedRefinement C F)
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3)
    (hangle : ∀ K, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex C K))
    (q : stokesTriangleMacroPressure F R.macroelements.owner)
    (hq : q.val ∈ stokesMeanZeroPressure D) :
    ∃ w : stokesTriangleP1Velocity F, stokesPressureForm D q.val w.val = ‖q‖ ^ 2 := by
  let hreg := hD.interior_closure_eq
  let hfrontC := C.frontierSubsetEdges_of_regularOpen hreg
  let hfrontF := F.frontierSubsetEdges_of_regularOpen hreg
  obtain ⟨L, _, ht⟩ := stokesTriangle_coarseDivergenceTest_lipschitz hD hb hc hθ hθ'
  obtain ⟨c, hcq⟩ := q.property
  change stokesTriangleMacroExpansion F R.macroelements.owner c = q.val at hcq
  let p : stokesTriangleMacroPressure C id := ⟨stokesTriangleMacroExpansion C id c, ⟨c, rfl⟩⟩
  have hp : p.val = q.val := (R.macroExpansion_eq_coarse c).symm.trans hcq
  have hpz : p.val ∈ stokesMeanZeroPressure D := by
    rw [hp]
    exact hq
  obtain ⟨u, _, hu⟩ := ht C hfrontC hangle id p hpz
  obtain ⟨w, hw⟩ := R.exists_flux_preserving_velocity (C.interiorEdgesSubset_of_regularOpen hreg)
    hfrontC hfrontF u
  have he := R.pressureForm_eq_of_coarseDivergence u.val w.val hw c
  have hf : stokesPressureForm D q.val w.val = stokesPressureForm D p.val u.val :=
    (congrArg (fun x : StokesPressure D => stokesPressureForm D x w.val) hcq.symm).trans he
  have hn : ‖p‖ ^ 2 = ‖q‖ ^ 2 := congrArg (fun x : StokesPressure D => ‖x‖ ^ 2) hp
  exact ⟨w, hf.trans (hu.trans hn)⟩

/-- On an enclosed red mesh, a mean-zero pressure that annihilates every fine
affine velocity and has zero jump energy is zero. -/
theorem pressure_eq_zero_of_pairing_and_jump_zero (R : StokesTriangleRedRefinement C F)
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ η : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3)
    (hangle : ∀ K, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex C K))
    (hη : 0 < η) (p : stokesTriangleP0MeanZero F)
    (hB : ∀ w : stokesTriangleP1Velocity F, stokesPressureForm D p.val w.val = 0)
    (hC : R.macroelements.jumpForm η p.val p.val = 0) : p = 0 := by
  let A := stokesTriangleMacroPressure F R.macroelements.owner
  let r := p.val - A.starProjection p.val
  have h := (R.macroelements.jumpForm_bounds hη.le ⟨p.val, p.property.1⟩).1
  change η * ‖r‖ ^ 2 ≤ R.macroelements.jumpForm η p.val p.val at h
  rw [hC] at h
  have hr : ‖r‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h hη) (sq_nonneg _)
  have he : p.val = A.starProjection p.val :=
    sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp (by rwa [← pow_two])))
  have hmem : p.val ∈ A := by
    rw [he]
    exact A.starProjection_apply_mem p.val
  let q : A := ⟨p.val, hmem⟩
  obtain ⟨w, hw⟩ := R.exists_coarsePressure_test_lipschitz hD hb hc hθ hθ' hangle q p.property.2
  have hq : ‖q‖ ^ 2 = 0 := hw.symm.trans (hB w)
  apply Subtype.ext
  exact congrArg Subtype.val (norm_eq_zero.mp (mul_self_eq_zero.mp (by rwa [← pow_two] : _)))

end StokesTriangleRedRefinement

set_option maxHeartbeats 1200000 in
-- The family carries subtype norms on both meshes.
/-- The physical triangular jump term yields a mesh-uniform generalized
inf–sup bound once the coarse-flux-preserving fine velocity lift has a
uniform full $H^1$ norm bound. The coarse test itself is furnished by the
angle-regular quadratic transfer. -/
theorem stokesTriangleP1P0_uniformJumpInfSup_of_redLift {I : Type*}
    (C F : I → Triangulation D) (R : ∀ i, StokesTriangleRedRefinement (C i) (F i))
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ η L : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) (hη : 0 < η) (hL : 0 ≤ L)
    (hangle : ∀ i K, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex (C i) K))
    (hlift : ∀ i (u : stokesTriangleP2Velocity (C i)
        ((C i).frontierSubsetEdges_of_regularOpen hD.interior_closure_eq)),
      ∃ w : stokesTriangleP1Velocity (F i), ‖w‖ ≤ L * ‖u‖ ∧
        ∀ K : (C i).elems, (∫ x in (C i).K K, stokesDivergence D w.val x) =
          ∫ x in (C i).K K, stokesDivergence D u.val x) :
    ∃ δ > 0, ∀ i (p : stokesTriangleP0MeanZero (F i)), δ * ‖p‖ ≤
      ‖(stokesPressureForm D p.val).comp (stokesTriangleP1Velocity (F i)).subtypeL‖ +
        Real.sqrt ((R i).macroelements.jumpForm η p.val p.val) := by
  let Q (i : I) := stokesTriangleP0MeanZero (F i)
  let X (i : I) := stokesTriangleP1Velocity (F i)
  let b (i : I) := (stokesPressureForm D).bilinearComp (Q i).subtypeL (X i).subtypeL
  let c (i : I) := ((R i).macroelements.jumpForm η).bilinearComp (Q i).subtypeL (Q i).subtypeL
  let P (i : I) := (R i).pressureProjection
  have hbound (i : I) : ‖b i‖ ≤ ‖stokesPressureForm D‖ := by
    refine (b i).opNorm_le_bound₂ (norm_nonneg _) fun p v => ?_
    change ‖stokesPressureForm D p.val v.val‖ ≤ ‖stokesPressureForm D‖ * ‖p‖ * ‖v‖
    exact (stokesPressureForm D).le_opNorm₂ p.val v.val
  obtain ⟨B, hB, hcoarse⟩ := stokesTriangle_coarseDivergenceTest_lipschitz hD hb hc hθ hθ'
  have htest (i : I) (p : Q i) : ∃ w : X i,
      ‖w‖ ≤ (L * B) * ‖P i p‖ ∧ ‖P i p‖ ^ 2 ≤ b i (P i p) w := by
    let A := stokesTriangleMacroPressure (F i) (R i).macroelements.owner
    obtain ⟨q, hq⟩ := A.starProjection_apply_mem p.val
    let y : stokesTriangleMacroPressure (C i) id :=
      ⟨stokesTriangleMacroExpansion (C i) id q, ⟨q, rfl⟩⟩
    have hy : y.val = (P i p).val := ((R i).macroExpansion_eq_coarse q).symm.trans hq
    let hfront := (C i).frontierSubsetEdges_of_regularOpen hD.interior_closure_eq
    have hyz : y.val ∈ stokesMeanZeroPressure D := by
      rw [hy]
      exact (P i p).property.2
    obtain ⟨u, hu, he⟩ := hcoarse (C i) hfront (hangle i) id y hyz
    obtain ⟨w, hw, hf⟩ := hlift i u
    have hn : ‖y‖ = ‖P i p‖ := by
      change ‖y.val‖ = ‖(P i p).val‖
      exact congrArg (norm : StokesPressure D → ℝ) hy
    refine ⟨w, hw.trans ?_, ?_⟩
    · rw [← hn, mul_assoc]
      exact mul_le_mul_of_nonneg_left hu hL
    · have h := (R i).pressureForm_eq_of_coarseDivergence u.val w.val hf q
      have hq' : stokesTriangleMacroExpansion (F i) (R i).macroelements.owner q =
          (P i p).val := hq
      have heq : stokesPressureForm D (P i p).val w.val = stokesPressureForm D y.val u.val :=
        (congrArg (fun x : StokesPressure D => stokesPressureForm D x w.val) hq'.symm).trans h
      have hnorm : ‖y‖ ^ 2 = ‖P i p‖ ^ 2 := congrArg (fun r : ℝ => r ^ 2) hn
      change ‖P i p‖ ^ 2 ≤ stokesPressureForm D (P i p).val w.val
      exact (heq.trans (he.trans hnorm)).ge
  have hjump (i : I) (p : Q i) : η * ‖p - P i p‖ ^ 2 ≤ c i p p :=
    ((R i).macroelements.jumpForm_bounds hη.le ⟨p.val, p.property.1⟩).1
  obtain ⟨δ, hδ, hstab⟩ := stokesUniformStabilization_of_coarse_tests b c P hη
    (mul_nonneg hL hB.le) (norm_nonneg _) hbound htest hjump
  exact ⟨δ, hδ, hstab⟩

end
end ElmanSilvesterWathen.Chapter03
