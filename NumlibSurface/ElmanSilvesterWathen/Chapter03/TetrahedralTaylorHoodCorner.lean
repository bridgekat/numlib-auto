/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodPressureControl
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodMoments
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralP2StarVertexStars

/-! # A corner pressure obstruction for unenriched tetrahedral Taylor–Hood -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation.SimplexLagrange Chapter01 EuclideanSpace MeasureTheory MvPolynomial Set
  SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonTetrahedralMesh Ω I)
local notation "p[" i "," a "]" => poissonTetrahedronVertex (M.linear i) (M.origin i) a
local notation "K[" i "]" => (M.partition.cell i : Set V)
local notation "μ" => volume.restrict (Ω : Set V)

set_option maxHeartbeats 2300000 in
-- The actual free nodal reconstruction vanishes when every local coefficient is zero.
/-- On a tetrahedron whose quadratic nodes all lie on the boundary, every
homogeneous conforming quadratic velocity vanishes in physical volume. -/
theorem stokesTetrahedronP2Velocity_ae_zero_of_boundary_nodes (i : I)
    (hi : ∀ a : P2Index 3, stokesTetrahedronP2Node M i a ∈ frontier (Ω : Set V))
    (u : stokesTetrahedronP2Velocity M) (k : Fin 3) :
    fn (u.val k) =ᵐ[volume.restrict K[i]] (0 : V → ℝ) := by
  obtain ⟨a, ha⟩ := (mem_stokesTetrahedronP2Velocity_iff M u.val).1 u.property
  let N := M.freeNodes (p2Node (d := 3))
  let data := PoissonTetrahedralMesh.tetraNodalDataL N (a k)
  have h := M.p2FreeExpansion_ae_eq (a k)
  rw [ha k]
  have hμ : volume.restrict K[i] ≤ μ := Measure.restrict_mono (M.cell_le i) le_rfl
  refine Filter.EventuallyEq.trans (ae_mono hμ h) ?_
  filter_upwards [ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx
  change M.p2Interpolate data x = 0
  rw [M.p2Interpolate_eqOn data i (subset_closure hx)]
  change (∑ b : P2Index 3,
    eval (fun j => (M.linear i).symm (x - M.origin i) j) (p2Shape b) •
      data (stokesTetrahedronP2Node M i b)) = 0
  apply Finset.sum_eq_zero
  intro b _
  have hb : stokesTetrahedronP2Node M i b ∉ N := fun h => h.2 (hi b)
  simp [data, PoissonTetrahedralMesh.tetraNodalDataL, hb]

set_option maxSynthPendingDepth 7 in
set_option maxRecDepth 900 in
set_option maxHeartbeats 5700000 in
-- Shift the physical corner hat by its volume mean and test the cell pressure derivatives.
/-- A vertex incident only to a tetrahedron whose quadratic nodes are all
on the boundary produces a nonzero gauged pressure annihilator for the
unenriched $P_2$–$P_1$ pair. The pressure is the physical corner hat minus
its volume mean. -/
theorem stokesTetrahedronTaylorHood_cornerPressureAnnihilator (hΩ : (Ω : Set V).Nonempty)
    (i : I) (r : Fin 4)
    (honly : ∀ j, j ≠ i → ∀ b : Fin 4, p[j,b] ≠ p[i,r])
    (hboundary : ∀ a : P2Index 3, stokesTetrahedronP2Node M i a ∈ frontier (Ω : Set V)) :
    ∃ q : StokesPressure Ω, IsTetrahedronTaylorHoodPressure M q ∧ q ≠ 0 ∧
      ∀ u : stokesTetrahedronP2Velocity M, stokesPressureForm Ω q u = 0 := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 M.bounded.measure_lt_top.ne
  let f (x : V) : ℝ := if x = p[i,r] then 1 else 0
  let c := (∫ x, M.p1Interpolate f x ∂μ) / (volume (Ω : Set V)).toReal
  let g (x : V) := f x - c
  obtain ⟨w, hw⟩ := exists_stokesTetrahedronP1Pressure M g
  let q : StokesPressure Ω := poissonVolumeValue w
  have hq : (q : V → ℝ) =ᵐ[μ] M.p1Interpolate g := hw
  have hdiff : M.p1Interpolate g =ᵐ[μ] (fun x => M.p1Interpolate f x - c) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hc : x ∈ closure (Ω : Set V) := subset_closure hx
    rw [M.partition.closure_eq] at hc
    obtain ⟨j, hj⟩ := mem_iUnion.1 hc
    rw [M.p1Interpolate_eqOn g j hj, M.p1Interpolate_eqOn f j hj]
    simp only [poissonTetrahedronP1Interpolate, poissonTetrahedronNodalInterpolate,
      Approximation.nodalInterp, g, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_bary, one_mul]
  have hmean : q ∈ stokesMeanZeroPressure Ω := by
    apply (mem_stokesMeanZeroPressure Ω q).2
    have hvol : (volume (Ω : Set V)).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨(Ω.isOpen.measure_pos volume hΩ).ne',
        M.bounded.measure_lt_top.ne⟩
    have hf := (M.p1Interpolate_memSobolev f 2).memLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [integral_congr_ae (hq.trans hdiff), integral_sub hf (integrable_const c),
      integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
    dsimp only [c]
    rw [mul_div_cancel₀ _ hvol, sub_self]
  refine ⟨q, ⟨hmean, g, hq⟩, ?_, ?_⟩
  · intro hzero
    have hval : M.p1Interpolate g =ᵐ[μ] (0 : V → ℝ) := by
      rw [hzero] at hq
      exact hq.symm.trans (Lp.coeFn_zero ℝ 2 μ)
    have he := (M.p1Interpolate_continuousOn g).eqOn_closure_of_ae_eq
      Ω.isOpen continuousOn_const hval
    have hnode (b : Fin 4) : p[i,b] ∈ M.nodes (p1Node (d := 3)) := ⟨(i, b), rfl⟩
    have hz (b : Fin 4) : g (p[i,b]) = 0 := by
      have hx := he (M.nodes_subset_closure p1Node_mem (hnode b))
      rw [M.p1Interpolate_node_value g (hnode b)] at hx
      exact hx
    let b : Fin 4 := if r = 0 then 1 else 0
    have hbr : b ≠ r := by by_cases hr : r = 0 <;> simp [b, hr, Ne.symm]
    have hne : p[i,b] ≠ p[i,r] := by
      intro heq
      have hp : p1Node b = p1Node r :=
        WithLp.toLp_injective 2 ((M.linear i).injective (add_right_cancel heq))
      have h := congrArg (fun x => eval x (bary b)) hp
      simp [eval_bary_p1Node, hbr] at h
    have h := hz r
    have h' := hz b
    simp only [g, f, ite_true] at h
    simp only [g, f, hne, ite_false] at h'
    linarith only [h, h']
  · intro u
    let u₀ : stokesZeroBoundaryVelocity Ω :=
      ⟨u.val, stokesTetrahedronP2Velocity_le_zeroBoundary M u.property⟩
    change stokesPressureForm Ω (weakDeriv w 0) u₀.val = 0
    rw [stokesTetrahedronP1PressureForm_cell_integrals M g w hw u₀]
    suffices h : ∑ j, ∑ k : Fin 3,
        ∫ x in K[j], stokesTetrahedronP1Derivative M g j (single k 1) * fn (u.val k) x = 0 by
      rw [h, neg_zero]
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    by_cases hji : j = i
    · subst j
      apply integral_eq_zero_of_ae
      filter_upwards [stokesTetrahedronP2Velocity_ae_zero_of_boundary_nodes M i hboundary u k]
        with x hx
      rw [hx, Pi.zero_apply, mul_zero]
    · have hd : stokesTetrahedronP1Derivative M g j = 0 := by
        apply norm_le_zero_iff.mp
        exact (stokesTetrahedronP1Derivative_norm_le_vertexDifferences M g j (B := 0)
          (fun b => by simp [g, f, honly j hji b, honly j hji 0])).trans_eq (mul_zero _)
      simp [hd]

set_option maxHeartbeats 2000000 in
-- A quadratic node uses at most two of the four local vertices.
/-- If the three closed faces containing an isolated corner vertex are
boundary faces, the unenriched tetrahedral Taylor–Hood pair has a
nonzero pressure annihilator in the mean-zero gauge. -/
theorem stokesTetrahedronTaylorHood_cornerPressureAnnihilator_of_boundary_faces
    (hΩ : (Ω : Set V).Nonempty)
    (i : I) (r : Fin 4)
    (honly : ∀ j, j ≠ i → ∀ b : Fin 4, p[j,b] ≠ p[i,r])
    (hfaces : ∀ s : Fin 4, s ≠ r →
      poissonTetrahedronFace (M.linear i) (M.origin i) (Finset.univ.erase s) ⊆
        frontier (Ω : Set V)) :
    ∃ q : StokesPressure Ω, IsTetrahedronTaylorHoodPressure M q ∧ q ≠ 0 ∧
      ∀ u : stokesTetrahedronP2Velocity M, stokesPressureForm Ω q u = 0 := by
  apply stokesTetrahedronTaylorHood_cornerPressureAnnihilator M hΩ i r honly
  intro a
  have hcard : (nodeSupport a).card ≤ 2 := by
    cases a with
    | inl b => simp [nodeSupport]
    | inr e => simp [nodeSupport, e.card]
  have hface : ∃ s : Fin 4, s ≠ r ∧ s ∉ nodeSupport a := by
    by_contra! h
    have hs : Finset.univ.erase r ⊆ nodeSupport a := by
      intro s hs
      exact h s (Finset.mem_erase.mp hs).1
    have hle := Finset.card_le_card hs
    have hc : (Finset.univ.erase r).card = 3 := by simp
    omega
  obtain ⟨s, hsr, hs⟩ := hface
  apply hfaces s hsr
  change (fun k => (M.linear i).symm (stokesTetrahedronP2Node M i a - M.origin i) k) ∈
    referenceFace (Finset.univ.erase s)
  rw [stokesTetrahedronP2Node, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  exact (p2Node_mem_face_iff _ _).2 (fun b hb => Finset.mem_erase.mpr
    ⟨fun h => hs (h ▸ hb), Finset.mem_univ b⟩)

set_option maxSynthPendingDepth 7 in
set_option maxRecDepth 900 in
set_option maxHeartbeats 4200000 in
-- A walk from the corner cell would start by crossing one of the three boundary faces.
/-- On a Lipschitz tetrahedral mesh, three boundary faces meeting at a
corner of one tetrahedron force a nonzero mean-zero pressure annihilator.
Connected vertex stars rule out any second cell at that corner. -/
theorem stokesTetrahedronTaylorHood_cornerPressureAnnihilator_of_isLipschitzDomain
    (hΩ : (Ω : Set V).Nonempty) (hLip : IsLipschitzDomain (d := 2) (Ω : Set V))
    (i : I) (r : Fin 4)
    (hfaces : ∀ s : Fin 4, s ≠ r →
      poissonTetrahedronFace (M.linear i) (M.origin i) (Finset.univ.erase s) ⊆
        frontier (Ω : Set V)) :
    ∃ q : StokesPressure Ω, IsTetrahedronTaylorHoodPressure M q ∧ q ≠ 0 ∧
      ∀ u : stokesTetrahedronP2Velocity M, stokesPressureForm Ω q u = 0 := by
  apply stokesTetrahedronTaylorHood_cornerPressureAnnihilator_of_boundary_faces M hΩ i r ?_ hfaces
  let z := p[i,r]
  let G := stokesTetrahedronVertexStarGraph M z
  let a : StokesTetrahedronVertexStar M z := ⟨i, r, rfl⟩
  have hvertex (j : I) (b : Fin 4) : p[j,b] ∈ closure K[j] := by
    apply (mem_poissonAffineTetrahedron_closure (M.linear j) (M.origin j) _).2
    rw [poissonTetrahedronVertex, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
    exact poissonTetrahedronReferencePoint_mem_closure (p1Node_mem b)
  have hclosed (j : I) (s : Fin 4) (hz : z ∈ closure K[j])
      (hs : closure K[i] ∩ closure K[j] =
        poissonTetrahedronFace (M.linear i) (M.origin i) (Finset.univ.erase s)) : s ≠ r := by
    have h : z ∈ poissonTetrahedronFace (M.linear i) (M.origin i) (Finset.univ.erase s) :=
      hs ▸ ⟨hvertex i r, hz⟩
    change (fun k => (M.linear i).symm (p[i,r] - M.origin i) k) ∈
      referenceFace (Finset.univ.erase s) at h
    rw [poissonTetrahedronVertex, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply] at h
    exact (Finset.mem_erase.mp ((p1Node_mem_face_iff _ _).1 h)).1.symm
  have hnoInterior (s : Fin 4) (hs : s ≠ r)
      (hinside : stokesTetrahedronOpenFace M i s ⊆ (Ω : Set V)) : False := by
    have hne : (stokesTetrahedronOpenFace M i s).Nonempty := by
      by_contra hn
      have he := not_nonempty_iff_eq_empty.1 hn
      have hm := stokesTetrahedronFaceMeasure_compl_openFace M i s
      rw [he, compl_empty] at hm
      have hp := stokesTetrahedronFaceArea_pos M i s
      simp [stokesTetrahedronFaceArea, Measure.real, hm] at hp
    obtain ⟨x, hx⟩ := hne
    exact (Ω.isOpen.frontier_eq ▸ hfaces s hs hx.1).2 (hinside hx)
  have hnoAdj (b : StokesTetrahedronVertexStar M z) : ¬G.Adj a b := by
    rintro ⟨F, hside⟩
    obtain ⟨t, ht⟩ := b.property
    have hzb : z ∈ closure K[b.val] :=
      (congrArg (fun x : V => x ∈ closure K[b.val]) ht).mp (hvertex b.val t)
    rcases hside with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · change F.left = i at hl
      have hface := F.left_face
      rw [hl, hr] at hface
      apply hnoInterior F.leftOpposite (hclosed b.val _ hzb hface)
      simpa only [hl] using F.interior
    · change F.right = i at hr
      have hface := F.right_face
      rw [hl, hr, inter_comm] at hface
      apply hnoInterior F.rightOpposite (hclosed b.val _ hzb hface)
      have hinside := F.interior
      rw [F.openFace_eq, hr] at hinside
      exact hinside
  intro j hji t ht
  let b : StokesTetrahedronVertexStar M z := ⟨j, t, ht⟩
  have walkEndsTogether {x y : StokesTetrahedronVertexStar M z} (w : G.Walk x y)
      (hn : ∀ v, ¬G.Adj x v) : x = y := by
    cases w with
    | nil => rfl
    | cons he _ => exact (hn _ he).elim
  obtain ⟨w⟩ := stokesTetrahedronConnectedVertexStars_of_isLipschitzDomain M hLip z a b
  exact hji (congrArg Subtype.val (walkEndsTogether w hnoAdj)).symm

end

end ElmanSilvesterWathen.Chapter03
