/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzRegularOpen
import Numlib.Analysis.Sobolev.Boundary.TriangleVertexPaths
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangleClementGradient
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesLipschitzDivergence
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularFortinCorrection
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodTransverseShape
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodStability

/-! # Uniform transfer of coarse pressure tests on triangular meshes -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {D : Opens V} (M : Triangulation D)

local notation "I" => StokesTriangleInteriorIncidence M
local notation "U" => StokesVelocity D

local instance : Fintype I := Fintype.ofFinite I

private theorem sum_incidence_le (f : M.elems → ℝ) (hf : ∀ K, 0 ≤ f K) :
    (∑ s : I, f s.val.1) ≤ 3 * ∑ K, f K := by
  classical
  let A := Finset.univ.filter (fun s : M.elems × Fin 3 => ¬ M.IsBoundaryEdge s.1 s.2)
  calc
    (∑ s : I, f s.val.1) = ∑ s ∈ A, f s.1 :=
      (Finset.sum_subtype A (fun s => by simp [A]) (fun s => f s.1)).symm
    _ ≤ ∑ s : M.elems × Fin 3, f s.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun s _ _ => hf s.1)
    _ = _ := by rw [Fintype.sum_prod_type, Finset.mul_sum]; simp [nsmul_eq_mul]

private theorem edge_tangent_length (hI : M.InteriorEdgesSubset) (s : I) :
    ‖(s.toMidpointEdge hI).tangent‖ = poissonTriangleIncidenceLength M s.val.1 s.val.2 := by
  rw [poissonTriangleIncidenceLength, dist_eq_norm, norm_sub_rev]
  rfl

set_option maxHeartbeats 5500000 in
-- The edge estimate and the nodal patch overlap use the physical weak traces.
private theorem fluxCorrection_coefficients_le (hfront : M.FrontierSubsetEdges)
    (hI : M.InteriorEdgesSubset) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3)
    (hangle : ∀ K, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M K))
    (u : U) {C : ℝ} (hC : 0 ≤ C)
    (hedge : ∀ (i : Fin 2) (K : M.elems) (a : Fin 3),
      ‖poissonTriangleIncidenceTraceL M K a
          ((u - (stokesTriangleP1AveragingVelocity M hfront u).val) i)‖ ≤
        C * Real.sqrt (poissonTriangleIncidenceLength M K a) *
          Real.sqrt (poissonTriangleVertexPatchEnergy M (u i) K)) :
    let v := u - (stokesTriangleP1AveragingVelocity M hfront u).val
    let b := Real.sin θ * Real.sqrt (Real.sin θ) / 6
    (∑ s : I, (stokesTriangleIncidenceFlux M s.val.1 s.val.2 v /
      (2 * (s.toMidpointEdge hI).transverseFlux)) ^ 2) ≤
        (6 * (C / (2 * b)) ^ 2 * (3 * (4 * Real.pi / Real.sin θ))) *
          stokesVelocityForm D u u := by
  classical
  intro v b
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hb : 0 < b := div_pos (mul_pos hsin (Real.sqrt_pos.2 hsin)) (by norm_num)
  let c := C / (2 * b)
  let E (K : M.elems) := ∑ i : Fin 2, poissonTriangleVertexPatchEnergy M (u i) K
  have hE (K : M.elems) (i : Fin 2) : 0 ≤ poissonTriangleVertexPatchEnergy M (u i) K :=
    poissonTriangleVertexPatchEnergy_nonneg M (u i) K
  have hc : 0 ≤ c := div_nonneg hC (by positivity)
  have hrow (s : I) :
      (stokesTriangleIncidenceFlux M s.val.1 s.val.2 v /
        (2 * (s.toMidpointEdge hI).transverseFlux)) ^ 2 ≤ (2 * c ^ 2) * E s.val.1 := by
    let e := s.toMidpointEdge hI
    let K := s.val.1
    let a := s.val.2
    let ℓ := poissonTriangleIncidenceLength M K a
    let S := ∑ i : Fin 2, Real.sqrt (poissonTriangleVertexPatchEnergy M (u i) K)
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hℓ : 0 < ℓ := poissonTriangleIncidenceLength_pos M K a
    have hf : b * ℓ ≤ e.transverseFlux := by
      simpa only [b, e, K, a, ℓ, edge_tangent_length M hI s] using
        e.transverseFlux_ge_of_minAngle hθ (hangle e.left) (hangle e.right)
    have hnum : |stokesTriangleIncidenceFlux M K a v| ≤ C * ℓ * S := calc
      _ ≤ Real.sqrt ℓ * ∑ i : Fin 2, ‖poissonTriangleIncidenceTraceL M K a (v i)‖ :=
        stokesTriangleIncidenceFlux_abs_le M K a v
      _ ≤ Real.sqrt ℓ * ((C * Real.sqrt ℓ) * S) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hedge i K a
      _ = C * (Real.sqrt ℓ) ^ 2 * S := by ring
      _ = _ := by rw [Real.sq_sqrt hℓ.le]
    have hdiv : |stokesTriangleIncidenceFlux M K a v / (2 * e.transverseFlux)| ≤ c * S := by
      rw [abs_div, abs_of_pos (mul_pos two_pos e.transverseFlux_pos),
        div_le_iff₀ (mul_pos two_pos e.transverseFlux_pos)]
      calc
        _ ≤ C * ℓ * S := hnum
        _ = c * S * (2 * (b * ℓ)) := by dsimp only [c]; field_simp
        _ ≤ c * S * (2 * e.transverseFlux) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf two_pos.le) (mul_nonneg hc hS)
    have hSsq : S ^ 2 ≤ 2 * E K := by
      dsimp only [S, E]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      nlinarith only [sq_nonneg (Real.sqrt (poissonTriangleVertexPatchEnergy M (u 0) K) -
        Real.sqrt (poissonTriangleVertexPatchEnergy M (u 1) K)),
        Real.sq_sqrt (hE K 0), Real.sq_sqrt (hE K 1)]
    calc
      _ = |stokesTriangleIncidenceFlux M K a v / (2 * e.transverseFlux)| ^ 2 := (sq_abs _).symm
      _ ≤ (c * S) ^ 2 := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hc hS)).mpr hdiv
      _ = c ^ 2 * S ^ 2 := mul_pow ..
      _ ≤ _ := by
        calc
          _ ≤ c ^ 2 * (2 * E K) := mul_le_mul_of_nonneg_left hSsq (sq_nonneg _)
          _ = _ := by ring
  let O := 3 * (4 * Real.pi / Real.sin θ)
  have hsum : (∑ K, E K) ≤ O * stokesVelocityForm D u u := by
    unfold E
    rw [Finset.sum_comm, stokesVelocityForm_apply, Finset.mul_sum]
    simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]
    exact Finset.sum_le_sum fun i _ =>
      poissonTriangleVertexPatchEnergy_sum_le M hθ hθ' hangle (u i)
  calc
    _ ≤ ∑ s : I, (2 * c ^ 2) * E s.val.1 := Finset.sum_le_sum fun s _ => hrow s
    _ ≤ (2 * c ^ 2) * (3 * ∑ K, E K) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_incidence_le M E (fun K => Finset.sum_nonneg fun i _ => hE K i)) (by positivity)
    _ ≤ (2 * c ^ 2) * (3 * (O * stokesVelocityForm D u u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by norm_num)) (by positivity)
    _ = _ := by change _ = (6 * c ^ 2 * O) * _; ring

set_option maxHeartbeats 5500000 in
-- Choose both approximation constants before fixing the mesh.
/-- A common angle floor gives a uniform Sobolev bound for the physical
triangular transfer on homogeneous velocities. -/
theorem exists_stokesTriangleFortinTransfer_norm_le
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ C > 0, ∀ (T : Triangulation D) (hfront : T.FrontierSubsetEdges)
      (hI : T.InteriorEdgesSubset),
      (∀ K, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T K)) →
      ∀ u : U, (∀ i, T.traceL 2 p₂ (u i) = 0) →
        ‖stokesTriangleFortinTransfer T hI hfront u‖ ≤ C * ‖u‖ := by
  obtain ⟨G, hG, hgrad⟩ := exists_poissonTriangleP1Averaging_gradNorm_le_of_minAngle hθ hθ'
  obtain ⟨C, hC, hlocal⟩ := exists_poissonTriangleP1Averaging_localBounds_of_minAngle hθ hθ'
  obtain ⟨R, hR, hDball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hR.le hDball
  let b := Real.sin θ * Real.sqrt (Real.sin θ) / 6
  let B := 512 * (6 / Real.sin θ ^ 2) ^ 2
  let H := (6 * B) * (6 * (C / (2 * b)) ^ 2 * (3 * (4 * Real.pi / Real.sin θ)))
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hH : 0 ≤ H := by dsimp only [H, B]; positivity
  refine ⟨(G + Real.sqrt H) / Real.sqrt α,
    div_pos (add_pos_of_pos_of_nonneg hG (Real.sqrt_nonneg _)) (Real.sqrt_pos.2 hα), ?_⟩
  intro T hfront hI hangle u hu
  let S := stokesTriangleP2Velocity T hfront
  let w := stokesTriangleP1AveragingVelocity T hfront u
  let z := stokesTriangleFluxCorrection T hI hfront (u - w.val)
  have hreg := hD.interior_closure_eq
  have hstars := T.connectedVertexStars_of_isLipschitzDomain hD
  have hA : stokesVelocityForm D u u ≤ ‖u‖ ^ 2 := by
    rw [stokesVelocityForm_apply, PiLp.norm_sq_eq_of_L2]
    simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (gradNorm_nonneg _) (gradNorm_le_norm _) 2
  have hw : stokesVelocityForm D w.val w.val ≤ G ^ 2 * ‖u‖ ^ 2 := by
    rw [stokesVelocityForm_apply, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq, ← mul_pow]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (gradNorm_nonneg _) ?_ 2
    exact (hgrad T hreg hstars hangle (u i) (hu i)).trans
      (mul_le_mul_of_nonneg_left (gradNorm_le_norm _) hG.le)
  have hB (s : StokesTriangleInteriorIncidence T) :
      let e := s.toMidpointEdge hI
      stokesVelocityForm D (e.transverseTest hfront).val (e.transverseTest hfront).val ≤ B :=
    (s.toMidpointEdge hI).transverseTest_energy_le_of_minAngle hfront hθ (hangle _) (hangle _)
  have hz : stokesVelocityForm D z.val z.val ≤ H * ‖u‖ ^ 2 := by
    have hcoeff := fluxCorrection_coefficients_le T hfront hI hθ hθ' hangle u hC.le
      (fun i K a => (hlocal T hreg hstars hangle (u i) (hu i) K).2 a)
    calc
      _ ≤ _ := stokesTriangleFluxCorrection_energy_le T hI hfront (u - w.val) hB
      _ ≤ _ := mul_le_mul_of_nonneg_left hcoeff (by dsimp only [B]; positivity)
      _ = H * stokesVelocityForm D u u := by dsimp only [H, b]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hA hH
  have hnorm (v : S) {r : ℝ} (hr : 0 ≤ r)
      (hv : stokesVelocityForm D v.val v.val ≤ r ^ 2 * ‖u‖ ^ 2) :
      ‖v‖ ≤ r / Real.sqrt α * ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, div_pow, Real.sq_sqrt hα.le, div_mul_eq_mul_div, le_div_iff₀ hα, mul_comm _ α]
    exact (hcoer v.val (stokesTriangleP2Velocity_le_zeroBoundary T hfront v.property)).trans hv
  have hw' := hnorm w hG.le hw
  have hz' := hnorm z (Real.sqrt_nonneg H) (by rwa [Real.sq_sqrt hH])
  exact (norm_add_le w z).trans ((add_le_add hw' hz').trans_eq (by ring))

variable [IsFiniteMeasure (volume.restrict (D : Set V))]

set_option maxHeartbeats 3700000 in
-- The continuous right inverse and the discrete transfer use the same volume restriction.
/-- The triangular analogue of the rectangular coarse test in (3.126) of
[elman2014finite]. The bound uses the full $H^1$ norm, which controls the
gradient seminorm. Negating the velocity gives the test for the book's
negative-divergence convention. -/
theorem stokesTriangle_coarseDivergenceTest_lipschitz
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ C > 0, ∀ (T : Triangulation D) (hfront : T.FrontierSubsetEdges),
      (∀ K, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T K)) →
      ∀ {A : Type*} (owner : T.elems → A) (p : stokesTriangleMacroPressure T owner),
        p.val ∈ stokesMeanZeroPressure D →
        ∃ v : stokesTriangleP2Velocity T hfront,
          ‖v‖ ≤ C * ‖p‖ ∧ stokesPressureForm D p.val v.val = ‖p‖ ^ 2 := by
  obtain ⟨L, hL, R, hR, hright⟩ := exists_stokesDivergenceRightInverse_lipschitzDomain hD hb hc
  obtain ⟨C, hC, htransfer⟩ := exists_stokesTriangleFortinTransfer_norm_le hD hb hθ hθ'
  refine ⟨C * L, mul_pos hC hL, ?_⟩
  intro T hfront hangle A owner p hp
  let hI := T.interiorEdgesSubset_of_regularOpen hD.interior_closure_eq
  let q : stokesMeanZeroPressure D := ⟨p.val, hp⟩
  let u := R q
  let v := stokesTriangleFortinTransfer T hI hfront u.val
  have hu (i : Fin 2) : T.traceL 2 p₂ (u.val i) = 0 := by
    have ht := (T.traceFamily hI).traceL_eq_zero_of_mem_zero p₂ (u.property i)
    rwa [T.traceFamily_traceL hI] at ht
  have hdiv : stokesDivergence D u.val = p.val := congrArg Subtype.val (hright q)
  have hnorm : ‖u‖ ≤ L * ‖p‖ :=
    (R.le_opNorm q).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg q))
  refine ⟨v, ?_, ?_⟩
  · exact (htransfer T hfront hI hangle u.val hu).trans
      ((mul_le_mul_of_nonneg_left hnorm hC.le).trans_eq (by ring))
  · rw [stokesTriangleFortinTransfer_macroPressure T hI hfront u.val hu owner p]
    change ⟪p.val, stokesDivergence D u.val⟫ = ‖p‖ ^ 2
    rw [hdiv, real_inner_self_eq_norm_sq]
    rfl

/-- **Sections 3.3.3 and 3.4.1** of [elman2014finite]. The actual triangular
Taylor–Hood pair satisfies a uniform pressure inf–sup bound under the
minimum angle and local macroelement cover estimates. The coarse pressure
test follows from the physical geometry and continuous divergence lifting. -/
theorem stokesTriangleP2P1_uniformInfSup_lipschitz
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ ρ σ : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) (hρ : 0 < ρ) (hσ : 0 < σ)
    (N K : ℕ) (hN : 0 < N) (hK : 0 < K) :
    ∃ β > 0, ∀ (T : Triangulation D) (hfront : T.FrontierSubsetEdges)
      {A E : Type*} [Finite A] [Fintype E] (G : StokesTriangleMacroelementCover T A E),
      (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) →
      (∀ e, let s := G.side e
        ‖s.tangent‖ * ‖(T.linearPart s.left).symm.toContinuousLinearMap‖ ≤ ρ ∧
          ‖s.tangent‖ * ‖(T.linearPart s.right).symm.toContinuousLinearMap‖ ≤ ρ) →
      (∀ i j, stokesTriangleTwiceArea T i ≤ σ * (G.side (G.row (i, j))).weight) →
      (∀ i, (G.incidentRows i).card ≤ N) →
      (∀ e, (G.assignedVertices e).card ≤ K) →
      ∀ p : stokesTriangleP1MeanZero T, β * ‖p‖ ≤
        ‖(stokesPressureForm D p.val).comp (stokesTriangleP2Velocity T hfront).subtypeL‖ := by
  obtain ⟨C, hC, hcoarse⟩ := stokesTriangle_coarseDivergenceTest_lipschitz hD hb hc hθ hθ'
  obtain ⟨β, hβ, hinf⟩ := stokesTriangleP2P1_uniformInfSup D hb hρ hσ hC.le N K hN hK
  refine ⟨β, hβ, ?_⟩
  intro T hfront A E _ _ G hangle hshape harea hcount hassign
  exact hinf T hfront G hshape harea hcount hassign (hcoarse T hfront hangle G.owner)

set_option maxHeartbeats 1400000 in
-- The identity-owner expansion and discrete pressure norm are elaborated together.
/-- **Section 3.3.3** of [elman2014finite]. The conforming quadratic velocity
and discontinuous cell-constant pressure pair is uniformly inf–sup stable
on triangles with a common angle bound. The pressure gauge is zero mean. -/
theorem stokesTriangleP2P0_uniformInfSup_lipschitz
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ β > 0, ∀ (T : Triangulation D) (hfront : T.FrontierSubsetEdges),
      (∀ K, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T K)) →
      ∀ p : stokesTriangleMacroPressure T id, p.val ∈ stokesMeanZeroPressure D →
        β * ‖p‖ ≤
          ‖(stokesPressureForm D p.val).comp (stokesTriangleP2Velocity T hfront).subtypeL‖ := by
  obtain ⟨C, hC, hcoarse⟩ := stokesTriangle_coarseDivergenceTest_lipschitz hD hb hc hθ hθ'
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro T hfront hangle p hp
  let F := (stokesPressureForm D p.val).comp (stokesTriangleP2Velocity T hfront).subtypeL
  change C⁻¹ * ‖p‖ ≤ ‖F‖
  obtain ⟨v, hv, hpair⟩ := hcoarse T hfront hangle id p hp
  have hf : F v = ‖p‖ ^ 2 := hpair
  have htest : ‖F v‖ = ‖p‖ ^ 2 := by rw [hf, Real.norm_of_nonneg (sq_nonneg _)]
  have hmul : ‖p‖ ^ 2 ≤ ‖F‖ * (C * ‖p‖) :=
    htest.symm.le.trans ((F.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
  by_cases hzero : ‖p‖ = 0
  · rw [hzero, mul_zero]
    exact norm_nonneg _
  have hpos := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hzero)
  rw [inv_mul_eq_div, div_le_iff₀ hC]
  rw [pow_two, ← mul_assoc] at hmul
  exact le_of_mul_le_mul_right hmul hpos

end
end ElmanSilvesterWathen.Chapter03
