/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.TriangleClementVertex
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodEdgeTests

/-!
# Elman, Silvester and Wathen, Chapter 3: Physical triangular divergence and incidence flux

This module accompanies Chapter 3 of [elman2014finite]. The outward physical normal flux through an
oriented triangle incidence, using the scalar weak trace of each velocity component.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter06 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {D : Opens V} (M : Triangulation D)

local notation "U" => StokesVelocity D
local notation "σ[" K "," a "]" => poissonTriangleIncidenceMeasure M K a
local notation "ℓ[" K "," a "]" => poissonTriangleIncidenceLength M K a
private def triangleIncidenceNormal (K : M.elems) (a : Fin 3) : V :=
  edgeNormal (K.val a) (K.val (a + 1)) (K.val (a + 2))

local notation "n[" K "," a "]" => triangleIncidenceNormal M K a

/-- The outward physical normal flux through an oriented triangle incidence,
using the scalar weak trace of each velocity component. -/
def stokesTriangleIncidenceFlux (K : M.elems) (a : Fin 3) (v : U) : ℝ :=
  ℓ[K,a] * ∑ i : Fin 2, n[K,a] i * poissonTriangleIncidenceMean M K a (v i)

private theorem stokesTriangleIncidenceFlux_eq_integral_sum (K : M.elems) (a : Fin 3)
    (v : U) :
    stokesTriangleIncidenceFlux M K a v =
      ∑ i : Fin 2, ∫ x, poissonTriangleIncidenceTraceL M K a (v i) x *
        n[K,a] i ∂σ[K,a] := by
  rw [stokesTriangleIncidenceFlux, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [poissonTriangleIncidenceMean, integral_mul_const]
  have hl := poissonTriangleIncidenceLength_pos M K a
  field_simp [hl.ne']

set_option maxHeartbeats 3600000 in
-- The volume divergence and the edge traces live over different restricted measures.
/-- The volume integral of the weak divergence on one cell equals the sum of
the three physical fluxes through its boundary incidences. -/
theorem stokesTriangle_integral_divergence_eq_incidenceFlux (K : M.elems) (v : U) :
    (∫ x in M.K K, stokesDivergence D v x) =
      ∑ a : Fin 3, stokesTriangleIncidenceFlux M K a v := by
  let w : StokesVelocity (M.Kopens K) :=
    WithLp.toLp 2 (fun i => triangulationRestrictH1 M K (v i))
  have hdiv : (stokesDivergence D v : V → ℝ) =ᵐ[volume.restrict (M.K K)]
      (stokesDivergence (M.Kopens K) w : V → ℝ) := by
    rw [stokesDivergence_apply, stokesDivergence_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    filter_upwards [
      ae_mono (Measure.restrict_mono (M.K_subset K) le_rfl)
        (Lp.coeFn_add (weakDeriv (v 0) (MultiIndexLE.single 0))
          (weakDeriv (v 1) (MultiIndexLE.single 1))),
      Lp.coeFn_add (weakDeriv (w 0) (MultiIndexLE.single 0))
        (weakDeriv (w 1) (MultiIndexLE.single 1)),
      weakDeriv_restrictL (M.Kopens_le K) (v 0) (MultiIndexLE.single 0),
      weakDeriv_restrictL (M.Kopens_le K) (v 1) (MultiIndexLE.single 1)]
      with x h₁ h₂ h₀ h₃
    change weakDeriv (w 0) (MultiIndexLE.single 0) x =
      weakDeriv (v 0) (MultiIndexLE.single 0) x at h₀
    change weakDeriv (w 1) (MultiIndexLE.single 1) x =
      weakDeriv (v 1) (MultiIndexLE.single 1) x at h₃
    rw [h₁, h₂, Pi.add_apply, Pi.add_apply, h₀, h₃]
  rw [integral_congr_ae hdiv]
  change (∫ x in (M.Kopens K : Set V), stokesDivergence (M.Kopens K) w x) = _
  rw [stokesDivergence_integral_eq_flux _ (M.elemTraceFamily K)]
  simp_rw [stokesTriangleIncidenceFlux_eq_integral_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f := (M.elemTraceL 2 p₂ K (v i) : V → ℝ)
  have hf : Integrable f (M.elemBoundaryData K).σ :=
    (Lp.memLp (M.elemTraceL 2 p₂ K (v i))).integrable (by norm_num)
  change (∫ x, triangleNormal (K.val 0) (K.val 1) (K.val 2) x i * f x
    ∂(M.elemBoundaryData K).σ) = _
  simp_rw [mul_comm (triangleNormal _ _ _ _ _)]
  change (∫ x, f x * triangleNormal (K.val 0) (K.val 1) (K.val 2) x i
    ∂triangleBoundaryMeasure (K.val 0) (K.val 1) (K.val 2)) = _
  rw [integral_mul_triangleNormal_apply (M.li K) hf]
  refine Finset.sum_congr rfl fun a _ => integral_congr_ae ?_
  filter_upwards [poissonTriangleIncidenceTraceL_ae_eq M K a (v i)] with x hx
  rw [hx]
  rfl

/-- The two incidences of an interior edge have equal and opposite fluxes. -/
theorem stokesTriangleIncidenceFlux_partner (hI : M.InteriorEdgesSubset)
    {K L : M.elems} {a b : Fin 3} (h : M.IsPartner K a L b) (v : U) :
    stokesTriangleIncidenceFlux M L b v = -stokesTriangleIncidenceFlux M K a v := by
  have hℓ : ℓ[L,b] = ℓ[K,a] := by
    have hm : σ[L,b] = σ[K,a] := h.edgeMeasure_eq
    rw [← poissonTriangleIncidenceMeasure_real_univ,
      ← poissonTriangleIncidenceMeasure_real_univ, hm]
  have hn : n[L,b] = -n[K,a] := h.edgeNormal_eq
  unfold stokesTriangleIncidenceFlux
  simp only [hℓ, hn, PiLp.neg_apply, neg_mul, poissonTriangleIncidenceMean_partner M hI h,
    Finset.sum_neg_distrib, mul_neg]

/-- An incidence flux is bounded by the square root of the physical edge
length times the sum of the component trace norms. -/
theorem stokesTriangleIncidenceFlux_abs_le (K : M.elems) (a : Fin 3) (v : U) :
    |stokesTriangleIncidenceFlux M K a v| ≤
      Real.sqrt ℓ[K,a] * ∑ i : Fin 2, ‖poissonTriangleIncidenceTraceL M K a (v i)‖ := by
  have hl := poissonTriangleIncidenceLength_pos M K a
  have hs := Real.sqrt_pos.2 hl
  have hn : ‖n[K,a]‖ = 1 := norm_edgeNormal
    ((linearIndependent_pair_iff_inner_perp_ne_zero _ _).mp (M.li_rot K a))
  have hmean (i : Fin 2) : |poissonTriangleIncidenceMean M K a (v i)| ≤
      ‖poissonTriangleIncidenceTraceL M K a (v i)‖ / Real.sqrt ℓ[K,a] := by
    have he := poissonTriangleIncidenceMean_sub_le M K a (v i) 0
    simpa [poissonTriangleEdgeConstant] using he
  rw [stokesTriangleIncidenceFlux, abs_mul, abs_of_pos hl, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hl.le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hni : |n[K,a] i| ≤ 1 := by
    simpa only [Real.norm_eq_abs, hn] using PiLp.norm_apply_le (p := 2) (n[K,a]) i
  rw [abs_mul]
  calc
    _ ≤ ℓ[K,a] * (1 * (‖poissonTriangleIncidenceTraceL M K a (v i)‖ / Real.sqrt ℓ[K,a])) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hni (hmean i) (abs_nonneg _) zero_le_one) hl.le
    _ = _ := by
      rw [one_mul, ← mul_div_assoc, div_eq_iff hs.ne']
      let t := ‖poissonTriangleIncidenceTraceL M K a (v i)‖
      change ℓ[K,a] * t = Real.sqrt ℓ[K,a] * t * Real.sqrt ℓ[K,a]
      calc
        _ = (Real.sqrt ℓ[K,a] * Real.sqrt ℓ[K,a]) * t :=
          congrArg (fun q : ℝ => q * t) (Real.mul_self_sqrt hl.le).symm
        _ = _ := by ring

/-- An oriented incidence of an interior physical triangle edge. -/
abbrev StokesTriangleInteriorIncidence := {s : M.elems × Fin 3 // ¬ M.IsBoundaryEdge s.1 s.2}

namespace StokesTriangleInteriorIncidence

variable {M}

local notation "Incidence" => StokesTriangleInteriorIncidence M

/-- The same interior side with its other cell taken as the first cell. -/
def partner (s : Incidence) : Incidence :=
  ⟨M.partner s.val.1 s.val.2 s.property,
    (M.isPartner_partner s.val.1 s.val.2 s.property).symm.not_isBoundaryEdge⟩

/-- The prescribed partner is the other incidence of the same side. -/
theorem isPartner (s : Incidence) :
    M.IsPartner s.val.1 s.val.2 s.partner.val.1 s.partner.val.2 :=
  M.isPartner_partner _ _ s.property

/-- Changing to the neighboring cell twice restores the original incidence. -/
theorem partner_involutive : Function.Involutive (partner (M := M)) := by
  intro s
  have he := M.partner_unique s.isPartner.symm s.partner.isPartner
  exact Subtype.ext (Prod.ext he.1 he.2)

set_option maxHeartbeats 2500000 in
-- The stored edge uses matching endpoints in the two cell numberings.
/-- Every interior incidence provides the physical midpoint test geometry
with exactly two incident cells. -/
def toMidpointEdge (s : Incidence) (hI : M.InteriorEdgesSubset) :
    StokesTriangleInteriorEdge M := by
  let K := s.val.1
  let a := s.val.2
  let L := s.partner.val.1
  let b := s.partner.val.2
  have h := s.isPartner
  have hp : ∃ p : Fin 3 × Fin 3, p.1 ≠ p.2 ∧
      L.val p.1 = K.val a ∧ L.val p.2 = K.val (a + 1) := by
    rcases h.2 with h | h
    · exact ⟨(b, b + 1), fin3_ne_add_one b, h.1.symm, h.2.symm⟩
    · exact ⟨(b + 1, b), (fin3_ne_add_one b).symm, h.1.symm, h.2.symm⟩
  let p := hp.choose
  have hm : midpoint ℝ (K.val a) (K.val (a + 1)) ∈
      openSegment ℝ (K.val a) (K.val (a + 1)) := midpoint_mem_openSegment _ _
  refine ⟨K, L, h.1.symm, a, a + 1, p.1, p.2, fin3_ne_add_one a, hp.choose_spec.1,
    hp.choose_spec.2.1, hp.choose_spec.2.2, hI K a s.property hm, ?_⟩
  intro J hj
  by_cases he : J = K
  · exact Or.inl he
  obtain ⟨i, j, hi, hj'⟩ := M.exists_eq_vertex_of_mem_closedK he hm hj
  have hij : i ≠ j := by
    intro e
    apply M.vertex_ne_vertex_add_one K a
    rw [hi, hj', e]
  obtain ⟨c, hc | hc⟩ := exists_fin3_of_ne hij
  · have hJ : M.IsPartner K a J c := ⟨he, Or.inl ⟨hc.1 ▸ hi, hc.2 ▸ hj'⟩⟩
    exact Or.inr (M.partner_unique h hJ).1
  · have hJ : M.IsPartner K a J c := ⟨he, Or.inr ⟨hc.1 ▸ hi, hc.2 ▸ hj'⟩⟩
    exact Or.inr (M.partner_unique h hJ).1

end StokesTriangleInteriorIncidence

/-- A homogeneous full trace implies zero outward flux on exterior sides. -/
theorem stokesTriangleIncidenceFlux_eq_zero_of_boundary {K : M.elems} {a : Fin 3}
    (h : M.IsBoundaryEdge K a) (v : U) (hv : ∀ i, M.traceL 2 p₂ (v i) = 0) :
    stokesTriangleIncidenceFlux M K a v = 0 := by
  rw [stokesTriangleIncidenceFlux_eq_integral_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [poissonTriangleIncidenceTraceL_eq_zero_of_boundary M h (v i) (hv i)]
  calc
    _ = ∫ _ : V, (0 : ℝ) ∂σ[K,a] := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero ℝ 2 σ[K,a]] with x hx
      have hz : ((0 : Lp ℝ 2 σ[K,a]) : V → ℝ) x = 0 := hx
      rw [hz, zero_mul]
    _ = 0 := by simp

set_option maxHeartbeats 3400000 in
-- Infer the same Sobolev types in the physical nodal and zero-trace polynomial realizations.
/-- Componentwise vertex averaging gives a conforming quadratic velocity test
through the inclusion of continuous homogeneous linear polynomials. -/
def stokesTriangleP1AveragingVelocity (hfront : M.FrontierSubsetEdges) (v : U) :
    stokesTriangleP2Velocity M hfront := by
  let w : U := WithLp.toLp 2 (fun i => (poissonTriangleP1AveragingInterpolant M (v i)).val)
  refine ⟨w, (mem_stokesTriangleP2Velocity_iff M hfront w).mpr (fun i => ?_)⟩
  let E := conformingTriangleP1 M
  let a := poissonTriangleP1AveragingData M (v i)
  let z := poissonTriangleP1AveragingInterpolant M (v i)
  have ha : EqOn a 0 (frontier (D : Set V)) := by
    intro x hx
    simp [a, poissonTriangleP1AveragingData, hx]
  have hpoly (j : Fin 3) : ∃ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ 2 ∧
      ∀ x, E.shape j x = MvPolynomial.eval (fun b => x b) q := by
    obtain ⟨q, hq, he⟩ := E.polynomial j
    exact ⟨q, hq.trans (by decide), he⟩
  have hz : EqOn (M.polySpaceRep 2 z) (M.globalInterp E.node E.shape a) (closure (D : Set V)) := by
    intro x hx
    obtain ⟨K, hK⟩ := mem_iUnion.mp (M.closure_eq_iUnion_closedK ▸ hx)
    have hg := globalNodalInterp_on_cell E (fun j => a j.val) K hK
    change M.polySpaceRep 2 z x = _ at hg
    rw [hg, M.globalInterp_eq_of_mem_closedK E.node E.shape E.conforming K a hK,
      M.localInterp_apply]
    rfl
  obtain ⟨f, hf, hfa⟩ := M.exists_mem_polySpaceZero_globalInterp 2 p₂
    E.conforming (fun j => (contDiff_baryCoord j).continuous)
    poissonP1_isEdgeUnisolvent hpoly hfront ha
  refine ⟨f, hf, ext_of_fn_ae_eq (hfa.trans ?_)⟩
  have he : (M.globalInterp E.node E.shape a) =ᵐ[volume.restrict (D : Set V)]
      M.polySpaceRep 2 z :=
    (ae_restrict_mem D.isOpen.measurableSet).mono fun x hx => (hz (subset_closure hx)).symm
  exact he.trans (M.fn_ae_eq_polySpaceRep 2 z).symm

end
end ElmanSilvesterWathen.Chapter03
