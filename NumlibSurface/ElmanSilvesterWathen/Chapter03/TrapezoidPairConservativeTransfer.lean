/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.QuadrilateralConservativeTransfer

/-! # Exact flux transfer on a nonaffine fitted trapezoid pair -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace Filter MeasureTheory MvPolynomial Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "LP" => Fin 2 → Fin 2
local notation "LV" => Fin 2 → Fin 3
local notation "μL" => OrthogonalPolynomial.legendreMeasure

/-- Summing the local bilinear pressure rows tests the integrated weak divergence
of an incident physical mapped Q₂ node on that cell. -/
theorem stokesBilinearCell_integratedDivergence_single {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonConvexQuadrilateralMesh Ω I) {n : ℕ} {w z : Fin n → ℝ}
    (hQ : Quadrature.IsExactOnMeasure μL w z 3) (hz : ∀ l, z l ∈ Icc (-1 : ℝ) 1)
    (e : I) (a : Fin 2) (r : LV) :
    (∫ x in (M.partition.cell e : Set V),
      stokesDivergence Ω (PiLp.single 2 a (stokesQuadrilateralQ2NodalVelocity M
        (M.q2Assembly.nodeIndex e r))) x) =
      -(∑ i : LP, stokesBilinearQ2Q1DivergenceGauss (M.vertex e) a w z i r) := by
  let μ := volume.restrict (M.partition.cell e : Set V)
  let ψ (i : LP) := stokesQuadrilateralQ1NodalPressure M (M.q1Assembly.nodeIndex e i)
  let d := weakDeriv
    (stokesQuadrilateralQ2NodalVelocity M (M.q2Assembly.nodeIndex e r)) (MultiIndexLE.single a)
  have ha : ∀ᵐ x ∂μ, ∑ i, ψ i x = 1 := by
    filter_upwards [ae_all_iff.2 (stokesQuadrilateralQ1NodalPressure_onCell M e)] with x hx
    have he (i : LP) : ψ i x =
        TensorLagrange.shape q1Axis i (quadrilateralReferenceCoords (M.strictConvex e) x).ofLp :=
      (hx i).trans (by simp only [quadrilateralMappedPolynomial, Function.comp_apply,
        evalBasis_basisFun, eval_quadrilateralTensorPolynomial])
    simp_rw [he]
    exact TensorLagrange.sum_shape q1Axis_injective _
  have hg (i : LP) :
      -(∫ x, ψ i x * d x ∂μ) = stokesBilinearQ2Q1DivergenceGauss (M.vertex e) a w z i r :=
    congrArg (fun A : Matrix LP LV ℝ => A i r)
      (stokesBilinearElementComponentDivergence_gauss M e a hQ hz)
  have hμ : μ ≤ volume.restrict (Ω : Set V) := Measure.restrict_mono (M.cell_le e) le_rfl
  rw [stokesDivergence_single, ← Finset.sum_neg_distrib]
  simp_rw [← hg, neg_neg]
  have hi (i : LP) : Integrable (fun x => ψ i x * d x) μ :=
    ((Lp.memLp (ψ i)).integrable_mul (Lp.memLp d)).mono_measure hμ
  rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  rw [← Finset.sum_mul, hx, one_mul]

private def sw (i : Fin 3) : ℝ := rectangleSimpsonWeight i / 3

private theorem sw_exact : Quadrature.IsExactOnMeasure μL sw rectangleSimpsonNode 3 := by
  intro p hp
  rw [OrthogonalPolynomial.integral_legendreMeasure,
    Quadrature.integral_eq_simpson_of_natDegree_le (by norm_num)
      (Polynomial.natDegree_le_of_degree_le hp)]
  norm_num [sw, rectangleSimpsonWeight, rectangleSimpsonNode, Fin.sum_univ_succ]
  ring

private theorem sw_nodes (i : Fin 3) : rectangleSimpsonNode i ∈ Icc (-1 : ℝ) 1 := by
  fin_cases i <;> norm_num [rectangleSimpsonNode]

local notation "D[" t "]" => trapezoidPairDomain t

variable {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))

local notation "P" => trapezoidPairMesh ht
local notation "K[" h "," e "]" =>
  (AffineCellPartition.cell
    (PoissonConvexQuadrilateralMesh.partition (trapezoidPairMesh h)) e : Set V)
local notation "B" => trapezoidPairBasis ht

private def seamHat : StokesVelocity D[t] := (B).velocityBasis (0, 2)

private theorem seamHat_mem : seamHat ht ∈ stokesQuadrilateralQ2VelocitySpace P := by
  unfold seamHat
  rw [trapezoidPair_velocityBasis_eq_freeBasis]
  intro a
  by_cases ha : a = 0
  · subst a
    rw [PiLp.single_eq_same]
    exact ⟨_, (((P).q2Assembly.basis (by decide)) (trapezoidPairFreeNodes ht 2)).property, rfl⟩
  · rw [PiLp.single_eq_of_ne 2 ha]
    exact (Submodule.map _ _).zero_mem

private def seamNode (e : Fin 2) : LV := if e = 0 then ![2, 1] else ![0, 1]

private def seamRows (t : ℝ) (e : Fin 2) : Fin 4 → ℝ :=
  if e = 0 then ![1 / 18, (5 - t) / 18, (5 + t) / 18, 1 / 18]
  else ![(-5 - t) / 18, -1 / 18, -1 / 18, (-5 + t) / 18]

/-- The actual homogeneous Q₂ seam test has signed cell fluxes (2/3,-2/3)
throughout the fitted trapezoid slope interval. -/
theorem trapezoidPair_sharedMidpoint_flux (e : Fin 2) :
    (∫ x in K[ht,e], stokesDivergence D[t] ((B).velocityBasis (0, 2)) x) =
      if e = 0 then (2 / 3 : ℝ) else -(2 / 3) := by
  have hnode : (B).velocityNode 2 = (P).q2Assembly.nodeIndex e (seamNode e) :=
    ((B).velocityIncidence e 2 (seamNode e)).mpr (by fin_cases e <;> rfl)
  rw [(B).velocityBasis_eq, hnode,
    stokesBilinearCell_integratedDivergence_single P sw_exact sw_nodes]
  have hsum (f : LP → ℝ) : ∑ i, f i = ∑ j : Fin 4, f (quadrilateralVertexIndex j) :=
    ((Equiv.ofBijective quadrilateralVertexIndex (by decide)).sum_comp f).symm
  rw [hsum]
  have hrow (i : Fin 4) : stokesBilinearQ2Q1DivergenceGauss ((P).vertex e) 0 sw
      rectangleSimpsonNode (quadrilateralVertexIndex i) (seamNode e) = -seamRows t e i := by
    fin_cases e
    · exact trapezoidPair_localRows ht 0 0 true i
    · exact trapezoidPair_localRows ht 1 0 true i
  simp_rw [hrow]
  fin_cases e <;> norm_num [seamRows, Fin.sum_univ_succ] <;> ring


include ht in
private theorem trapezoid_domain_subset_ball :
    (D[t] : Set V) ⊆ Metric.ball 0 3 := by
  intro x hx
  change ((-1 < x 0 ∧ x 0 < 1) ∧ 0 < x 1) ∧ x 1 - t * x 0 < 1 at hx
  have ht' : |t| ≤ (1 / 2 : ℝ) := abs_le.mpr ht
  have hx₀ : |x 0| < 1 := abs_lt.mpr hx.1.1
  have hx₁ : |x 1| < 2 := by
    rw [abs_of_nonneg hx.1.2.le]
    have h := mul_le_mul ht' hx₀.le (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← abs_mul] at h
    have htx := (le_abs_self (t * x 0)).trans h
    linarith [hx.2]
  rw [Metric.mem_ball, dist_zero_right]
  have he : ‖x‖ ^ 2 = |x 0| ^ 2 + |x 1| ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs]
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)).mp
  have h₀ := (sq_lt_sq₀ (abs_nonneg (x 0)) (by norm_num : (0 : ℝ) ≤ 1)).mpr hx₀
  have h₁ := (sq_lt_sq₀ (abs_nonneg (x 1)) (by norm_num : (0 : ℝ) ≤ 2)).mpr hx₁
  linarith

private theorem seamHat_norm_sq_le :
    ‖seamHat ht‖ ^ 2 ≤ 37 * stokesVelocityForm D[t] (seamHat ht) (seamHat ht) := by
  let v := (((P).q2Assembly.basis (by decide)) (trapezoidPairFreeNodes ht 2)).val
  have he : seamHat ht = PiLp.single 2 (0 : Fin 2) v.val :=
    trapezoidPair_velocityBasis_eq_freeBasis ht 0 2
  rw [he, PiLp.norm_single, stokesVelocityForm_single, ite_eq_left rfl,
    Elliptic.dirichletForm_self_eq]
  have h := SobolevEuclideanZero.norm_sq_le_sum_norm_weakDeriv_single_sq (d := 1)
    (by norm_num : (0 : ℝ) ≤ 3) (trapezoid_domain_subset_ball ht) v
  norm_num [Fin.sum_univ_two] at h
  exact h

private theorem seamHat_norm_uniform :
    ∃ C > 0, ∀ (t : ℝ) (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)), ‖seamHat ht‖ ≤ C := by
  let S := Icc (-(1 / 2) : ℝ) (1 / 2)
  let J := ↥S
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let M (j : J) := trapezoidPairMesh j.property
  let B' (j : J) := trapezoidPairBasis j.property
  have hv : ∀ (j : J) e k r, (B' j).velocityNode k = (M j).q2Assembly.nodeIndex e r ↔
      trapezoidPairVelocityIncidence e k r := fun j => (B' j).velocityIncidence
  have hvertices (e : Fin 2) : ContinuousOn (fun j : J => (M j).vertex e) univ :=
    ((continuous_pi_iff.mp trapezoidPairVertex_continuous e).comp
      continuous_subtype_val).continuousOn
  have hE := stokesBilinearMacroelement_continuousOn_velocityEnergy isCompact_univ M
    (fun j => (B' j).velocityNode) trapezoidPairVelocityIncidence hvertices hv 2 2
  have hpair (j : J) : stokesVelocityForm D[j.val]
      (seamHat j.property) (seamHat j.property) =
        Elliptic.dirichletForm D[j.val]
          (stokesQuadrilateralQ2NodalVelocity (M j) ((B' j).velocityNode 2))
          (stokesQuadrilateralQ2NodalVelocity (M j) ((B' j).velocityNode 2)) := by
    unfold seamHat
    rw [(trapezoidPairBasis j.property).velocityBasis_eq, stokesVelocityForm_single,
      ite_eq_left rfl]
  have hc : Continuous (fun j : J => stokesVelocityForm D[j.val]
      (seamHat j.property) (seamHat j.property)) := by
    rw [← continuousOn_univ]
    simp_rw [hpair]
    exact hE
  obtain ⟨E, hE⟩ := (isCompact_range hc).bddAbove
  refine ⟨Real.sqrt (37 * max E 0) + 1, by positivity, fun t ht => ?_⟩
  have hle : stokesVelocityForm D[t] (seamHat ht) (seamHat ht) ≤ max E 0 :=
    (hE ⟨⟨t, ht⟩, rfl⟩).trans (le_max_left _ _)
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  exact (seamHat_norm_sq_le ht).trans (mul_le_mul_of_nonneg_left hle (by norm_num))

private theorem pair_flux_sum_zero (u : stokesZeroBoundaryVelocity D[t]) :
    (∑ e : Fin 2, ∫ x in K[ht,e], stokesDivergence D[t] u x) = 0 := by
  let _ := trapezoidPair_finiteMeasure ht
  have hi : Integrable (stokesDivergence D[t] u : V → ℝ) (volume.restrict (D[t] : Set V)) :=
    (Lp.memLp _).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let μ (e : Fin 2) := volume.restrict K[ht,e]
  have hs := integral_finsetSum_measure (μ := μ) (s := Finset.univ)
    (fun e _ => hi.mono_measure (Measure.restrict_mono ((P).partition.cell_le e) le_rfl))
  have hm : volume.restrict (D[t] : Set V) = ∑ e : Fin 2, μ e :=
    (P).partition.volume_restrict_eq_sum
  refine hs.symm.trans ?_
  rw [← hm]
  exact (mem_stokesMeanZeroPressure D[t] _).mp
    (stokesDivergence_mem_meanZero_of_zeroBoundary (d := 0) u)

private def leftMoment : stokesZeroBoundaryVelocity D[t] →L[ℝ] ℝ :=
  let _ := trapezoidPair_finiteMeasure ht
  (stokesIntegratedDivergenceL ((P).partition.cell 0)).comp
    (stokesZeroBoundaryVelocity D[t]).subtypeL

private theorem leftMoment_apply (u : stokesZeroBoundaryVelocity D[t]) :
    leftMoment ht u = ∫ x in K[ht,0], stokesDivergence D[t] u x := by
  let _ := trapezoidPair_finiteMeasure ht
  exact stokesIntegratedDivergenceL_apply ((P).cell_le 0) u

set_option maxHeartbeats 850000 in
-- The indicator norm and the vector divergence bound elaborate on dependent physical domains.
private theorem leftMoment_norm_le (u : stokesZeroBoundaryVelocity D[t]) :
    ‖leftMoment ht u‖ ≤
      (2 * Real.sqrt ((volume (Metric.ball (0 : V) 3)).toReal)) * ‖u‖ := by
  let _ := trapezoidPair_finiteMeasure ht
  let μ := volume.restrict (D[t] : Set V)
  let p : StokesPressure D[t] :=
    indicatorConstLp 2 ((P).partition.cell 0).isOpen.measurableSet (measure_lt_top μ K[ht,0]).ne 1
  have hp : ‖p‖ ≤ Real.sqrt ((volume (Metric.ball (0 : V) 3)).toReal) := by
    change ‖indicatorConstLp 2 ((P).partition.cell 0).isOpen.measurableSet
      (measure_lt_top μ K[ht,0]).ne (1 : ℝ)‖ ≤ _
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp only [Real.norm_eq_abs, abs_one, one_mul, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
    have hsub : K[ht,0] ⊆ Metric.ball 0 3 :=
      fun _ hx => trapezoid_domain_subset_ball ht ((P).partition.cell_le 0 hx)
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono ((Metric.isBounded_ball (x := (0 : V)) (r := 3)).measure_lt_top).ne
        (measure_mono hsub |>.trans' (Measure.restrict_le_self (s := (D[t] : Set V)) K[ht,0])))
      (by norm_num)
  have hd : ‖stokesDivergence D[t] u‖ ≤ 2 * ‖u‖ := by
    rw [stokesDivergence_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 2, ‖u‖ := Finset.sum_le_sum fun a _ =>
        (norm_weakDeriv_single_le_gradNorm _ _).trans ((gradNorm_le_norm _).trans
          (PiLp.norm_apply_le (u : StokesVelocity D[t]) a))
      _ = _ := by rw [Fin.sum_univ_two, two_mul]
  change ‖⟪p, stokesDivergence D[t] u⟫_ℝ‖ ≤ _
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm p _).trans
    ((mul_le_mul hp hd (norm_nonneg _) (by positivity)).trans_eq (by ring))

private def seamLift : stokesQuadrilateralQ2VelocitySpace P :=
  ⟨seamHat ht, seamHat_mem ht⟩

private def pairTransfer :
    stokesZeroBoundaryVelocity D[t] →L[ℝ] stokesQuadrilateralQ2VelocitySpace P :=
  (((3 / 2 : ℝ) • leftMoment ht)).smulRight (seamLift ht)

private theorem pairTransfer_moment (u : stokesZeroBoundaryVelocity D[t]) (e : Fin 2) :
    (∫ x in K[ht,e], stokesDivergence D[t] (pairTransfer ht u) x) =
      ∫ x in K[ht,e], stokesDivergence D[t] u x := by
  let _ := trapezoidPair_finiteMeasure ht
  let L (e : Fin 2) : StokesVelocity D[t] →L[ℝ] ℝ :=
    stokesIntegratedDivergenceL ((P).partition.cell e)
  have he (j : Fin 2) (v : StokesVelocity D[t]) :
      L j v = ∫ x in K[ht,j], stokesDivergence D[t] v x :=
    stokesIntegratedDivergenceL_apply ((P).cell_le j) v
  have hrow : L e (seamHat ht) = if e = 0 then (2 / 3 : ℝ) else -(2 / 3) := by
    rw [he e]
    exact trapezoidPair_sharedMidpoint_flux ht e
  rw [← he e (pairTransfer ht u : StokesVelocity D[t]), ← he e (u : StokesVelocity D[t])]
  change L e (((3 / 2 : ℝ) * leftMoment ht u) • seamHat ht) = _
  rw [map_smul, smul_eq_mul, hrow, leftMoment_apply]
  fin_cases e
  · norm_num
    rw [he (0 : Fin 2)]
    ring
  · have hz := pair_flux_sum_zero ht u
    rw [Fin.sum_univ_two] at hz
    norm_num
    rw [he (1 : Fin 2)]
    linarith

set_option maxHeartbeats 850000 in
-- Norm estimates pass through the Sobolev and fitted nodal velocity subtypes.
/-- The entire compact fitted trapezoid family admits a bounded linear
homogeneous mapped Q₂ transfer conserving both actual weak divergence
integrals. The bound is uniform in the slope, including both endpoints. -/
theorem trapezoidPair_uniform_conservativeTransfer :
    ∃ C > 0, ∀ (t : ℝ) (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)),
      ∃ T : stokesZeroBoundaryVelocity D[t] →L[ℝ]
          stokesQuadrilateralQ2VelocitySpace (trapezoidPairMesh ht),
        (∀ u, ‖T u‖ ≤ C * ‖u‖) ∧
        ∀ u (e : Fin 2), (∫ x in K[ht,e], stokesDivergence D[t] (T u) x) =
          ∫ x in K[ht,e], stokesDivergence D[t] u x := by
  obtain ⟨C, hC, hCnorm⟩ := seamHat_norm_uniform
  let R := Real.sqrt ((volume (Metric.ball (0 : V) 3)).toReal)
  refine ⟨3 * R * C + 1, by positivity, fun t ht => ⟨pairTransfer ht, ?_, pairTransfer_moment ht⟩⟩
  intro u
  change ‖((3 / 2 : ℝ) * leftMoment ht u) • seamLift ht‖ ≤ _
  rw [norm_smul, norm_mul, show ‖(3 / 2 : ℝ)‖ = 3 / 2 by norm_num]
  change (3 / 2 : ℝ) * ‖leftMoment ht u‖ * ‖seamHat ht‖ ≤ _
  calc
    _ ≤ (3 / 2 : ℝ) * ((2 * R) * ‖u‖) * C := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (leftMoment_norm_le ht u) (by norm_num))
        (hCnorm t ht) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [show (3 / 2 : ℝ) * (2 * R * ‖u‖) * C = (3 * R * C) * ‖u‖ by ring]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

section Embedded

variable {Ω U : Opens V} {I J : Type*} [Finite I] [Finite J]
  {M : PoissonConvexQuadrilateralMesh Ω I} {N : PoissonConvexQuadrilateralMesh U J}
  (E : StokesQuadrilateralPatchEmbedding M N)

set_option maxHeartbeats 1200000 in
-- Compare the restrictions of the same ambient weak divergence representative.
/-- For a matching fitted patch, the physical weak divergence integrals
of a zero-extended test are the local cell integrals on the embedded cells
and zero on every other fine cell. -/
theorem StokesQuadrilateralPatchEmbedding.zeroExtension_cellDivergence
    (v : stokesZeroBoundaryVelocity U) :
    (∀ j, (∫ x in (M.partition.cell (E.fine j) : Set V),
      stokesDivergence Ω (stokesZeroExtension E.domain_le v) x) =
        ∫ x in (N.partition.cell j : Set V), stokesDivergence U v x) ∧
    ∀ i ∉ range E.fine, (∫ x in (M.partition.cell i : Set V),
      stokesDivergence Ω (stokesZeroExtension E.domain_le v) x) = 0 := by
  have hc (j : J) : M.partition.cell (E.fine j) = N.partition.cell j := by
    change quadrilateralOpenCell (M.vertex (E.fine j)) = quadrilateralOpenCell (N.vertex j)
    rw [E.vertex_eq]
  have hdiv := stokesDivergence_zeroExtension E.domain_le v
  constructor
  · intro j
    rw [hc]
    apply integral_congr_ae
    have hs : N.partition.cell j ≤ Ω := (N.partition.cell_le j).trans E.domain_le
    filter_upwards [hdiv.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl)),
      ae_restrict_mem (N.partition.cell j).isOpen.measurableSet] with x hx hmem
    exact hx.trans (indicator_of_mem (N.partition.cell_le j hmem) _)
  · intro i hi
    have hz : (∫ _ in (M.partition.cell i : Set V), (0 : ℝ)) = 0 := integral_zero _ _
    refine Eq.trans (integral_congr_ae ?_) hz
    filter_upwards [hdiv.filter_mono (ae_mono (Measure.restrict_mono
      (M.partition.cell_le i) le_rfl)),
      ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx hmem
    refine hx.trans (indicator_of_notMem (fun hU => ?_) _)
    have hclosure : x ∈ closure (U : Set V) := subset_closure hU
    rw [N.partition.closure_eq] at hclosure
    obtain ⟨j, hj⟩ := mem_iUnion.mp hclosure
    have hne : i ≠ E.fine j := fun h => hi ⟨j, h.symm⟩
    have hd := (M.partition.cell_disjoint hne).closure_right (M.partition.cell i).isOpen
    rw [hc] at hd
    exact Set.disjoint_left.mp hd hmem hj

end Embedded

/-- The normalized trapezoid seam test extends into any fitted ambient
Q₂ mesh containing that pair with matching charts. Its two-cell flux
vector and uniform H¹ bound survive the physical zero extension. -/
theorem trapezoidPair_uniform_embedded_seamLift :
    ∃ C > 0, ∀ (t : ℝ) (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
      {Ω : Opens V} {I : Type*} [Finite I] {M : PoissonConvexQuadrilateralMesh Ω I}
      (E : StokesQuadrilateralPatchEmbedding M (trapezoidPairMesh ht)),
      ∃ v : stokesQuadrilateralQ2VelocitySpace M, ‖v‖ ≤ C ∧
        (∀ e : Fin 2, (∫ x in (M.partition.cell (E.fine e) : Set V),
          stokesDivergence Ω v x) = if e = 0 then (2 / 3 : ℝ) else -(2 / 3)) ∧
        ∀ i ∉ range E.fine, (∫ x in (M.partition.cell i : Set V), stokesDivergence Ω v x) = 0 := by
  obtain ⟨C, hC, hnorm⟩ := seamHat_norm_uniform
  refine ⟨C, hC, fun t ht Ω I _ M E => ?_⟩
  let w : stokesZeroBoundaryVelocity D[t] := ⟨seamHat ht, fun a => by
    obtain ⟨z, _, hz⟩ := seamHat_mem ht a
    change z.val = seamHat ht a at hz
    exact hz ▸ z.property⟩
  let v := stokesZeroExtension E.domain_le w
  have hmem : (v : StokesVelocity Ω) ∈ stokesQuadrilateralQ2VelocitySpace M :=
    E.stokesZeroExtension_mem w (seamHat_mem ht)
  have hm := E.zeroExtension_cellDivergence w
  exact ⟨⟨v, hmem⟩, (norm_stokesZeroExtension_apply_le E.domain_le w).trans (hnorm t ht),
    fun e => (hm.1 e).trans (trapezoidPair_sharedMidpoint_flux ht e), hm.2⟩

end
end ElmanSilvesterWathen.Chapter03
