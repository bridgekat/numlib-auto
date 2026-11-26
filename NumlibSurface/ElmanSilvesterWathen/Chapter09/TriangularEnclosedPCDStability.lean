/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzExtension
import NumlibSurface.ElmanSilvesterWathen.Chapter04.TriangularTaylorHoodSchur
import NumlibSurface.ElmanSilvesterWathen.Chapter09.TriangularEnclosedPCDPressure

/-!
# Enclosed triangular PCD pressure bounds and the physical Stokes gauge
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 EuclideanSpace Matrix MeasureTheory Module Set
  SobolevMultiIndex TopologicalSpace
open scoped Matrix ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)

variable {D : Opens V} (T : Triangulation D)

local notation "E" => conformingTriangleP1 T
local notation "Node" => TriangleGlobalNode T (ConformingTriangleElement.node E)

/-- When the full Stokes Schur kernel is hydrostatic, its mass-orthogonal
gauge is exactly the physical volume gauge of the auxiliary PCD pressures. -/
theorem triangularPCDVolumeGauge_eq_stokesSchurGauge (hfront : T.FrontierSubsetEdges)
    (S : Matrix Node Node ℝ) (hS : S.mulVecLin.ker = ℝ ∙ (1 : Node → ℝ)) :
    triangularPCDVolumeGauge T =
      stokesSchurGauge S (stokesTriangleTaylorHoodFullMatrices T hfront).pressureMass := by
  ext q
  rw [mem_triangularPCDVolumeGauge, mem_stokesSchurGauge, ← triangularPCDMass_eq_stokes T hfront]
  constructor
  · intro h k hk
    have hk' : k ∈ S.mulVecLin.ker := LinearMap.mem_ker.mpr hk
    rw [hS, Submodule.mem_span_singleton] at hk'
    obtain ⟨c, rfl⟩ := hk'
    rw [smul_dotProduct, h, smul_zero]
  · intro h
    apply h 1
    change (1 : Node → ℝ) ∈ S.mulVecLin.ker
    rw [hS]
    exact Submodule.mem_span_singleton_self _

set_option maxHeartbeats 2600000 in
-- Match the actual velocity and pressure coefficient types at the physical gauge.
/-- The full assembled triangular Taylor–Hood Stokes Schur comparison holds
on the same physical volume representative space as the quotient PCD.
The lower constant is uniform under a fixed minimum angle and the
connected three-cell-cover hypotheses. -/
theorem triangularPCDVolumeGauge_stokesSchur_uniform [IsFiniteMeasure μ[D]]
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ β > 0, ∀ (M : Triangulation D) (hfront : M.FrontierSubsetEdges),
      (stokesTriangleDualGraph M).Connected → 3 ≤ Fintype.card M.elems →
      (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M i)) →
      let K := stokesTriangleTaylorHoodFullMatrices M hfront
      let S := Chapter04.stokesPressureSchur K.velocity K.divergence 0
      K.velocity.PosDef ∧
      (∀ q ∈ triangularPCDVolumeGauge M,
        β ^ 2 * (q ⬝ᵥ (triangularPCDMass M *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q)) ∧
      (∀ q, q ⬝ᵥ (S *ᵥ q) ≤ q ⬝ᵥ (triangularPCDMass M *ᵥ q)) := by
  obtain ⟨β, hβ, hmesh⟩ := stokesTriangleTaylorHoodFullSchur_uniform hD hb hc hθ hθ'
  refine ⟨β, hβ, ?_⟩
  intro M hfront hconn hcard hangle K S
  obtain ⟨hA, _, hlo, hhi, _⟩ := hmesh M hfront hconn hcard hangle
  have hk : S.mulVecLin.ker = ℝ ∙ (1 : TriangleGlobalNode M (conformingTriangleP1 M).node → ℝ) :=
    (stokesTriangleTaylorHoodFullSchur_kernel M hfront hD hb hc hθ hθ' hconn hcard hangle).2
  have hg := triangularPCDVolumeGauge_eq_stokesSchurGauge M hfront S hk
  have hQ : triangularPCDMass M = K.pressureMass := triangularPCDMass_eq_stokes M hfront
  rw [hg, hQ]
  exact ⟨hA, hlo, hhi⟩

/-- A fixed bounded connected Lipschitz enclosure supplies a volume-mean
Poincaré constant independently of the discrete pressure space. -/
theorem enclosedPCD_volumeMean_poincare_lipschitz (D : Opens V) [IsFiniteMeasure μ[D]]
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) :
    ∃ C > 0, ∀ u : H[D], poissonVolumeValue u ∈ stokesMeanZeroPressure D →
      ‖poissonVolumeValue u‖ ≤ C * gradNorm u := by
  let m : H[D] →L[ℝ] ℝ := (innerSL ℝ (stokesConstantPressure D)).comp poissonVolumeValue
  let q : Seminorm ℝ H[D] := (normSeminorm ℝ ℝ).comp m.toLinearMap
  have hq (u : H[D]) : q u = ‖m u‖ := rfl
  have hcompact := SobolevEuclidean.isCompactEmbedding_toLp_self_of_isSobolevExtensionDomain
    (p := (2 : NNReal)) (hD.isSobolevExtensionDomain_two hb) hb.measure_lt_top.ne
  rw [toLpₗ_self] at hcompact
  have hzero (u : H[D])
      (hu : topSeminorm ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 D volume u = 0)
      (hm : m u = 0) : u = 0 := by
    have hp := (topSeminorm_eq_zero_iff u).mp hu
    obtain ⟨c, hc'⟩ := exists_ae_eq_add_const_of_forall_fderiv_apply_ae_eq hc.isPreconnected u
      (g := fun _ => 0) contDiff_const (fun i => by
        rw [hp ⟨MultiIndexLE.singleLE i, by simp [MultiIndexLE.singleLE]⟩]
        filter_upwards [Lp.coeFn_zero ℝ 2 μ[D]] with x hx
        simpa using hx.symm)
    simp only [zero_add] at hc'
    have hi : (∫ x, fn u x ∂μ[D]) = 0 :=
      (stokesConstantPressure_inner D (poissonVolumeValue u)).symm.trans hm
    rw [integral_congr_ae hc', integral_const, Measure.real, Measure.restrict_apply_univ,
      smul_eq_mul] at hi
    have hvol : 0 < (volume (D : Set V)).toReal :=
      ENNReal.toReal_pos (D.isOpen.measure_pos volume hc.nonempty).ne' hb.measure_lt_top.ne
    have hn := (mul_eq_zero.mp hi).resolve_left hvol.ne'
    apply SobolevMultiIndex.ext_of_fn_ae_eq
    rw [hn] at hc'
    exact hc'.trans SobolevMultiIndex.fn_zero.symm
  obtain ⟨C, hC, hbound⟩ := exists_norm_le_topSeminorm_add_sum_of_isCompactEmbedding
    ENNReal.ofNat_ne_top
    (SobolevEuclidean.isCompactEmbedding_toLowerOrderL_of_isCompactEmbedding_fnL hcompact 0)
    (fun _ : Unit => q) (fun _ => by simpa only [← hq] using m.continuous.norm)
    (fun u hu hz => hzero u hu (norm_eq_zero.mp (by simpa only [hq] using hz ())))
  refine ⟨C, hC, fun u hu => (norm_fnL_apply_le u).trans ?_⟩
  have hm : m u = 0 := hu
  have hs := hbound u
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul, hq, hm, norm_zero,
    add_zero] at hs
  exact hs.trans_eq (congrArg (C * ·) (topSeminorm_one_eq_gradNorm u))

section TransportBounds

local notation "φ" => globalNodalBasis E
local notation "Gauge" => triangularPCDVolumeGauge T
local macro "massNorm" ppSpace T:term:max ppSpace x:term:max : term =>
  `(√($x ⬝ᵥ (triangularPCDMass $T *ᵥ $x)))
local macro "gradEnergy" ppSpace T:term:max ppSpace x:term:max : term =>
  `(√($x ⬝ᵥ (triangularPCDLaplacian $T *ᵥ $x)))

private theorem triangularPCDPressureVolume_meanZero [IsFiniteMeasure μ[D]] (p : Gauge) :
    poissonVolumeValue ((φ).equivFun.symm p.val : H[D]) ∈ stokesMeanZeroPressure D := by
  rw [mem_stokesMeanZeroPressure]
  exact (triangularPCDIntegral_eq T p.val).symm.trans p.property

private theorem triangularPCDTransport_mass_poincare [IsFiniteMeasure μ[D]] {C : ℝ}
    (hP : ∀ u : H[D], poissonVolumeValue u ∈ stokesMeanZeroPressure D →
      ‖poissonVolumeValue u‖ ≤ C * gradNorm u) (p : Gauge) :
    massNorm T p.val ≤ C * gradEnergy T p.val := by
  rw [triangularPCDMass_norm, triangularPCDLaplacian,
    show pressureLaplacianMatrix D (fun i => (φ i : H[D])) = poissonStiffness φ from rfl,
    poissonStiffness_quadratic, Real.sqrt_sq (gradNorm_nonneg _)]
  have hsum : ((φ).equivFun.symm p.val : H[D]) = ∑ i, p.val i • (φ i : H[D]) := by
    rw [Basis.equivFun_symm_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul]
  rw [← hsum]
  exact hP _ (triangularPCDPressureVolume_meanZero T p)

private theorem triangularPCDMass_norm_add (x y : Node → ℝ) :
    massNorm T (x + y) ≤ massNorm T x + massNorm T y := by
  simp only [triangularPCDMass_norm]
  have h : ((φ).equivFun.symm (x + y) : H[D]) =
      ((φ).equivFun.symm x : H[D]) + ((φ).equivFun.symm y : H[D]) := by
    rw [map_add]
    rfl
  rw [h, map_add]
  exact norm_add_le _ _

private theorem triangularPCDMass_norm_smul (ν : ℝ) (hν : 0 ≤ ν) (x : Node → ℝ) :
    massNorm T (ν • x) = ν * massNorm T x := by
  simp only [triangularPCDMass_norm, map_smul, Submodule.coe_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hν]

private theorem triangularPCDMass_norm_neg (x : Node → ℝ) :
    massNorm T (-x) = massNorm T x := by
  simp only [triangularPCDMass_norm, map_neg, Submodule.coe_neg, norm_neg]

private theorem triangularPCDTransport_correction [IsFiniteMeasure μ[D]]
    {B : BoundaryData D} (tr : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity 2 2 D)
    (W : EnclosedPCDWind B) {ν C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hP : ∀ u : H[D], poissonVolumeValue u ∈ stokesMeanZeroPressure D →
      ‖poissonVolumeValue u‖ ≤ C * gradNorm u) (z : Gauge) (p : Node → ℝ)
    (hz : α * (z.val ⬝ᵥ (triangularPCDLaplacian T *ᵥ z.val)) =
      z.val ⬝ᵥ ((triangularPCDOseen T ν W - ν • triangularPCDLaplacian T) *ᵥ p)) :
    massNorm T z.val ≤ (C * ‖W.toLp‖ / α) * massNorm T p := by
  let a := gradEnergy T z.val
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hP' := triangularPCDTransport_mass_poincare T hP z
  change massNorm T z.val ≤ C * a at hP'
  rcases ha.eq_or_lt with ha₀ | haPos
  · rw [← ha₀, mul_zero] at hP'
    exact hP'.trans (by positivity)
  · have hA : z.val ⬝ᵥ (triangularPCDLaplacian T *ᵥ z.val) = a ^ 2 := by
      change z.val ⬝ᵥ (poissonStiffness φ *ᵥ z.val) = a ^ 2
      exact (Real.sq_sqrt (by
        rw [poissonStiffness_quadratic]
        positivity)).symm
    have hconv : |z.val ⬝ᵥ
        ((triangularPCDOseen T ν W - ν • triangularPCDLaplacian T) *ᵥ p)| ≤
        ‖W.toLp‖ * a * massNorm T p :=
      enclosedPCD_pressure_convection_mixedBound D tr hd W φ ν z.val p
    have haux : α * a ≤ ‖W.toLp‖ * massNorm T p := by
      apply le_of_mul_le_mul_right _ haPos
      calc
        (α * a) * a = α * (z.val ⬝ᵥ (triangularPCDLaplacian T *ᵥ z.val)) := by rw [hA]; ring
        _ ≤ _ := (hz.le.trans (le_abs_self _)).trans (hconv.trans_eq (by ring))
    have ha' : a ≤ ‖W.toLp‖ * massNorm T p / α := (le_div_iff₀ hα).mpr
      (by rwa [mul_comm])
    calc
      massNorm T z.val ≤ C * a := hP'
      _ ≤ C * (‖W.toLp‖ * massNorm T p / α) := mul_le_mul_of_nonneg_left ha' hC
      _ = _ := by ring

/-- The quotient pressure correction $A_p^{-1}F_p-νI$ is bounded in the
physical pressure mass norm by the Poincaré number times the wind norm. -/
theorem triangularPCDTransport_sub_viscosity_massBound [IsFiniteMeasure μ[D]]
    [Nonempty (TriangleGlobalNode T (conformingTriangleP1 T).node)]
    (hc : IsPreconnected (D : Set V)) {B : BoundaryData D} (tr : B.TraceFamily)
    (hd : SobolevEuclidean.HasSmoothDensity 2 2 D) (W : EnclosedPCDWind B)
    {ν C : ℝ} (hν : 0 < ν) (hC : 0 ≤ C)
    (hP : ∀ u : H[D], poissonVolumeValue u ∈ stokesMeanZeroPressure D →
      ‖poissonVolumeValue u‖ ≤ C * gradNorm u) (x : Gauge) :
    let y := triangularPCDTransportEquiv T hc tr hd W hν x
    massNorm T (y.val - ν • x.val) ≤ (C * ‖W.toLp‖) * massNorm T x.val := by
  intro y
  let A := triangularPCDLaplacian T
  let F := triangularPCDOseen T ν W
  let z : Gauge := y - ν • x
  have h : A *ᵥ y.val = F *ᵥ x.val :=
    triangularPCDTransportEquiv_apply_eq T hc tr hd W hν x
  have hz : A *ᵥ z.val = (F - ν • A) *ᵥ x.val := by
    change A *ᵥ (y.val - ν • x.val) = _
    rw [mulVec_sub, mulVec_smul, sub_mulVec, smul_mulVec, h]
  have hcor := triangularPCDTransport_correction T tr hd W hC zero_lt_one hP z x.val
    ((one_mul _).trans (congrArg (z.val ⬝ᵥ ·) hz))
  simpa only [z, Submodule.coe_sub, Submodule.coe_smul, div_one] using hcor

set_option maxHeartbeats 2600000 in
-- The test in both correction equations is the same physical zero-mean pressure.
/-- **Section 9.2.2** of [elman2014finite]. The actual quotient transport
$A_p^{-1} F_p$ has two-sided mass bounds on a fixed connected Lipschitz
enclosure, uniformly over its conforming triangular meshes. The only wind
dependence is the essential supremum norm of the conservative tangential wind. -/
theorem triangularPCDTransport_uniform_massBounds [IsFiniteMeasure μ[D]]
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) :
    ∃ C > 0, ∀ (M : Triangulation D)
      [Nonempty (TriangleGlobalNode M (conformingTriangleP1 M).node)]
      {B : BoundaryData D} (tr : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity 2 2 D)
      (W : EnclosedPCDWind B) {ν : ℝ} (hν : 0 < ν) (x : triangularPCDVolumeGauge M),
      let y := triangularPCDTransportEquiv M hc.isPreconnected tr hd W hν x
      (ν / (1 + C * ‖W.toLp‖ / ν)) * massNorm M x.val ≤ massNorm M y.val ∧
      massNorm M y.val ≤ (ν + C * ‖W.toLp‖) * massNorm M x.val := by
  obtain ⟨C, hC, hP⟩ := enclosedPCD_volumeMean_poincare_lipschitz D hD hb hc
  refine ⟨C, hC, ?_⟩
  intro M _ B tr hd W ν hν x y
  let A := triangularPCDLaplacian M
  let F := triangularPCDOseen M ν W
  let z : triangularPCDVolumeGauge M := y - ν • x
  have hold : A *ᵥ y.val = F *ᵥ x.val :=
    triangularPCDTransportEquiv_apply_eq M hc.isPreconnected tr hd W hν x
  have hzi : F *ᵥ z.val = (F - ν • A) *ᵥ y.val := by
    change F *ᵥ (y.val - ν • x.val) = _
    rw [mulVec_sub, mulVec_smul, sub_mulVec, smul_mulVec, hold]
  have hen : z.val ⬝ᵥ (F *ᵥ z.val) = ν * (z.val ⬝ᵥ (A *ᵥ z.val)) :=
    enclosedPCD_oseen_energy tr hd W ν
      (fun i => (globalNodalBasis (conformingTriangleP1 M) i : H[D])) z.val
  have hlo := triangularPCDTransport_correction M tr hd W hC.le hν hP z y.val
    (hen.symm.trans (congrArg (z.val ⬝ᵥ ·) hzi))
  have hhi := triangularPCDTransport_sub_viscosity_massBound M hc.isPreconnected tr hd W hν
    hC.le hP x
  constructor
  · have hx : ν • x.val = y.val + -z.val := by
      change ν • x.val = y.val + -(y.val - ν • x.val)
      abel
    have h : ν * massNorm M x.val ≤ (1 + C * ‖W.toLp‖ / ν) * massNorm M y.val := by
      calc
        _ = massNorm M (ν • x.val) := (triangularPCDMass_norm_smul M ν hν.le x.val).symm
        _ = massNorm M (y.val + -z.val) := by rw [hx]
        _ ≤ massNorm M y.val + massNorm M z.val := by
          simpa only [triangularPCDMass_norm_neg] using triangularPCDMass_norm_add M y.val (-z.val)
        _ ≤ massNorm M y.val + (C * ‖W.toLp‖ / ν) * massNorm M y.val := add_le_add le_rfl hlo
        _ = _ := by ring
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (h.trans_eq (mul_comm _ _))
  · have hy : y.val = ν • x.val + z.val := by
      change y.val = ν • x.val + (y.val - ν • x.val)
      abel
    calc
      massNorm M y.val = massNorm M (ν • x.val + z.val) := by rw [← hy]
      _ ≤ massNorm M (ν • x.val) + massNorm M z.val := triangularPCDMass_norm_add M _ _
      _ ≤ ν * massNorm M x.val + (C * ‖W.toLp‖) * massNorm M x.val := by
        rw [triangularPCDMass_norm_smul M ν hν.le x.val]
        exact add_le_add_right hhi _
      _ = _ := by ring

end TransportBounds

end
end ElmanSilvesterWathen.Chapter09
