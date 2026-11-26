/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section04
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavitySteadyEnergy

/-! # The physical whole-side outflow boundary of a coordinate rectangle -/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter03 Chapter06 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "H₁[" Ω "]" => SobolevEuclidean 2 1 2 Ω

/-- Essential data are imposed on the open left, bottom, and top faces.
The right face is the outlet. Corners have zero arclength. -/
def rectangularOutflowEssential (L H : ℝ) : Set V :=
  CavityWall.left.face L H ∪ CavityWall.bottom.face L H ∪ CavityWall.top.face L H

/-- The union of the three essential open walls is measurable. -/
theorem measurableSet_rectangularOutflowEssential (L H : ℝ) :
    MeasurableSet (rectangularOutflowEssential L H) :=
  ((CavityWall.left.measurableSet_face L H).union (CavityWall.bottom.measurableSet_face L H)).union
    (CavityWall.top.measurableSet_face L H)

/-- The common homogeneous test space for the primal and adjoint equations. -/
def rectangularOutflowSpace {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    Submodule ℝ H₁[rectangularCavity L H] :=
  (poissonBoundaryTrace (rectangularCavity_traceFamily hL hH)
    (rectangularOutflowEssential L H)).ker

/-- The homogeneous physical trace space is closed in $H^1$. -/
theorem rectangularOutflowSpace_isClosed {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    IsClosed (rectangularOutflowSpace hL hH : Set H₁[rectangularCavity L H]) :=
  (poissonBoundaryTrace (rectangularCavity_traceFamily hL hH)
    (rectangularOutflowEssential L H)).isClosed_ker

/-- The natural boundary is the open right face, up to arclength-null corners. -/
theorem rectangularOutflow_natural_ae_eq {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    frontier (rectangularCavity L H : Set V) \ rectangularOutflowEssential L H
      =ᵐ[(rectangularCavityBoundaryData hL hH).σ] CavityWall.right.face L H := by
  let B := rectangularCavityBoundaryData hL hH
  filter_upwards [B.ae_mem_frontier, (rectangularCavitySurface hL hH).ae_openFaces] with x hx hs
  change (x ∈ frontier (rectangularCavity L H : Set V) ∧ x ∉ rectangularOutflowEssential L H) =
    (x ∈ CavityWall.right.face L H)
  obtain ⟨w, hw⟩ := hs
  cases w <;>
    simp only [hx, true_and, rectangularOutflowEssential, mem_union, CavityWall.face,
      mem_ofPred_eq] at hw ⊢ <;> rcases hw with ⟨h, hlo, hhi⟩
  · have h0 : (0 : ℝ) ≠ L := hL.ne
    simp [h, hlo, hhi, h0]
  · simp [h, hlo, hhi, hL.ne', hlo.ne', hhi.ne]
  · simp [h, hlo, hhi]
  · simp [h, hlo, hhi, hH.ne']

/-- The constant physical wind points from the left face to the right face
when the speed is positive. -/
def rectangularOutflowWind {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (speed : ℝ) :
    Lp V ⊤ (volume.restrict (rectangularCavity L H : Set V)) :=
  closureWindLp (rectangularCavityBoundaryData hL hH)
    (W := fun _ : V => planeVector speed 0) continuousOn_const

private theorem rectangularOutflow_contDiff (L H speed : ℝ) :
    ContDiffOnClosure ℝ 1 (fun _ : V => planeVector speed 0) (rectangularCavity L H : Set V) :=
  contDiff_const.contDiffOn.contDiffOnClosure (rectangularCavity L H).isOpen

private theorem rectangularOutflow_div (L H speed : ℝ) :
    EuclideanSpace.div (fun _ : V => planeVector speed 0)
      =ᵐ[volume.restrict (rectangularCavity L H : Set V)] 0 :=
  Eventually.of_forall fun x => by simp [EuclideanSpace.div]

/-- The normal component of the wind on the physical outlet is exactly the speed. -/
theorem rectangularOutflow_normalWind {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (speed : ℝ) :
    (fun x => ⟪planeVector speed 0, (rectangularCavityBoundaryData hL hH).ν x⟫_ℝ) =ᵐ[
      (rectangularCavityBoundaryData hL hH).σ.restrict (CavityWall.right.face L H)]
      fun _ => speed :=
  (ae_restrict_mem (CavityWall.right.measurableSet_face L H)).mono fun x hx => by
    change ⟪planeVector speed 0, rectangularCavityNormal L H x⟫_ℝ = speed
    rw [rectangularCavityNormal_eq_wall hL hH .right hx]
    simp [CavityWall.normal, planeVector, EuclideanSpace.inner_single_right]

/-- Positive horizontal wind and the natural outlet condition give physical
gradient coercivity on the homogeneous test space. -/
theorem rectangularOutflow_coercive {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {speed : ℝ} (hspeed : 0 ≤ speed) (ε : ℝ) (v : H₁[rectangularCavity L H])
    (hv : v ∈ rectangularOutflowSpace hL hH) :
    ε * gradNorm v ^ 2 ≤
      convectionDiffusionForm (rectangularCavity L H) ε
        (rectangularOutflowWind hL hH speed) v v := by
  have hn := rectangularOutflow_normalWind hL hH speed
  rw [← Measure.restrict_congr_set (rectangularOutflow_natural_ae_eq hL hH)] at hn
  exact convectionDiffusion_coercive (rectangularCavity_traceFamily hL hH)
    (rectangularCavity_hasSmoothDensity hL hH) continuousOn_const
    (rectangularOutflow_contDiff L H speed) (rectangularOutflow_div L H speed)
    (measurableSet_rectangularOutflowEssential L H) (hn.mono fun _ hx => by
      dsimp only at hx
      rw [hx]
      exact hspeed) ε v hv

/-- There is a physical Poincaré constant on the three-wall homogeneous space. -/
theorem rectangularOutflow_poincare {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ rectangularOutflowSpace hL hH, ‖v‖ ≤ C * gradNorm v := by
  obtain ⟨C, hC, _, hP⟩ := rectangularCavity_H1Poincare hL hH .vertical
  refine ⟨C, hC, fun v hv => ?_⟩
  let T := rectangularCavity_traceFamily hL hH
  have hs : cavityThermalDirichlet L H .vertical ⊆ rectangularOutflowEssential L H := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  have hz : poissonBoundaryTrace T (cavityThermalDirichlet L H .vertical) v = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.2
    apply (poissonBoundaryTrace_ae_eq T _ v).trans
    apply ae_mono (Measure.restrict_mono hs le_rfl)
    exact (poissonBoundaryTrace_ae_eq T _ v).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.1 (show poissonBoundaryTrace T _ v = 0 from hv))
  have h := hP v hz
  rwa [Elliptic.dirichletForm_self_eq_gradNorm_sq, Real.sqrt_sq (gradNorm_nonneg _)] at h

section OutletGreen

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

local notation "Ω" => rectangularCavity L H
local notation "B" => rectangularCavityBoundaryData hL hH
local notation "T" => rectangularCavity_traceFamily hL hH
local notation "N" => CavityWall.right.face L H
local notation "H₂" => SobolevEuclidean 2 2 2 Ω
local notation "V₂" => poissonVolumeValue

/-- The physical trace on the natural right wall. -/
abbrev rectangularOutletTrace : H₁[Ω] →L[ℝ] Lp ℝ 2 ((B).σ.restrict N) :=
  poissonBoundaryTrace T N

/-- On the right wall the outward normal derivative is the trace of the
first coordinate derivative. -/
def rectangularOutletDerivative : H₂ →L[ℝ] Lp ℝ 2 ((B).σ.restrict N) :=
  (rectangularOutletTrace hL hH).comp
    (partialDerivL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 2 Ω volume 0)

private theorem rectangularOutletDerivative_ae_eq (u : H₂) :
    ((rectangularOutletDerivative hL hH u : Lp ℝ 2 ((B).σ.restrict N)) : V → ℝ)
      =ᵐ[(B).σ.restrict N] (T).normalTrace u := by
  refine (poissonBoundaryTrace_ae_eq T N _).trans ?_
  filter_upwards [ae_restrict_mem (CavityWall.right.measurableSet_face L H)] with x hx
  have hn : (B).ν x = EuclideanSpace.single 0 1 := by
    change rectangularCavityNormal L H x = _
    rw [rectangularCavityNormal_eq_wall hL hH .right hx]
    simp [CavityWall.normal, planeVector]
  simp [BoundaryData.TraceFamily.normalTrace, hn, EuclideanSpace.single]

set_option maxHeartbeats 750000 in
-- The full surface Green term is localized to the physical outlet.
/-- Green’s identity on the homogeneous trace space retains the
physical boundary pairing on the right outlet. -/
theorem rectangularOutflow_green (u : H₂) (v : H₁[Ω])
    (hv : v ∈ rectangularOutflowSpace hL hH) :
    Elliptic.dirichletForm Ω (poissonH2ToH1 u) v =
      ⟪-sobolevLaplacianL Ω u, V₂ v⟫_ℝ +
        ⟪rectangularOutletDerivative hL hH u, rectangularOutletTrace hL hH v⟫_ℝ := by
  have h := greenPoisson_h2 T u v
  rw [poissonWeakLoad_apply] at h
  change Elliptic.dirichletForm Ω (poissonH2ToH1 u) v =
    ⟪-sobolevLaplacianL Ω u, V₂ v⟫_ℝ +
      ⟪((T).memLp_normalTrace u).toLp ((T).normalTrace u),
        (T).traceL 2 ENNReal.ofNat_ne_top v⟫_ℝ at h
  rw [h]
  congr 1
  let Γ := rectangularOutflowEssential L H
  let q := ((T).memLp_normalTrace u).toLp ((T).normalTrace u)
  let vT := (T).traceL 2 ENNReal.ofNat_ne_top v
  have hΓ : MeasurableSet Γ := measurableSet_rectangularOutflowEssential L H
  have hμ : (B).σ.restrict Γᶜ = (B).σ.restrict N := by
    apply Measure.restrict_congr_set
    filter_upwards [(B).ae_mem_frontier, rectangularOutflow_natural_ae_eq hL hH] with x hx hn
    apply propext
    exact (show x ∈ Γᶜ ↔ x ∈ frontier (Ω : Set V) \ Γ from
      ⟨fun ht => ⟨hx, ht⟩, fun ht => ht.2⟩).trans (Iff.of_eq hn)
  have hz : (vT : V → ℝ) =ᵐ[(B).σ.restrict Γ] 0 :=
    (poissonBoundaryTrace_ae_eq T Γ v).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.1 (show poissonBoundaryTrace T Γ v = 0 from hv))
  have hzero : (∫ x in Γ, q x * vT x ∂(B).σ) = 0 := by
    rw [← integral_zero (μ := (B).σ.restrict Γ) (α := V) (G := ℝ)]
    exact integral_congr_ae (hz.mono fun x hx => by
      change q x * vT x = 0
      rw [show vT x = 0 from hx, mul_zero])
  change ⟪q, vT⟫_ℝ = _
  rw [L2.inner_eq_integral_mul, L2.inner_eq_integral_mul,
    ← integral_add_compl (f := fun x => q x * vT x) hΓ
      ((Lp.memLp q).integrable_mul (Lp.memLp vT)), hzero, zero_add, hμ]
  apply integral_congr_ae
  filter_upwards [ae_mono Measure.restrict_le_self ((T).memLp_normalTrace u).coeFn_toLp,
    rectangularOutletDerivative_ae_eq hL hH u, poissonBoundaryTrace_ae_eq T N v]
    with x hq hd ht
  rw [show q x = (T).normalTrace u x from hq, hd, ht]

set_option maxHeartbeats 900000 in
-- Identify the volume and arclength terms of the same transposed form.
/-- In the transposed weak problem, the right-face Robin term consists of the
outward diffusive derivative plus the outward wind flux. -/
theorem rectangularOutflow_adjoint_green (ε speed : ℝ) (u : H₂) (v : H₁[Ω])
    (hv : v ∈ rectangularOutflowSpace hL hH) :
    convectionDiffusionForm Ω ε (rectangularOutflowWind hL hH speed) v (poissonH2ToH1 u) =
      ⟪ε • (-sobolevLaplacianL Ω u) -
        windDerivative Ω (rectangularOutflowWind hL hH speed) (poissonH2ToH1 u), V₂ v⟫_ℝ +
      ⟪ε • rectangularOutletDerivative hL hH u +
        speed • rectangularOutletTrace hL hH (poissonH2ToH1 u),
          rectangularOutletTrace hL hH v⟫_ℝ := by
  let w := rectangularOutflowWind hL hH speed
  have hflux := convectionForm_symm T (rectangularCavity_hasSmoothDensity hL hH)
    (W := fun _ : V => planeVector speed 0) continuousOn_const
    (rectangularOutflow_contDiff L H speed) (rectangularOutflow_div L H speed)
    (measurableSet_rectangularOutflowEssential L H) (poissonH2ToH1 u) v hv
  rw [Measure.restrict_congr_set (rectangularOutflow_natural_ae_eq hL hH)] at hflux
  change convectionForm Ω w (poissonH2ToH1 u) v + convectionForm Ω w v (poissonH2ToH1 u) =
    _ at hflux
  have hf : convectionForm Ω w (poissonH2ToH1 u) v + convectionForm Ω w v (poissonH2ToH1 u) =
      speed * ⟪rectangularOutletTrace hL hH (poissonH2ToH1 u),
        rectangularOutletTrace hL hH v⟫_ℝ := by
    rw [hflux, L2.inner_eq_integral_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [rectangularOutflow_normalWind hL hH speed,
      poissonBoundaryTrace_ae_eq T N (poissonH2ToH1 u), poissonBoundaryTrace_ae_eq T N v]
      with x hw hu hx
    rw [hu, hx, hw]
    ring
  have hd : Elliptic.dirichletForm Ω v (poissonH2ToH1 u) =
      Elliptic.dirichletForm Ω (poissonH2ToH1 u) v := by
    simpa only [starRingEnd_apply, star_trivial] using
      Elliptic.dirichletForm_isHermitian Ω v (poissonH2ToH1 u)
  rw [convectionDiffusionForm_apply, hd, rectangularOutflow_green hL hH u v hv,
    inner_sub_left, real_inner_smul_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left]
  rw [convectionForm_apply_inner Ω w (poissonH2ToH1 u) v] at hf
  change _ + convectionForm Ω w v (poissonH2ToH1 u) = _
  linarith only [hf]

end OutletGreen

end

end ElmanSilvesterWathen.Chapter07
