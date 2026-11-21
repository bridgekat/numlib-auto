/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter04.RectangularQ2PressureMass
import NumlibSurface.ElmanSilvesterWathen.Chapter11.Section03

/-! # Fitted biquadratic velocity and temperature spaces in the rectangular cavity -/

open Approximation Matrix MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter11

open Chapter03 Chapter04

noncomputable section

local notation "V" => FlowSpace 2

/-- A fitted biquadratic mesh of the rectangular cavity with a triangular
refinement certifying the Sobolev gluing of its scalar shape functions. -/
structure CavityQ2Mesh (L H : ℝ) (E : Type*) where
  rectangles : RectangularQ2Pressure.Mesh E
  triangulation : Triangulation (rectangularCavity L H)
  owner : triangulation.elems → E
  domain_eq : rectangles.domain = closure (rectangularCavity L H : Set V)
  triangle_subset : ∀ K, triangulation.closedK K ⊆ (rectangles.cells (owner K)).cell

namespace CavityQ2Mesh

variable {L H : ℝ} {E : Type*} [Fintype E] (M : CavityQ2Mesh L H E)

local notation "G" => rectangularCavity L H

/-- The physical scalar Sobolev shape function of a cavity node. -/
noncomputable def shape (i : M.rectangles.Node) : BoussinesqTemperature G :=
  Classical.choose
    (M.rectangles.exists_nodalShape_H1 M.triangulation M.owner M.domain_eq M.triangle_subset i)

/-- The Sobolev shape is represented by the continuous physical nodal function. -/
theorem shape_ae_eq (i : M.rectangles.Node) :
    fn (M.shape i) =ᵐ[volume.restrict (G : Set V)] M.rectangles.nodalShape i :=
  Classical.choose_spec
    (M.rectangles.exists_nodalShape_H1 M.triangulation M.owner M.domain_eq M.triangle_subset i)

/-- The common biquadratic basis before applying velocity and temperature constraints. -/
noncomputable def basis :
    Module.Basis M.rectangles.Node ℝ (Submodule.span ℝ (range M.shape)) :=
  Module.Basis.span (M.rectangles.linearIndependent_nodalShape_H1 M.domain_eq M.shape M.shape_ae_eq)

/-- The ambient value of a basis member is its physical Sobolev shape. -/
@[simp]
theorem basis_apply (i : M.rectangles.Node) :
    (M.basis i : BoussinesqTemperature G) = M.shape i :=
  Module.Basis.coe_span_apply _ i

/-- No-slip velocity retains precisely the interior nodes. -/
def velocityNodes : M.rectangles.Node → Prop := fun i => i.val ∈ (G : Set V)

/-- Temperature retains nodes off the two essential thermal walls. -/
def temperatureNodes (heating : CavityHeating) : M.rectangles.Node → Prop := fun i =>
  match heating with
  | .vertical => i.val 1 ∈ Ioo 0 H
  | .lateral => i.val 0 ∈ Ioo 0 L

/-- The embedding of the free velocity nodes into the common numbering. -/
def velocityNodesEmbedding : Subtype M.velocityNodes ↪ M.rectangles.Node :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- The embedding of the free thermal nodes into the common numbering. -/
def temperatureNodesEmbedding (heating : CavityHeating) :
    Subtype (M.temperatureNodes heating) ↪ M.rectangles.Node :=
  ⟨Subtype.val, Subtype.val_injective⟩

variable (hL : 0 < L) (hH : 0 < H)

private def wallFunctional : CavityWall → V →L[ℝ] ℝ
  | .left => -(EuclideanSpace.proj 0)
  | .right => EuclideanSpace.proj 0
  | .bottom => -(EuclideanSpace.proj 1)
  | .top => EuclideanSpace.proj 1

private def wallLevel (L H : ℝ) : CavityWall → ℝ
  | .left => 0
  | .right => L
  | .bottom => 0
  | .top => H

omit [Fintype E] in
include hL hH in
private theorem wallFunctional_le (w : CavityWall) {x : V} (hx : x ∈ M.rectangles.domain) :
    wallFunctional w x ≤ wallLevel L H w := by
  rw [M.domain_eq, closure_rectangularCavity hL hH] at hx
  cases w
  · exact neg_nonpos.mpr hx.1.1
  · exact hx.1.2
  · exact neg_nonpos.mpr hx.2.1
  · exact hx.2.2

private theorem wallFunctional_eq (w : CavityWall) {x : V} (hx : x ∈ w.face L H) :
    wallFunctional w x = wallLevel L H w := by
  cases w
  · change -(x 0) = 0
    simp [show x 0 = 0 from hx.1]
  · exact hx.1
  · change -(x 1) = 0
    simp [show x 1 = 0 from hx.1]
  · exact hx.1

omit [Fintype E] in
include hL hH in
private theorem nodalShape_zero_on_wall (i : M.rectangles.Node) (w : CavityWall)
    (hi : wallFunctional w i.val ≠ wallLevel L H w) :
    EqOn (M.rectangles.nodalShape i) 0 (w.face L H) := by
  intro x hx
  have hphys : x ∈ M.rectangles.domain := by
    rw [M.domain_eq, closure_rectangularCavity hL hH]
    cases w
    · exact ⟨⟨hx.1.ge, hx.1.symm ▸ hL.le⟩, Ioo_subset_Icc_self hx.2⟩
    · exact ⟨⟨hx.1.symm ▸ hL.le, hx.1.le⟩, Ioo_subset_Icc_self hx.2⟩
    · exact ⟨Ioo_subset_Icc_self hx.2, ⟨hx.1.ge, hx.1.symm ▸ hH.le⟩⟩
    · exact ⟨Ioo_subset_Icc_self hx.2, ⟨hx.1.symm ▸ hH.le, hx.1.le⟩⟩
  have he := wallFunctional_eq w hx
  exact M.rectangles.nodalShape_eq_zero_off_supportingLine i (wallFunctional w) hphys
    (fun y hy => he ▸ M.wallFunctional_le hL hH w hy) (fun h => hi (h.trans he))

include hL hH in
private theorem wall_arclength_ae (w : CavityWall) :
    ∀ᵐ x ∂w.arclength L H, x ∈ w.face L H := by
  rw [← rectangularCavityArclength_restrict_face hL hH w]
  exact ae_restrict_mem (w.measurableSet_face L H)

omit [Fintype E] in
private theorem velocity_node_off_wall (i : Subtype M.velocityNodes) (w : CavityWall) :
    wallFunctional w i.val.val ≠ wallLevel L H w := by
  have hi : i.val.val 0 ∈ Ioo (0 : ℝ) L ∧ i.val.val 1 ∈ Ioo (0 : ℝ) H := i.property
  cases w
  · exact (neg_neg_of_pos hi.1.1).ne
  · exact hi.1.2.ne
  · exact (neg_neg_of_pos hi.2.1).ne
  · exact hi.2.2.ne

omit [Fintype E] in
private theorem temperature_node_off_wall (heating : CavityHeating)
    (i : Subtype (M.temperatureNodes heating)) :
    wallFunctional heating.hotWall i.val.val ≠ wallLevel L H heating.hotWall ∧
      wallFunctional heating.coldWall i.val.val ≠ wallLevel L H heating.coldWall := by
  cases heating
  · have hi : i.val.val 1 ∈ Ioo (0 : ℝ) H := i.property
    exact ⟨(neg_neg_of_pos hi.1).ne, hi.2.ne⟩
  · have hi : i.val.val 0 ∈ Ioo (0 : ℝ) L := i.property
    exact ⟨(neg_neg_of_pos hi.1).ne, hi.2.ne⟩

/-- **Equation (11.26)** of [elman2014finite]. The two geometric selections
of the actual fitted biquadratic nodal family satisfy their respective
homogeneous Sobolev trace conditions. -/
theorem freeSpaces_conforming (heating : CavityHeating) :
    boussinesqComponentVelocitySpace
      (boussinesqFreeScalarSpace M.basis M.velocityNodesEmbedding) ≤ cavityVelocityTests hL hH ∧
    boussinesqFreeScalarSpace M.basis (M.temperatureNodesEmbedding heating) ≤
      cavityTemperatureTests hL hH heating := by
  have hc (i : M.rectangles.Node) :
      ContinuousOn (M.rectangles.nodalShape i) (closure (G : Set V)) :=
    M.domain_eq ▸ M.rectangles.nodalShape_continuousOn i
  apply cavityFreeScalarSpaces_conforming hL hH heating M.basis
    M.velocityNodesEmbedding (M.temperatureNodesEmbedding heating)
  · intro i
    rw [basis_apply]
    change (rectangularCavity_traceFamily hL hH).traceL
      2 ENNReal.ofNat_ne_top (M.shape i.val) = 0
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    refine ((rectangularCavity_traceFamily hL hH).traceL_ae_eq 2 ENNReal.ofNat_ne_top
      (M.shape i.val) _ (M.shape_ae_eq i.val) (hc i.val)).trans ?_
    have hzero (w : CavityWall) : M.rectangles.nodalShape i.val =ᵐ[w.arclength L H] 0 :=
      (wall_arclength_ae hL hH w).mono fun x hx =>
        M.nodalShape_zero_on_wall hL hH i.val w (M.velocity_node_off_wall i w) hx
    change M.rectangles.nodalShape i.val =ᵐ[rectangularCavityArclength L H] 0
    simp only [Filter.EventuallyEq, rectangularCavityArclength, ae_add_measure_iff]
    exact ⟨⟨⟨hzero .left, hzero .right⟩, hzero .bottom⟩, hzero .top⟩
  · intro i
    rw [basis_apply]
    change M.shape i.val ∈ cavityTemperatureTests hL hH heating
    obtain ⟨hhot, hcold⟩ := M.temperature_node_off_wall heating i
    exact cavityTemperature_mem_tests_of_walls hL hH heating (hc i.val) (M.shape_ae_eq i.val)
      ((wall_arclength_ae hL hH _).mono fun x hx =>
        M.nodalShape_zero_on_wall hL hH i.val _ hhot hx)
      ((wall_arclength_ae hL hH _).mono fun x hx =>
        M.nodalShape_zero_on_wall hL hH i.val _ hcold hx)

include hL hH in
/-- The cavity scalar mass is the scatter assembly of the exact physical
biquadratic cell matrices. The free thermal matrix uses its own principal block. -/
theorem mass_assembly :
    Matrix.of (fun (i j : M.rectangles.Node) =>
      boussinesqTemperatureMass G (M.basis j : BoussinesqTemperature G)
        (M.basis i : BoussinesqTemperature G)) =
      ∑ e, connectivity (M.rectangles.node e) *
        RectangularQ2Pressure.cellMass (M.rectangles.cells e) *
        (connectivity (M.rectangles.node e))ᵀ := by
  have hset : (G : Set V) =ᵐ[volume] M.rectangles.domain := by
    rw [M.domain_eq, closure_rectangularCavity hL hH]
    have hprod : (Ioo (0 : ℝ) L ×ˢ Ioo (0 : ℝ) H) =ᵐ[(volume : Measure (ℝ × ℝ))]
        (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) H) :=
      Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
    exact EuclideanSpace.measurePreserving_planeMeasurableEquiv.quasiMeasurePreserving.ae_eq_comp
      hprod
  rw [← M.rectangles.mass_assembly]
  ext i j
  simp only [Matrix.of_apply, basis_apply]
  change ⟪temperatureToL2 G (M.shape j), temperatureToL2 G (M.shape i)⟫_ℝ =
    ∫ x in M.rectangles.domain, M.rectangles.nodalShape i x * M.rectangles.nodalShape j x
  rw [L2.inner_eq_integral_mul, ← setIntegral_congr_set hset]
  apply integral_congr_ae
  filter_upwards [M.shape_ae_eq i, M.shape_ae_eq j] with x hi hj
  change fn (M.shape j) x * fn (M.shape i) x = _
  rw [hi, hj, mul_comm]

end CavityQ2Mesh

end
end ElmanSilvesterWathen.Chapter11
