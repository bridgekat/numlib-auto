/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.RectangularQ2PressureMass
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.Section03

/-!
# Elman, Silvester and Wathen, Chapter 11: Fitted biquadratic spaces in the rectangular cavity

This module accompanies Chapter 11 of [elman2014finite]. A fitted biquadratic mesh of the
rectangular cavity with a triangular refinement certifying the Sobolev gluing of its scalar shape
functions.
-/

open Approximation Matrix MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter11

open Chapter03 Chapter04 Chapter08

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
    have h :=
      EuclideanSpace.measurePreserving_planeMeasurableEquiv.quasiMeasurePreserving.preimage_ae_eq
        hprod
    convert h using 1 <;> ext x <;>
      simp [rectangularCavity, EuclideanSpace.planeMeasurableEquiv_apply]
    tauto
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

/-- The interior of a physical rectangular cell. -/
def openCell (e : E) : Opens V := ⟨interior (M.rectangles.cells e).cell, isOpen_interior⟩

omit [Fintype E] in
include hL hH in
/-- Each open cell lies in the open cavity. -/
theorem openCell_le (e : E) : M.openCell e ≤ G := by
  have hG : Convex ℝ (G : Set V) :=
    ((convex_Ioo 0 L).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo 0 H).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hne : (interior (G : Set V)).Nonempty := by
    rw [(rectangularCavity L H).isOpen.interior_eq]
    refine ⟨planeVector (L / 2) (H / 2), ?_⟩
    change planeVector (L / 2) (H / 2) 0 ∈ Ioo 0 L ∧
      planeVector (L / 2) (H / 2) 1 ∈ Ioo 0 H
    simp only [planeVector_zero_coord, planeVector_one_coord, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hsub : (M.rectangles.cells e).cell ⊆ closure (G : Set V) := by
    rw [← M.domain_eq]
    exact subset_iUnion (fun e => (M.rectangles.cells e).cell) e
  have he := hG.interior_closure_eq_interior_of_nonempty_interior hne
  exact (interior_mono hsub).trans (he.trans (rectangularCavity L H).isOpen.interior_eq).le

include hL hH in
/-- The restrictions of volume to the open rectangular cells sum to the
cavity volume. The auxiliary triangles certify coverage up to a null set. -/
theorem volume_restrict_eq_sum_openCell :
    volume.restrict (G : Set V) =
      ∑ e, volume.restrict (M.openCell e : Set V) := by
  have hcover : (G : Set V) =ᵐ[volume] (⋃ e, (M.openCell e : Set V)) := by
    refine Filter.Eventually.set_eq ?_
    filter_upwards [M.triangulation.ae_eq_iUnion_K.mem_iff] with x hx
    constructor
    · intro hxΩ
      have ht : x ∈ ⋃ K, M.triangulation.K K := hx.2 hxΩ
      obtain ⟨K, hK⟩ := mem_iUnion.mp ht
      refine mem_iUnion.mpr ⟨M.owner K, ?_⟩
      exact ((M.triangulation.isOpen_K K).subset_interior_iff.mpr
        ((M.triangulation.K_subset_closedK K).trans (M.triangle_subset K))) hK
    · intro hxC
      obtain ⟨e, he⟩ := mem_iUnion.mp hxC
      exact M.openCell_le hL hH e he
  have hdisj : Pairwise fun e f =>
      AEDisjoint (volume : Measure V) (M.openCell e : Set V) (M.openCell f : Set V) :=
    fun _ _ h => (M.rectangles.volume_disjoint h).mono interior_subset interior_subset
  rw [Measure.restrict_congr_set hcover]
  rw [Measure.restrict_iUnion_ae hdisj
    (fun e => (M.openCell e).isOpen.measurableSet.nullMeasurableSet), Measure.sum_fintype]

include hL hH in
/-- The physical weak derivative equals the derivative of the local
biquadratic polynomial on the open cell. -/
theorem shape_partial_on_cell (e : E) (i : M.rectangles.Node) (j : Fin 2) :
    (weakDeriv (M.shape i) (MultiIndexLE.single j) : V → ℝ)
      =ᵐ[volume.restrict (M.openCell e : Set V)]
        fun x => fderiv ℝ (M.rectangles.localShape e i) x (EuclideanSpace.single j 1) := by
  let hc := M.openCell_le hL hH e
  let u := restrictL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 volume hc (M.shape i)
  have hu : fn u =ᵐ[volume.restrict (M.openCell e : Set V)] M.rectangles.localShape e i := by
    refine Filter.EventuallyEq.trans (fn_restrictL hc (M.shape i))
      (Filter.EventuallyEq.trans
        (ae_mono (Measure.restrict_mono hc le_rfl) (M.shape_ae_eq i)) ?_)
    filter_upwards [ae_restrict_mem (M.openCell e).isOpen.measurableSet] with x hx
    exact M.rectangles.nodalShape_on_cell e i (interior_subset hx)
  exact (weakDeriv_restrictL hc (M.shape i) (MultiIndexLE.single j)).symm.trans
    (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn (M.openCell e)
      (M.rectangles.localShape_contDiff e i).contDiffOn hu j)

include hL hH in
/-- The scalar stiffness form is assembled from the derivatives of the
physical biquadratic nodal polynomials on the open rectangular cells. -/
theorem stiffness_eq_sum (i j : M.rectangles.Node) :
    Elliptic.dirichletForm G (M.shape j) (M.shape i) =
      ∑ e, ∫ x in (M.openCell e : Set V), ∑ a : Fin 2,
        fderiv ℝ (M.rectangles.localShape e j) x (EuclideanSpace.single a 1) *
          fderiv ℝ (M.rectangles.localShape e i) x (EuclideanSpace.single a 1) := by
  let F (x : V) := ∑ a : Fin 2, weakDeriv (M.shape j) (MultiIndexLE.single a) x *
    weakDeriv (M.shape i) (MultiIndexLE.single a) x
  have hF : Integrable F (volume.restrict (G : Set V)) :=
    integrable_finsetSum _ fun a _ =>
      (Lp.memLp (weakDeriv (M.shape j) (MultiIndexLE.single a))).integrable_mul
        (Lp.memLp (weakDeriv (M.shape i) (MultiIndexLE.single a)))
  rw [Elliptic.dirichletForm_apply]
  change (∫ x, F x ∂volume.restrict (G : Set V)) = _
  rw [M.volume_restrict_eq_sum_openCell hL hH,
    integral_finsetSum_measure
      (fun e (_ : e ∈ (Finset.univ : Finset E)) =>
        hF.mono_measure (Measure.restrict_mono (M.openCell_le hL hH e) le_rfl))]
  refine Finset.sum_congr rfl fun e _ => ?_
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (M.shape_partial_on_cell hL hH e i),
    ae_all_iff.mpr (M.shape_partial_on_cell hL hH e j)] with x hi hj
  exact Finset.sum_congr rfl fun a _ => congrArg₂ (· * ·) (hj a) (hi a)

include hL hH in
/-- The temperature convection term integrates the physical derivative
and test polynomial over each open rectangular cell. -/
theorem convection_eq_sum (E4 : NavierStokesL4Embedding G) (w : StokesVelocity G)
    (i j : M.rectangles.Node) :
    boussinesqTemperatureConvection G E4 w (M.shape j) (M.shape i) =
      ∑ a : Fin 2, ∑ e, ∫ x in (M.openCell e : Set V), fn (w a) x *
        fderiv ℝ (M.rectangles.localShape e j) x (EuclideanSpace.single a 1) *
          M.rectangles.localShape e i x := by
  rw [boussinesqTemperatureConvection_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  let F (x : V) := fn (w a) x * weakDeriv (M.shape j) (MultiIndexLE.single a) x * fn (M.shape i) x
  have hw : MemLp (fn (w a)) 4 (volume.restrict (G : Set V)) :=
    (memLp_congr_ae (E4.ae_eq (w a))).mp (Lp.memLp (E4.toL4 (w a)))
  have hv : MemLp (fn (M.shape i)) 4 (volume.restrict (G : Set V)) :=
    (memLp_congr_ae (E4.ae_eq (M.shape i))).mp (Lp.memLp (E4.toL4 (M.shape i)))
  have hmul : MemLp (fun x => fn (w a) x * fn (M.shape i) x) 2
      (volume.restrict (G : Set V)) := hw.mul hv
  have hF : Integrable F (volume.restrict (G : Set V)) :=
    (hmul.integrable_mul (Lp.memLp (weakDeriv (M.shape j) (MultiIndexLE.single a)))).congr
      (Filter.Eventually.of_forall fun x => by dsimp [F]; ring)
  change (∫ x, F x ∂volume.restrict (G : Set V)) = _
  rw [M.volume_restrict_eq_sum_openCell hL hH,
    integral_finsetSum_measure
      (fun e (_ : e ∈ (Finset.univ : Finset E)) =>
        hF.mono_measure (Measure.restrict_mono (M.openCell_le hL hH e) le_rfl))]
  refine Finset.sum_congr rfl fun e _ => ?_
  apply integral_congr_ae
  filter_upwards [M.shape_partial_on_cell hL hH e j a,
    ae_mono (Measure.restrict_mono (M.openCell_le hL hH e) le_rfl) (M.shape_ae_eq i),
    ae_restrict_mem (M.openCell e).isOpen.measurableSet] with x hj hi hx
  simp only [F, hj, hi, M.rectangles.nodalShape_on_cell e i (interior_subset hx)]

include hL hH in
/-- The physical buoyancy block uses the scalar mass scatter matrix with
the corresponding velocity component and the two independent node selections. -/
theorem buoyancy_eq_scatter (up : V) (a : Fin 2) (i j : M.rectangles.Node) :
    boussinesqBuoyancy G up (M.shape j) (PiLp.single 2 a (M.shape i)) =
      up a * (∑ e, connectivity (M.rectangles.node e) *
        RectangularQ2Pressure.cellMass (M.rectangles.cells e) *
        (connectivity (M.rectangles.node e))ᵀ :
          Matrix M.rectangles.Node M.rectangles.Node ℝ) i j := by
  rw [boussinesqBuoyancy_single]
  exact congrArg (up a * ·) (by
    simpa only [Matrix.of_apply, basis_apply] using
      congrArg (fun A : Matrix M.rectangles.Node M.rectangles.Node ℝ => A i j)
        (M.mass_assembly hL hH))

omit [Fintype E] in
private theorem cellForm_eq_scatter (e : E) (B : (V → ℝ) → (V → ℝ) → ℝ)
    (hleft : ∀ g, B 0 g = 0) (hright : ∀ f, B f 0 = 0) :
    Matrix.of (fun (i j : M.rectangles.Node) =>
      B (M.rectangles.localShape e i) (M.rectangles.localShape e j)) =
        connectivity (M.rectangles.node e) *
          Matrix.of (fun i j => B (RectangularQ2Pressure.shape (M.rectangles.cells e) i)
            (RectangularQ2Pressure.shape (M.rectangles.cells e) j)) *
          (connectivity (M.rectangles.node e))ᵀ := by
  let A := Matrix.of (fun (i j : M.rectangles.Node) =>
    B (M.rectangles.localShape e i) (M.rectangles.localShape e j))
  have hsub : A.submatrix (M.rectangles.node e) (M.rectangles.node e) =
      Matrix.of (fun i j => B (RectangularQ2Pressure.shape (M.rectangles.cells e) i)
        (RectangularQ2Pressure.shape (M.rectangles.cells e) j)) := by
    ext i j
    change B (M.rectangles.localShape e (M.rectangles.node e i))
      (M.rectangles.localShape e (M.rectangles.node e j)) = _
    rw [show M.rectangles.localShape e (M.rectangles.node e i) = _ from
      funext (M.rectangles.localShape_incident e i),
      show M.rectangles.localShape e (M.rectangles.node e j) = _ from
      funext (M.rectangles.localShape_incident e j)]
    rfl
  change A = _
  rw [← hsub]
  symm
  apply connectivity_mul_submatrix_mul_transpose (M.rectangles.node_injective e)
  intro i j h
  change B (M.rectangles.localShape e i) (M.rectangles.localShape e j) = 0
  rcases h with hi | hj
  · rw [show M.rectangles.localShape e i = 0 from funext (M.rectangles.localShape_absent e i hi)]
    exact hleft _
  · rw [show M.rectangles.localShape e j = 0 from funext (M.rectangles.localShape_absent e j hj)]
    exact hright _

/-- The stiffness matrix of the nine physical biquadratic cell polynomials. -/
def cellStiffness (e : E) : Matrix RectangularQ2Pressure.CellNode
    RectangularQ2Pressure.CellNode ℝ :=
  Matrix.of fun i j => ∫ x in (M.openCell e : Set V), ∑ a : Fin 2,
    fderiv ℝ (RectangularQ2Pressure.shape (M.rectangles.cells e) j) x (EuclideanSpace.single a 1) *
      fderiv ℝ (RectangularQ2Pressure.shape (M.rectangles.cells e) i) x (EuclideanSpace.single a 1)

include hL hH in
/-- The cavity biquadratic stiffness matrix scatters the physical cell integrals. -/
theorem stiffness_assembly :
    Matrix.of (fun (i j : M.rectangles.Node) => Elliptic.dirichletForm G (M.shape j) (M.shape i)) =
      ∑ e, connectivity (M.rectangles.node e) * M.cellStiffness e *
        (connectivity (M.rectangles.node e))ᵀ := by
  let B (e : E) (v u : V → ℝ) := ∫ x in (M.openCell e : Set V), ∑ a : Fin 2,
    fderiv ℝ u x (EuclideanSpace.single a 1) * fderiv ℝ v x (EuclideanSpace.single a 1)
  calc
    _ = ∑ e, Matrix.of (fun (i j : M.rectangles.Node) =>
        B e (M.rectangles.localShape e i) (M.rectangles.localShape e j)) := by
      ext i j
      rw [Matrix.sum_apply]
      exact M.stiffness_eq_sum hL hH i j
    _ = _ := by
      refine Finset.sum_congr rfl fun e _ => ?_
      exact M.cellForm_eq_scatter e (B e) (fun _ => by simp [B]) (fun _ => by simp [B])

/-- The convection matrix on one cell uses the given physical wind and
the nine biquadratic trial and test polynomials. -/
def cellConvection (w : StokesVelocity G) (e : E) :
    Matrix RectangularQ2Pressure.CellNode RectangularQ2Pressure.CellNode ℝ :=
  Matrix.of fun i j => ∑ a : Fin 2, ∫ x in (M.openCell e : Set V), fn (w a) x *
    fderiv ℝ (RectangularQ2Pressure.shape (M.rectangles.cells e) j) x (EuclideanSpace.single a 1) *
    RectangularQ2Pressure.shape (M.rectangles.cells e) i x

include hL hH in
/-- The cavity convection matrix is the scatter sum of the local
integrals with the common extrapolated wind. -/
theorem convection_assembly (E4 : NavierStokesL4Embedding G) (w : StokesVelocity G) :
    Matrix.of (fun (i j : M.rectangles.Node) =>
      boussinesqTemperatureConvection G E4 w (M.shape j) (M.shape i)) =
      ∑ e, connectivity (M.rectangles.node e) * M.cellConvection w e *
        (connectivity (M.rectangles.node e))ᵀ := by
  let B (e : E) (v u : V → ℝ) := ∑ a : Fin 2, ∫ x in (M.openCell e : Set V),
    fn (w a) x * fderiv ℝ u x (EuclideanSpace.single a 1) * v x
  calc
    _ = ∑ e, Matrix.of (fun (i j : M.rectangles.Node) =>
        B e (M.rectangles.localShape e i) (M.rectangles.localShape e j)) := by
      ext i j
      rw [Matrix.sum_apply]
      change _ = ∑ e, ∑ a : Fin 2, ∫ x in (M.openCell e : Set V), fn (w a) x *
        fderiv ℝ (M.rectangles.localShape e j) x (EuclideanSpace.single a 1) *
          M.rectangles.localShape e i x
      rw [Finset.sum_comm]
      exact M.convection_eq_sum hL hH E4 w i j
    _ = _ := by
      refine Finset.sum_congr rfl fun e _ => ?_
      exact M.cellForm_eq_scatter e (B e) (fun _ => by simp [B]) (fun _ => by simp [B])

end CavityQ2Mesh

end
end ElmanSilvesterWathen.Chapter11
