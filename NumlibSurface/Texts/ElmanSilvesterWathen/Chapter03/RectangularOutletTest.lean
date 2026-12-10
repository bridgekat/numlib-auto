/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.MeasureSupport
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.Extension
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleLipschitzGeometry
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PoiseuilleOutletTest
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesLipschitzDivergence

/-!
# Elman, Silvester and Wathen, Chapter 3: A fixed outward flux test on a rectangular enclosure

For any of the four sides of a fixed Cartesian rectangle, a signed normal ramp times a tangential
quadratic bubble gives a velocity with positive outward flux. The test vanishes on the other sides
and at the outlet endpoints. Every conforming Cartesian $Q_2$ space reproduces it exactly. The
enclosed pressure bound and this flux control the full pressure norm. This material accompanies
Chapter 3 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace Polynomial

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

private theorem rectangleEnclosure_bounded (R : PoissonRectangle) :
    Bornology.IsBounded (R.cell : Set V) :=
  Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)

private theorem rectangleEnclosure_center_mem (R : PoissonRectangle) :
    R.center ∈ (R.cell : Set V) := by
  rw [R.mem_cell_iff_coords]
  intro k
  fin_cases k <;>
    dsimp [PoissonRectangle.coordLower, PoissonRectangle.coordUpper, mem_Ioo] <;>
    constructor <;> linarith [R.width_pos, R.height_pos]

/-- The physical Lipschitz boundary data of a fixed Cartesian rectangle. -/
def stokesRectangleEnclosureBoundaryData (R : PoissonRectangle) : BoundaryData R.cell :=
  R.isLipschitzDomain_cell.boundaryData (rectangleEnclosure_bounded R)

/-- The physical Sobolev trace on the fixed rectangular boundary. -/
def stokesRectangleEnclosureTraceFamily (R : PoissonRectangle) :
    (stokesRectangleEnclosureBoundaryData R).TraceFamily :=
  R.isLipschitzDomain_cell.traceFamily (rectangleEnclosure_bounded R)

local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local instance rectangularOutletMeasureFinite (R : PoissonRectangle) : IsFiniteMeasure μ[R] :=
  (B[R]).isFiniteMeasure_volume_restrict

private def sideCoordinate (R : PoissonRectangle) (k : Fin 2) (upper : Bool) : ℝ :=
  if upper then R.coordUpper k else R.coordLower k

private theorem sideCoordinate_mem (R : PoissonRectangle) (k : Fin 2) (upper : Bool) :
    sideCoordinate R k upper ∈ Icc (R.coordLower k) (R.coordUpper k) := by
  cases upper
  · exact ⟨le_rfl, (R.coordLower_lt_upper k).le⟩
  · exact ⟨(R.coordLower_lt_upper k).le, le_rfl⟩

private theorem sideCoordinate_ne_opposite (R : PoissonRectangle) (k : Fin 2) (upper : Bool) :
    sideCoordinate R k upper ≠ sideCoordinate R k (!upper) := by
  cases upper
  · exact (R.coordLower_lt_upper k).ne
  · exact (R.coordLower_lt_upper k).ne'

private theorem sideCoordinate_notMem (R : PoissonRectangle) (k : Fin 2) (upper : Bool) :
    sideCoordinate R k upper ∉ Ioo (R.coordLower k) (R.coordUpper k) := by
  cases upper <;> simp [sideCoordinate]

/-- The open outlet on either side normal to coordinate $k$. The
Boolean selects its upper or lower location and the corners are excluded. -/
def stokesRectangleOutlet (R : PoissonRectangle) (k : Fin 2) (upper : Bool) : Set V :=
  {x | x k = sideCoordinate R k upper ∧
    x (k + 1) ∈ Ioo (R.coordLower (k + 1)) (R.coordUpper (k + 1))}

/-- The open outlet side is measurable for the physical surface measure. -/
theorem measurableSet_stokesRectangleOutlet (R : PoissonRectangle) (k : Fin 2) (upper : Bool) :
    MeasurableSet (stokesRectangleOutlet R k upper) :=
  (measurableSet_eq_fun (EuclideanSpace.proj k).continuous.measurable measurable_const).inter
    ((EuclideanSpace.proj (k + 1)).continuous.measurable measurableSet_Ioo)

/-- The essential complement has positive surface measure because it
contains a relative neighborhood of a point on the opposite side. -/
theorem stokesRectangleOutlet_compl_measure_pos (R : PoissonRectangle) (k : Fin 2) (upper : Bool) :
    0 < (B[R]).σ (stokesRectangleOutlet R k upper)ᶜ := by
  let U := {x : V | x k ≠ sideCoordinate R k upper}
  have hU : IsOpen U := (isClosed_eq (EuclideanSpace.proj k).continuous
    continuous_const).isOpen_compl
  let x : V := WithLp.toLp 2 (fun i : Fin 2 =>
    if i = k then sideCoordinate R k (!upper) else R.center i)
  have hxk : x k = sideCoordinate R k (!upper) := by
    change (if k = k then _ else _) = _
    simp
  have hx : x ∈ frontier (R.cell : Set V) := by
    rw [R.cell.isOpen.frontier_eq]
    refine ⟨(R.mem_closure_cell_iff_coords x).2 fun i => ?_, ?_⟩
    · by_cases hi : i = k
      · subst i
        rw [hxk]
        exact sideCoordinate_mem R k (!upper)
      · change (if i = k then _ else _) ∈ _
        rw [ite_eq_right hi]
        exact Ioo_subset_Icc_self
          ((R.mem_cell_iff_coords R.center).1 (rectangleEnclosure_center_mem R) i)
    · intro h
      apply sideCoordinate_notMem R k (!upper)
      rw [← hxk]
      exact (R.mem_cell_iff_coords x).1 h k
  have hxU : x ∈ U := by
    change x k ≠ sideCoordinate R k upper
    rw [hxk]
    exact (sideCoordinate_ne_opposite R k upper).symm
  have hpos := R.isLipschitzDomain_cell.boundaryData_σ_pos_of_isOpen
    (rectangleEnclosure_bounded R) hU ⟨x, hxU, hx⟩
  exact hpos.trans_le (measure_mono fun _ h h' => h h'.1)

private def tangentialBubble (R : PoissonRectangle) (k : Fin 2) (x : V) : ℝ :=
  (x (k + 1) - R.coordLower (k + 1)) * (R.coordUpper (k + 1) - x (k + 1))

/-- The physical flux test component is a signed affine normal ramp times a
quadratic tangential bubble. Its sign agrees with the outward normal. -/
def stokesRectangleOutletProfile (R : PoissonRectangle) (k : Fin 2) (upper : Bool) (x : V) : ℝ :=
  (x k - sideCoordinate R k (!upper)) * tangentialBubble R k x

private theorem outletProfile_contDiff (R : PoissonRectangle) (k : Fin 2) (upper : Bool) :
    ContDiff ℝ ∞ (stokesRectangleOutletProfile R k upper) := by
  unfold stokesRectangleOutletProfile tangentialBubble
  fun_prop

/-- The fixed outlet profile is reproduced by quadratic tensor interpolation
on every physical Cartesian rectangle in the mesh. -/
theorem stokesRectangleOutletProfile_q2 (R K : PoissonRectangle) (k : Fin 2) (upper : Bool) :
    K.tensorInterpolate q2Axis (stokesRectangleOutletProfile R k upper) =
      stokesRectangleOutletProfile R k upper := by
  let a : ℝ[X] := Polynomial.X - Polynomial.C (sideCoordinate R k (!upper))
  let b : ℝ[X] := (Polynomial.X - Polynomial.C (R.coordLower (k + 1))) *
    (Polynomial.C (R.coordUpper (k + 1)) - Polynomial.X)
  let p (i : Fin 2) := if i = k then a else b
  have hA : a.natDegree ≤ 2 :=
    Polynomial.natDegree_sub_le_of_le (show (Polynomial.X : ℝ[X]).natDegree ≤ 2 by simp)
      (show (Polynomial.C (sideCoordinate R k (!upper))).natDegree ≤ 2 by simp)
  have hB : b.natDegree ≤ 2 := by
    refine Polynomial.natDegree_mul_le.trans (show _ ≤ 1 + 1 from ?_)
    have hx : (Polynomial.X : ℝ[X]).natDegree ≤ 1 := by simp
    exact Nat.add_le_add (Polynomial.natDegree_sub_le_of_le hx (show
      (Polynomial.C (R.coordLower (k + 1))).natDegree ≤ 1 by simp))
      (Polynomial.natDegree_sub_le_of_le (show
        (Polynomial.C (R.coordUpper (k + 1))).natDegree ≤ 1 by simp) hx)
  have hrep : stokesRectangleOutletProfile R k upper = fun x => ∏ i, (p i).eval (x i) := by
    funext x
    fin_cases k <;>
      simp [p, a, b, Fin.prod_univ_two, stokesRectangleOutletProfile, tangentialBubble, mul_comm]
  rw [hrep]
  apply poissonRectangle_tensorInterpolate_q2_of_coordinatePolynomials
  intro i
  by_cases hi : i = k
  · simpa [p, hi] using hA
  · simpa [p, hi] using hB

/-- The flux profile vanishes pointwise on the entire essential frontier. -/
theorem stokesRectangleOutletProfile_eq_zero_on_essential
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool)
    {x : V} (hx : x ∈ frontier (R.cell : Set V)) (he : x ∉ stokesRectangleOutlet R k upper) :
    stokesRectangleOutletProfile R k upper x = 0 := by
  rw [R.cell.isOpen.frontier_eq] at hx
  by_cases hnormal : x k = sideCoordinate R k (!upper)
  · simp [stokesRectangleOutletProfile, hnormal]
  by_cases hlo : x (k + 1) = R.coordLower (k + 1)
  · simp [stokesRectangleOutletProfile, tangentialBubble, hlo]
  by_cases hup : x (k + 1) = R.coordUpper (k + 1)
  · simp [stokesRectangleOutletProfile, tangentialBubble, hup]
  have ht := R.coords_of_mem_closure (k + 1) hx.1
  have ht' : x (k + 1) ∈ Ioo (R.coordLower (k + 1)) (R.coordUpper (k + 1)) :=
    ⟨lt_of_le_of_ne ht.1 (fun h => hlo h.symm), lt_of_le_of_ne ht.2 hup⟩
  have ho : x k ≠ sideCoordinate R k upper := fun h => he ⟨h, ht'⟩
  have hn := R.coords_of_mem_closure k hx.1
  have hn' : x k ∈ Ioo (R.coordLower k) (R.coordUpper k) := by
    cases upper
    · exact ⟨lt_of_le_of_ne hn.1 ho.symm, lt_of_le_of_ne hn.2 hnormal⟩
    · exact ⟨lt_of_le_of_ne hn.1 (fun h => hnormal h.symm), lt_of_le_of_ne hn.2 ho⟩
  have haxis : ∀ i j : Fin 2, j = i ∨ j = i + 1 := by decide
  exact (hx.2 ((R.mem_cell_iff_coords x).2 fun j => by
    rcases haxis k j with rfl | rfl
    · exact hn'
    · exact ht')).elim

private theorem outletProfile_fderiv (R : PoissonRectangle) (k : Fin 2) (upper : Bool) (x : V) :
    fderiv ℝ (stokesRectangleOutletProfile R k upper) x (EuclideanSpace.single k 1) =
      tangentialBubble R k x := by
  let A : V →L[ℝ] ℝ := EuclideanSpace.proj k
  let C : V →L[ℝ] ℝ := EuclideanSpace.proj (k + 1)
  have h := (A.hasFDerivAt (x := x)).sub_const (sideCoordinate R k (!upper))
  have hb := ((C.hasFDerivAt (x := x)).sub_const (R.coordLower (k + 1))).mul
    ((C.hasFDerivAt (x := x)).const_sub (R.coordUpper (k + 1)))
  have hdiff := (h.mul hb).fderiv
  change fderiv ℝ _ x (EuclideanSpace.single k 1) = _
  rw [show stokesRectangleOutletProfile R k upper =
    (fun y => A y - sideCoordinate R k (!upper)) *
      ((fun y => C y - R.coordLower (k + 1)) * (fun y => R.coordUpper (k + 1) - C y))
      from rfl, hdiff]
  simp [A, C, EuclideanSpace.single, tangentialBubble, smul_eq_mul]

private theorem integral_tangentialBubble_pos (R : PoissonRectangle) (k : Fin 2) :
    0 < ∫ x in (R.cell : Set V), tangentialBubble R k x := by
  have hc : Continuous (tangentialBubble R k) := by
    unfold tangentialBubble
    fun_prop
  have hi : Integrable (tangentialBubble R k) μ[R] :=
    memLp_one_iff_integrable.1 (hc.memLp_restrict_of_isBounded (rectangleEnclosure_bounded R) 1)
  have hpos (x : V) (hx : x ∈ (R.cell : Set V)) : 0 < tangentialBubble R k x := by
    have ht := (R.mem_cell_iff_coords x).1 hx (k + 1)
    exact mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
  have hnonneg : 0 ≤ᵐ[μ[R]] tangentialBubble R k :=
    (ae_restrict_mem R.cell.isOpen.measurableSet).mono fun x hx => (hpos x hx).le
  change 0 < ∫ x, tangentialBubble R k x ∂μ[R]
  apply (integral_pos_iff_support_of_nonneg_ae hnonneg hi).2
  have hvol : 0 < μ[R] (R.cell : Set V) := by
    rw [Measure.restrict_apply_self]
    exact R.cell.isOpen.measure_pos volume ⟨R.center, rectangleEnclosure_center_mem R⟩
  exact hvol.trans_le (measure_mono fun x hx => (hpos x hx).ne')

private theorem outletProfile_trace_zero (R : PoissonRectangle) (k : Fin 2) (upper : Bool)
    {u : SobolevEuclidean 2 1 2 R.cell}
    (hu : fn u =ᵐ[μ[R]] stokesRectangleOutletProfile R k upper) :
    poissonBoundaryTrace T[R] (stokesRectangleOutlet R k upper)ᶜ u = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  refine (poissonBoundaryTrace_ae_eq _ _ u).trans ?_
  have htrace := T[R].traceL_ae_eq 2 ENNReal.ofNat_ne_top u _ hu
    ((outletProfile_contDiff R k upper).continuous.continuousOn)
  refine Filter.EventuallyEq.trans (ae_restrict_of_ae htrace) ?_
  filter_upwards [ae_restrict_of_ae (B[R]).ae_mem_frontier,
    ae_restrict_mem (measurableSet_stokesRectangleOutlet R k upper).compl] with x hx he
  exact stokesRectangleOutletProfile_eq_zero_on_essential R k upper hx he

private theorem outletProfile_flux_pos (R : PoissonRectangle) (k : Fin 2) (upper : Bool)
    {u : SobolevEuclidean 2 1 2 R.cell}
    (hu : fn u =ᵐ[μ[R]] stokesRectangleOutletProfile R k upper) :
    0 < stokesBoundaryFlux R.cell B[R] T[R] (PiLp.single 2 k u) := by
  let v : StokesVelocity R.cell := PiLp.single 2 k u
  rw [← stokesPressureForm_one_eq_boundaryFlux R.cell B[R] T[R] (stokesConstantPressure R.cell)
    (memLp_const (1 : ℝ)).coeFn_toLp v]
  change 0 < ⟪stokesConstantPressure R.cell, stokesDivergence R.cell v⟫_ℝ
  rw [stokesConstantPressure_inner, show stokesDivergence R.cell v =
    weakDeriv u (MultiIndexLE.single k) from stokesDivergence_single R.cell k u]
  have hh := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn R.cell
    ((outletProfile_contDiff R k upper).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn
    hu k
  exact (integral_congr_ae (hh.trans (.of_forall (outletProfile_fderiv R k upper)))).symm ▸
    integral_tangentialBubble_pos R k

set_option maxHeartbeats 3500000 in
-- Identify the fixed Sobolev class with every conforming mesh interpolant.
/-- One fixed velocity has positive physical outward flux through the selected
side and lies in the homogeneous essential-trace $Q_2$ space of every mesh. -/
theorem stokesRectangleOutlet_exists_nodalTest (R : PoissonRectangle) (k : Fin 2) (upper : Bool) :
    ∃ v : StokesVelocity R.cell, 0 < stokesBoundaryFlux R.cell B[R] T[R] v ∧
      ∀ {I : Type*} (M : PoissonRectangleQ1Mesh R.cell I),
        v ∈ stokesRectangleQ2MixedTestSpace M T[R] (stokesRectangleOutlet R k upper)ᶜ ∧
          v = PiLp.single 2 k (M.tensorInterp G₂ (stokesRectangleOutletProfile R k upper)) := by
  obtain ⟨u, hu⟩ := SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 1) (p := 2)
    (rectangleEnclosure_bounded R) (outletProfile_contDiff R k upper)
  let v : StokesVelocity R.cell := PiLp.single 2 k u
  have hz : stokesBoundaryTrace R.cell T[R] (stokesRectangleOutlet R k upper)ᶜ v = 0 := by
    apply PiLp.ext
    intro a
    rw [stokesBoundaryTrace_apply, PiLp.zero_apply]
    change poissonBoundaryTrace T[R] _ ((PiLp.single 2 k u : StokesVelocity R.cell) a) = 0
    by_cases h : a = k
    · subst a
      rw [PiLp.single_eq_same]
      exact outletProfile_trace_zero R k upper hu
    · rw [PiLp.single_eq_of_ne 2 h, map_zero]
  refine ⟨v, outletProfile_flux_pos R k upper hu, ?_⟩
  intro I M
  let f := stokesRectangleOutletProfile R k upper
  have hglued : M.tensorGlued G₂ f =ᵐ[μ[R]] f := by
    filter_upwards [ae_restrict_mem R.cell.isOpen.measurableSet] with x hx
    obtain ⟨t, ht⟩ := mem_iUnion.mp (M.triangulation.subset_iUnion_closedK hx)
    rw [M.tensorGlued_on_cell G₂ _ (M.owner t) (M.triangle_in_cell t ht),
      PoissonRectangleNodalGrid.evenlySpaced_two_axis, stokesRectangleOutletProfile_q2]
  have huM : u = M.tensorInterp G₂ f :=
    ext_of_fn_ae_eq (hu.trans (hglued.symm.trans (M.fn_tensorInterp G₂ _).symm))
  have hvM : v = PiLp.single 2 k (M.tensorInterp G₂ f) := congrArg (PiLp.single 2 k) huM
  refine ⟨⟨fun a => ?_, hz⟩, hvM⟩
  rw [hvM]
  change ((PiLp.single 2 k (M.tensorInterp G₂ f) : StokesVelocity R.cell) a) ∈ M.tensorSpace G₂
  by_cases h : a = k
  · subst a
    rw [PiLp.single_eq_same]
    exact M.tensorInterp_mem G₂ f
  · rw [PiLp.single_eq_of_ne 2 h]
    exact Submodule.zero_mem _

set_option maxHeartbeats 4200000 in
-- The enclosed divergence bound and the mixed trace use the fixed volume space.
/-- For a fixed Cartesian rectangle, a uniformly bounded physical outlet
test with a positive outward flux extends the enclosed pressure inf–sup
bound to the full pressure norm. -/
theorem stokesRectangleEnclosureQ2Q1_uniformInfSup_of_flux (R : PoissonRectangle)
    (Γ : Set V) {ρ δ K : ℝ} (hρ : 1 ≤ ρ) (hδ : 0 < δ) (hK : 0 ≤ K) :
    ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) →
      (∃ w : stokesRectangleQ2MixedTestSpace M T[R] Γ,
        ‖w‖ ≤ K ∧ δ ≤ stokesBoundaryFlux R.cell B[R] T[R] (w : StokesVelocity R.cell)) →
      ∀ p : stokesRectangleQ1PressureSpace M,
        β * ‖p‖ ≤ ‖(stokesPressureForm R.cell (p : StokesPressure R.cell)).comp
          (stokesRectangleQ2MixedTestSpace M T[R] Γ).subtypeL‖ := by
  have hc : IsConnected (R.cell : Set V) :=
    ⟨⟨R.center, rectangleEnclosure_center_mem R⟩, R.convex_cell.isPreconnected⟩
  obtain ⟨L, hL, G, hGnorm, hG⟩ :=
    exists_stokesDivergenceRightInverse_lipschitzDomain
      R.isLipschitzDomain_cell (rectangleEnclosure_bounded R) hc
  have hdiv (q : stokesMeanZeroPressure R.cell) : ∃ v : stokesZeroBoundaryVelocity R.cell,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm R.cell (q : StokesPressure R.cell) v := by
    let v := G q
    refine ⟨v, (G.le_opNorm q).trans (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg _)), ?_⟩
    change ‖q‖ ^ 2 ≤ ⟪(q : StokesPressure R.cell), stokesDivergence R.cell v⟫_ℝ
    have hv : stokesDivergence R.cell v = (q : StokesPressure R.cell) :=
      congrArg Subtype.val (hG q)
    rw [hv]
    exact (real_inner_self_eq_norm_sq (q : StokesPressure R.cell)).ge
  exact stokesRectQ2Q1MixedUniformInfSup_of_flux R.cell T[R] Γ
    R.regularOpen_cell hc.isPreconnected hρ hL.le hδ hK hdiv

set_option maxHeartbeats 4200000 in
-- Combine the enclosed bound with the same fixed flux and norm on every mesh.
/-- On a fixed Cartesian rectangle with any one entire side natural, the
physical mixed $Q_2/Q_1$ pair has a mesh-uniform inf–sup bound on the full
pressure space. The aspect ratio bound and the outlet are fixed first. -/
theorem stokesRectangleOutletQ2Q1_uniform_infSup (R : PoissonRectangle) (k : Fin 2) (upper : Bool)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (p : stokesRectangleQ1PressureSpace M),
        β * ‖p‖ ≤ ‖(stokesPressureForm R.cell (p : StokesPressure R.cell)).comp
          (stokesRectangleQ2MixedTestSpace M T[R]
            (stokesRectangleOutlet R k upper)ᶜ).subtypeL‖ := by
  obtain ⟨w, hw, hmesh⟩ := stokesRectangleOutlet_exists_nodalTest R k upper
  obtain ⟨β, hβ, hInf⟩ := stokesRectangleEnclosureQ2Q1_uniformInfSup_of_flux R _
    hρ hw (norm_nonneg w)
  exact ⟨β, hβ, fun M S ha p => hInf M S ha ⟨⟨w, (hmesh M).1⟩, le_rfl, le_rfl⟩ p⟩

set_option maxHeartbeats 3700000 in
-- The compact volume inclusion and the essential restriction use different measures.
/-- On a bounded connected Lipschitz domain, a positive-measure essential
trace controls the full velocity norm by the physical gradient energy. -/
theorem stokesMixedVelocity_coercive {Ω : Opens V} {B : BoundaryData Ω}
    (T : B.TraceFamily) (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hconn : IsPreconnected (Ω : Set V)) {Γ : Set V} (hΓ : B.σ Γ ≠ 0) :
    ∃ α > 0, ∀ v : (stokesBoundaryTrace Ω T Γ).ker,
      α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v := by
  have hb := B.isBounded
  have hc := SobolevEuclidean.isCompactEmbedding_toLp_self_of_isSobolevExtensionDomain
    (p := (2 : NNReal)) (hLipschitz.isSobolevExtensionDomain_two hb)
    hb.measure_lt_top.ne
  rw [toLpₗ_self] at hc
  obtain ⟨C, hC, hP⟩ := proposition_1_6 T hΓ hconn hc
  refine ⟨(C ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hC), fun v => ?_⟩
  have hz : stokesBoundaryTrace Ω T Γ (v : StokesVelocity Ω) = 0 := v.property
  have hnorm (a : Fin 2) : ‖(v : StokesVelocity Ω) a‖ ≤
      C * gradNorm ((v : StokesVelocity Ω) a) := by
    apply (hP _ ?_).2
    have ht := congrArg (fun w : StokesBoundaryValues (B.σ.restrict Γ) => w a) hz
    rwa [stokesBoundaryTrace_apply, PiLp.zero_apply] at ht
  have hsum : ‖v‖ ^ 2 ≤ C ^ 2 * stokesVelocityForm Ω v v := by
    rw [← Submodule.norm_coe, PiLp.norm_sq_eq_of_L2, stokesVelocityForm_apply, Finset.mul_sum]
    simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hnorm a) 2
  rwa [inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hC), mul_comm]

/-- Positive essential surface measure gives a fixed coercivity constant in
the full $H^1$ norm for all homogeneous velocity tests on the rectangle. -/
theorem stokesRectangleEnclosure_mixedVelocity_coercive (R : PoissonRectangle) {Γ : Set V}
    (hΓ : (B[R]).σ Γ ≠ 0) :
    ∃ α > 0, ∀ v : (stokesBoundaryTrace R.cell T[R] Γ).ker,
      α * ‖v‖ ^ 2 ≤ stokesVelocityForm R.cell v v :=
  stokesMixedVelocity_coercive T[R] R.isLipschitzDomain_cell R.convex_cell.isPreconnected hΓ

end
end ElmanSilvesterWathen.Chapter03
