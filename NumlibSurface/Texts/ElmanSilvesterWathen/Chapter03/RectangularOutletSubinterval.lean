/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularOutletTest
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.RectangularQ2Q1Approximation

/-!
# Elman, Silvester and Wathen, Chapter 3: Full-pressure stability on a fitted outlet subinterval

A smooth tangential cutoff and an affine normal ramp give a fixed velocity with positive flux
through a prescribed open subinterval. The mixed quadratic interpolant has homogeneous essential
trace when the essential frontier is a union of full mesh sides. Its gradient error preserves a
fixed positive flux on sufficiently fine meshes. This material accompanies Chapter 3 of
[elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 Chapter08 EuclideanSpace MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)
local notation "H3to1" => navierStokesVelocityToH1 _ (by decide : 1 ≤ 3)

local instance rectOutletSubintervalMeasureFinite (R : PoissonRectangle) : IsFiniteMeasure μ[R] :=
  (B[R]).isFiniteMeasure_volume_restrict

/-- The open natural outlet with prescribed tangential endpoints $a,b$. -/
def stokesRectangleOutletSubinterval (R : PoissonRectangle)
    (k : Fin 2) (upper : Bool) (a b : ℝ) : Set V :=
  stokesRectangleOutlet R k upper ∩ {x | x (k + 1) ∈ Ioo a b}

/-- The prescribed natural outlet is measurable. -/
theorem measurableSet_stokesRectangleOutletSubinterval (R : PoissonRectangle)
    (k : Fin 2) (upper : Bool) (a b : ℝ) :
    MeasurableSet (stokesRectangleOutletSubinterval R k upper a b) :=
  (measurableSet_stokesRectangleOutlet R k upper).inter
    ((EuclideanSpace.proj (k + 1)).continuous.measurable measurableSet_Ioo)

/-- The physical essential frontier is a union of entire closed mesh sides.
In particular a transition point inside a domain side has to be a mesh vertex. -/
def stokesRectangleEssentialBoundaryFitted {D : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh D I) (Γ : Set V) : Prop :=
  ∃ sides : Finset (I × Fin 4), M.essentialSides sides = frontier (D : Set V) ∩ Γ

set_option maxHeartbeats 3600000 in
-- The interpolant's scalar traces are compared on the fixed physical boundary measure.
/-- A fitted essential frontier preserves homogeneous pointwise data in
the actual mixed Cartesian velocity test space. -/
theorem stokesRectangleQ2VelocityInterpolant_mem_mixed_of_fitted
    {D : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh D I)
    {B : BoundaryData D} (T : B.TraceFamily) {Γ : Set V}
    (hΓ : MeasurableSet Γ) (hfit : stokesRectangleEssentialBoundaryFitted M Γ)
    (f : Fin 2 → V → ℝ) (hf : ∀ i, EqOn (f i) 0 (frontier (D : Set V) ∩ Γ)) :
    stokesRectangleQ2VelocityInterpolant M f ∈ stokesRectangleQ2MixedTestSpace M T Γ := by
  obtain ⟨sides, hsides⟩ := hfit
  refine ⟨fun i => M.tensorInterp_mem G₂ (f i), ?_⟩
  apply PiLp.ext
  intro i
  rw [stokesBoundaryTrace_apply, PiLp.zero_apply]
  change poissonBoundaryTrace T Γ (M.tensorInterp G₂ (f i)) = 0
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  refine (poissonBoundaryTrace_ae_eq T Γ _).trans
    (Filter.EventuallyEq.trans (ae_restrict_of_ae (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top
      _ _ (M.fn_tensorInterp G₂ (f i)) (M.continuousOn_tensorGlued G₂ (f i)))) ?_)
  filter_upwards [ae_restrict_of_ae B.ae_mem_frontier, ae_restrict_mem hΓ] with x hxF hxΓ
  have hx : x ∈ M.essentialSides sides := hsides.symm ▸ ⟨hxF, hxΓ⟩
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
  have hd (a : Fin 3) : f i ((M.cells e.1).sideNode G₂ e.2 a) = 0 :=
    hf i (hsides ▸ mem_iUnion₂.mpr ⟨e, he, (M.cells e.1).sideNode_mem_edge G₂ e.2 a⟩)
  have hs := PoissonRectangle.tensorInterpolate_eqOn_shared_edge G₂
    (T := M.cells e.1) (S := M.cells e.1) (e := e.2) (f := e.2)
    (u := f i) (v := (0 : V → ℝ)) rfl rfl hd hxe
  rw [M.tensorGlued_on_cell G₂ _ e.1 ((M.cells e.1).edge_subset_closure_cell e.2 hxe), hs]
  simp [PoissonRectangle.tensorInterpolate, poissonReferenceTensor, nodalInterp_apply,
    PoissonRectangle.pullback]

private def intervalBump {a b : ℝ} (hab : a < b) : ContDiffBump ((a + b) / 2) :=
  ⟨(b - a) / 8, (b - a) / 4, by positivity, by linarith⟩

private theorem intervalBump_eq_zero {a b : ℝ} (hab : a < b) {x : ℝ} (hx : x ∉ Ioo a b) :
    intervalBump hab x = 0 := by
  apply (intervalBump hab).zero_of_le_dist
  rw [Real.dist_eq]
  change (b - a) / 4 ≤ |x - (a + b) / 2|
  have h : x ≤ a ∨ b ≤ x := by
    by_contra! h
    exact hx ⟨h.1, h.2⟩
  rcases h with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith

private def intervalOutletProfile (R : PoissonRectangle) (k : Fin 2) (upper : Bool)
    {a b : ℝ} (hab : a < b) (x : V) : ℝ :=
  (x k - (if upper then R.coordLower k else R.coordUpper k)) * intervalBump hab (x (k + 1))

private theorem intervalOutletProfile_contDiff (R : PoissonRectangle) (k : Fin 2) (upper : Bool)
    {a b : ℝ} (hab : a < b) : ContDiff ℝ ∞ (intervalOutletProfile R k upper hab) := by
  unfold intervalOutletProfile
  exact (((EuclideanSpace.proj k : V →L[ℝ] ℝ).contDiff).sub contDiff_const).mul
    ((intervalBump hab).contDiff.comp ((EuclideanSpace.proj (k + 1) : V →L[ℝ] ℝ).contDiff))

private theorem intervalOutletProfile_eq_zero (R : PoissonRectangle) (k : Fin 2) (upper : Bool)
    {a b : ℝ} (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1)) :
    EqOn (intervalOutletProfile R k upper hab) 0
      (frontier (R.cell : Set V) ∩ (stokesRectangleOutletSubinterval R k upper a b)ᶜ) := by
  intro x hx
  by_cases ht : x (k + 1) ∈ Ioo a b
  · have htan : x (k + 1) ∈ Ioo (R.coordLower (k + 1)) (R.coordUpper (k + 1)) :=
      ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
    have hxF := R.cell.isOpen.frontier_eq ▸ hx.1
    have hn := R.coords_of_mem_closure k hxF.1
    have haxis : ∀ i j : Fin 2, j = i ∨ j = i + 1 := by decide
    have hkn : x k ∉ Ioo (R.coordLower k) (R.coordUpper k) := fun h =>
      hxF.2 ((R.mem_cell_iff_coords x).2 fun j => by
        rcases haxis k j with rfl | rfl
        · exact h
        · exact htan)
    have ho : x k = R.coordLower k ∨ x k = R.coordUpper k := by
      by_contra! h
      exact hkn ⟨lt_of_le_of_ne hn.1 (fun hh => h.1 hh.symm), lt_of_le_of_ne hn.2 h.2⟩
    have hop : x k = (if upper then R.coordLower k else R.coordUpper k) := by
      cases upper
      · rcases ho with h | h
        · exact (hx.2 ⟨⟨h, htan⟩, ht⟩).elim
        · exact h
      · rcases ho with h | h
        · exact h
        · exact (hx.2 ⟨⟨h, htan⟩, ht⟩).elim
    simp [intervalOutletProfile, hop]
  · simp [intervalOutletProfile, intervalBump_eq_zero hab ht]

private theorem intervalOutletProfile_fderiv (R : PoissonRectangle) (k : Fin 2) (upper : Bool)
    {a b : ℝ} (hab : a < b) (x : V) :
    fderiv ℝ (intervalOutletProfile R k upper hab) x (EuclideanSpace.single k 1) =
      intervalBump hab (x (k + 1)) := by
  let A : V →L[ℝ] ℝ := EuclideanSpace.proj k
  let C : V →L[ℝ] ℝ := EuclideanSpace.proj (k + 1)
  have h₁ := (A.hasFDerivAt (x := x)).sub_const
    (if upper then R.coordLower k else R.coordUpper k)
  have hχ : Differentiable ℝ (intervalBump hab : ℝ → ℝ) :=
    (intervalBump hab).contDiff.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have h₂ := ((hχ (C x)).hasFDerivAt).comp x C.hasFDerivAt
  have h := (h₁.mul h₂).fderiv
  rw [show intervalOutletProfile R k upper hab =
    (fun y => A y - (if upper then R.coordLower k else R.coordUpper k)) *
      ((intervalBump hab : ℝ → ℝ) ∘ C) from rfl, h]
  have hne : ∀ i : Fin 2, i + 1 ≠ i := by decide
  simp [A, C, EuclideanSpace.single, hne k, smul_eq_mul]

private theorem integral_intervalBump_pos (R : PoissonRectangle) (k : Fin 2)
    {a b : ℝ} (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1)) :
    0 < ∫ x in (R.cell : Set V), intervalBump hab (x (k + 1)) := by
  let g : V → ℝ := fun x => intervalBump hab (x (k + 1))
  have hgc : Continuous g :=
    ((intervalBump hab).contDiff (n := (1 : ℕ∞))).continuous.comp
      (EuclideanSpace.proj (k + 1)).continuous
  have hi : Integrable g μ[R] :=
    memLp_one_iff_integrable.1 (hgc.memLp_restrict_of_isBounded (B[R]).isBounded 1)
  let c := (a + b) / 2
  let x : V := WithLp.toLp 2 (fun j : Fin 2 =>
    if j = k + 1 then c else (R.coordLower j + R.coordUpper j) / 2)
  have hxj : x (k + 1) = c := by
    change (if k + 1 = k + 1 then _ else _) = _
    simp
  have hx : x ∈ (R.cell : Set V) := (R.mem_cell_iff_coords x).2 fun j => by
    by_cases hj : j = k + 1
    · subst j
      rw [hxj]
      exact ⟨ha.trans_lt (by dsimp [c]; linarith), (show c < b by dsimp [c]; linarith).trans_le hb⟩
    · change (if j = k + 1 then _ else _) ∈ _
      rw [ite_eq_right hj]
      have h := R.coordLower_lt_upper j
      exact ⟨by linarith, by linarith⟩
  have hxg : g x = 1 := by
    change intervalBump hab (x (k + 1)) = 1
    rw [hxj]
    exact (intervalBump hab).one_of_mem_closedBall
      (Metric.mem_closedBall_self (show 0 ≤ (b - a) / 8 by linarith))
  let U := {y | 0 < g y} ∩ (R.cell : Set V)
  have hU : IsOpen U := (isOpen_lt continuous_const hgc).inter R.cell.isOpen
  have hUpos := hU.measure_pos volume ⟨x, by change 0 < g x; rw [hxg]; norm_num, hx⟩
  change 0 < ∫ x, g x ∂μ[R]
  apply (integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => (intervalBump hab).nonneg) hi).2
  refine (show 0 < μ[R] U from ?_).trans_le (measure_mono fun _ h => h.1.ne')
  rw [Measure.restrict_apply hU.measurableSet, inter_eq_left.mpr inter_subset_right]
  exact hUpos

set_option maxHeartbeats 4300000 in
-- The same smooth data are read in the Sobolev, trace, and pressure pairings.
private theorem exists_smoothOutletSubinterval_test (R : PoissonRectangle) (k : Fin 2)
    (upper : Bool) {a b : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1)) :
    let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    ∃ (u : Fin 2 → SobolevEuclidean 2 3 2 R.cell) (f : Fin 2 → V → ℝ),
      (∀ i, fn (u i) =ᵐ[μ[R]] f i) ∧
      (∀ i, ContinuousOn (f i) (closure (R.cell : Set V))) ∧
      (∀ i, EqOn (f i) 0 (frontier (R.cell : Set V) ∩ Γ)) ∧
      H3to1 (WithLp.toLp 2 u) ∈ (stokesBoundaryTrace R.cell T[R] Γ).ker ∧
      0 < stokesBoundaryFlux R.cell B[R] T[R] (H3to1 (WithLp.toLp 2 u)) := by
  let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
  let f₀ := intervalOutletProfile R k upper hab
  have hf₀ : ContDiff ℝ ∞ f₀ := intervalOutletProfile_contDiff R k upper hab
  obtain ⟨u₀, hu₀⟩ := SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 3) (p := 2)
    (B[R]).isBounded hf₀
  let u : Fin 2 → SobolevEuclidean 2 3 2 R.cell := Pi.single k u₀
  let f : Fin 2 → V → ℝ := Pi.single k f₀
  have hrep (i : Fin 2) : fn (u i) =ᵐ[μ[R]] f i := by
    by_cases h : i = k
    · subst i
      simpa [u, f] using hu₀
    · simp [u, f, Pi.single_eq_of_ne h, SobolevMultiIndex.fn_zero]
  have hfc (i : Fin 2) : ContinuousOn (f i) (closure (R.cell : Set V)) := by
    by_cases h : i = k
    · subst i
      simpa [f] using hf₀.continuous.continuousOn
    · rw [show f i = 0 by simp [f, Pi.single_eq_of_ne h]]
      exact continuousOn_const
  have hzero (i : Fin 2) : EqOn (f i) 0 (frontier (R.cell : Set V) ∩ Γ) := by
    by_cases h : i = k
    · subst i
      simpa [f, f₀, Γ] using intervalOutletProfile_eq_zero R k upper ha hab hb
    · rw [show f i = 0 by simp [f, Pi.single_eq_of_ne h]]
      exact fun _ _ => rfl
  let U := H3to1 (WithLp.toLp 2 u)
  refine ⟨u, f, hrep, hfc, hzero, ?_, ?_⟩
  · change stokesBoundaryTrace R.cell T[R] Γ U = 0
    apply PiLp.ext
    intro i
    rw [stokesBoundaryTrace_apply, PiLp.zero_apply]
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    refine (poissonBoundaryTrace_ae_eq T[R] Γ _).trans
      (Filter.EventuallyEq.trans (ae_restrict_of_ae
        (T[R].traceL_ae_eq 2 ENNReal.ofNat_ne_top (U i) (f i) (hrep i) (hfc i))) ?_)
    filter_upwards [ae_restrict_of_ae (B[R]).ae_mem_frontier,
      ae_restrict_mem (measurableSet_stokesRectangleOutletSubinterval R k upper a b).compl]
      with x hxF hxΓ
    exact hzero i ⟨hxF, hxΓ⟩
  · let w := poissonHigherToH1 u₀
    have huw : U = PiLp.single 2 k w := by
      apply PiLp.ext
      intro i
      change poissonHigherToH1 (u i) = (PiLp.single 2 k w : StokesVelocity R.cell) i
      by_cases h : i = k
      · subst i
        simp [u, w]
      · rw [show u i = 0 by simp [u, Pi.single_eq_of_ne h], PiLp.single_eq_of_ne 2 h]
        exact map_zero (toLowerOrderL ℝ (basisFun (Fin 2) ℝ).toBasis 2 R.cell volume
          (by decide : 1 ≤ 3))
    have hflux := stokesPressureForm_one_eq_boundaryFlux R.cell B[R] T[R]
      (stokesConstantPressure R.cell) (memLp_const (1 : ℝ)).coeFn_toLp U
    rw [← hflux]
    change 0 < ⟪stokesConstantPressure R.cell, stokesDivergence R.cell U⟫_ℝ
    rw [stokesConstantPressure_inner, huw, stokesDivergence_single]
    have hderiv := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn R.cell
      (hf₀.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn
      (show fn w =ᵐ[μ[R]] f₀ from hu₀) k
    exact (integral_congr_ae (hderiv.trans (.of_forall
      (intervalOutletProfile_fderiv R k upper hab)))).symm ▸ integral_intervalBump_pos R k ha hab hb

/-- A smooth outlet test of positive physical flux, in the Sobolev spaces
used by the bilinear nodal velocity interpolation estimate. -/
theorem exists_stokesRectangleOutletSubinterval_H2_fluxTest (R : PoissonRectangle)
    (k : Fin 2) (upper : Bool) {a b : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1)) :
    let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    ∃ (u : Fin 2 → SobolevEuclidean 2 2 2 R.cell) (f : Fin 2 → V → ℝ),
      (∀ i, fn (u i) =ᵐ[μ[R]] f i) ∧
      (∀ i, ContinuousOn (f i) (closure (R.cell : Set V))) ∧
      (∀ i, EqOn (f i) 0 (frontier (R.cell : Set V) ∩ Γ)) ∧
      0 < stokesBoundaryFlux R.cell B[R] T[R] (stokesVelocityOfH2 R.cell u) := by
  obtain ⟨u, f, hrep, hcont, hzero, _, hflux⟩ :=
    exists_smoothOutletSubinterval_test R k upper ha hab hb
  let u₂ (i : Fin 2) : SobolevEuclidean 2 2 2 R.cell :=
    toLowerOrder ℝ (basisFun (Fin 2) ℝ).toBasis 2 R.cell volume (by decide : 2 ≤ 3) (u i)
  exact ⟨u₂, f, hrep, hcont, hzero, hflux⟩

set_option maxHeartbeats 8300000 in
-- Use an enclosed mean-free divergence test and a fitted interpolation of the fixed flux field.
/-- On a bounded connected Lipschitz domain, a smooth homogeneous essential
velocity with positive physical outlet flux yields mesh-uniform full-pressure
Taylor–Hood stability on sufficiently fine aspect-bounded fitted rectangles. -/
theorem stokesRectQ2Q1MixedUniformInfSup_of_smoothField
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {Γ : Set V} (hΓ : MeasurableSet Γ) (hessential : B.σ Γ ≠ 0)
    {ρ : ℝ} (hρ : 1 ≤ ρ)
    (u : Fin 2 → SobolevEuclidean 2 3 2 Ω) (f : Fin 2 → V → ℝ)
    (hrep : ∀ i, fn (u i) =ᵐ[volume.restrict (Ω : Set V)] f i)
    (hfc : ∀ i, ContinuousOn (f i) (closure (Ω : Set V)))
    (hzero : ∀ i, EqOn (f i) 0 (frontier (Ω : Set V) ∩ Γ))
    (htrace : H3to1 (WithLp.toLp 2 u) ∈ (stokesBoundaryTrace Ω T Γ).ker)
    (hflux : 0 < stokesBoundaryFlux Ω B T (H3to1 (WithLp.toLp 2 u))) :
    ∃ ε > 0, ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∀ p : stokesRectangleQ1PressureSpace M,
        β * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : StokesPressure Ω)).comp
          (stokesRectangleQ2MixedTestSpace M T Γ).subtypeL‖ := by
  let := B.isFiniteMeasure_volume_restrict
  obtain ⟨α, hα, hcoer⟩ := stokesMixedVelocity_coercive T hLipschitz hconn.isPreconnected hessential
  obtain ⟨C, hC, happrox⟩ := exists_stokesRectangleQ2VelocityInterpolation_gradNorm_le
  let U := H3to1 (WithLp.toLp 2 u)
  let F := stokesPressureForm Ω (stokesConstantPressure Ω)
  let δ := stokesBoundaryFlux Ω B T U / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let L := C * ρ * Real.sqrt (∑ i, poissonTopDerivativeSq (u i)) / Real.sqrt α
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let ε := min 1 (δ / ((‖F‖ + 1) * (L + 1)))
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  obtain ⟨D, hD, G, hGnorm, hG⟩ := exists_stokesDivergenceRightInverse_lipschitzDomain
    hLipschitz B.isBounded hconn
  have hdiv (p : stokesMeanZeroPressure Ω) : ∃ v : stokesZeroBoundaryVelocity Ω,
      ‖v‖ ≤ D * ‖p‖ ∧ ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : StokesPressure Ω) v := by
    refine ⟨G p, (G.le_opNorm p).trans (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg _)), ?_⟩
    change ‖p‖ ^ 2 ≤ ⟪(p : StokesPressure Ω), stokesDivergence Ω (G p)⟫_ℝ
    rw [show stokesDivergence Ω (G p) = (p : StokesPressure Ω) from
      congrArg Subtype.val (hG p)]
    exact (real_inner_self_eq_norm_sq (p : StokesPressure Ω)).ge
  obtain ⟨β, hβ, hinf⟩ := stokesRectQ2Q1MixedUniformInfSup_of_flux Ω T Γ
    hreg hconn.isPreconnected hρ hD.le hδ
    (show 0 ≤ ‖U‖ + L from add_nonneg (norm_nonneg _) hL) hdiv
  refine ⟨ε, hε, β, hβ, ?_⟩
  intro I _ _ M S hshape hfit hm p
  refine hinf M S hshape ?_ p
  let W := stokesRectangleQ2VelocityInterpolant M f
  have hW : W ∈ stokesRectangleQ2MixedTestSpace M T Γ :=
    stokesRectangleQ2VelocityInterpolant_mem_mixed_of_fitted M T hΓ hfit f hzero
  let e := U - W
  have he : e ∈ (stokesBoundaryTrace Ω T Γ).ker := sub_mem htrace hW.2
  have hco := hcoer ⟨e, he⟩
  change α * ‖e‖ ^ 2 ≤ stokesVelocityForm Ω e e at hco
  rw [stokesVelocityForm_self_eq_gradientNorm_sq] at hco
  have hgrad : ‖e‖ ≤ stokesVelocityGradientNorm e / Real.sqrt α := by
    apply (sq_le_sq₀ (norm_nonneg _) (by unfold stokesVelocityGradientNorm; positivity)).mp
    rw [div_pow, Real.sq_sqrt hα.le, le_div_iff₀ hα, mul_comm]
    exact hco
  have happ : ‖e‖ ≤ L * M.meshSize ^ 2 := (hgrad.trans (div_le_div_of_nonneg_right
    (happrox M u f hrep hfc ρ (by linarith) hshape) (Real.sqrt_nonneg α))).trans_eq
      (by
        dsimp only [L]
        rw [mul_right_comm (C * ρ), mul_div_right_comm])
  have hm₀ : 0 ≤ M.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)
  have hm₁ : M.meshSize ≤ 1 := hm.trans (min_le_left _ _)
  have hsq : M.meshSize ^ 2 ≤ M.meshSize := by nlinarith
  have he1 : ‖e‖ ≤ L := happ.trans
    ((mul_le_mul_of_nonneg_left (hsq.trans hm₁) hL).trans_eq (mul_one L))
  have heflux : ‖F e‖ ≤ δ := calc
    _ ≤ ‖F‖ * ‖e‖ := F.le_opNorm e
    _ ≤ ((‖F‖ + 1) * (L + 1)) * M.meshSize := by
      calc
        _ ≤ ‖F‖ * (L * M.meshSize) := mul_le_mul_of_nonneg_left
          (happ.trans (mul_le_mul_of_nonneg_left hsq hL)) (norm_nonneg _)
        _ = (‖F‖ * L) * M.meshSize := by ring
        _ ≤ _ := by gcongr <;> linarith
    _ ≤ δ := by
      have ht := hm.trans (min_le_right (1 : ℝ) (δ / ((‖F‖ + 1) * (L + 1))))
      exact (le_div_iff₀' (by positivity)).mp ht
  have hpair (v : StokesVelocity Ω) : F v = stokesBoundaryFlux Ω B T v :=
    stokesPressureForm_one_eq_boundaryFlux Ω B T (stokesConstantPressure Ω)
      (memLp_const (1 : ℝ)).coeFn_toLp v
  refine ⟨⟨W, hW⟩, ?_, ?_⟩
  · change ‖W‖ ≤ ‖U‖ + L
    rw [show W = U - e by dsimp [e]; abel]
    exact (norm_sub_le U e).trans (add_le_add le_rfl he1)
  · change δ ≤ stokesBoundaryFlux Ω B T W
    rw [← hpair]
    have h : F e ≤ δ := (le_abs_self (F e)).trans (by simpa only [Real.norm_eq_abs] using heflux)
    change F (U - W) ≤ δ at h
    rw [map_sub, hpair U] at h
    dsimp only [δ] at h ⊢
    linarith only [h]

set_option maxHeartbeats 7200000 in
-- Compare physical fluxes by the continuous pressure row in the full Sobolev norm.
/-- A prescribed nonempty outlet subinterval gives mesh-uniform full-pressure
inf–sup on all sufficiently fine aspect-bounded meshes fitting its essential
complement with full sides. The mesh-size threshold and the stability constant
depend only on the fixed rectangle, outlet and aspect bound. -/
theorem stokesRectangleOutletSubintervalQ2Q1_uniform_infSup
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    ∃ ε > 0, ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∀ p : stokesRectangleQ1PressureSpace M,
        β * ‖p‖ ≤ ‖(stokesPressureForm R.cell (p : StokesPressure R.cell)).comp
          (stokesRectangleQ2MixedTestSpace M T[R] Γ).subtypeL‖ := by
  let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
  have hΓ : MeasurableSet Γ := (measurableSet_stokesRectangleOutletSubinterval R k upper a b).compl
  have hpos : 0 < (B[R]).σ Γ :=
    (stokesRectangleOutlet_compl_measure_pos R k upper).trans_le
      (measure_mono (compl_subset_compl.mpr inter_subset_left))
  obtain ⟨u, f, hrep, hfc, hzero, htrace, hflux⟩ :=
    exists_smoothOutletSubinterval_test R k upper ha hab hb
  have hconn : IsConnected (R.cell : Set V) := by
    refine ⟨⟨R.center, ?_⟩, R.convex_cell.isPreconnected⟩
    rw [R.mem_cell_iff_coords]
    intro i
    fin_cases i <;>
      dsimp [PoissonRectangle.coordLower, PoissonRectangle.coordUpper, mem_Ioo] <;>
      constructor <;> linarith [R.width_pos, R.height_pos]
  exact stokesRectQ2Q1MixedUniformInfSup_of_smoothField T[R] R.isLipschitzDomain_cell
    hconn R.regularOpen_cell hΓ hpos.ne' hρ u f hrep hfc hzero htrace hflux

end
end ElmanSilvesterWathen.Chapter03
