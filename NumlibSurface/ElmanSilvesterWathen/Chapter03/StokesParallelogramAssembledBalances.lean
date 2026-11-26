/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ParallelogramBubbleTestAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter03.QuadrilateralStokesBases
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesParallelogramPatchRows

/-!
# Assembled balances for the forced parallelogram Stokes estimator

The physical mixed weak form is evaluated on the assembled scalar
biquadratic tests in each velocity component. Restriction commutes
with the weak derivatives. The local Green formula keeps the actual
cell Laplacian, which may be nonzero on a skew parallelogram.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "H₂[" Ω "]" => SobolevEuclidean 2 2 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

variable {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)
local notation "K[" i "]" => quadrilateralOpenCell (M.vertex i)

/-- The restriction of a physical scalar $H^1$ function to a fitted cell. -/
def stokesParallelogramRestrictH1 (i : I) : H[Ω] →L[ℝ] H[K[i]] :=
  restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.cell_le i)

/-- The restriction of a physical $L^2$ pressure or force to a fitted cell. -/
def stokesParallelogramRestrictPressure (i : I) : StokesPressure Ω →L[ℝ] StokesPressure K[i] :=
  Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl)

/-- The componentwise physical velocity restriction to a fitted cell. -/
def stokesParallelogramRestrictVelocity (i : I) (u : StokesVelocity Ω) : StokesVelocity K[i] :=
  WithLp.toLp 2 (fun k => stokesParallelogramRestrictH1 M i (u k))

private theorem restrictVelocity_sub (i : I) (u w : StokesVelocity Ω) :
    stokesParallelogramRestrictVelocity M i (u - w) =
      stokesParallelogramRestrictVelocity M i u - stokesParallelogramRestrictVelocity M i w := by
  apply PiLp.ext
  intro k
  exact (stokesParallelogramRestrictH1 M i).map_sub _ _

/-- The physical restriction of the weak divergence is the weak
divergence of the restricted velocity. -/
theorem stokesParallelogramRestrictPressure_divergence (i : I) (u : StokesVelocity Ω) :
    stokesParallelogramRestrictPressure M i (stokesDivergence Ω u) =
      stokesDivergence K[i] (stokesParallelogramRestrictVelocity M i u) := by
  rw [stokesDivergence_apply, stokesDivergence_apply, map_sum]
  rfl

/-- Exact incompressibility supplies the divergence error identity in
the patch indicator from the assembled weak velocities. -/
theorem stokesParallelogram_assembled_divergence_error (i : I) (u w : StokesVelocity Ω)
    (hu : stokesDivergence Ω u = 0) :
    stokesDivergence K[i] (stokesParallelogramRestrictVelocity M i u -
        stokesParallelogramRestrictVelocity M i w) =
      -stokesParallelogramRestrictPressure M i (stokesDivergence Ω w) := by
  rw [← restrictVelocity_sub, ← stokesParallelogramRestrictPressure_divergence,
    map_sub, hu, zero_sub, map_neg]

private theorem velocity_single_right {T : Opens V} (u : StokesVelocity T)
    (b : H[T]) (k : Fin 2) :
    stokesVelocityForm T u (PiLp.single 2 k b) = Elliptic.dirichletForm T (u k) b := by
  rw [stokesVelocityForm_apply, Finset.sum_eq_single k]
  · rw [PiLp.single_eq_same]
  · intro j _ hj
    rw [PiLp.single_eq_of_ne 2 hj, map_zero]
  · simp

private theorem pressure_single_right {T : Opens V} (p : StokesPressure T)
    (b : H[T]) (k : Fin 2) :
    stokesPressureForm T p (PiLp.single 2 k b) =
      ⟪p, weakDeriv b (MultiIndexLE.single k)⟫_ℝ := by
  change ⟪p, stokesDivergence T (PiLp.single 2 k b)⟫_ℝ = _
  rw [stokesDivergence_single]

/-- A zero test contributes no momentum pairing. -/
@[simp] theorem stokesParallelogramMomentumErrorTest_zero {T : Opens V}
    (v : StokesVelocity T) (q : StokesPressure T) (k : Fin 2) :
    stokesParallelogramMomentumErrorTest v q k 0 = 0 := by
  have h : (PiLp.single 2 k (0 : H[T]) : StokesVelocity T) = 0 := by
    apply PiLp.ext
    intro j
    by_cases hj : j = k
    · subst j
      rw [PiLp.single_eq_same]
      rfl
    · rw [PiLp.single_eq_of_ne 2 hj]
      rfl
  simp only [stokesParallelogramMomentumErrorTest, h, map_zero, sub_zero]

variable [Fintype I]

private theorem inner_eq_sum (p q : StokesPressure Ω) :
    ⟪p, q⟫_ℝ = ∑ i, ⟪stokesParallelogramRestrictPressure M i p,
      stokesParallelogramRestrictPressure M i q⟫_ℝ := by
  rw [L2.inner_eq_integral_mul, (stokesQuadrilateralPartition M).integral_mul_eq_sum p q]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_eq_integral_mul]
  exact integral_congr_ae ((Lp.coeFn_monoMeasureL
    (Measure.restrict_mono (M.cell_le i) le_rfl) p).symm.mul
    (Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) q).symm)

private theorem scalar_dirichlet_eq_sum (u b : H[Ω]) :
    Elliptic.dirichletForm Ω u b =
      ∑ i, Elliptic.dirichletForm K[i] (stokesParallelogramRestrictH1 M i u)
        (stokesParallelogramRestrictH1 M i b) := by
  simp only [Elliptic.dirichletForm_apply_inner]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => inner_eq_sum M _ _

/-- Assembly of the one-component physical momentum form by summing
the viscous and pressure pairings on the open cells. -/
theorem stokesParallelogramMomentumErrorTest_eq_sum (u : StokesVelocity Ω)
    (p : StokesPressure Ω) (k : Fin 2) (b : H[Ω]) :
    stokesParallelogramMomentumErrorTest u p k b =
      ∑ i, stokesParallelogramMomentumErrorTest (stokesParallelogramRestrictVelocity M i u)
        (stokesParallelogramRestrictPressure M i p) k (stokesParallelogramRestrictH1 M i b) := by
  simp only [stokesParallelogramMomentumErrorTest, velocity_single_right, pressure_single_right,
    Finset.sum_sub_distrib, scalar_dirichlet_eq_sum M]
  exact congrArg (_ - ·) (inner_eq_sum M _ _)

private theorem load_eq_sum (f : StokesPressure Ω) (b : H[Ω]) :
    Elliptic.load Ω f b = ∑ i, Elliptic.load K[i] (stokesParallelogramRestrictPressure M i f)
      (stokesParallelogramRestrictH1 M i b) := by
  simp only [Elliptic.load_apply_inner]
  exact inner_eq_sum M _ _

omit [Fintype I] in
/-- The physical force-aware momentum residual is the restricted body
force plus the broken cell Laplacian minus the cell pressure gradient. -/
def stokesParallelogramForcedMomentum (f : Fin 2 → StokesPressure Ω)
    (wT : ∀ i, Fin 2 → H₂[K[i]]) (pT : ∀ i, H[K[i]]) (k : Fin 2) (i : I) :
    StokesPressure K[i] :=
  stokesParallelogramRestrictPressure M i (f k) + (stokesAposterioriResiduals (wT i) (pT i)).1 k

set_option maxHeartbeats 6500000 in
-- The broken Green formula and the global weak equation use distinct trace spaces.
/-- The assembled force-aware momentum balance tested on a physical
scalar $H^1$ test in one velocity component. The right-hand side
retains the separate outward physical tractions from the cells. -/
theorem stokesParallelogram_assembled_test_balance
    {B : BoundaryData Ω} (tg : B.TraceFamily) (D : M.EssentialBoundarySides)
    (f : Fin 2 → StokesPressure Ω) (n : Fin 2 → Lp ℝ 2 B.σ)
    (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
    {BT : ∀ i : I, BoundaryData K[i]} (t : ∀ i, (BT i).TraceFamily)
    (wT : ∀ i : I, Fin 2 → H₂[K[i]]) (pT : ∀ i : I, H[K[i]])
    (hw : ∀ i, stokesParallelogramRestrictVelocity M i w = stokesVelocityOfH2 K[i] (wT i))
    (hp : ∀ i, stokesParallelogramRestrictPressure M i ph = weakDeriv (pT i) 0)
    (hMom : ∀ v : (stokesBoundaryTrace Ω tg D.carrier).ker,
      stokesVelocityForm Ω u v - stokesPressureForm Ω p v =
        ∑ k, (Elliptic.load Ω (f k) ((v : StokesVelocity Ω) k) +
          ⟪n k, tg.traceL 2 p₂ ((v : StokesVelocity Ω) k)⟫_ℝ))
    (b : H[Ω]) (k : Fin 2)
    (hb : poissonBoundaryTrace tg D.carrier b = 0) :
    let z := stokesParallelogramRestrictH1 M
    let v := stokesParallelogramRestrictVelocity M
    let q := stokesParallelogramRestrictPressure M
    (∑ i, (Elliptic.load K[i] (stokesParallelogramForcedMomentum M f wT pT k i) (z i b) -
      stokesParallelogramMomentumErrorTest (v i u - v i w) (q i p - q i ph) k (z i b))) =
      (∑ i, ⟪stokesOutwardTraction (t i) 1 (wT i) (pT i) k, (t i).traceL 2 p₂ (z i b)⟫_ℝ) -
        ⟪n k, tg.traceL 2 p₂ b⟫_ℝ := by
  let z := stokesParallelogramRestrictH1 M
  let v := stokesParallelogramRestrictVelocity M
  let q := stokesParallelogramRestrictPressure M
  let τ (i : I) := ⟪stokesOutwardTraction (t i) 1 (wT i) (pT i) k,
    (t i).traceL 2 p₂ (z i b)⟫_ℝ
  let bₖ : StokesVelocity Ω := PiLp.single 2 k b
  have hker : stokesBoundaryTrace Ω tg D.carrier bₖ = 0 := by
    apply PiLp.ext
    intro j
    rw [stokesBoundaryTrace_apply]
    change poissonBoundaryTrace tg D.carrier (bₖ j) = 0
    by_cases he : j = k
    · subst j
      simpa only [bₖ, PiLp.single_eq_same] using hb
    · simp only [bₖ, PiLp.single_eq_of_ne 2 he, map_zero]
  have hs := hMom ⟨bₖ, hker⟩
  change stokesParallelogramMomentumErrorTest u p k b =
    ∑ j, (Elliptic.load Ω (f j) (bₖ j) + ⟪n j, tg.traceL 2 p₂ (bₖ j)⟫_ℝ) at hs
  have hs' : stokesParallelogramMomentumErrorTest u p k b =
      Elliptic.load Ω (f k) b + ⟪n k, tg.traceL 2 p₂ b⟫_ℝ := by
    rw [hs, Finset.sum_eq_single k]
    · simp only [bₖ, PiLp.single_eq_same]
    · intro j _ hj
      simp only [bₖ, PiLp.single_eq_of_ne 2 hj, map_zero, inner_zero_right, add_zero]
    · simp
  have hcell (i : I) :
      Elliptic.load K[i] (stokesParallelogramForcedMomentum M f wT pT k i) (z i b) -
          stokesParallelogramMomentumErrorTest (v i u - v i w) (q i p - q i ph) k (z i b) =
        (Elliptic.load K[i] (q i (f k)) (z i b) -
          stokesParallelogramMomentumErrorTest (v i u) (q i p) k (z i b)) + τ i := by
    have hgreen := stokesCell_residual_green (t i) (wT i) (pT i) (z i b) k
    change -Elliptic.dirichletForm K[i] (stokesVelocityOfH2 K[i] (wT i) k) (z i b) +
      ⟪weakDeriv (pT i) 0, weakDeriv (z i b) (MultiIndexLE.single k)⟫_ℝ = _ - τ i at hgreen
    rw [← hw i, ← hp i] at hgreen
    simp only [stokesParallelogramMomentumErrorTest, velocity_single_right, pressure_single_right,
      map_sub, sub_apply, stokesParallelogramForcedMomentum,
      Elliptic.load_add]
    linarith only [hgreen]
  dsimp only
  calc
    _ = ∑ i, ((Elliptic.load K[i] (q i (f k)) (z i b) -
        stokesParallelogramMomentumErrorTest (v i u) (q i p) k (z i b)) + τ i) :=
      Finset.sum_congr rfl (fun i _ => hcell i)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← load_eq_sum M, ← stokesParallelogramMomentumErrorTest_eq_sum M, hs']
      ring

omit [Fintype I] in
/-- Restricting an assembled Sobolev representative gives its closed-cell formula
almost everywhere on the open cell. -/
theorem stokesParallelogram_fn_restrictTest_of_rep
    (b : H[Ω]) (F : V → ℝ) (hb : fn b =ᵐ[μ[Ω]] F) (i : I)
    (g : V → ℝ) (hg : EqOn F g (closure (K[i] : Set V))) :
    fn (stokesParallelogramRestrictH1 M i b) =ᵐ[μ[K[i]]] g := by
  have hF : fn b =ᵐ[μ[K[i]]] F := ae_restrict_of_ae_restrict_of_subset (M.cell_le i) hb
  have hG : F =ᵐ[μ[K[i]]] g :=
    (ae_restrict_mem (K[i]).isOpen.measurableSet).mono fun _ hx => hg (subset_closure hx)
  exact (fn_restrictL (M.cell_le i) b).trans (hF.trans hG)

set_option maxHeartbeats 5700000 in
-- The assembled Q₂ lift localizes to one open cell and has zero physical trace.
omit [Fintype I] in
/-- The actual force-aware center balance on any cell of the fitted
parallelogram mesh. The global test is an assembled $Q_2$ bubble
supported on that cell with zero boundary trace. -/
theorem stokesParallelogram_assembled_center_balance [Finite I]
    {B : BoundaryData Ω} (tg : B.TraceFamily) (D : M.EssentialBoundarySides)
    (f : Fin 2 → StokesPressure Ω) (n : Fin 2 → Lp ℝ 2 B.σ)
    (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
    {BT : ∀ i : I, BoundaryData K[i]} (t : ∀ i, (BT i).TraceFamily)
    (wT : ∀ i : I, Fin 2 → H₂[K[i]]) (pT : ∀ i : I, H[K[i]])
    (hw : ∀ i, stokesParallelogramRestrictVelocity M i w = stokesVelocityOfH2 K[i] (wT i))
    (hp : ∀ i, stokesParallelogramRestrictPressure M i ph = weakDeriv (pT i) 0)
    (hMom : ∀ v : (stokesBoundaryTrace Ω tg D.carrier).ker,
      stokesVelocityForm Ω u v - stokesPressureForm Ω p v =
        ∑ k, (Elliptic.load Ω (f k) ((v : StokesVelocity Ω) k) +
          ⟪n k, tg.traceL 2 p₂ ((v : StokesVelocity Ω) k)⟫_ℝ))
    (hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
    (i : I) (k : Fin 2) :
    let b := poissonParallelogramBubbleH1 (M.strictConvex i) none
    Elliptic.load K[i] (stokesParallelogramForcedMomentum M f wT pT k i) b =
      stokesParallelogramMomentumErrorTest
        (stokesParallelogramRestrictVelocity M i u - stokesParallelogramRestrictVelocity M i w)
        (stokesParallelogramRestrictPressure M i p - stokesParallelogramRestrictPressure M i ph)
        k b := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨b, F, _, hF, hc, hfront, hi, hoff⟩ := exists_poissonParallelogramCenterTest M hpar i
  let z := stokesParallelogramRestrictH1 M
  have htrace := tg.traceL_ae_eq 2 p₂ b F hF hc
  have hBoundary : tg.traceL 2 p₂ b = 0 :=
    Lp.eq_zero_iff_ae_eq_zero.mpr (htrace.trans (B.ae_mem_frontier.mono fun _ hx => hfront hx))
  have hDir : poissonBoundaryTrace tg D.carrier b = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have hr : (tg.traceL 2 p₂ b : V → ℝ) =ᵐ[B.σ.restrict D.carrier] F :=
      ae_restrict_of_ae htrace
    exact (poissonBoundaryTrace_ae_eq tg D.carrier b).trans
      (hr.trans ((ae_restrict_mem D.measurableSet_carrier).mono fun _ hx =>
        hfront (D.carrier_subset_frontier hx)))
  have h := stokesParallelogram_assembled_test_balance M tg D f n u w p ph t wT pT hw hp hMom
    b k hDir
  dsimp only at h
  rw [hBoundary, inner_zero_right, sub_zero] at h
  have hp₀ : z i b = poissonParallelogramBubbleH1 (M.strictConvex i) none := by
    apply ext_of_fn_ae_eq
    exact (stokesParallelogram_fn_restrictTest_of_rep M b F hF i _ hi).trans
      (fn_poissonParallelogramBubbleH1 (M.strictConvex i) none).symm
  have hz (j : I) (hj : j ≠ i) : z j b = 0 := by
    apply ext_of_fn_ae_eq
    exact (stokesParallelogram_fn_restrictTest_of_rep M b F hF j 0 (hoff j hj)).trans fn_zero.symm
  have ht (j : I) : (t j).traceL 2 p₂ (z j b) = 0 := by
    by_cases he : j = i
    · subst j
      have hr := stokesParallelogram_fn_restrictTest_of_rep M b F hF i _ hi
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      have hcont : ContinuousOn (poissonParallelogramBubble (M.strictConvex i) none)
          (closure (K[i] : Set V)) :=
        (poissonParallelogramBubble_contDiff (M.strictConvex i) none
          (m := 0)).continuous.continuousOn
      exact ((t i).traceL_ae_eq 2 p₂ (z i b) _ hr hcont).trans
        ((BT i).ae_mem_frontier.mono fun _ hx =>
          poissonParallelogramBubble_center_eq_zero_on_frontier (M.strictConvex i) (hpar i) hx)
    · rw [hz j he, map_zero]
  have hτ : (∑ j, ⟪stokesOutwardTraction (t j) 1 (wT j) (pT j) k,
      (t j).traceL 2 p₂ (z j b)⟫_ℝ) = 0 := Finset.sum_eq_zero fun j _ => by
    rw [ht j, inner_zero_right]
  change _ = ∑ j, ⟪stokesOutwardTraction (t j) 1 (wT j) (pT j) k,
    (t j).traceL 2 p₂ (z j b)⟫_ℝ at h
  rw [hτ] at h
  rw [Finset.sum_eq_single i] at h
  · rw [hp₀, sub_eq_zero] at h
    exact h
  · intro j _ hj
    rw [hz j hj, map_zero, stokesParallelogramMomentumErrorTest_zero, sub_zero]
  · simp

end

end ElmanSilvesterWathen.Chapter03
