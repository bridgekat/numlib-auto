/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section04
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section04
import Numlib.Analysis.PDE.Transport.AdvectionDiffusion

/-!
# Elman, Silvester and Wathen, Section 6.3: Approximation by finite elements

Section 6.3 of [elman2014finite] adds an elementwise strong residual pairing to the conforming
Galerkin equations. The cellwise Laplacians come from compatible $H^2$ restrictions. The low-order
stability result and the higher-order absorption estimate apply to the affine discrete problem on
its homogeneous test space. The compatible cell lifts are constructed on conforming triangular $P_1$
and on finite-dimensional conforming spaces with physical rectangular $Q_1$ representatives. Their
cell Laplacians vanish. On bounded cells with the stated trace, density and wind regularity, the
homogeneous unit bubble exists uniquely, is nonnegative almost everywhere, and has positive mean
when the cell is nonempty. Zero extension assembles the homogeneous cell spaces into the global
bubble space. Testing with an extended bubble gives the exact cell residual equation. The two Green
identities give the local Schur term. On harmonic discrete carriers with cellwise constant
directional derivatives, wind, and source, the global enriched and streamline equations are
equivalent. The weights are the exact cell unit-bubble means. Conforming triangular $P_1$ spaces
with the stated element data meet those hypotheses. On an interval the unit-load bubble solves the
zero-trace weak problem, and eliminating the local correction produces the exact coth weight. The
uniform piecewise affine stencil has the centered recurrence at the effective viscosity.

## Deviations from the source

* **Equations (6.38)–(6.41)** (reading). The Neumann data are kept in the Galerkin load with the
  factor $\epsilon$ from (6.11). Only the extra streamline test is broken.
* **Equations (6.29)–(6.35)** (reading). The scalar weight derivation uses both cellwise constant
  source and wind for affine shapes. A rectangular $Q_1$ directional derivative can vary even with
  constant wind, as shown by the counterexample to Remark 6.10.
* **Equation (6.44)** (reading). For a nonzero frozen wind on an axis-aligned rectangle, the
  streamline length in the footnote is the longest parallel chord. The smart parameter has the
  additional cap $h^2/(16\epsilon)$ and is strictly below the exact interval bubble weight for
  positive wind and viscosity.
* **Problem 6.1** (correction). The derivative diverges at the outflow $x=L$. The printed point
  $x=1$ is the outflow only on the unit interval. When $L>1$ the derivative there converges to
  $1/w$.

## Not formalized

* Higher-order mesh-uniform inverse constants and geometric estimator constants require separate
  estimates. The higher-order stability theorem takes a local inverse bound as input.
* Condensation for variable cell residuals or directional derivatives needs the full local residual
  solve in place of the scalar weight calculation. Strict interior pointwise positivity and explicit
  two-dimensional profiles remain open.
-/

open MeasureTheory Set TopologicalSpace SobolevMultiIndex
open scoped BigOperators ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter06

local notation "H[" T "]" => SobolevEuclidean _ 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean _ 2 2 T

private noncomputable abbrev volumeOn {n : ℕ} (Ω : Opens (FlowSpace n)) :
    Measure (FlowSpace n) := volume.restrict (Ω : Set (FlowSpace n))

local notation "μ[" T "]" => volumeOn T
local notation "L²[" T "]" => Lp ℝ 2 (volumeOn T)

section Galerkin

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Shifting the lift gives a Galerkin problem with a modified load. -/
theorem isConvectionDiffusionGalerkin_iff_shift (a : SesqForm ℝ V) (ℓ : V →L[ℝ] ℝ)
    (S : Submodule ℝ V) (lift u : V) :
    IsConvectionDiffusionGalerkin a ℓ S lift u ↔
      IsGalerkinSolution a (ℓ - a lift) S (u - lift) := by
  change (u - lift ∈ S ∧ ∀ v ∈ S, a u v = ℓ v) ↔
    (u - lift ∈ S ∧ ∀ v ∈ S, a (u - lift) v = (ℓ - a lift) v)
  simp only [map_sub, sub_apply, sub_left_inj]

/-- A bounded form coercive on the complete test space gives a unique
Galerkin solution for the given lift and load. -/
theorem convectionDiffusionGalerkin_unique (a : SesqForm ℝ V) (ℓ : V →L[ℝ] ℝ)
    (S : Submodule ℝ V) [CompleteSpace S] (lift : V) {γ : ℝ}
    (hγ : 0 < γ) (ha : (a.restrict S).IsCoerciveWith γ) :
    ∃! u, IsConvectionDiffusionGalerkin a ℓ S lift u := by
  obtain ⟨x, hx, huniq⟩ := IsGalerkinSolution.existsUnique_of_restrict
    (ℓ := ℓ - a lift) hγ ha
  refine ⟨x + lift, (isConvectionDiffusionGalerkin_iff_shift _ _ _ _ _).mpr (by simpa),
    fun y hy => ?_⟩
  exact sub_eq_iff_eq_add.mp (huniq _ ((isConvectionDiffusionGalerkin_iff_shift _ _ _ _ _).mp hy))

end Galerkin

section Broken

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {σ : Measure (FlowSpace n)} {E : Type*}

local notation "Mesh" => Chapter01.PoissonElementPartition Ω σ E

/-- Compatible cell $H^2$ restrictions for a conforming carrier space. The
second-derivative information is used only on each element. The carrier contains
the lift and discrete test space and may also contain an exact solution. -/
structure StreamlineBrokenH2 (M : Mesh) (X : Submodule ℝ H[Ω]) where
  cellH2 : ∀ e, X →L[ℝ] H₂[M.cell e]
  compatible : ∀ e (v : X), toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    2 (M.cell e) volume (by decide : (1 : ℕ) ≤ 2) (cellH2 e v) =
      Chapter01.poissonCellRestriction M e (v : H[Ω])

private theorem streamlineCellMeasure_le (M : Mesh) (e : E) : μ[M.cell e] ≤ μ[Ω] :=
  Measure.restrict_mono (M.cell_le e) le_rfl

/-- The volume source restricted to an open element. -/
noncomputable def streamlineCellSource (M : Mesh) (f : L²[Ω]) (e : E) : L²[M.cell e] :=
  Lp.monoMeasureL (streamlineCellMeasure_le M e) f

/-- The global wind restricted to an open element. -/
noncomputable def streamlineCellWind (M : Mesh) (w : Lp (FlowSpace n) ⊤ μ[Ω])
    (e : E) : Lp (FlowSpace n) ⊤ μ[M.cell e] :=
  Lp.monoMeasureL (streamlineCellMeasure_le M e) w

/-- Take the weak streamline derivative after restricting a conforming
function and the wind to a cell. -/
noncomputable def streamlineCellDerivative (M : Mesh) (w : Lp (FlowSpace n) ⊤ μ[Ω])
    (e : E) : H[Ω] →L[ℝ] L²[M.cell e] :=
  (windDerivative (M.cell e) (streamlineCellWind M w e)).comp
    (Chapter01.poissonCellRestriction M e)

/-- The actual weak Laplacian of the compatible cell restriction. -/
noncomputable def streamlineCellLaplacian {M : Mesh} {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (e : E) : X →L[ℝ] L²[M.cell e] :=
  (sobolevLaplacianL (M.cell e)).comp (B.cellH2 e)

/-- The strong cell operator $-\epsilon\Delta_T+w\cdot\nabla$. -/
noncomputable def streamlineCellOperator (M : Mesh) {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω]) (e : E) :
    X →L[ℝ] L²[M.cell e] :=
  (streamlineCellDerivative M w e).comp X.subtypeL - ε • streamlineCellLaplacian B e

/-- The two broken expressions in §6.3 and §6.4 use the same strong residual. -/
theorem streamlineCellSource_sub_operator_eq_residual (M : Mesh)
    {X : Submodule ℝ H[Ω]} (B : StreamlineBrokenH2 M X)
    (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω]) (f : L²[Ω]) (e : E) (u : X) :
    streamlineCellSource M f e - streamlineCellOperator M B ε w e u =
      elementResidual ε (streamlineCellSource M f e) (streamlineCellWind M w e)
        (Chapter01.poissonCellRestriction M e (u : H[Ω])) (streamlineCellLaplacian B e u) := by
  simp only [streamlineCellOperator, streamlineCellDerivative, elementResidual,
    sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    Submodule.subtypeL_apply]
  abel

variable [Fintype E]

private noncomputable def streamlineCellForm (M : Mesh) {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω]) (e : E) :
    SesqForm ℝ X :=
  (((innerSL ℝ).comp (streamlineCellOperator M B ε w e)).flip.comp
    ((streamlineCellDerivative M w e).comp X.subtypeL)).flip

set_option synthInstance.maxHeartbeats 120000 in
-- The mixed Sobolev and restricted L² instances are expensive to synthesize.
/-- The streamline diffusion form (6.41) of [elman2014finite]. Each test
streamline derivative is paired with the strong cell operator on the trial function. -/
noncomputable def streamlineDiffusionForm (M : Mesh) {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω]) (δ : E → ℝ) :
    SesqForm ℝ X :=
  (convectionDiffusionForm Ω ε w).restrict X +
    ∑ e, δ e • streamlineCellForm M B ε w e

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 150000 in
-- Elaborating the broken Sobolev restrictions needs extra heartbeats.
/-- The form evaluates to the conforming term plus the broken strong pairing. -/
theorem streamlineDiffusionForm_apply (M : Mesh) {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω])
    (δ : E → ℝ) (u v : X) :
    streamlineDiffusionForm M B ε w δ u v = convectionDiffusionForm Ω ε w u v +
      ∑ e, δ e * ⟪streamlineCellOperator M B ε w e u, streamlineCellDerivative M w e v⟫_ℝ := by
  simp only [streamlineDiffusionForm, add_apply, SesqForm.restrict_apply, sum_apply]
  congr 1

/-- The streamline diffusion load keeps the conforming Neumann contribution
and adds the cell source pairings. -/
noncomputable def streamlineDiffusionLoad (M : Mesh) {X : Submodule ℝ H[Ω]}
    (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω]) (δ : E → ℝ)
    (traceN : H[Ω] →L[ℝ] Lp ℝ 2 σ) (g : Lp ℝ 2 σ) (f : L²[Ω]) : X →L[ℝ] ℝ :=
  (convectionDiffusionLoad Ω ε traceN f g).comp X.subtypeL +
    ∑ e, δ e • (innerSL ℝ (streamlineCellSource M f e)).comp
      ((streamlineCellDerivative M w e).comp X.subtypeL)

/-- The extra load uses just the volume source on each cell. -/
theorem streamlineDiffusionLoad_apply (M : Mesh) {X : Submodule ℝ H[Ω]}
    (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω]) (δ : E → ℝ)
    (traceN : H[Ω] →L[ℝ] Lp ℝ 2 σ) (g : Lp ℝ 2 σ) (f : L²[Ω]) (v : X) :
    streamlineDiffusionLoad M ε w δ traceN g f v =
      convectionDiffusionLoad Ω ε traceN f g v +
        ∑ e, δ e * ⟪streamlineCellSource M f e, streamlineCellDerivative M w e v⟫_ℝ := by
  simp [streamlineDiffusionLoad]

/-- Equation (6.40) is the Galerkin residual plus the weighted broken strong
residual. This formulation also gives the sign of the broken term. -/
theorem streamlineDiffusion_residual_eq (M : Mesh) {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω]) (δ : E → ℝ)
    (traceN : H[Ω] →L[ℝ] Lp ℝ 2 σ) (g : Lp ℝ 2 σ) (f : L²[Ω]) (u v : X) :
    streamlineDiffusionLoad M ε w δ traceN g f v - streamlineDiffusionForm M B ε w δ u v =
      (convectionDiffusionLoad Ω ε traceN f g v - convectionDiffusionForm Ω ε w u v) +
        ∑ e, δ e * ⟪elementResidual ε (streamlineCellSource M f e) (streamlineCellWind M w e)
          (Chapter01.poissonCellRestriction M e (u : H[Ω])) (streamlineCellLaplacian B e u),
          streamlineCellDerivative M w e v⟫_ℝ := by
  rw [streamlineDiffusionLoad_apply, streamlineDiffusionForm_apply]
  simp only [← streamlineCellSource_sub_operator_eq_residual M B, inner_sub_left, mul_sub,
    Finset.sum_sub_distrib]
  ring

/-- The exact equation is consistent with streamline diffusion. The global weak
equation and the strong equation on every cell supply its two terms. -/
theorem streamlineDiffusion_consistent (M : Mesh) {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω]) (δ : E → ℝ)
    (traceN : H[Ω] →L[ℝ] Lp ℝ 2 σ) (g : Lp ℝ 2 σ) (f : L²[Ω]) (u v : X)
    (hweak : convectionDiffusionForm Ω ε w u v = convectionDiffusionLoad Ω ε traceN f g v)
    (hstrong : ∀ e, streamlineCellOperator M B ε w e u = streamlineCellSource M f e) :
    streamlineDiffusionForm M B ε w δ u v = streamlineDiffusionLoad M ε w δ traceN g f v := by
  rw [streamlineDiffusionForm_apply, streamlineDiffusionLoad_apply, hweak]
  simp only [hstrong]

/-- Zero stabilization weights recover the ordinary conforming form and load. -/
theorem streamlineDiffusion_zero_weights (M : Mesh) {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω])
    (traceN : H[Ω] →L[ℝ] Lp ℝ 2 σ) (g : Lp ℝ 2 σ) (f : L²[Ω]) (u v : X) :
    streamlineDiffusionForm M B ε w (fun _ => 0) u v = convectionDiffusionForm Ω ε w u v ∧
      streamlineDiffusionLoad M ε w (fun _ => 0) traceN g f v =
        convectionDiffusionLoad Ω ε traceN f g v := by
  simp [streamlineDiffusionForm_apply, streamlineDiffusionLoad_apply]

omit [Fintype E] in
/-- The cell Petrov residual (6.38)–(6.40). Green's identity applies to the
conforming test while the added directional derivative pairs with the volume
residual. The outgoing flux mismatch retains its negative sign. -/
theorem streamlineDiffusion_cellPetrovResidual {T : Opens (FlowSpace n)}
    {B : BoundaryData T} (F : B.TraceFamily) (ε δ : ℝ) (f : L²[T])
    (w : Lp (FlowSpace n) ⊤ μ[T]) (g : Lp ℝ 2 B.σ) (u : H₂[T]) (v : H[T]) :
    let u₁ := toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 2 T volume
      (by decide : 1 ≤ 2) u
    let tr := F.traceL 2 ENNReal.ofNat_ne_top
    let q := (F.memLp_normalTrace u).toLp (F.normalTrace u)
    let r := elementResidual ε f w u₁ (sobolevLaplacianL T u)
    (convectionDiffusionLoad T ε tr f g v - convectionDiffusionForm T ε w u₁ v) +
        δ * ⟪r, windDerivative T w v⟫_ℝ =
      ⟪r, weakDeriv v 0 + δ • windDerivative T w v⟫_ℝ -
        ε * ⟪edgeResidual (.neumann q g), tr v⟫_ℝ := by
  dsimp only
  rw [convectionDiffusion_cellResidualIdentity F ε f w g u v]
  simp only [inner_add_right, real_inner_smul_right]
  ring

/-- The square of the streamline diffusion energy in (6.42). -/
noncomputable def streamlineDiffusionEnergy (M : Mesh) (ε : ℝ)
    (w : Lp (FlowSpace n) ⊤ μ[Ω]) (δ : E → ℝ) (v : H[Ω]) : ℝ :=
  ε * gradNorm v ^ 2 + ∑ e, δ e * ‖streamlineCellDerivative M w e v‖ ^ 2

/-- The streamline diffusion seminorm. It is a norm on a homogeneous test
space with a Poincaré inequality and positive viscosity. -/
noncomputable def streamlineDiffusionNorm (M : Mesh) (ε : ℝ)
    (w : Lp (FlowSpace n) ⊤ μ[Ω]) (δ : E → ℝ) (v : H[Ω]) : ℝ :=
  Real.sqrt (streamlineDiffusionEnergy M ε w δ v)

/-- The streamline diffusion energy controls the squared gradient seminorm. -/
theorem streamlineDiffusionEnergy_ge_grad (M : Mesh) (ε : ℝ)
    (w : Lp (FlowSpace n) ⊤ μ[Ω]) (δ : E → ℝ) (hδ : ∀ e, 0 ≤ δ e) (v : H[Ω]) :
    ε * gradNorm v ^ 2 ≤ streamlineDiffusionEnergy M ε w δ v :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => mul_nonneg (hδ e) (sq_nonneg _))

/-- The square of the streamline diffusion norm is its defining energy expression. -/
theorem streamlineDiffusionNorm_sq (M : Mesh) (ε : ℝ)
    (w : Lp (FlowSpace n) ⊤ μ[Ω]) (δ : E → ℝ) (hε : 0 ≤ ε) (hδ : ∀ e, 0 ≤ δ e)
    (v : H[Ω]) :
    streamlineDiffusionNorm M ε w δ v ^ 2 = streamlineDiffusionEnergy M ε w δ v :=
  Real.sq_sqrt ((mul_nonneg hε (sq_nonneg _)).trans
    (streamlineDiffusionEnergy_ge_grad M ε w δ hδ v))

/-- Positive diffusion and a Poincaré bound make the streamline energy
separate zero from every nonzero test function. -/
theorem streamlineDiffusionNorm_eq_zero_iff (M : Mesh) (ε : ℝ)
    (w : Lp (FlowSpace n) ⊤ μ[Ω]) (δ : E → ℝ) (hε : 0 < ε) (hδ : ∀ e, 0 ≤ δ e)
    (v : H[Ω]) {C : ℝ} (hp : ‖v‖ ≤ C * gradNorm v) :
    streamlineDiffusionNorm M ε w δ v = 0 ↔ v = 0 := by
  constructor
  · intro hz
    have henergy := streamlineDiffusionNorm_sq M ε w δ hε.le hδ v
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at henergy
    have hgrad := streamlineDiffusionEnergy_ge_grad M ε w δ hδ v
    rw [← henergy] at hgrad
    have hg : gradNorm v = 0 := by
      by_contra hn
      exact (not_lt_of_ge hgrad) (mul_pos hε (sq_pos_of_ne_zero hn))
    exact norm_le_zero_iff.mp (by simpa [hg] using hp)
  · rintro rfl
    have hg : grad (0 : H[Ω]) = 0 := by
      simpa only [zero_smul] using grad_smul (0 : ℝ) (0 : H[Ω])
    simp [streamlineDiffusionNorm, streamlineDiffusionEnergy, gradNorm, hg]

/-- The only term in addition to the energy and the conforming convection
diagonal is the diffusion part of the broken strong operator. -/
theorem streamlineDiffusionForm_self (M : Mesh) {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω])
    (δ : E → ℝ) (v : X) :
    streamlineDiffusionForm M B ε w δ v v =
      streamlineDiffusionEnergy M ε w δ v + convectionForm Ω w v v -
        ∑ e, δ e * (ε * ⟪streamlineCellLaplacian B e v, streamlineCellDerivative M w e v⟫_ℝ) := by
  rw [streamlineDiffusionForm_apply, convectionDiffusionForm_apply,
    Elliptic.dirichletForm_self_eq_gradNorm_sq]
  simp only [streamlineDiffusionEnergy, streamlineCellOperator, sub_apply,
    smul_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The coefficient-one stability bound (6.43) when the broken Laplacian
vanishes and convection has a nonnegative diagonal on the chosen tests. -/
theorem streamlineDiffusion_coercive (M : Mesh) {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω])
    (δ : E → ℝ) (v : X) (hconv : 0 ≤ convectionForm Ω w v v)
    (hlap : ∀ e, streamlineCellLaplacian B e v = 0) :
    streamlineDiffusionEnergy M ε w δ v ≤ streamlineDiffusionForm M B ε w δ v v := by
  rw [streamlineDiffusionForm_self]
  simpa [hlap] using hconv

private theorem streamline_crossTerm_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (a d : V) {ε δ q : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    (h : ε * δ * ‖a‖ ^ 2 ≤ q ^ 2) :
    δ * (ε * ⟪a, d⟫_ℝ) ≤ (ε * q ^ 2 + δ * ‖d‖ ^ 2) / 2 := by
  have ha : Real.sqrt (ε * δ) * ‖a‖ ≤ q := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (ε * δ)) (norm_nonneg a),
      Real.sq_sqrt (mul_nonneg hε hδ),
      sq_nonneg (Real.sqrt (ε * δ) * ‖a‖ - q)]
  have hs : Real.sqrt (ε * δ) = Real.sqrt ε * Real.sqrt δ := Real.sqrt_mul hε δ
  calc
    δ * (ε * ⟪a, d⟫_ℝ) ≤ δ * (ε * (‖a‖ * ‖d‖)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm a d)) hε) hδ
    _ = (Real.sqrt ε * (Real.sqrt (ε * δ) * ‖a‖)) * (Real.sqrt δ * ‖d‖) := by
      rw [hs]
      calc
        _ = (Real.sqrt ε ^ 2) * (Real.sqrt δ ^ 2) * (‖a‖ * ‖d‖) := by
          rw [Real.sq_sqrt hε, Real.sq_sqrt hδ]
          ring
        _ = _ := by ring
    _ ≤ (Real.sqrt ε * q) * (Real.sqrt δ * ‖d‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg ε))
        (mul_nonneg (Real.sqrt_nonneg δ) (norm_nonneg d))
    _ ≤ _ := by
      have h₁ : (Real.sqrt ε * q) ^ 2 = ε * q^2 := by rw [mul_pow, Real.sq_sqrt hε]
      have h₂ : (Real.sqrt δ * ‖d‖) ^ 2 = δ * ‖d‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hδ]
      linarith [sq_nonneg (Real.sqrt ε * q - Real.sqrt δ * ‖d‖),
        show (Real.sqrt ε * q - Real.sqrt δ * ‖d‖) ^ 2 =
          (Real.sqrt ε * q) ^ 2 + (Real.sqrt δ * ‖d‖) ^ 2 -
            2 * ((Real.sqrt ε * q) * (Real.sqrt δ * ‖d‖)) by ring]

/-- The gradient energy decomposes over the almost-everywhere disjoint volume
partition, with genuine Sobolev restrictions on the cells. -/
theorem streamlineCell_gradNorm_sq_sum (M : Mesh) (v : H[Ω]) :
    ∑ e, gradNorm (Chapter01.poissonCellRestriction M e v) ^ 2 = gradNorm v ^ 2 := by
  simp only [← Elliptic.dirichletForm_self_eq_gradNorm_sq, Elliptic.dirichletForm_apply]
  let g (x : FlowSpace n) := ∑ i : Fin n, weakDeriv v (MultiIndexLE.single i) x *
    weakDeriv v (MultiIndexLE.single i) x
  have hg : Integrable g μ[Ω] := integrable_finsetSum _ fun i _ => by
    simpa [RCLike.inner_apply, pow_two] using L2.integrable_inner (𝕜 := ℝ)
      (weakDeriv v (MultiIndexLE.single i)) (weakDeriv v (MultiIndexLE.single i))
  have hu : μ[Ω] = ∑ e, μ[M.cell e] :=
    (Measure.restrict_congr_set M.volume_cover).symm.trans
      ((Measure.restrict_iUnion_ae M.volume_disjoint
        fun e => (M.cell e).isOpen.measurableSet.nullMeasurableSet).trans (Measure.sum_fintype _))
  trans ∑ e, ∫ x, g x ∂μ[M.cell e]
  · refine Finset.sum_congr rfl fun e _ => integral_congr_ae ?_
    have hd := ae_all_iff.mpr
      (fun i : Fin n => weakDeriv_restrictL (M.cell_le e) v (MultiIndexLE.single i))
    filter_upwards [hd] with x hx
    exact Finset.sum_congr rfl fun i _ => by
      unfold Chapter01.poissonCellRestriction
      rw [hx i]
  · change _ = ∫ x, g x ∂μ[Ω]
    rw [hu]
    exact (integral_finsetSum_measure fun e _ =>
      hg.mono_measure (Measure.restrict_mono (M.cell_le e) le_rfl)).symm

/-- Under the local inverse estimates and weight caps, the absolute value
of the broken Laplacian term is at most half the streamline energy. -/
theorem streamlineDiffusion_crossTerm_abs_le (M : Mesh)
    {X : Submodule ℝ H[Ω]} (B : StreamlineBrokenH2 M X) (ε : ℝ) (hε : 0 < ε)
    (w : Lp (FlowSpace n) ⊤ μ[Ω]) (δ h C : E → ℝ) (v : X)
    (hδ : ∀ e, 0 ≤ δ e) (hh : ∀ e, 0 < h e) (hC : ∀ e, 0 < C e)
    (hweight : ∀ e, δ e ≤ (h e) ^ 2 / (ε * (C e) ^ 2))
    (hinverse : ∀ e, ‖streamlineCellLaplacian B e v‖ ≤ (C e / h e) *
      gradNorm (Chapter01.poissonCellRestriction M e (v : H[Ω]))) :
    |∑ e, δ e * (ε * ⟪streamlineCellLaplacian B e v, streamlineCellDerivative M w e v⟫_ℝ)| ≤
      streamlineDiffusionEnergy M ε w δ v / 2 := by
  let q (e : E) := gradNorm (Chapter01.poissonCellRestriction M e (v : H[Ω]))
  have hq (e : E) : 0 ≤ q e := gradNorm_nonneg _
  have hlocal (e : E) : ε * δ e * ‖streamlineCellLaplacian B e v‖ ^ 2 ≤ q e ^ 2 := calc
    _ ≤ ε * ((h e) ^ 2 / (ε * (C e) ^ 2)) * ((C e / h e) * q e) ^ 2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hweight e) hε.le)
        (pow_le_pow_left₀ (norm_nonneg _) (hinverse e) 2) (sq_nonneg _)
        (mul_nonneg hε.le (div_nonneg (sq_nonneg _) (mul_nonneg hε.le (sq_nonneg _))))
    _ = _ := by field_simp [ne_of_gt hε, ne_of_gt (hh e), ne_of_gt (hC e)]
  have hlocalAbs (e : E) :
      |δ e * (ε * ⟪streamlineCellLaplacian B e v, streamlineCellDerivative M w e v⟫_ℝ)| ≤
        (ε * q e ^ 2 + δ e * ‖streamlineCellDerivative M w e v‖ ^ 2) / 2 := by
    apply abs_le.mpr
    constructor
    · have h := streamline_crossTerm_le (streamlineCellLaplacian B e v)
        (-streamlineCellDerivative M w e v) hε.le (hδ e) (hq e) (hlocal e)
      simp only [inner_neg_right, norm_neg, mul_neg] at h
      linarith
    · exact streamline_crossTerm_le (streamlineCellLaplacian B e v)
        (streamlineCellDerivative M w e v) hε.le (hδ e) (hq e) (hlocal e)
  have hsum := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum fun e _ => hlocalAbs e)
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hgrad := congrArg (ε * ·) (streamlineCell_gradNorm_sq_sum M (v : H[Ω]))
  unfold streamlineDiffusionEnergy
  change ε * (∑ e, q e ^ 2) = _ at hgrad
  linarith

/-- Higher-order stability (Problem 6.5). The geometric inverse constants
are inputs. The cell gradient squares add up to the global gradient square. -/
theorem streamlineDiffusion_coercive_of_inverseEstimate (M : Mesh)
    {X : Submodule ℝ H[Ω]} (B : StreamlineBrokenH2 M X) (ε : ℝ) (hε : 0 < ε)
    (w : Lp (FlowSpace n) ⊤ μ[Ω]) (δ h C : E → ℝ) (v : X)
    (hδ : ∀ e, 0 ≤ δ e) (hh : ∀ e, 0 < h e) (hC : ∀ e, 0 < C e)
    (hconv : 0 ≤ convectionForm Ω w v v)
    (hweight : ∀ e, δ e ≤ (h e) ^ 2 / (ε * (C e) ^ 2))
    (hinverse : ∀ e, ‖streamlineCellLaplacian B e v‖ ≤ (C e / h e) *
      gradNorm (Chapter01.poissonCellRestriction M e (v : H[Ω]))) :
    streamlineDiffusionEnergy M ε w δ v / 2 ≤ streamlineDiffusionForm M B ε w δ v v := by
  have hcross := (le_abs_self _).trans
    (streamlineDiffusion_crossTerm_abs_le M B ε hε w δ h C v hδ hh hC hweight hinverse)
  rw [streamlineDiffusionForm_self]
  linarith

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 150000 in
-- The two nested Sobolev subspaces require additional elaboration time.
/-- Positive energy coercivity and a Poincaré bound on the homogeneous test
space give a unique solution with the prescribed affine lift. The coercivity
constant in its Sobolev norm is $β ε/C ^ 2$. -/
theorem streamlineDiffusion_existsUnique_of_energy (M : Mesh) {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (ε : ℝ) (w : Lp (FlowSpace n) ⊤ μ[Ω])
    (δ : E → ℝ) (traceN : H[Ω] →L[ℝ] Lp ℝ 2 σ) (g : Lp ℝ 2 σ) (f : L²[Ω])
    (S : Submodule ℝ X) [CompleteSpace S] (lift : X) {β C : ℝ}
    (hε : 0 < ε) (hβ : 0 < β) (hC : 0 < C) (hδ : ∀ e, 0 ≤ δ e)
    (hp : ∀ v : S, ‖v‖ ≤ C * gradNorm ((v : X) : H[Ω]))
    (ha : ∀ v : S, β * streamlineDiffusionEnergy M ε w δ ((v : X) : H[Ω]) ≤
      streamlineDiffusionForm M B ε w δ v v) :
    ∃! u, IsConvectionDiffusionGalerkin (streamlineDiffusionForm M B ε w δ)
      (streamlineDiffusionLoad M ε w δ traceN g f) S lift u := by
  apply convectionDiffusionGalerkin_unique _ _ _ _ (γ := β * ε / C ^ 2) (by positivity)
  change ∀ v : S, β * ε / C ^ 2 * ‖v‖ ^ 2 ≤ streamlineDiffusionForm M B ε w δ (v : X) (v : X)
  intro v
  have hp' := pow_le_pow_left₀ (norm_nonneg v) (hp v) 2
  rw [mul_pow, mul_comm (C ^ 2), ← div_le_iff₀ (sq_pos_of_pos hC)] at hp'
  have henergy := streamlineDiffusionEnergy_ge_grad M ε w δ hδ ((v : X) : H[Ω])
  calc
    β * ε / C ^ 2 * ‖v‖ ^ 2 = β * ε * (‖v‖ ^ 2 / C ^ 2) := by ring
    _ ≤ β * ε * gradNorm ((v : X) : H[Ω]) ^ 2 :=
      mul_le_mul_of_nonneg_left hp' (mul_nonneg hβ.le hε.le)
    _ ≤ β * streamlineDiffusionEnergy M ε w δ ((v : X) : H[Ω]) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left henergy hβ.le
    _ ≤ _ := ha v

end Broken

section LowOrderCells

open MvPolynomial

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {σ : Measure (FlowSpace n)} {E : Type*}

local notation "Mesh" => Chapter01.PoissonElementPartition Ω σ E
local notation "bₙ" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin n) ℝ)
local notation "lower[" T "]" => toLowerOrderL ℝ bₙ 2 T volume (by decide : (1 : ℕ) ≤ 2)

private theorem streamlineLowerOrder_eq_of_rep {T : Opens (FlowSpace n)} {φ : FlowSpace n → ℝ}
    {u : H₂[T]} {v : H[T]} (hu : fn u =ᵐ[μ[T]] φ) (hv : fn v =ᵐ[μ[T]] φ) :
    lower[T] u = v :=
  ext_of_fn_ae_eq (hu.trans hv.symm)

set_option maxHeartbeats 800000 in
-- Elaborating the normed Sobolev structure and the continuous lift is expensive.
/-- Construct the bounded broken $H^2$ lift on a finite-dimensional conforming
space from pointwise existence of the compatible cell restrictions. Uniqueness
of the Sobolev restriction gives linearity. -/
noncomputable def StreamlineBrokenH2.of_cellRestrictions (M : Mesh) (X : Submodule ℝ H[Ω])
    [FiniteDimensional ℝ X]
    (h : ∀ e (v : X), ∃ u : H₂[M.cell e],
      lower[M.cell e] u = Chapter01.poissonCellRestriction M e (v : H[Ω])) :
    StreamlineBrokenH2 M X := by
  classical
  choose u hu using h
  have hinj (e : E) : Function.Injective lower[M.cell e] :=
    toLowerOrderL_injective (by decide : (1 : ℕ) ≤ 2)
  let L (e : E) : X →ₗ[ℝ] H₂[M.cell e] :=
    { toFun := u e
      map_add' := fun v w => hinj e (by
        rw [map_add, hu, hu, hu]
        simp only [Submodule.coe_add, map_add])
      map_smul' := fun c v => hinj e (by
        rw [map_smul, hu, hu]
        simp only [Submodule.coe_smul, map_smul, RingHom.id_apply]) }
  exact ⟨fun e => (L e).toContinuousLinearMap, hu⟩

private theorem laplacian_eq_zero_of_topSeminorm_eq_zero {T : Opens (FlowSpace n)}
    (u : H₂[T]) (h : topSeminorm ℝ bₙ 2 2 T volume u = 0) :
    sobolevLaplacianL T u = 0 := by
  rw [sobolevLaplacianL_apply]
  apply Finset.sum_eq_zero
  intro i _
  exact (topSeminorm_eq_zero_iff u).mp h
    ⟨MultiIndexLE.addSingle i (MultiIndexLE.single i), by
      rw [MultiIndexLE.sum_addSingle]
      simp [MultiIndexLE.single]⟩

/-- The weak Laplacian vanishes for every physical affine polynomial representative.
In fact the Sobolev seminorm of order two vanishes. -/
theorem affineP1_topSeminorm_eq_zero {T : Opens (FlowSpace n)}
    (u : H₂[T]) {q : MvPolynomial (Fin n) ℝ} (hq : q.totalDegree ≤ 1)
    (hu : fn u =ᵐ[μ[T]] fun x => eval (fun i => x i) q) :
    topSeminorm ℝ bₙ 2 2 T volume u = 0 := by
  apply topSeminorm_eq_zero_of_fn_ae_eq_evalBasis u (q := q) (k := 1)
  · exact fun m hm => (MvPolynomial.le_totalDegree hm).trans hq
  · exact hu.mono fun x hx => hx.trans (evalBasis_basisFun q x).symm


/-- For a cell Laplacian that vanishes identically, the scaled inverse bound
used in Problem 6.5 holds for any positive length, with constant one. -/
theorem streamlineDiffusion_laplacianInverse_of_zero (M : Mesh) {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (e : E) {h : ℝ} (hh : 0 < h)
    (hz : ∀ v, streamlineCellLaplacian B e v = 0) (v : X) :
    ‖streamlineCellLaplacian B e v‖ ≤
      (1 / h) * gradNorm (Chapter01.poissonCellRestriction M e (v : H[Ω])) := by
  rw [hz, norm_zero]
  exact mul_nonneg (by positivity) (gradNorm_nonneg _)

end LowOrderCells

section PlanarLowOrderCells

open MvPolynomial EuclideanSpace

local notation "V₂" => FlowSpace 2

variable {Ω : Opens V₂} {σ : Measure V₂} {E : Type*}

/-- Each restriction from the conforming triangular $P_1$ space has an
affine polynomial representative in physical coordinates. -/
theorem triangulationP1_cell_rep (mesh : Triangulation Ω) (e : mesh.elems)
    (v : mesh.polySpace 2 1) :
    ∃ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ 1 ∧
      fn (v : H[Ω]) =ᵐ[μ[mesh.Kopens e]] fun x => eval (fun i => x i) q := by
  obtain ⟨p, hp, hrep⟩ := mesh.isPiecewisePoly_polySpaceRep 2 v e
  let L := (mesh.linearPart e).symm.toLinearMap
  let A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap.comp
      (L.comp (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap)
  let c : Fin 2 → ℝ := fun i => -(L (e.1 0)) i
  refine ⟨bind₁ (Quadrature.affinePoly A c) p,
    (totalDegree_bind₁_le_of_totalDegree_le_one
      (Quadrature.totalDegree_affinePoly_le A c) p).trans hp, ?_⟩
  have hle : μ[mesh.Kopens e] ≤ μ[Ω] := Measure.restrict_mono (mesh.K_subset e) le_rfl
  filter_upwards [ae_mono hle (mesh.fn_ae_eq_polySpaceRep 2 v),
    ae_restrict_mem (mesh.Kopens e).isOpen.measurableSet] with x hx hxK
  have hclosed : x ∈ mesh.closedK e := by
    rw [← mesh.closure_K]
    exact subset_closure hxK
  rw [hx, hrep x hclosed]
  rw [← Quadrature.eval_add_eq_eval_bind₁]
  congr 2
  funext j
  change (L (x - e.1 0)) j = (L x) j + -(L (e.1 0)) j
  rw [map_sub, PiLp.sub_apply, sub_eq_add_neg]

/-- The actual conforming triangular $P_1$ space has compatible cell $H^2$
restrictions and identically zero broken Laplacian. The Neumann portion of the
partition is arbitrary and its volume cells are the open triangles. -/
theorem streamlineDiffusion_lowOrderSpace (mesh : Triangulation Ω)
    (M : Chapter01.PoissonElementPartition Ω σ mesh.elems)
    (hM : ∀ e, M.cell e = mesh.Kopens e) :
    ∃ B : StreamlineBrokenH2 M (mesh.polySpace 2 1),
      ∀ e v, streamlineCellLaplacian B e v = 0 := by
  let P := Chapter01.conformingTriangleP1 mesh
  let := mesh.finiteDimensional_polySpace 2 P.conforming P.node_mem P.reproduce
  have hcell (e : mesh.elems) (v : mesh.polySpace 2 1) :
      ∃ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ 1 ∧
        fn (v : H[Ω]) =ᵐ[μ[M.cell e]] fun x => eval (fun i => x i) q := by
    rw [hM e]
    exact triangulationP1_cell_rep mesh e v
  have hb (e : mesh.elems) : Bornology.IsBounded (M.cell e : Set V₂) := by
    rw [hM e, Triangulation.coe_Kopens]
    exact mesh.isBounded.subset (mesh.K_subset e)
  have hl (e : mesh.elems) (v : mesh.polySpace 2 1) :
      ∃ u : H₂[M.cell e],
        toLowerOrderL ℝ (basisFun (Fin 2) ℝ).toBasis 2 (M.cell e) volume
          (by decide : (1 : ℕ) ≤ 2) u = Chapter01.poissonCellRestriction M e (v : H[Ω]) := by
    obtain ⟨q, _, hq⟩ := hcell e v
    refine ⟨SobolevEuclidean.ofPolynomial (hb e) q, streamlineLowerOrder_eq_of_rep
      (SobolevEuclidean.fn_ofPolynomial (hb e) q) ?_⟩
    exact (fn_restrictL (M.cell_le e) (v : H[Ω])).trans hq
  let B := StreamlineBrokenH2.of_cellRestrictions M (mesh.polySpace 2 1) hl
  refine ⟨B, fun e v => ?_⟩
  obtain ⟨q, hq, hv⟩ := hcell e v
  have hrep : fn (B.cellH2 e v) =ᵐ[μ[M.cell e]] fun x => eval (fun i => x i) q := by
    change fn (toLowerOrderL ℝ (basisFun (Fin 2) ℝ).toBasis 2 (M.cell e) volume
      (by decide : (1 : ℕ) ≤ 2) (B.cellH2 e v)) =ᵐ[μ[M.cell e]] _
    rw [B.compatible]
    exact (fn_restrictL (M.cell_le e) (v : H[Ω])).trans hv
  exact laplacian_eq_zero_of_topSeminorm_eq_zero _ (affineP1_topSeminorm_eq_zero _ hq hrep)

/-- A finite-dimensional conforming carrier with physical axis-aligned $Q_1$
representatives on bounded cells has compatible $H^2$ restrictions and zero
broken Laplacian. The hypothesis names physical polynomials, as obtained
from tensor $Q_1$ by independent affine changes of the two coordinates. -/
theorem streamlineDiffusion_rectangularQ1Space (M : Chapter01.PoissonElementPartition Ω σ E)
    (X : Submodule ℝ H[Ω]) [FiniteDimensional ℝ X]
    (hb : ∀ e, Bornology.IsBounded (M.cell e : Set V₂))
    (hshape : ∀ e (v : X), ∃ a b c d : ℝ,
      fn (v : H[Ω]) =ᵐ[μ[M.cell e]] rectangularQ1 a b c d) :
    ∃ B : StreamlineBrokenH2 M X, ∀ e v, streamlineCellLaplacian B e v = 0 := by
  have hs (a b c d : ℝ) : ContDiff ℝ 2 (rectangularQ1 a b c d) := by
    unfold rectangularQ1
    fun_prop
  have hl (e : E) (v : X) : ∃ u : H₂[M.cell e],
      toLowerOrderL ℝ (basisFun (Fin 2) ℝ).toBasis 2 (M.cell e) volume
        (by decide : (1 : ℕ) ≤ 2) u = Chapter01.poissonCellRestriction M e (v : H[Ω]) := by
    obtain ⟨a, b, c, d, hv⟩ := hshape e v
    obtain ⟨u, hu⟩ := ((hs a b c d).contDiffOn.contDiffOnClosure (M.cell e).isOpen
      |>.memSobolevMultiIndex_of_isBounded_of_le (M.cell e) (hb e) 2
        (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 2)).exists_sobolevMultiIndex
    exact ⟨u, streamlineLowerOrder_eq_of_rep hu
      ((fn_restrictL (M.cell_le e) (v : H[Ω])).trans hv)⟩
  let B := StreamlineBrokenH2.of_cellRestrictions M X hl
  refine ⟨B, fun e v => ?_⟩
  obtain ⟨a, b, c, d, hv⟩ := hshape e v
  have hrep : fn (B.cellH2 e v) =ᵐ[μ[M.cell e]] rectangularQ1 a b c d := by
    change fn (toLowerOrderL ℝ (basisFun (Fin 2) ℝ).toBasis 2 (M.cell e) volume
      (by decide : (1 : ℕ) ≤ 2) (B.cellH2 e v)) =ᵐ[μ[M.cell e]] _
    rw [B.compatible]
    exact (fn_restrictL (M.cell_le e) (v : H[Ω])).trans hv
  apply Lp.ext
  exact (Chapter01.poissonLaplacian_ae_eq (hs a b c d).contDiffOn hrep).trans
    ((show Laplacian.laplacian (rectangularQ1 a b c d) =ᵐ[μ[M.cell e]] 0 from
      Filter.Eventually.of_forall (laplacian_rectangularQ1 a b c d)).trans
      (Lp.coeFn_zero ℝ 2 _).symm)

end PlanarLowOrderCells

/-- The mesh Péclet number (6.24) includes the factor of two in the denominator. -/
noncomputable def meshPecletNumber (W h ε : ℝ) : ℝ := AdvectionDiffusion.localPeclet W h ε

/-- The mesh Péclet number equals the global Péclet number times $h/L$, with the factor $1/2$
included.
-/
theorem meshPecletNumber_eq_global (W h L ε : ℝ) (hL : L ≠ 0) :
    meshPecletNumber W h ε = (|W| * L / ε) / 2 * (h / L) := by
  unfold meshPecletNumber AdvectionDiffusion.localPeclet
  field_simp

/-- Streamline length of an axis-aligned rectangle. Zero wind components are
omitted from the minimum. The zero-wind length is set to zero. -/
noncomputable def rectangleStreamlineLength (hx hy : ℝ) (w : FlowSpace 2) : ℝ :=
  if w 0 = 0 then
    if w 1 = 0 then 0 else hy * ‖w‖ / |w 1|
  else if w 1 = 0 then hx * ‖w‖ / |w 0|
  else min (hx * ‖w‖ / |w 0|) (hy * ‖w‖ / |w 1|)

/-- The streamline length is the largest distance allowed by both coordinate
widths, with a zero wind component imposing no bound in its coordinate. -/
theorem le_rectangleStreamlineLength_iff {hx hy L : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    {w : FlowSpace 2} (hw : w ≠ 0) :
    L ≤ rectangleStreamlineLength hx hy w ↔
      L * |w 0| ≤ hx * ‖w‖ ∧ L * |w 1| ≤ hy * ‖w‖ := by
  unfold rectangleStreamlineLength
  by_cases h₀ : w 0 = 0
  · have h₁ : w 1 ≠ 0 := by
      intro h₁
      apply hw
      ext i
      fin_cases i <;> assumption
    rw [ite_eq_left h₀, ite_eq_right h₁, le_div_iff₀ (abs_pos.mpr h₁), h₀, abs_zero, mul_zero]
    simp [mul_nonneg hhx (norm_nonneg w)]
  · by_cases h₁ : w 1 = 0
    · rw [ite_eq_right h₀, ite_eq_left h₁, le_div_iff₀ (abs_pos.mpr h₀), h₁, abs_zero, mul_zero]
      simp [mul_nonneg hhy (norm_nonneg w)]
    · rw [ite_eq_right h₀, ite_eq_right h₁, le_min_iff,
        le_div_iff₀ (abs_pos.mpr h₀), le_div_iff₀ (abs_pos.mpr h₁)]

/-- For a nonzero frozen wind on an axis-aligned rectangle, the length in the
footnote to (6.44) is the maximum chord length in the wind direction. A chord
through the rectangle centre attains it. -/
theorem rectangleStreamlineLength_isGreatest {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (c : FlowSpace 2) {w : FlowSpace 2} (hw : w ≠ 0) :
    let K : Set (FlowSpace 2) := {x | |x 0 - c 0| ≤ hx / 2 ∧ |x 1 - c 1| ≤ hy / 2}
    IsGreatest {L : ℝ | 0 ≤ L ∧ ∃ x ∈ K, ∃ y ∈ K, y - x = (L / ‖w‖) • w}
      (rectangleStreamlineLength hx hy w) := by
  let L := rectangleStreamlineLength hx hy w
  have hw' := norm_pos_iff.mpr hw
  have hL : 0 ≤ L := (le_rectangleStreamlineLength_iff hhx hhy hw).mpr
    ⟨by simpa using mul_nonneg hhx hw'.le, by simpa using mul_nonneg hhy hw'.le⟩
  have hfits : L * |w 0| ≤ hx * ‖w‖ ∧ L * |w 1| ≤ hy * ‖w‖ :=
    (le_rectangleStreamlineLength_iff hhx hhy hw).mp le_rfl
  let d := (L / (2 * ‖w‖)) • w
  have hd (i : Fin 2) (h : ℝ) (hi : L * |w i| ≤ h * ‖w‖) : |d i| ≤ h / 2 := by
    change |(L / (2 * ‖w‖)) * w i| ≤ h / 2
    rw [abs_mul, abs_of_nonneg (div_nonneg hL (by positivity)), div_mul_eq_mul_div,
      div_le_iff₀ (mul_pos two_pos hw')]
    linarith only [hi]
  constructor
  · refine ⟨hL, c - d, ⟨?_, ?_⟩, c + d, ⟨?_, ?_⟩, ?_⟩
    · simpa only [PiLp.sub_apply, sub_sub_cancel_left, abs_neg] using hd 0 hx hfits.1
    · simpa only [PiLp.sub_apply, sub_sub_cancel_left, abs_neg] using hd 1 hy hfits.2
    · simpa only [PiLp.add_apply, add_sub_cancel_left] using hd 0 hx hfits.1
    · simpa only [PiLp.add_apply, add_sub_cancel_left] using hd 1 hy hfits.2
    · have hcoef : L / (2 * ‖w‖) + L / (2 * ‖w‖) = L / ‖w‖ := by
        field_simp
        ring
      change c + d - (c - d) = (L / ‖w‖) • w
      rw [show c + d - (c - d) = d + d by abel]
      exact (add_smul _ _ _).symm.trans (congrArg (· • w) hcoef)
  · intro ℓ hℓ
    obtain ⟨hℓ, x, hxK, y, hyK, hxy⟩ := hℓ
    apply (le_rectangleStreamlineLength_iff hhx hhy hw).mpr
    have hc (i : Fin 2) (a : ℝ) (hx' : |x i - c i| ≤ a / 2) (hy' : |y i - c i| ≤ a / 2) :
        ℓ * |w i| ≤ a * ‖w‖ := by
      have hdist : |y i - x i| ≤ a := calc
        _ = |(y i - c i) - (x i - c i)| := by congr 1; ring
        _ ≤ |y i - c i| + |x i - c i| := abs_sub _ _
        _ ≤ _ := by linarith
      have he : y i - x i = (ℓ / ‖w‖) * w i := congrArg (fun z : FlowSpace 2 => z i) hxy
      rw [he, abs_mul, abs_of_nonneg (div_nonneg hℓ hw'.le), div_mul_eq_mul_div,
        div_le_iff₀ hw'] at hdist
      exact hdist
    exact ⟨hc 0 hx hxK.1 hyK.1, hc 1 hy hxK.2 hyK.2⟩

/-- The local Péclet number from the centroid wind and the streamline length. -/
noncomputable def elementPecletNumber {n : ℕ} (w : FlowSpace n) (h ε : ℝ) : ℝ :=
  meshPecletNumber ‖w‖ h ε

/-- The parameter in (6.44), expressed using the speed (or signed interval wind). -/
noncomputable def streamlineDiffusionParameter (s h ε : ℝ) : ℝ :=
  if 1 < meshPecletNumber s h ε then
    (h / (2 * |s|)) * (1 - 1 / meshPecletNumber s h ε)
  else 0

/-- With zero wind, the streamline diffusion parameter vanishes. -/
theorem streamlineDiffusionParameter_zero_wind (h ε : ℝ) :
    streamlineDiffusionParameter 0 h ε = 0 := by
  simp [streamlineDiffusionParameter, meshPecletNumber, AdvectionDiffusion.localPeclet]

/-- The streamline diffusion parameter is nonnegative under the stated assumptions. -/
theorem streamlineDiffusionParameter_nonneg (s h ε : ℝ) (hh : 0 ≤ h) :
    0 ≤ streamlineDiffusionParameter s h ε := by
  unfold streamlineDiffusionParameter
  split_ifs with hp
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr
      ((div_le_iff₀ (zero_lt_one.trans hp)).mpr (by linarith)))
  · exact le_rfl

/-- Along the wind, the method adds precisely the viscosity needed to reach
the Péclet-one threshold when the unstabilized cell is above that threshold. -/
theorem streamlineDiffusionParameter_effectiveViscosity (s h ε : ℝ) (hε : 0 < ε) :
    ε + streamlineDiffusionParameter s h ε * s ^ 2 = max ε (|s| * h / 2) := by
  have hp := AdvectionDiffusion.mul_localPeclet (β := s) (h := h) hε.ne'
  change 2 * ε * meshPecletNumber s h ε = |s| * h at hp
  unfold streamlineDiffusionParameter
  split_ifs with hPe
  · have hs : |s| ≠ 0 := by
      intro hs
      rw [hs, zero_mul] at hp
      exact (mul_pos (by positivity) (zero_lt_one.trans hPe)).ne' hp
    have hmax : ε ≤ |s| * h / 2 := by
      have := mul_le_mul_of_nonneg_left hPe.le (show 0 ≤ 2 * ε by positivity)
      linarith
    rw [max_eq_right hmax, ← sq_abs s]
    have hprod : h * |s| = 2 * ε * meshPecletNumber s h ε := by linarith
    calc
      ε + (h / (2 * |s|) * (1 - 1 / meshPecletNumber s h ε)) * |s| ^ 2 =
          ε + h * |s| / 2 * (1 - 1 / meshPecletNumber s h ε) := by
        field_simp
      _ = _ := by
        rw [hprod, ← hp]
        field_simp [ne_of_gt (zero_lt_one.trans hPe)]
        ring
  · have hmax : |s| * h / 2 ≤ ε := by
      have := mul_le_mul_of_nonneg_left (le_of_not_gt hPe) (show 0 ≤ 2 * ε by positivity)
      linarith
    simp [max_eq_left hmax]

/-- With positive physical viscosity, the stabilized mesh Péclet number is at most one. -/
theorem streamlineDiffusionParameter_effectivePeclet_le_one (s h ε : ℝ) (hε : 0 < ε) :
    meshPecletNumber s h (ε + streamlineDiffusionParameter s h ε * s ^ 2) ≤ 1 := by
  rw [streamlineDiffusionParameter_effectiveViscosity _ _ _ hε]
  unfold meshPecletNumber AdvectionDiffusion.localPeclet
  rw [div_le_iff₀ (mul_pos two_pos (hε.trans_le (le_max_left _ _)))]
  linarith [le_max_right ε (|s| * h / 2)]

/-- The smart weight satisfies the cap with the same speed and directional
length used in its definition. Problem 6.8 additionally needs comparison
with the physical cell wind bound and longest edge. -/
theorem streamlineDiffusionParameter_mul_speed_le (s h ε : ℝ) (hh : 0 ≤ h)
    (hε : 0 < ε) : streamlineDiffusionParameter s h ε * |s| ≤ h / 2 := by
  by_cases hs : s = 0
  · simpa [hs] using (div_nonneg hh two_pos.le)
  · have hp := streamlineDiffusionParameter_effectiveViscosity s h ε hε
    have hle : max ε (|s| * h / 2) ≤ ε + |s| * h / 2 := by
      exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left hε.le)
    apply le_of_mul_le_mul_right _ (abs_pos.mpr hs)
    rw [mul_assoc, ← pow_two, sq_abs]
    nlinarith only [hp, hle]

/-- At fixed length and positive viscosity, the smart weight is bounded by
$h^2/(16\epsilon)$ for all speeds. The constant comes from completing the
square in the active branch. -/
theorem streamlineDiffusionParameter_le_sq_div (s h ε : ℝ) (hε : 0 < ε) :
    streamlineDiffusionParameter s h ε ≤ h ^ 2 / (16 * ε) := by
  by_cases hs : s = 0
  · subst s
    rw [streamlineDiffusionParameter_zero_wind]
    positivity
  have hsq : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hb : 0 ≤ h ^ 2 / (16 * ε) := by positivity
  have he := streamlineDiffusionParameter_effectiveViscosity s h ε hε
  apply le_of_mul_le_mul_right _ hsq
  have hcoef : (h ^ 2 / (16 * ε)) * s ^ 2 = (h * |s|) ^ 2 / (16 * ε) := by
    rw [mul_pow, sq_abs]
    ring
  rw [hcoef]
  rcases le_total ε (|s| * h / 2) with hp | hp
  · rw [max_eq_right hp] at he
    have hbound : |s| * h / 2 - ε ≤ (h * |s|) ^ 2 / (16 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (h * |s| - 4 * ε)]
    linarith only [he, hbound]
  · rw [max_eq_left hp] at he
    linarith only [he, show 0 ≤ (h * |s|) ^ 2 / (16 * ε) by positivity]

/-- The cell weight from (6.34) is the average of the unit-load bubble.
The same functional applies to an approximate bubble. -/
noncomputable def residualFreeBubbleParameter {n : ℕ} {T : Opens (FlowSpace n)}
    (d : H[T]) : ℝ := elementResidualMean (T := T) (weakDeriv d 0)

/-- The local unit-load bubble on the closure of compactly supported smooth
functions. The convection energy vanishes by the divergence and trace identities.
Poincaré on the homogeneous test space then gives coercivity. -/
theorem existsUnique_residualFreeUnitBubble {d : ℕ} {T : Opens (FlowSpace (d + 1))}
    {B : BoundaryData T} (F : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity (d + 1) 2 T)
    {W : FlowSpace (d + 1) → FlowSpace (d + 1)}
    (hW₀ : ContinuousOn W (closure (T : Set (FlowSpace (d + 1)))))
    (hW : ContDiffOnClosure ℝ 1 W (T : Set (FlowSpace (d + 1))))
    (hdiv : EuclideanSpace.div W =ᵐ[μ[T]] 0) {ε : ℝ} (hε : 0 < ε) :
    letI := B.isFiniteMeasure_volume_restrict
    ∃! b : SobolevEuclideanZero (d + 1) 1 2 T,
      ∀ v : SobolevEuclideanZero (d + 1) 1 2 T,
        convectionDiffusionForm T ε (closureWindLp B hW₀) b v =
          Elliptic.load T (Lp.const 2 (μ[T]) (1 : ℝ)) v := by
  let := B.isFiniteMeasure_volume_restrict
  let S := SobolevEuclideanZero (d + 1) 1 2 T
  let a := convectionDiffusionForm T ε (closureWindLp B hW₀)
  let f := Lp.const 2 (μ[T]) (1 : ℝ)
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : FlowSpace (d + 1))).mp B.isBounded
  have hR : (T : Set (FlowSpace (d + 1))) ⊆ Metric.ball 0 (max 1 r) :=
    hr.trans (Metric.ball_subset_ball (le_max_right _ _))
  let C : ℝ := (1 + (2 * max 1 r) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
  have hC : 0 < C := by dsimp [C]; positivity
  have hP (v : S) : ‖(v : H[T])‖ ≤ C * gradNorm (v : H[T]) := by
    simpa only [C, ENNReal.toReal_ofNat] using
      SobolevEuclideanZero.norm_le_gradNorm ENNReal.ofNat_ne_top
        (show 0 ≤ max 1 r from zero_le_one.trans (le_max_left _ _)) hR v
  have henergy (v : S) : a v v = ε * gradNorm (v : H[T]) ^ 2 := by
    have hz := F.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top v.property
    exact convectionDiffusion_self_eq_of_fullDirichlet F hd hW₀ hW hdiv ε v (by
      simp [Chapter01.poissonBoundaryTrace, hz])
  have hc : (a.restrict S).IsCoerciveWith (ε / C ^ 2) := by
    intro v
    change ε / C ^ 2 * ‖(v : H[T])‖ ^ 2 ≤ a v v
    rw [henergy]
    have hs := pow_le_pow_left₀ (norm_nonneg (v : H[T])) (hP v) 2
    calc
      _ ≤ ε / C ^ 2 * (C * gradNorm (v : H[T])) ^ 2 :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by field_simp [hC.ne']
  exact (a.restrict S).laxMilgram ((Elliptic.load T f).comp S.subtypeL) (by positivity) hc

set_option maxHeartbeats 1000000 in
-- Identifying the zero-space inclusion with the volume load needs extra elaboration.
/-- The weak unit-load bubble has strictly positive integral and therefore a
positive exact stabilization weight. This uses the energy identity and density of
the homogeneous test space in $L^2$, and holds in every positive dimension. -/
theorem residualFreeBubbleParameter_pos {d : ℕ} {T : Opens (FlowSpace (d + 1))}
    {B : BoundaryData T} (F : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity (d + 1) 2 T)
    (hT : (T : Set (FlowSpace (d + 1))).Nonempty)
    {W : FlowSpace (d + 1) → FlowSpace (d + 1)}
    (hW₀ : ContinuousOn W (closure (T : Set (FlowSpace (d + 1)))))
    (hW : ContDiffOnClosure ℝ 1 W (T : Set (FlowSpace (d + 1))))
    (hdiv : EuclideanSpace.div W =ᵐ[μ[T]] 0) {ε : ℝ} (hε : 0 < ε)
    (b : SobolevEuclideanZero (d + 1) 1 2 T)
    (hb : letI := B.isFiniteMeasure_volume_restrict
      ∀ v : SobolevEuclideanZero (d + 1) 1 2 T,
        convectionDiffusionForm T ε (closureWindLp B hW₀) b v =
          Elliptic.load T (Lp.const 2 (μ[T]) (1 : ℝ)) v) :
    0 < residualFreeBubbleParameter (b : H[T]) := by
  let := B.isFiniteMeasure_volume_restrict
  let f := Lp.const 2 (μ[T]) (1 : ℝ)
  have hμ : 0 < μ[T] univ := by
    rw [Measure.restrict_apply_univ]
    exact T.isOpen.measure_pos volume hT
  have hf : f ≠ 0 := by
    intro h
    have hn : 0 < ‖f‖ := by
      change 0 < ‖Lp.const 2 (μ[T]) (1 : ℝ)‖
      rw [Lp.norm_const' (p := 2) (μ := μ[T]) (c := (1 : ℝ))
        (by norm_num) ENNReal.ofNat_ne_top]
      simp only [norm_one, one_mul]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hμ.ne' (measure_ne_top _ _)) _
    exact hn.ne' (by simp [h])
  have hb₀ : b ≠ 0 := by
    intro h
    apply hf
    refine (SobolevEuclideanZero.denseRange_fnL (N := d + 1) (Ω := T)).eq_of_inner_left ℝ ?_
    intro v
    have hv : Elliptic.load T f v = 0 := by
      simpa [f, h] using (hb v).symm
    rw [inner_zero_left]
    exact hv
  have hg : 0 < gradNorm (b : H[T]) := by
    apply lt_of_le_of_ne (gradNorm_nonneg _)
    intro h
    apply hb₀
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : FlowSpace (d + 1))).mp B.isBounded
    have hR := hr.trans (Metric.ball_subset_ball (le_max_right (1 : ℝ) r))
    have he := SobolevEuclideanZero.norm_le_gradNorm ENNReal.ofNat_ne_top
      (show 0 ≤ max 1 r from zero_le_one.trans (le_max_left _ _)) hR b
    rw [← h, mul_zero] at he
    apply Subtype.ext
    exact norm_le_zero_iff.mp he
  have hz := F.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top b.property
  have he := convectionDiffusion_self_eq_of_fullDirichlet F hd hW₀ hW hdiv ε b (by
    simp [Chapter01.poissonBoundaryTrace, hz])
  have hl : Elliptic.load T f b = ∫ x, weakDeriv (b : H[T]) 0 x ∂(μ[T]) := by
    rw [Elliptic.load_apply_inner, L2.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const (p := 2) (μ[T]) (1 : ℝ)] with x hx
    change f x = 1 at hx
    simp [hx]
  rw [residualFreeBubbleParameter, elementResidualMean, average_eq, ← hl, ← hb b, he]
  exact smul_pos (inv_pos.mpr (ENNReal.toReal_pos hμ.ne' (measure_ne_top _ _))) (by positivity)

/-- The local Schur term for a residual amplitude $r$ and a harmonic cell test
with constant directional derivative $q$. This is the cell contribution in
(6.31)–(6.35); it follows from the two Green identities on the physical cell. -/
theorem residualFreeBubble_localSchur {n : ℕ} {T : Opens (FlowSpace n)}
    {B : BoundaryData T} (F : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity n 2 T)
    {W : FlowSpace n → FlowSpace n}
    (hW₀ : ContinuousOn W (closure (T : Set (FlowSpace n))))
    (hW : ContDiffOnClosure ℝ 1 W (T : Set (FlowSpace n)))
    (hdiv : EuclideanSpace.div W =ᵐ[μ[T]] 0)
    (b : SobolevEuclideanZero n 1 2 T) (v : H₂[T])
    (hΔ : sobolevLaplacianL T v = 0) (ε r q : ℝ)
    (hq : letI := B.isFiniteMeasure_volume_restrict
      windDerivative T (closureWindLp B hW₀)
        (toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 2 T volume
          (by decide : (1 : ℕ) ≤ 2) v) = Lp.const 2 (μ[T]) q) :
    convectionDiffusionForm T ε (closureWindLp B hW₀) (r • (b : H[T]))
      (toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 2 T volume
        (by decide : (1 : ℕ) ≤ 2) v) =
      -(r * q * ((μ[T]).real univ * residualFreeBubbleParameter (b : H[T]))) := by
  let := B.isFiniteMeasure_volume_restrict
  let v₁ : H[T] := toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 2 T
    volume (by decide : (1 : ℕ) ≤ 2) v
  have ht := F.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top b.property
  have hD : Elliptic.dirichletForm T b v₁ = 0 := by
    have hG := Chapter01.greenPoisson_h2 F v (b : H[T])
    rw [Chapter01.poissonWeakLoad_apply, hΔ, ht] at hG
    rw [show Elliptic.dirichletForm T b v₁ = Elliptic.dirichletForm T v₁ b from
      by simpa using (Elliptic.dirichletForm_isHermitian T) (b : H[T]) v₁]
    simpa [v₁, Elliptic.load_apply_inner] using hG
  have hC := convectionForm_skew F hd hW₀ hW hdiv v₁ (b : H[T]) (by
    simp [Chapter01.poissonBoundaryTrace, ht])
  have hload : convectionForm T (closureWindLp B hW₀) v₁ b =
      q * ∫ x, weakDeriv (b : H[T]) 0 x ∂(μ[T]) := by
    rw [convectionForm_apply_inner, hq, L2.inner_eq_integral_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const (p := 2) (μ[T]) q] with x hx
    rw [hx]
    rfl
  have hmean := MeasureTheory.measure_smul_average (μ := μ[T])
    (f := fun x => weakDeriv (b : H[T]) 0 x)
  have hC' : convectionForm T (closureWindLp B hW₀) b v₁ =
      -convectionForm T (closureWindLp B hW₀) v₁ b := by linarith only [hC]
  change convectionDiffusionForm T ε (closureWindLp B hW₀) (r • (b : H[T])) v₁ = _
  rw [map_smul, smul_apply, convectionDiffusionForm_apply, hD,
    mul_zero, zero_add, hC', hload]
  have havg : (μ[T]).real univ * residualFreeBubbleParameter (b : H[T]) =
      ∫ x, weakDeriv (b : H[T]) 0 x ∂(μ[T]) := hmean
  rw [havg, smul_eq_mul]
  ring

section BubblePositivity

variable {n : ℕ} {T : Opens (FlowSpace n)}

/-- If the test is the positive part of the trial, the convection–diffusion
pairing equals the energy of the test. The positive-part weak gradient is
supported on the same positivity set as the test. -/
theorem convectionDiffusionForm_apply_posPart (ε : ℝ)
    (w : Lp (FlowSpace n) ⊤ (μ[T])) {u v : H[T]}
    (hv : fn v =ᵐ[μ[T]] fun x => max (fn u x) 0) :
    convectionDiffusionForm T ε w u v = convectionDiffusionForm T ε w v v := by
  have hD : ∀ᵐ x ∂μ[T], ∀ i : Fin n,
      weakDeriv v (MultiIndexLE.single i) x =
        {x | 0 < fn u x}.indicator (weakDeriv u (MultiIndexLE.single i)) x :=
    ae_all_iff.mpr fun i => weakDeriv_single_ae_eq_of_fn_ae_eq_posPart hv i
  have hdiff : Elliptic.dirichletForm T u v = Elliptic.dirichletForm T v v := by
    rw [Elliptic.dirichletForm_apply, Elliptic.dirichletForm_apply]
    refine integral_congr_ae (hD.mono fun x hx => Finset.sum_congr rfl fun i _ => ?_)
    by_cases hp : 0 < fn u x
    · rw [show weakDeriv v (MultiIndexLE.single i) x =
          weakDeriv u (MultiIndexLE.single i) x from
          (hx i).trans (indicator_of_mem hp _)]
    · rw [show weakDeriv v (MultiIndexLE.single i) x = 0 from
          (hx i).trans (indicator_of_notMem hp _), mul_zero, mul_zero]
  have hconv : convectionForm T w u v = convectionForm T w v v := by
    rw [convectionForm_apply, convectionForm_apply]
    apply integral_congr_ae
    filter_upwards [hv, hD] with x hxval hx
    by_cases hp : 0 < fn u x
    · have he : gradFn u x = gradFn v x := by
        ext i
        rw [gradFn_apply, gradFn_apply, hx i, indicator_of_mem hp]
      rw [he]
    · rw [hxval, max_eq_right (le_of_not_gt hp), mul_zero, mul_zero]
  rw [convectionDiffusionForm_apply, convectionDiffusionForm_apply, hdiff, hconv]

end BubblePositivity

/-- The weak Dirichlet convection–diffusion problem with nonnegative volume
source has a nonnegative solution almost everywhere. The test is the negative
part in the closure of compactly supported smooth functions. The trace family
and closure-regular solenoidal wind give the full Dirichlet energy identity. -/
theorem convectionDiffusion_ae_nonneg_of_nonneg_load {d : ℕ} {T : Opens (FlowSpace (d + 1))}
    {B : BoundaryData T} (F : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity (d + 1) 2 T)
    {W : FlowSpace (d + 1) → FlowSpace (d + 1)}
    (hW₀ : ContinuousOn W (closure (T : Set (FlowSpace (d + 1)))))
    (hW : ContDiffOnClosure ℝ 1 W (T : Set (FlowSpace (d + 1))))
    (hdiv : EuclideanSpace.div W =ᵐ[μ[T]] 0) {ε : ℝ} (hε : 0 < ε)
    {f : L²[T]} (hf : ∀ᵐ x ∂μ[T], 0 ≤ f x)
    (b : SobolevEuclideanZero (d + 1) 1 2 T)
    (hb : ∀ v : SobolevEuclideanZero (d + 1) 1 2 T,
      convectionDiffusionForm T ε (closureWindLp B hW₀) b v = Elliptic.load T f v) :
    ∀ᵐ x ∂μ[T], 0 ≤ fn (b : H[T]) x := by
  let u : SobolevEuclideanZero (d + 1) 1 2 T := -b
  obtain ⟨v, hv⟩ := ((memSobolevMultiIndex (u : H[T])).posPart
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)).exists_sobolevMultiIndex
  let v₀ : SobolevEuclideanZero (d + 1) 1 2 T :=
    ⟨v, SobolevEuclideanZero.posPart_mem ENNReal.ofNat_ne_top u hv⟩
  have htest := hb v₀
  have hload : 0 ≤ Elliptic.load T f v := by
    rw [Elliptic.load_apply]
    exact integral_nonneg_of_ae ((hf.and hv).mono fun x ⟨hx, hxv⟩ => by
      change 0 ≤ f x * fn v x
      rw [hxv]
      exact mul_nonneg hx (le_max_right _ _))
  have henergy : convectionDiffusionForm T ε (closureWindLp B hW₀) v v ≤ 0 := by
    rw [← convectionDiffusionForm_apply_posPart ε (closureWindLp B hW₀) hv]
    change convectionDiffusionForm T ε (closureWindLp B hW₀) (-(b : H[T])) v ≤ 0
    rw [map_neg, neg_apply, show convectionDiffusionForm T ε (closureWindLp B hW₀) b v =
      Elliptic.load T f v from htest]
    exact neg_nonpos.mpr hload
  have ht := F.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top v₀.property
  have htrace : Chapter01.poissonBoundaryTrace F (frontier (T : Set (FlowSpace (d + 1)))) v = 0 :=
    by simp [Chapter01.poissonBoundaryTrace, show F.traceL 2 ENNReal.ofNat_ne_top v = 0 from ht]
  rw [convectionDiffusion_self_eq_of_fullDirichlet F hd hW₀ hW hdiv ε v htrace] at henergy
  have hgrad : gradNorm v = 0 := by
    by_contra hg
    exact (not_lt_of_ge henergy) (mul_pos hε (sq_pos_of_ne_zero hg))
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : FlowSpace (d + 1))).mp B.isBounded
  have hR := hr.trans (Metric.ball_subset_ball (le_max_right (1 : ℝ) r))
  have hP := SobolevEuclideanZero.norm_le_gradNorm ENNReal.ofNat_ne_top
    (show 0 ≤ max 1 r from zero_le_one.trans (le_max_left _ _)) hR v₀
  change ‖v‖ ≤ _ * gradNorm v at hP
  rw [hgrad, mul_zero] at hP
  have hv₀ : v = 0 := norm_le_zero_iff.mp hP
  have hu : fn (u : H[T]) =ᵐ[μ[T]] fun x => -fn (b : H[T]) x := by
    change fn (-(b : H[T])) =ᵐ[μ[T]] _
    rw [← neg_one_smul ℝ (b : H[T])]
    exact (fn_smul (-1 : ℝ) (b : H[T])).mono fun x hx => by simpa using hx
  rw [hv₀] at hv
  filter_upwards [hv, (fn_zero (F := ℝ) (b := (EuclideanSpace.basisFun
    (Fin (d + 1)) ℝ).toBasis) (k := 1) (p := 2) (Ω := T) (μ := volume)), hu]
    with x hx hz hneg
  have he : max (-fn (b : H[T]) x) 0 = 0 := by rw [← hneg, ← hx, hz]; rfl
  exact neg_nonpos.mp (he ▸ le_max_left (-fn (b : H[T]) x) 0)

/-- **Problem 6.4** of [elman2014finite]. The weak unit-load bubble is
nonnegative almost everywhere. On a nonempty cell its average is strictly
positive by the separate energy and nonzero-load argument. -/
theorem residualFreeUnitBubble_ae_nonneg {d : ℕ} {T : Opens (FlowSpace (d + 1))}
    {B : BoundaryData T} (F : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity (d + 1) 2 T)
    {W : FlowSpace (d + 1) → FlowSpace (d + 1)}
    (hW₀ : ContinuousOn W (closure (T : Set (FlowSpace (d + 1)))))
    (hW : ContDiffOnClosure ℝ 1 W (T : Set (FlowSpace (d + 1))))
    (hdiv : EuclideanSpace.div W =ᵐ[μ[T]] 0) {ε : ℝ} (hε : 0 < ε)
    (b : SobolevEuclideanZero (d + 1) 1 2 T)
    (hb : letI := B.isFiniteMeasure_volume_restrict
      ∀ v : SobolevEuclideanZero (d + 1) 1 2 T,
        convectionDiffusionForm T ε (closureWindLp B hW₀) b v =
          Elliptic.load T (Lp.const 2 (μ[T]) (1 : ℝ)) v) :
    ∀ᵐ x ∂μ[T], 0 ≤ fn (b : H[T]) x := by
  let := B.isFiniteMeasure_volume_restrict
  exact convectionDiffusion_ae_nonneg_of_nonneg_load F hd hW₀ hW hdiv hε
    ((Lp.coeFn_const (p := 2) (μ[T]) (1 : ℝ)).mono fun x hx => by
      change 0 ≤ (Lp.const 2 (μ[T]) (1 : ℝ)) x
      rw [hx]; exact zero_le_one) b hb

/-- On a nonempty bounded cell, the uniquely solvable unit-load problem
produces an almost everywhere nonnegative bubble and a strictly positive
weight as in (6.34). -/
theorem existsUnique_residualFreeUnitBubble_nonneg_mean {d : ℕ}
    {T : Opens (FlowSpace (d + 1))} {B : BoundaryData T}
    (F : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity (d + 1) 2 T)
    (hT : (T : Set (FlowSpace (d + 1))).Nonempty)
    {W : FlowSpace (d + 1) → FlowSpace (d + 1)}
    (hW₀ : ContinuousOn W (closure (T : Set (FlowSpace (d + 1)))))
    (hW : ContDiffOnClosure ℝ 1 W (T : Set (FlowSpace (d + 1))))
    (hdiv : EuclideanSpace.div W =ᵐ[μ[T]] 0) {ε : ℝ} (hε : 0 < ε) :
    letI := B.isFiniteMeasure_volume_restrict
    ∃! b : SobolevEuclideanZero (d + 1) 1 2 T,
      (∀ v : SobolevEuclideanZero (d + 1) 1 2 T,
        convectionDiffusionForm T ε (closureWindLp B hW₀) b v =
          Elliptic.load T (Lp.const 2 (μ[T]) (1 : ℝ)) v) ∧
      (∀ᵐ x ∂μ[T], 0 ≤ fn (b : H[T]) x) ∧ 0 < residualFreeBubbleParameter (b : H[T]) := by
  let := B.isFiniteMeasure_volume_restrict
  obtain ⟨b, hb, huniq⟩ := existsUnique_residualFreeUnitBubble F hd hW₀ hW hdiv hε
  exact ⟨b, ⟨hb, residualFreeUnitBubble_ae_nonneg F hd hW₀ hW hdiv hε b hb,
    residualFreeBubbleParameter_pos F hd hT hW₀ hW hdiv hε b hb⟩, fun c hc => huniq c hc.1⟩

section AssemblyTopology

open scoped Topology

section GlobalBubbles

variable {n : ℕ} {Ω T U : Opens (FlowSpace n)}

local notation "H₀[" T "]" => SobolevEuclideanZero _ 1 2 T

/-- Extend a homogeneous cell bubble by zero in the ambient domain.
The zero extension preserves the weak coordinate derivatives. -/
noncomputable def residualFreeBubbleCellExtension (Ω T : Opens (FlowSpace n)) :
    H₀[T] →L[ℝ] H[Ω] :=
  (restrictL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 1 2 volume
    (le_top : Ω ≤ ⊤)).comp (SobolevEuclideanZero.extendZeroL n 2 T)

/-- The volume representative of the bubble extension is zero off the cell. -/
theorem fn_residualFreeBubbleCellExtension (b : H₀[T]) :
    fn (residualFreeBubbleCellExtension Ω T b) =ᵐ[μ[Ω]]
      (T : Set (FlowSpace n)).indicator (fn (b : H[T])) :=
  (fn_restrictL (le_top : Ω ≤ ⊤) (SobolevEuclideanZero.extendZeroL n 2 T b)).trans
    (ae_restrict_of_ae (SobolevEuclideanZero.fn_extendZeroL b))

/-- The weak gradient of the extended bubble is its local gradient on the
cell, extended by zero. -/
theorem weakDeriv_residualFreeBubbleCellExtension (b : H₀[T]) (i : Fin n) :
    (weakDeriv (residualFreeBubbleCellExtension Ω T b) (MultiIndexLE.single i) :
      FlowSpace n → ℝ) =ᵐ[μ[Ω]]
      (T : Set (FlowSpace n)).indicator (weakDeriv (b : H[T]) (MultiIndexLE.single i)) :=
  (weakDeriv_restrictL (le_top : Ω ≤ ⊤) (SobolevEuclideanZero.extendZeroL n 2 T b)
    (MultiIndexLE.single i)).trans
    (ae_restrict_of_ae (SobolevEuclideanZero.weakDeriv_extendZeroL_single b i))

/-- A zero-extended homogeneous bubble is in the global homogeneous Sobolev
space. Extend the compactly supported approximating tests and pass to the
limit using continuity of the zero-extension map. No boundary trace on the
cell interface is needed for this construction. -/
theorem residualFreeBubbleCellExtension_mem_zero (h : T ≤ Ω) (b : H₀[T]) :
    residualFreeBubbleCellExtension Ω T b ∈ H₀[Ω] := by
  obtain ⟨u, φ, hφ, ht⟩ := SobolevMultiIndexZero.exists_seq_testFunction_tendsto b.property
  let v : ℕ → H₀[T] :=
    fun m => ⟨u m, SobolevMultiIndexZero.testFunctions_le ⟨φ m, hφ m⟩⟩
  have htv : Filter.Tendsto v Filter.atTop (𝓝 b) := tendsto_subtype_rng.mpr ht
  apply SobolevMultiIndexZero.isClosed.mem_of_tendsto
    ((residualFreeBubbleCellExtension Ω T).continuous.tendsto b |>.comp htv)
  apply Filter.Eventually.of_forall
  intro m
  apply SobolevMultiIndexZero.testFunctions_le
  refine ⟨⟨φ m, (φ m).contDiff, (φ m).hasCompactSupport,
    (φ m).tsupport_subset.trans h⟩, ?_⟩
  exact (fn_residualFreeBubbleCellExtension (Ω := Ω) (v m)).trans
    (ae_restrict_of_ae (SobolevMultiIndexZero.indicator_fn_ae_eq_testFunction (hφ m)))

/-- Restriction to the bubble's own element recovers the original
homogeneous Sobolev function. -/
theorem residualFreeBubbleCellExtension_restrict (h : T ≤ Ω) (b : H₀[T]) :
    restrictL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 1 2 volume h
      (residualFreeBubbleCellExtension Ω T b) = (b : H[T]) := by
  apply ext_of_fn_ae_eq
  have hm : μ[T] ≤ μ[Ω] := Measure.restrict_mono h le_rfl
  have he : fn (residualFreeBubbleCellExtension Ω T b) =ᵐ[μ[T]]
      (T : Set (FlowSpace n)).indicator (fn (b : H[T])) :=
    ae_mono hm (fn_residualFreeBubbleCellExtension b)
  exact (fn_restrictL h _).trans
    (he.trans (indicator_ae_eq_restrict T.isOpen.measurableSet.nullMeasurableSet))

/-- Restriction to a volume-disjoint cell gives the zero Sobolev element. -/
theorem residualFreeBubbleCellExtension_restrict_of_disjoint (h : T ≤ Ω)
    (hd : AEDisjoint (volume : Measure (FlowSpace n)) (T : Set (FlowSpace n)) (U : Set _))
    (b : H₀[U]) :
    restrictL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 1 2 volume h
      (residualFreeBubbleCellExtension Ω U b) = 0 := by
  apply ext_of_fn_ae_eq
  have hm : μ[T] ≤ μ[Ω] := Measure.restrict_mono h le_rfl
  have hn : ∀ᵐ x ∂μ[T], x ∉ (U : Set (FlowSpace n)) := by
    rw [ae_iff]
    change μ[T] ((U : Set (FlowSpace n))ᶜᶜ) = 0
    rw [compl_compl, Measure.restrict_apply U.isOpen.measurableSet, inter_comm]
    exact hd
  have he : fn (residualFreeBubbleCellExtension Ω U b) =ᵐ[μ[T]]
      (U : Set (FlowSpace n)).indicator (fn (b : H[U])) :=
    ae_mono hm (fn_residualFreeBubbleCellExtension b)
  have hz : (U : Set (FlowSpace n)).indicator (fn (b : H[U])) =ᵐ[μ[T]] 0 :=
    hn.mono fun x hx => indicator_of_notMem hx _
  exact (fn_restrictL h _).trans (he.trans (hz.trans fn_zero.symm))

variable {σ : Measure (FlowSpace n)} {E : Type*} [Fintype E]

/-- Assemble element bubbles by summing their Sobolev zero extensions. -/
noncomputable def residualFreeBubbleAssembly (M : Chapter01.PoissonElementPartition Ω σ E) :
    (∀ e, H₀[M.cell e]) →L[ℝ] H[Ω] :=
  ∑ e, (residualFreeBubbleCellExtension Ω (M.cell e)).comp
    (ContinuousLinearMap.proj (R := ℝ) e)

/-- The cell expansion is recovered by the corresponding finite sum. -/
theorem residualFreeBubbleAssembly_apply (M : Chapter01.PoissonElementPartition Ω σ E)
    (b : ∀ e, H₀[M.cell e]) :
    residualFreeBubbleAssembly M b =
      ∑ e, residualFreeBubbleCellExtension Ω (M.cell e) (b e) := by
  simp only [residualFreeBubbleAssembly, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- A restriction of the assembled bubble recovers the input in that
cell. Thus bubbles on distinct cells contribute independently. -/
theorem residualFreeBubbleAssembly_restrict (M : Chapter01.PoissonElementPartition Ω σ E)
    (b : ∀ e, H₀[M.cell e]) (e : E) :
    Chapter01.poissonCellRestriction M e (residualFreeBubbleAssembly M b) =
      (b e : H[M.cell e]) := by
  classical
  rw [residualFreeBubbleAssembly_apply, map_sum, Finset.sum_eq_single e]
  · exact residualFreeBubbleCellExtension_restrict (M.cell_le e) (b e)
  · intro k _ hk
    exact residualFreeBubbleCellExtension_restrict_of_disjoint (M.cell_le e)
      (M.volume_disjoint hk.symm) (b k)
  · simp

/-- Each global bubble has a unique tuple of cell bubbles. -/
theorem residualFreeBubbleAssembly_injective (M : Chapter01.PoissonElementPartition Ω σ E) :
    Function.Injective (residualFreeBubbleAssembly M) := by
  intro b c h
  funext e
  apply Subtype.ext
  rw [← residualFreeBubbleAssembly_restrict M b e,
    ← residualFreeBubbleAssembly_restrict M c e, h]

/-- The bubble space in (6.25)–(6.26), realized as the direct sum of the
zero-extended homogeneous Sobolev spaces on a finite cell partition. -/
noncomputable def residualFreeBubbleSpace (M : Chapter01.PoissonElementPartition Ω σ E) :
    Submodule ℝ H[Ω] :=
  (residualFreeBubbleAssembly M).toLinearMap.range

/-- Every assembled bubble has zero global Dirichlet trace in the sense of
membership in the closure of compactly supported smooth functions. -/
theorem residualFreeBubbleSpace_le_zero (M : Chapter01.PoissonElementPartition Ω σ E) :
    residualFreeBubbleSpace M ≤ H₀[Ω] := by
  rintro _ ⟨b, rfl⟩
  rw [show (residualFreeBubbleAssembly M).toLinearMap b = residualFreeBubbleAssembly M b from rfl,
    residualFreeBubbleAssembly_apply]
  exact Submodule.sum_mem _ fun e _ => residualFreeBubbleCellExtension_mem_zero (M.cell_le e) (b e)

/-- Adjoining the residual-free bubbles to a conforming space preserves any
prescribed essential trace, since every bubble has zero full trace. -/
theorem residualFreeBubbleEnrichment_le_traceKer {B : BoundaryData Ω} (F : B.TraceFamily)
    (M : Chapter01.PoissonElementPartition Ω σ E) (Γ : Set (FlowSpace n))
    (S : Submodule ℝ H[Ω]) (hS : S ≤ (Chapter01.poissonBoundaryTrace F Γ).ker) :
    S ⊔ residualFreeBubbleSpace M ≤ (Chapter01.poissonBoundaryTrace F Γ).ker := by
  refine sup_le hS fun v hv => ?_
  change Chapter01.poissonBoundaryTrace F Γ v = 0
  simp [Chapter01.poissonBoundaryTrace,
    F.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top (residualFreeBubbleSpace_le_zero M hv)]

end GlobalBubbles


section BubbleTesting

variable {n : ℕ} {Ω T : Opens (FlowSpace n)}

local notation "H₀[" T "]" => SobolevEuclideanZero _ 1 2 T
local notation "restrict₁[" h "]" =>
  (restrictL ℝ (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin _) ℝ)) 1 2 volume h)

private theorem integral_bubble_indicator (h : T ≤ Ω) (g : FlowSpace n → ℝ) :
    (∫ x, (T : Set (FlowSpace n)).indicator g x ∂(μ[Ω])) =
      ∫ x, g x ∂(μ[T]) := by
  rw [integral_indicator T.isOpen.measurableSet,
    Measure.restrict_restrict T.isOpen.measurableSet, inter_eq_left.mpr h]

set_option maxHeartbeats 700000 in
-- Pointwise weak gradients must be compared across the restricted measures.
private theorem dirichletForm_apply_bubbleExtension (h : T ≤ Ω) (u : H[Ω]) (b : H₀[T]) :
    Elliptic.dirichletForm Ω u (residualFreeBubbleCellExtension Ω T b) =
      Elliptic.dirichletForm T (restrict₁[h] u) b := by
  let g (x : FlowSpace n) := ∑ i : Fin n,
    weakDeriv u (MultiIndexLE.single i) x * weakDeriv (b : H[T]) (MultiIndexLE.single i) x
  let v := residualFreeBubbleCellExtension Ω T b
  have hd₀ : ∀ᵐ x ∂μ[Ω], ∀ i : Fin n,
      weakDeriv v (MultiIndexLE.single i) x =
        (T : Set (FlowSpace n)).indicator (weakDeriv (b : H[T]) (MultiIndexLE.single i)) x :=
    ae_all_iff.mpr fun i => weakDeriv_residualFreeBubbleCellExtension b i
  have hd₁ : ∀ᵐ x ∂μ[T], ∀ i : Fin n,
      weakDeriv (restrict₁[h] u) (MultiIndexLE.single i) x =
        weakDeriv u (MultiIndexLE.single i) x :=
    ae_all_iff.mpr fun i => weakDeriv_restrictL h u (MultiIndexLE.single i)
  rw [Elliptic.dirichletForm_apply, Elliptic.dirichletForm_apply]
  calc
    _ = ∫ x, (T : Set (FlowSpace n)).indicator g x ∂(μ[Ω]) := by
      apply integral_congr_ae
      filter_upwards [hd₀] with x hx
      by_cases hxT : x ∈ (T : Set (FlowSpace n))
      · rw [indicator_of_mem hxT]
        exact Finset.sum_congr rfl fun i _ => by rw [hx i, indicator_of_mem hxT]
      · rw [indicator_of_notMem hxT]
        exact Finset.sum_eq_zero fun i _ => by rw [hx i, indicator_of_notMem hxT, mul_zero]
    _ = ∫ x, g x ∂(μ[T]) := integral_bubble_indicator h g
    _ = _ := integral_congr_ae (hd₁.mono fun x hx => Finset.sum_congr rfl fun i _ => by
      rw [hx i])

set_option maxHeartbeats 1000000 in
-- Comparing weak coordinate derivatives across restricted measures takes extra unfolding.
/-- A global test formed by zero extension yields exactly the cell
convection–diffusion form with the restricted trial and wind. -/
theorem convectionDiffusionForm_apply_bubbleExtension (h : T ≤ Ω) (ε : ℝ)
    (w : Lp (FlowSpace n) ⊤ (μ[Ω])) (u : H[Ω]) (b : H₀[T]) :
    convectionDiffusionForm Ω ε w u (residualFreeBubbleCellExtension Ω T b) =
      convectionDiffusionForm T ε (Lp.monoMeasureL (Measure.restrict_mono h le_rfl) w)
        (restrict₁[h] u) b := by
  let v := residualFreeBubbleCellExtension Ω T b
  have hd₁ : ∀ᵐ x ∂μ[T], ∀ i : Fin n,
      weakDeriv (restrict₁[h] u) (MultiIndexLE.single i) x =
        weakDeriv u (MultiIndexLE.single i) x :=
    ae_all_iff.mpr fun i => weakDeriv_restrictL h u (MultiIndexLE.single i)
  let wT : Lp (FlowSpace n) ⊤ (μ[T]) :=
    Lp.monoMeasureL (Measure.restrict_mono h le_rfl) w
  let q (x : FlowSpace n) := ⟪w x, gradFn u x⟫_ℝ * fn (b : H[T]) x
  have hwind : (wT : FlowSpace n → FlowSpace n) =ᵐ[μ[T]] w :=
    Lp.coeFn_monoMeasureL (Measure.restrict_mono h le_rfl) w
  have hC : convectionForm Ω w u v = convectionForm T wT (restrict₁[h] u) b := by
    rw [convectionForm_apply, convectionForm_apply]
    calc
      _ = ∫ x, (T : Set (FlowSpace n)).indicator q x ∂(μ[Ω]) := by
        apply integral_congr_ae
        filter_upwards [fn_residualFreeBubbleCellExtension (Ω := Ω) b] with x hx
        change ⟪w x, gradFn u x⟫_ℝ * fn v x = _
        by_cases hxT : x ∈ (T : Set (FlowSpace n))
        · rw [hx, indicator_of_mem hxT, indicator_of_mem hxT]
        · rw [hx, indicator_of_notMem hxT, indicator_of_notMem hxT, mul_zero]
      _ = ∫ x, q x ∂(μ[T]) := integral_bubble_indicator h q
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hd₁, hwind] with x hx hw
        have he : gradFn (restrict₁[h] u) x = gradFn u x := by
          ext i
          rw [gradFn_apply, gradFn_apply, hx i]
        dsimp [q]
        rw [he, hw]
  rw [convectionDiffusionForm_apply, convectionDiffusionForm_apply,
    dirichletForm_apply_bubbleExtension h u b, hC]

set_option maxHeartbeats 850000 in
-- The proof compares the global and restricted weak gradients.
/-- The global form with an extended bubble in its trial slot is the local
form against the restriction of the global test. This direction uses support
of the weak derivatives and permits wind jumps across cells. -/
theorem convectionDiffusionForm_bubbleExtension_apply (h : T ≤ Ω) (ε : ℝ)
    (w : Lp (FlowSpace n) ⊤ (μ[Ω])) (b : H₀[T]) (v : H[Ω]) :
    convectionDiffusionForm Ω ε w (residualFreeBubbleCellExtension Ω T b) v =
      convectionDiffusionForm T ε (Lp.monoMeasureL (Measure.restrict_mono h le_rfl) w)
        b (restrict₁[h] v) := by
  let z := residualFreeBubbleCellExtension Ω T b
  let wT : Lp (FlowSpace n) ⊤ (μ[T]) := Lp.monoMeasureL (Measure.restrict_mono h le_rfl) w
  have hD : Elliptic.dirichletForm Ω z v = Elliptic.dirichletForm T b (restrict₁[h] v) := by
    rw [show Elliptic.dirichletForm Ω z v = Elliptic.dirichletForm Ω v z from
      by simpa using (Elliptic.dirichletForm_isHermitian Ω) z v,
      show Elliptic.dirichletForm T b (restrict₁[h] v) =
        Elliptic.dirichletForm T (restrict₁[h] v) b from
      by simpa using (Elliptic.dirichletForm_isHermitian T) (b : H[T]) (restrict₁[h] v)]
    exact dirichletForm_apply_bubbleExtension h v b
  rw [convectionDiffusionForm_apply, convectionDiffusionForm_apply, hD]
  congr 1
  rw [convectionForm_apply, convectionForm_apply]
  let q (x : FlowSpace n) := ⟪w x, gradFn (b : H[T]) x⟫_ℝ * fn v x
  have hd : ∀ᵐ x ∂μ[Ω], ∀ i : Fin n,
      weakDeriv z (MultiIndexLE.single i) x =
        (T : Set (FlowSpace n)).indicator (weakDeriv (b : H[T]) (MultiIndexLE.single i)) x :=
    ae_all_iff.mpr fun i => weakDeriv_residualFreeBubbleCellExtension b i
  calc
    _ = ∫ x, (T : Set (FlowSpace n)).indicator q x ∂(μ[Ω]) := by
      apply integral_congr_ae
      filter_upwards [hd] with x hx
      change ⟪w x, gradFn z x⟫_ℝ * fn v x = _
      by_cases hxT : x ∈ (T : Set (FlowSpace n))
      · have hg : gradFn z x = gradFn (b : H[T]) x := by
          ext i
          rw [gradFn_apply, gradFn_apply, hx i, indicator_of_mem hxT]
        rw [hg, indicator_of_mem hxT]
      · have hg : gradFn z x = 0 := by
          ext i
          simp only [gradFn_apply, hx i, indicator_of_notMem hxT, PiLp.zero_apply]
        rw [hg, inner_zero_right, zero_mul, indicator_of_notMem hxT]
    _ = ∫ x, q x ∂(μ[T]) := integral_bubble_indicator h q
    _ = _ := by
      have hw : (wT : FlowSpace n → FlowSpace n) =ᵐ[μ[T]] w := Lp.coeFn_monoMeasureL _ _
      refine integral_congr_ae ?_
      filter_upwards [hw.symm, (fn_restrictL h v).symm] with x hx hv
      change ⟪w x, gradFn (b : H[T]) x⟫_ℝ * fn v x =
          ⟪wT x, gradFn (b : H[T]) x⟫_ℝ * fn (restrict₁[h] v) x
      rw [hx, hv]

/-- The volume load of a zero-extended test is exactly its cell load. -/
theorem load_apply_bubbleExtension (h : T ≤ Ω) (f : L²[Ω]) (b : H₀[T]) :
    Elliptic.load Ω f (residualFreeBubbleCellExtension Ω T b) =
      Elliptic.load T (Lp.monoMeasureL (Measure.restrict_mono h le_rfl) f) b := by
  let q (x : FlowSpace n) := f x * fn (b : H[T]) x
  rw [Elliptic.load_apply, Elliptic.load_apply]
  calc
    _ = ∫ x, (T : Set (FlowSpace n)).indicator q x ∂(μ[Ω]) := by
      apply integral_congr_ae
      filter_upwards [fn_residualFreeBubbleCellExtension (Ω := Ω) b] with x hx
      change f x * fn (residualFreeBubbleCellExtension Ω T b) x = _
      by_cases hxT : x ∈ (T : Set (FlowSpace n))
      · rw [hx, indicator_of_mem hxT, indicator_of_mem hxT]
      · rw [hx, indicator_of_notMem hxT, indicator_of_notMem hxT, mul_zero]
    _ = ∫ x, q x ∂(μ[T]) := integral_bubble_indicator h q
    _ = _ := by
      apply integral_congr_ae
      exact (Lp.coeFn_monoMeasureL (Measure.restrict_mono h le_rfl) f).mono fun x hx => by
        dsimp [q]
        rw [hx]

end BubbleTesting


section LocalBubbleEquation

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {E : Type*} [Fintype E]

local notation "H₀[" T "]" => SobolevEuclideanZero _ 1 2 T
local notation "lower[" T "]" =>
  (toLowerOrderL ℝ (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin _) ℝ)) 2 T volume
    (by decide : (1 : ℕ) ≤ 2))

/-- A single extended cell test belongs to the global bubble space. -/
theorem residualFreeBubbleCellExtension_mem_space {σ : Measure (FlowSpace n)}
    (M : Chapter01.PoissonElementPartition Ω σ E) (e : E) (c : H₀[M.cell e]) :
    residualFreeBubbleCellExtension Ω (M.cell e) c ∈ residualFreeBubbleSpace M := by
  classical
  refine ⟨Pi.single e c, ?_⟩
  change residualFreeBubbleAssembly M (Pi.single e c) = _
  rw [residualFreeBubbleAssembly_apply, Finset.sum_eq_single e]
  · rw [Pi.single_eq_same]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, map_zero]
  · simp

private theorem dirichletForm_apply_bubble {T : Opens (FlowSpace n)} {B : BoundaryData T}
    (F : B.TraceFamily) (u : H₂[T]) (c : H₀[T]) :
    Elliptic.dirichletForm T (lower[T] u) c = Elliptic.load T (-sobolevLaplacianL T u) c := by
  have hc := F.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top c.property
  have hg := Chapter01.greenPoisson_h2 F u (c : H[T])
  rwa [Chapter01.poissonWeakLoad_apply, hc, inner_zero_right, add_zero] at hg

set_option maxHeartbeats 800000 in
-- Restricting the Sobolev form and identifying the local H² representative needs unfolding.
/-- Equations (6.27)–(6.28) of [elman2014finite] in weak form. Testing an
enriched Galerkin solution with a single cell bubble gives the equation
for its local component, with source equal to the strong residual of its
discrete part. The natural boundary load on the extended test vanishes. -/
theorem residualFreeBubble_localEquation {G : BoundaryData Ω} (F : G.TraceFamily)
    (ΓN : Set (FlowSpace n)) (M : Chapter01.PoissonElementPartition Ω (G.σ.restrict ΓN) E)
    {X : Submodule ℝ H[Ω]} (B : StreamlineBrokenH2 M X)
    (w : Lp (FlowSpace n) ⊤ (μ[Ω])) (ε : ℝ) (f : L²[Ω]) (g : Lp ℝ 2 (G.σ.restrict ΓN))
    (S : Submodule ℝ H[Ω]) (lift : H[Ω]) (u : X) (b : ∀ e, H₀[M.cell e])
    (hGal : IsConvectionDiffusionGalerkin (convectionDiffusionForm Ω ε w)
      (convectionDiffusionLoad Ω ε (Chapter01.poissonBoundaryTrace F ΓN) f g)
      (S ⊔ residualFreeBubbleSpace M) lift ((u : H[Ω]) + residualFreeBubbleAssembly M b))
    (e : E) {Gₑ : BoundaryData (M.cell e)} (Fₑ : Gₑ.TraceFamily) (c : H₀[M.cell e]) :
    convectionDiffusionForm (M.cell e) ε (streamlineCellWind M w e) (b e) c =
      Elliptic.load (M.cell e)
        (elementResidual ε (streamlineCellSource M f e) (streamlineCellWind M w e)
          (Chapter01.poissonCellRestriction M e (u : H[Ω])) (streamlineCellLaplacian B e u)) c := by
  let z := residualFreeBubbleCellExtension Ω (M.cell e) c
  have hz : z ∈ S ⊔ residualFreeBubbleSpace M :=
    (show residualFreeBubbleSpace M ≤ S ⊔ residualFreeBubbleSpace M from le_sup_right)
      (residualFreeBubbleCellExtension_mem_space M e c)
  have ht : Chapter01.poissonBoundaryTrace F ΓN z = 0 := by
    have h0 := F.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top
      (residualFreeBubbleCellExtension_mem_zero (M.cell_le e) c)
    simp [Chapter01.poissonBoundaryTrace, z, h0]
  have he := hGal.2 z hz
  rw [convectionDiffusionLoad_apply, ht, inner_zero_right, mul_zero, add_zero] at he
  change convectionDiffusionForm Ω ε w ((u : H[Ω]) + residualFreeBubbleAssembly M b)
    (residualFreeBubbleCellExtension Ω (M.cell e) c) =
      Elliptic.load Ω f (residualFreeBubbleCellExtension Ω (M.cell e) c) at he
  rw [convectionDiffusionForm_apply_bubbleExtension (M.cell_le e),
    load_apply_bubbleExtension (M.cell_le e)] at he
  let T := M.cell e
  let wₑ := streamlineCellWind M w e
  let fₑ := streamlineCellSource M f e
  let uₑ := Chapter01.poissonCellRestriction M e (u : H[Ω])
  let Δu := streamlineCellLaplacian B e u
  change convectionDiffusionForm T ε wₑ
    (Chapter01.poissonCellRestriction M e ((u : H[Ω]) + residualFreeBubbleAssembly M b)) c =
      Elliptic.load T fₑ c at he
  rw [map_add, residualFreeBubbleAssembly_restrict] at he
  have hD : Elliptic.dirichletForm T uₑ c = Elliptic.load T (-Δu) c := by
    rw [show uₑ = lower[T] (B.cellH2 e u) from (B.compatible e u).symm]
    exact dirichletForm_apply_bubble Fₑ (B.cellH2 e u) c
  rw [map_add, add_apply] at he
  change convectionDiffusionForm T ε wₑ (b e) c =
    Elliptic.load T (elementResidual ε fₑ wₑ uₑ Δu) c
  calc
    _ = Elliptic.load T fₑ c - convectionDiffusionForm T ε wₑ uₑ c := by
      exact eq_sub_of_add_eq
        ((add_comm (convectionDiffusionForm T ε wₑ (b e) c)
          (convectionDiffusionForm T ε wₑ uₑ c)).trans he)
    _ = _ := by
      rw [convectionDiffusionForm_apply, hD, convectionForm_apply_inner]
      simp only [elementResidual, Elliptic.load_apply_inner, inner_neg_left, inner_sub_left,
        inner_add_left, real_inner_smul_left, fnL_eq_weakDeriv_zero]
      ring

end LocalBubbleEquation


section DisjointEnrichment

variable {d : ℕ} {Ω : Opens (FlowSpace (d + 1))} {σ : Measure (FlowSpace (d + 1))}
  {E : Type*} [Fintype E]

set_option maxHeartbeats 800000 in
-- The compatible H² cell lift and the homogeneous trace both enter Green's identity.
/-- The conforming carrier and bubble space in (6.26) intersect only at zero
when the discrete carriers are harmonic on the cells. Each overlap component
has zero boundary trace and zero weak Laplacian, so it has zero gradient. -/
theorem residualFreeBubbleSpace_disjoint_of_zeroLaplacian
    (M : Chapter01.PoissonElementPartition Ω σ E) {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (hΔ : ∀ e (u : X), streamlineCellLaplacian B e u = 0)
    (G : ∀ e, BoundaryData (M.cell e)) (F : ∀ e, (G e).TraceFamily) :
    Disjoint X (residualFreeBubbleSpace M) := by
  rw [Submodule.disjoint_def]
  rintro _ hx ⟨b, rfl⟩
  let u : X := ⟨residualFreeBubbleAssembly M b, hx⟩
  have hb (e : E) : b e = 0 := by
    let T := M.cell e
    let c := b e
    have he := dirichletForm_apply_bubble (F e) (B.cellH2 e u) c
    have hL : toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis 2 T volume
        (by decide : (1 : ℕ) ≤ 2) (B.cellH2 e u) = (c : H[T]) :=
      (B.compatible e u).trans (residualFreeBubbleAssembly_restrict M b e)
    have hl : sobolevLaplacianL T (B.cellH2 e u) = 0 := hΔ e u
    rw [hL, hl, neg_zero, Elliptic.load_apply_inner, inner_zero_left,
      Elliptic.dirichletForm_self_eq_gradNorm_sq] at he
    have hgrad : gradNorm (c : H[T]) = 0 := sq_eq_zero_iff.mp he
    obtain ⟨r, hr⟩ :=
      (Metric.isBounded_iff_subset_ball (0 : FlowSpace (d + 1))).mp (G e).isBounded
    have hR := hr.trans (Metric.ball_subset_ball (le_max_right (1 : ℝ) r))
    have hp := SobolevEuclideanZero.norm_le_gradNorm ENNReal.ofNat_ne_top
      (show 0 ≤ max 1 r from zero_le_one.trans (le_max_left _ _)) hR c
    rw [hgrad, mul_zero] at hp
    exact Subtype.ext (norm_le_zero_iff.mp hp)
  have hz : b = 0 := funext hb
  change residualFreeBubbleAssembly M b = 0
  rw [hz]
  exact (residualFreeBubbleAssembly M).map_zero

end DisjointEnrichment


section BubbleCondensation

variable {d : ℕ} {Ω : Opens (FlowSpace (d + 1))} {σ : Measure (FlowSpace (d + 1))}
  {E : Type*}

local notation "H₀[" T "]" => SobolevEuclideanZero _ 1 2 T
local notation "lower[" T "]" =>
  (toLowerOrderL ℝ (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin _) ℝ)) 2 T volume
    (by decide : (1 : ℕ) ≤ 2))

/-- Constant volume data on a bounded cell, in the cell's own $L^2$ space. -/
noncomputable def residualFreeCellConstant {n : ℕ} {T : Opens (FlowSpace n)}
    (G : BoundaryData T) (r : ℝ) : L²[T] :=
  letI := G.isFiniteMeasure_volume_restrict
  Lp.const 2 μ[T] r

private theorem residualFreeCellConstant_sub {n : ℕ} {T : Opens (FlowSpace n)}
    (G : BoundaryData T) (r s : ℝ) :
    residualFreeCellConstant G (r - s) = residualFreeCellConstant G r -
      residualFreeCellConstant G s := by
  let := G.isFiniteMeasure_volume_restrict
  apply Lp.ext
  refine (Lp.coeFn_const (p := 2) μ[T] (r - s)).trans ?_
  refine .trans ?_ (Lp.coeFn_sub (residualFreeCellConstant G r) (residualFreeCellConstant G s)).symm
  exact (Lp.coeFn_const (p := 2) μ[T] r).sub (Lp.coeFn_const (p := 2) μ[T] s) |>.symm

private theorem residualFreeCellConstant_smul {n : ℕ} {T : Opens (FlowSpace n)}
    (G : BoundaryData T) (r : ℝ) :
    residualFreeCellConstant G r = r • residualFreeCellConstant G 1 := by
  let := G.isFiniteMeasure_volume_restrict
  apply Lp.ext
  refine (Lp.coeFn_const (p := 2) μ[T] r).trans ?_
  refine .trans ?_ (Lp.coeFn_smul r (residualFreeCellConstant G 1)).symm
  filter_upwards [Lp.coeFn_const (p := 2) μ[T] (1 : ℝ)] with x hx
  change r = r * Lp.const 2 μ[T] (1 : ℝ) x
  rw [hx]
  simp

private theorem inner_residualFreeCellConstant {n : ℕ} {T : Opens (FlowSpace n)}
    (G : BoundaryData T) (r s : ℝ) :
    ⟪residualFreeCellConstant G r, residualFreeCellConstant G s⟫_ℝ =
      r * s * (μ[T]).real univ := by
  let := G.isFiniteMeasure_volume_restrict
  rw [L2.inner_eq_integral_mul]
  change (∫ x, Lp.const 2 μ[T] r x * Lp.const 2 μ[T] s x ∂μ[T]) = _
  calc
    _ = ∫ _ : FlowSpace n, r * s ∂μ[T] := integral_congr_ae
      ((Lp.coeFn_const (p := 2) μ[T] r).mul (Lp.coeFn_const (p := 2) μ[T] s))
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- The local hypotheses for exact residual-free bubble condensation. The
carrier is conforming and has compatible broken $H^2$ restrictions. Its cell
Laplacian vanishes and its streamline derivatives are constant on each
cell. The wind and source can change across interfaces. No global wind
regularity is required for this elimination. -/
structure ResidualFreeBubbleCells {d : ℕ} {Ω : Opens (FlowSpace (d + 1))}
    {σ : Measure (FlowSpace (d + 1))} {E : Type*}
    (M : Chapter01.PoissonElementPartition Ω σ E) {X : Submodule ℝ H[Ω]}
    (B : StreamlineBrokenH2 M X) (w : Lp (FlowSpace (d + 1)) ⊤ μ[Ω]) (f : L²[Ω]) where
  boundary : ∀ e, BoundaryData (M.cell e)
  traceFamily : ∀ e, (boundary e).TraceFamily
  smoothDensity : ∀ e, SobolevEuclidean.HasSmoothDensity (d + 1) 2 (M.cell e)
  windValue : E → FlowSpace (d + 1)
  wind_eq : ∀ e, streamlineCellWind M w e =
    closureWindLp (boundary e) (W := fun _ => windValue e) continuousOn_const
  sourceValue : E → ℝ
  source_eq : ∀ e, streamlineCellSource M f e =
    residualFreeCellConstant (boundary e) (sourceValue e)
  directionalValue : E → X → ℝ
  directional_eq : ∀ e (v : X), streamlineCellDerivative M w e v =
    residualFreeCellConstant (boundary e) (directionalValue e v)
  laplacian_zero : ∀ e (v : X), streamlineCellLaplacian B e v = 0

variable {M : Chapter01.PoissonElementPartition Ω σ E} {X : Submodule ℝ H[Ω]}
  {B : StreamlineBrokenH2 M X}
  {w : Lp (FlowSpace (d + 1)) ⊤ μ[Ω]} {f : L²[Ω]}
  (C : ResidualFreeBubbleCells M B w f) {ε : ℝ} (hε : 0 < ε)

private theorem div_constant (a : FlowSpace (d + 1)) :
    EuclideanSpace.div (fun _ => a) = 0 := by
  funext x
  simp [EuclideanSpace.div]

set_option maxHeartbeats 1500000 in
-- The restricted constant wind and cell measure elaborate together.
/-- Each cell admits a unique homogeneous weak solution with unit body force. -/
theorem ResidualFreeBubbleCells.existsUnique_unitBubble (hε : 0 < ε) (e : E) :
    ∃! b : H₀[M.cell e], ∀ c : H₀[M.cell e],
      convectionDiffusionForm (M.cell e) ε (streamlineCellWind M w e) b c =
        Elliptic.load (M.cell e) (residualFreeCellConstant (C.boundary e) 1) c := by
  rw [C.wind_eq]
  exact existsUnique_residualFreeUnitBubble (C.traceFamily e) (C.smoothDensity e)
    continuousOn_const (ContDiffOnClosure.const (C.windValue e))
    (by rw [div_constant]) hε

/-- The weak unit-load bubble in (6.30) on a physical cell. -/
noncomputable def ResidualFreeBubbleCells.unitBubble (hε : 0 < ε) (e : E) : H₀[M.cell e] :=
  (C.existsUnique_unitBubble hε e).exists.choose

/-- Equation (6.34). The weight is the average of the exact local unit bubble. -/
noncomputable def ResidualFreeBubbleCells.weight (hε : 0 < ε) (e : E) : ℝ :=
  residualFreeBubbleParameter (C.unitBubble hε e : H[M.cell e])

/-- Equation (6.29). A cell's residual amplitude scales its unit bubble. -/
noncomputable def ResidualFreeBubbleCells.correction (hε : 0 < ε) (u : X) (e : E) : H₀[M.cell e] :=
  (C.sourceValue e - C.directionalValue e u) • C.unitBubble hε e

private theorem unitBubble_equation (e : E) (c : H₀[M.cell e]) :
    convectionDiffusionForm (M.cell e) ε (streamlineCellWind M w e) (C.unitBubble hε e) c =
      Elliptic.load (M.cell e) (residualFreeCellConstant (C.boundary e) 1) c :=
  (C.existsUnique_unitBubble hε e).exists.choose_spec c

set_option maxHeartbeats 1500000 in
-- The chosen cell bubble is elaborated in the local positivity theorem.
/-- The exact cell weight is strictly positive on each nonempty cell. -/
theorem ResidualFreeBubbleCells.weight_pos (e : E)
    (he : (M.cell e : Set (FlowSpace (d + 1))).Nonempty) :
    0 < C.weight hε e := by
  apply residualFreeBubbleParameter_pos (C.traceFamily e) (C.smoothDensity e) he
    (W := fun _ => C.windValue e) continuousOn_const (ContDiffOnClosure.const (C.windValue e))
    (by rw [div_constant]) hε (C.unitBubble hε e)
  intro c
  rw [← C.wind_eq e]
  exact unitBubble_equation C hε e c

private theorem correction_equation (u : X) (e : E) (c : H₀[M.cell e]) :
    convectionDiffusionForm (M.cell e) ε (streamlineCellWind M w e) (C.correction hε u e) c =
      Elliptic.load (M.cell e) (residualFreeCellConstant (C.boundary e)
        (C.sourceValue e - C.directionalValue e u)) c := by
  unfold ResidualFreeBubbleCells.correction
  simp only [Submodule.coe_smul, map_smul, smul_apply, unitBubble_equation]
  rw [residualFreeCellConstant_smul (C.boundary e) (C.sourceValue e - C.directionalValue e u),
    Elliptic.load_smul]
  rfl

private theorem condensation_residual_constant (u : X) (e : E) :
    streamlineCellSource M f e - streamlineCellDerivative M w e u =
      residualFreeCellConstant (C.boundary e) (C.sourceValue e - C.directionalValue e u) := by
  rw [C.source_eq, C.directional_eq, residualFreeCellConstant_sub]


include C in
set_option maxHeartbeats 1500000 in
-- The lower-order cell restriction must be identified in Green’s identity.
private theorem nodal_apply_cellBubble (u : X) (e : E) (c : H₀[M.cell e]) :
    convectionDiffusionForm (M.cell e) ε (streamlineCellWind M w e)
        (Chapter01.poissonCellRestriction M e (u : H[Ω])) c =
      Elliptic.load (M.cell e) (streamlineCellDerivative M w e u) c := by
  let v := Chapter01.poissonCellRestriction M e (u : H[Ω])
  have hD : Elliptic.dirichletForm (M.cell e) v c = 0 := by
    rw [show v = lower[M.cell e] (B.cellH2 e u) from (B.compatible e u).symm,
      dirichletForm_apply_bubble (C.traceFamily e)]
    change Elliptic.load (M.cell e) (-streamlineCellLaplacian B e u) c = _
    rw [C.laplacian_zero, neg_zero, Elliptic.load_apply_inner, inner_zero_left]
  rw [convectionDiffusionForm_apply, hD, mul_zero, zero_add, convectionForm_apply_inner,
    Elliptic.load_apply_inner, ← fnL_eq_weakDeriv_zero]
  rfl

set_option maxHeartbeats 1500000 in
-- The uniqueness proof combines the two local Sobolev solutions.
/-- Equation (6.29) follows from the weak cell residual equation and uniqueness
of the local homogeneous problem. -/
theorem residualFreeBubble_eq_localSolution (u : X) (e : E) (b : H₀[M.cell e])
    (hb : ∀ c : H₀[M.cell e],
      convectionDiffusionForm (M.cell e) ε (streamlineCellWind M w e) b c =
        Elliptic.load (M.cell e)
          (streamlineCellSource M f e - streamlineCellDerivative M w e u) c) :
    b = C.correction hε u e := by
  let a := convectionDiffusionForm (M.cell e) ε (streamlineCellWind M w e)
  let z := b - C.correction hε u e
  have hz (c : H₀[M.cell e]) : a z c = 0 := by
    change a ((b : H[M.cell e]) - C.correction hε u e) c = 0
    rw [map_sub, sub_apply, hb c, condensation_residual_constant C, correction_equation C hε,
      sub_self]
  have hunit (c : H₀[M.cell e]) :
      a (C.unitBubble hε e + z : H₀[M.cell e]) c =
        Elliptic.load (M.cell e) (residualFreeCellConstant (C.boundary e) 1) c := by
    change a ((C.unitBubble hε e : H[M.cell e]) + z) c = _
    rw [map_add, add_apply, hz c, add_zero]
    exact unitBubble_equation C hε e c
  obtain ⟨D, _, huniq⟩ := C.existsUnique_unitBubble hε e
  have he := (huniq _ hunit).trans (huniq _ (unitBubble_equation C hε e)).symm
  have hz₀ : z = 0 := add_left_cancel (show C.unitBubble hε e + z = C.unitBubble hε e + 0 by
    rw [add_zero]
    exact he)
  exact sub_eq_zero.mp hz₀

set_option maxHeartbeats 1500000 in
-- The two cell Sobolev orders and the directional pairing elaborate together.
private theorem correction_schur_cell (u v : X) (e : E) :
    convectionDiffusionForm (M.cell e) ε (streamlineCellWind M w e)
      (C.correction hε u e) (Chapter01.poissonCellRestriction M e (v : H[Ω])) =
      - (C.weight hε e * ⟪streamlineCellSource M f e - streamlineCellDerivative M w e u,
        streamlineCellDerivative M w e v⟫_ℝ) := by
  have hq : windDerivative (M.cell e) (streamlineCellWind M w e)
        (lower[M.cell e] (B.cellH2 e v)) =
      residualFreeCellConstant (C.boundary e) (C.directionalValue e v) := by
    rw [B.compatible e v]
    exact C.directional_eq e v
  rw [← B.compatible e v, C.wind_eq e, ResidualFreeBubbleCells.correction, Submodule.coe_smul]
  have he := residualFreeBubble_localSchur (C.traceFamily e) (C.smoothDensity e)
    (W := fun _ => C.windValue e) continuousOn_const (ContDiffOnClosure.const (C.windValue e))
    (by rw [div_constant]) (C.unitBubble hε e) (B.cellH2 e v) (C.laplacian_zero e v)
    ε (C.sourceValue e - C.directionalValue e u) (C.directionalValue e v)
    (by rw [← C.wind_eq]; exact hq)
  rw [he, condensation_residual_constant C, C.directional_eq, inner_residualFreeCellConstant]
  unfold ResidualFreeBubbleCells.weight
  ring

variable [Fintype E]

set_option maxHeartbeats 1500000 in
-- The finite sum uses the cell-dependent extension spaces.
private theorem correction_schur_global (u v : X) :
    convectionDiffusionForm Ω ε w (residualFreeBubbleAssembly M (C.correction hε u)) v =
      -∑ e, C.weight hε e * ⟪streamlineCellSource M f e - streamlineCellDerivative M w e u,
        streamlineCellDerivative M w e v⟫_ℝ := by
  classical
  rw [residualFreeBubbleAssembly_apply, map_sum, sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [convectionDiffusionForm_bubbleExtension_apply (M.cell_le e)]
  exact correction_schur_cell C hε u v e

set_option maxHeartbeats 1500000 in
-- The condensed form is evaluated on the conforming carrier subtype.
/-- For the harmonic carrier, the form with the exact bubble means adds
only the streamline derivative pairings, as on the left of (6.35). -/
theorem streamlineDiffusion_bubbleWeight_form_apply (u v : X) :
    streamlineDiffusionForm M B ε w (C.weight hε) u v =
      convectionDiffusionForm Ω ε w u v +
        ∑ e, C.weight hε e *
          ⟪streamlineCellDerivative M w e u, streamlineCellDerivative M w e v⟫_ℝ := by
  rw [streamlineDiffusionForm_apply]
  simp only [streamlineCellOperator, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    C.laplacian_zero, smul_zero, sub_zero, Submodule.subtypeL_apply]

set_option maxHeartbeats 1500000 in
-- Both forms must be unfolded on the same carrier and measure.
/-- The nodal rows of the enriched problem become (6.35). The unit-bubble
average multiplies the whole residual pairing, with the original weak load
carried through unchanged. -/
theorem residualFreeBubble_condensedRow
    (traceN : H[Ω] →L[ℝ] Lp ℝ 2 σ) (g : Lp ℝ 2 σ) (u v : X) :
    convectionDiffusionForm Ω ε w ((u : H[Ω]) +
      residualFreeBubbleAssembly M (C.correction hε u)) v -
      convectionDiffusionLoad Ω ε traceN f g v =
    streamlineDiffusionForm M B ε w (C.weight hε) u v -
      streamlineDiffusionLoad M ε w (C.weight hε) traceN g f v := by
  rw [map_add, add_apply, correction_schur_global C hε,
    streamlineDiffusion_bubbleWeight_form_apply, streamlineDiffusionLoad_apply]
  simp only [inner_sub_left, mul_sub, Finset.sum_sub_distrib]
  ring

variable (traceN : H[Ω] →L[ℝ] Lp ℝ 2 σ) (g : Lp ℝ 2 σ)
  (htraceN : ∀ z ∈ SobolevEuclideanZero (d + 1) 1 2 Ω, traceN z = 0)

include C htraceN in
set_option maxHeartbeats 1500000 in
-- The global and local forms use distinct Sobolev spaces.
private theorem assembledCellTest_iff (u : X) (b : ∀ e, H₀[M.cell e]) (e : E)
    (c : H₀[M.cell e]) :
    convectionDiffusionForm Ω ε w ((u : H[Ω]) + residualFreeBubbleAssembly M b)
        (residualFreeBubbleCellExtension Ω (M.cell e) c) =
      convectionDiffusionLoad Ω ε traceN f g (residualFreeBubbleCellExtension Ω (M.cell e) c) ↔
    convectionDiffusionForm (M.cell e) ε (streamlineCellWind M w e) (b e) c =
      Elliptic.load (M.cell e) (streamlineCellSource M f e - streamlineCellDerivative M w e u) c := by
  let z := residualFreeBubbleCellExtension Ω (M.cell e) c
  let U := (u : H[Ω]) + residualFreeBubbleAssembly M b
  let a := convectionDiffusionForm (M.cell e) ε (streamlineCellWind M w e)
  let uT := Chapter01.poissonCellRestriction M e (u : H[Ω])
  have hR : Chapter01.poissonCellRestriction M e U = uT + (b e : H[M.cell e]) := by
    simp only [U, map_add, residualFreeBubbleAssembly_restrict, uT]
  have hA : convectionDiffusionForm Ω ε w U z = a uT c + a (b e) c := by
    have he := convectionDiffusionForm_apply_bubbleExtension (M.cell_le e) ε w U c
    change convectionDiffusionForm Ω ε w U z = a (Chapter01.poissonCellRestriction M e U) c at he
    simpa only [hR, map_add, add_apply] using he
  have hz : traceN z = 0 := htraceN z (residualFreeBubbleCellExtension_mem_zero (M.cell_le e) c)
  have hL : convectionDiffusionLoad Ω ε traceN f g z =
      Elliptic.load (M.cell e) (streamlineCellSource M f e) c := by
    rw [convectionDiffusionLoad_apply, hz, inner_zero_right, mul_zero, add_zero]
    exact load_apply_bubbleExtension (M.cell_le e) f c
  change convectionDiffusionForm Ω ε w U z = _ ↔ a (b e) c = _
  rw [hA, hL, Elliptic.load_sub]
  have hN : a uT c = Elliptic.load (M.cell e) (streamlineCellDerivative M w e u) c :=
    nodal_apply_cellBubble C (ε := ε) u e c
  rw [hN]
  constructor <;> intro h <;> linarith only [h]

private theorem linearMap_eq_on_sup {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A L : V →ₗ[ℝ] ℝ) (P Q : Submodule ℝ V)
    (hP : ∀ v ∈ P, A v = L v) (hQ : ∀ v ∈ Q, A v = L v) :
    ∀ v ∈ P ⊔ Q, A v = L v := by
  intro v hv
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add, map_add, hP p hp, hQ q hq]

include htraceN in
set_option maxHeartbeats 1500000 in
-- The affine trial condition and both families of test functions elaborate together.
/-- For a prescribed admissible nodal trial, a pair solves the enriched
equations exactly when the nodal part solves the condensed equations and
the bubbles are the reconstructed local corrections. -/
theorem streamlineDiffusion_iff_enrichedBubbleReconstruction
    (S : Submodule ℝ X) (lift u : X) (hu : u - lift ∈ S)
    (b : ∀ e, H₀[M.cell e]) :
    IsConvectionDiffusionGalerkin (convectionDiffusionForm Ω ε w)
      (convectionDiffusionLoad Ω ε traceN f g)
      (S.map X.subtype ⊔ residualFreeBubbleSpace M) (lift : H[Ω])
      ((u : H[Ω]) + residualFreeBubbleAssembly M b) ↔
    IsConvectionDiffusionGalerkin (streamlineDiffusionForm M B ε w (C.weight hε))
        (streamlineDiffusionLoad M ε w (C.weight hε) traceN g f) S lift u ∧
      b = C.correction hε u := by
  let A := convectionDiffusionForm Ω ε w ((u : H[Ω]) + residualFreeBubbleAssembly M b)
  let L := convectionDiffusionLoad Ω ε traceN f g
  let P := S.map X.subtype
  let Q := residualFreeBubbleSpace M
  have hrow (hb : b = C.correction hε u) (v : X) :
      A v = L v ↔
        streamlineDiffusionForm M B ε w (C.weight hε) u v =
          streamlineDiffusionLoad M ε w (C.weight hε) traceN g f v := by
    have hr := residualFreeBubble_condensedRow C hε traceN g u v
    rw [← hb] at hr
    change A v - L v = _ at hr
    rw [← sub_eq_zero, hr, sub_eq_zero]
  have hCell (e : E) (v : H₀[M.cell e]) :
      A (residualFreeBubbleCellExtension Ω (M.cell e) v) =
          L (residualFreeBubbleCellExtension Ω (M.cell e) v) ↔
        convectionDiffusionForm (M.cell e) ε (streamlineCellWind M w e) (b e) v =
          Elliptic.load (M.cell e)
            (streamlineCellSource M f e - streamlineCellDerivative M w e u) v :=
    assembledCellTest_iff C traceN g htraceN u b e v
  constructor
  · intro h
    have ht : ∀ v ∈ P ⊔ Q, A v = L v := h.2
    have hb : b = C.correction hε u := by
      funext e
      apply residualFreeBubble_eq_localSolution C hε
      intro v
      exact (hCell e v).mp (ht _ (Submodule.mem_sup_right
        (residualFreeBubbleCellExtension_mem_space M e v)))
    refine ⟨⟨hu, fun v hv => (hrow hb v).mp (ht v (Submodule.mem_sup_left ?_))⟩, hb⟩
    exact ⟨v, hv, rfl⟩
  · rintro ⟨h, hb⟩
    have hm : ((u : H[Ω]) - lift) ∈ P := ⟨u - lift, hu, rfl⟩
    have hm' : residualFreeBubbleAssembly M b ∈ Q := ⟨b, rfl⟩
    have hGal : ((u : H[Ω]) + residualFreeBubbleAssembly M b) - lift ∈ P ⊔ Q := by
      rw [add_sub_right_comm]
      exact Submodule.add_mem_sup hm hm'
    refine ⟨hGal, linearMap_eq_on_sup A.toLinearMap L.toLinearMap P Q ?_ ?_⟩
    · intro v hv
      obtain ⟨v, hvS, rfl⟩ := Submodule.mem_map.mp hv
      exact (hrow hb v).mpr (h.2 v hvS)
    · intro v hv
      obtain ⟨c, rfl⟩ := hv
      change A (residualFreeBubbleAssembly M c) = L (residualFreeBubbleAssembly M c)
      let z (e : E) := residualFreeBubbleCellExtension Ω (M.cell e) (c e)
      have hc : residualFreeBubbleAssembly M c = ∑ e, z e :=
        residualFreeBubbleAssembly_apply M c
      have hz (e : E) : A (z e) = L (z e) := by
        apply (hCell e (c e)).mpr
        have he : b e = C.correction hε u e := congrFun hb e
        let Aₑ (t : H₀[M.cell e]) :=
          convectionDiffusionForm (M.cell e) ε (streamlineCellWind M w e)
            (t : H[M.cell e]) (c e : H[M.cell e])
        let Lₑ (r : L²[M.cell e]) := Elliptic.load (M.cell e) r (c e : H[M.cell e])
        exact (congrArg Aₑ he).trans ((correction_equation C hε u e (c e)).trans
          (congrArg Lₑ (condensation_residual_constant C u e).symm))
      calc
        _ = A (∑ e, z e) := congrArg (fun x : H[Ω] => A x) hc
        _ = ∑ e, A (z e) := map_sum A z Finset.univ
        _ = ∑ e, L (z e) := Finset.sum_congr rfl fun e _ => hz e
        _ = L (∑ e, z e) := (map_sum L z Finset.univ).symm
        _ = _ := congrArg (fun x : H[Ω] => L x) hc.symm

include C in
set_option maxHeartbeats 1500000 in
-- The carrier and assembly maps are used together in the subtype equality.
private theorem bubbleNodal_unique {u v : X} {b c : ∀ e, H₀[M.cell e]}
    (he : (u : H[Ω]) + residualFreeBubbleAssembly M b =
      (v : H[Ω]) + residualFreeBubbleAssembly M c) : u = v := by
  have hdis := residualFreeBubbleSpace_disjoint_of_zeroLaplacian M B C.laplacian_zero
    C.boundary C.traceFamily
  let Ub := residualFreeBubbleAssembly M b
  let Vc := residualFreeBubbleAssembly M c
  have hz : (u : H[Ω]) - v = Vc - Ub := by
    calc
      _ = ((u : H[Ω]) + Ub) - ((v : H[Ω]) + Ub) := by abel
      _ = _ := by rw [show (u : H[Ω]) + Ub = v + Vc from he]; abel
  have hX : (u : H[Ω]) - v ∈ X := X.sub_mem u.property v.property
  have hb : (u : H[Ω]) - v ∈ residualFreeBubbleSpace M := by
    rw [hz]
    exact Submodule.sub_mem _ ⟨c, rfl⟩ ⟨b, rfl⟩
  exact Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp hdis _ hX hb))

include htraceN in
set_option maxHeartbeats 1500000 in
-- The enriched affine decomposition passes between the carrier and ambient space.
private theorem bubbleElimination_aux (S : Submodule ℝ X) (lift : X) (U : H[Ω]) :
    IsConvectionDiffusionGalerkin (convectionDiffusionForm Ω ε w)
      (convectionDiffusionLoad Ω ε traceN f g)
      (S.map X.subtype ⊔ residualFreeBubbleSpace M) (lift : H[Ω]) U ↔
    ∃! u : X, IsConvectionDiffusionGalerkin (streamlineDiffusionForm M B ε w (C.weight hε))
        (streamlineDiffusionLoad M ε w (C.weight hε) traceN g f) S lift u ∧
      U = (u : H[Ω]) + residualFreeBubbleAssembly M (C.correction hε u) := by
  constructor
  · intro h
    have hm : U - (lift : H[Ω]) ∈ S.map X.subtype ⊔ residualFreeBubbleSpace M := h.1
    obtain ⟨s, hs, b, ⟨c, rfl⟩, he⟩ := Submodule.mem_sup.mp hm
    obtain ⟨s, hsS, rfl⟩ := Submodule.mem_map.mp hs
    let u := lift + s
    have hu : u - lift ∈ S := by simpa [u] using hsS
    have hU : U = (u : H[Ω]) + residualFreeBubbleAssembly M c := by
      change (s : H[Ω]) + residualFreeBubbleAssembly M c = U - (lift : H[Ω]) at he
      rw [show (u : H[Ω]) = (lift : H[Ω]) + s by rfl, add_assoc, he]
      abel
    have hg := (streamlineDiffusion_iff_enrichedBubbleReconstruction C hε traceN g htraceN S lift
      u hu c).mp (hU ▸ h)
    rw [hg.2] at hU
    exact ⟨u, ⟨hg.1, hU⟩, fun v hv => bubbleNodal_unique C (hv.2.symm.trans hU)⟩
  · rintro ⟨u, ⟨hu, rfl⟩, _⟩
    exact (streamlineDiffusion_iff_enrichedBubbleReconstruction C hε traceN g htraceN S lift
      u hu.1 (C.correction hε u)).mpr ⟨hu, rfl⟩

set_option maxHeartbeats 1500000 in
-- The natural trace measure is identified with the partition boundary measure.
/-- **Equations (6.34)–(6.35)** of [elman2014finite]. An enriched conforming
Galerkin solution is exactly the reconstruction of a unique streamline
solution for the weights given by the cell unit-bubble means. Uniqueness
here is the uniqueness of the nodal part of that enriched function.
The trace in the natural load is the physical Sobolev trace. -/
theorem streamlineDiffusion_eq_bubbleElimination
    {G : BoundaryData Ω} (F : G.TraceFamily) (ΓN : Set (FlowSpace (d + 1)))
    (M : Chapter01.PoissonElementPartition Ω (G.σ.restrict ΓN) E)
    {X : Submodule ℝ H[Ω]} {B : StreamlineBrokenH2 M X}
    {w : Lp (FlowSpace (d + 1)) ⊤ μ[Ω]} {f : L²[Ω]}
    (C : ResidualFreeBubbleCells M B w f) {ε : ℝ} (hε : 0 < ε)
    (g : Lp ℝ 2 (G.σ.restrict ΓN)) (S : Submodule ℝ X) (lift : X) (U : H[Ω]) :
    let traceN := Chapter01.poissonBoundaryTrace F ΓN
    IsConvectionDiffusionGalerkin (convectionDiffusionForm Ω ε w)
      (convectionDiffusionLoad Ω ε traceN f g)
      (S.map X.subtype ⊔ residualFreeBubbleSpace M) (lift : H[Ω]) U ↔
    ∃! u : X, IsConvectionDiffusionGalerkin (streamlineDiffusionForm M B ε w (C.weight hε))
        (streamlineDiffusionLoad M ε w (C.weight hε) traceN g f) S lift u ∧
      U = (u : H[Ω]) + residualFreeBubbleAssembly M (C.correction hε u) := by
  apply bubbleElimination_aux C hε
  intro z hz
  simp [Chapter01.poissonBoundaryTrace, F.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top hz]

end BubbleCondensation


section TriangularBubbleCondensation

open MvPolynomial EuclideanSpace

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {σ : Measure V}

private theorem triangleP1_cell_gradFn_ae_const (mesh : Triangulation Ω)
    (e : mesh.elems) {T : Opens V} (hT : T ≤ Ω) (hcell : T = mesh.Kopens e)
    (v : mesh.polySpace 2 1) :
    ∃ a : V, gradFn (restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume
      hT (v : H[Ω])) =ᵐ[μ[T]] fun _ => a := by
  obtain ⟨p, hp, hrep⟩ := triangulationP1_cell_rep mesh e v
  let b := (basisFun (Fin 2) ℝ).toBasis
  let u : H[T] := restrictL ℝ b 1 2 volume hT (v : H[Ω])
  have hrepT : fn (v : H[Ω]) =ᵐ[μ[T]] fun x => eval (fun i => x i) p := by
    rw [hcell]
    exact hrep
  have hu : fn u =ᵐ[μ[T]] evalBasis b p :=
    ((fn_restrictL hT (v : H[Ω])).trans hrepT).mono
      fun x hx => hx.trans (evalBasis_basisFun p x).symm
  let a : V := WithLp.toLp 2 fun i => (pderiv i p).coeff 0
  refine ⟨a, ?_⟩
  have h (i : Fin 2) :
      (weakDeriv u (MultiIndexLE.single i) : V → ℝ) =ᵐ[μ[T]] fun _ => a i := by
    have hdeg : (pderiv i p).totalDegree ≤ 0 :=
      (totalDegree_pderiv_le i p).trans (Nat.sub_le_sub_right hp 1)
    have hconst := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hdeg)
    refine (SobolevEuclidean.weakDeriv_single_ae_eq_fderiv u
      ((contDiff_evalBasis b p).of_le (by simp)) hu i).mono fun x hx => hx.trans ?_
    change fderiv ℝ (evalBasis b p) x (single i 1) = (pderiv i p).coeff 0
    rw [show single i (1 : ℝ) = b i from (basisFun_toBasis_apply _).symm,
      fderiv_evalBasis_apply_basis]
    conv_lhs => rw [hconst]
    exact evalBasis_C b ((pderiv i p).coeff 0) x
  filter_upwards [ae_all_iff.mpr h] with x hx
  change gradFn u x = a
  ext i
  exact (gradFn_apply u x i).trans (hx i)

set_option maxHeartbeats 900000 in
-- The derivative and both volume restrictions are compared in the cell measure.
private theorem triangleP1_cell_streamline_const (mesh : Triangulation Ω)
    (M : Chapter01.PoissonElementPartition Ω σ mesh.elems)
    (hM : ∀ e, M.cell e = mesh.Kopens e)
    (G : ∀ e, BoundaryData (M.cell e)) (w : Lp V ⊤ μ[Ω]) (wind : mesh.elems → V)
    (hw : ∀ e, (w : V → V) =ᵐ[μ[M.cell e]] fun _ => wind e)
    (e : mesh.elems) (v : mesh.polySpace 2 1) :
    ∃ r, streamlineCellDerivative M w e v = residualFreeCellConstant (G e) r := by
  obtain ⟨a, ha⟩ := triangleP1_cell_gradFn_ae_const mesh e (M.cell_le e) (hM e) v
  refine ⟨⟪wind e, a⟫_ℝ, ?_⟩
  let := (G e).isFiniteMeasure_volume_restrict
  have hg : gradFn (Chapter01.poissonCellRestriction M e (v : H[Ω])) =ᵐ[μ[M.cell e]] fun _ => a :=
    ha
  have hwind : (streamlineCellWind M w e : V → V) =ᵐ[μ[M.cell e]] fun _ => wind e :=
    (Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le e) le_rfl) w).trans (hw e)
  apply Lp.ext
  change (windDerivative (M.cell e) (streamlineCellWind M w e)
    (Chapter01.poissonCellRestriction M e (v : H[Ω])) : V → ℝ) =ᵐ[μ[M.cell e]] _
  refine (coeFn_windDerivative _ _ _).trans ?_
  refine .trans ?_ (Lp.coeFn_const (p := 2) μ[M.cell e] ⟪wind e, a⟫_ℝ).symm
  filter_upwards [hwind, hg] with x hx hp
  change ⟪streamlineCellWind M w e x,
    gradFn (Chapter01.poissonCellRestriction M e (v : H[Ω])) x⟫_ℝ = _
  rw [hx, hp]
  rfl

set_option maxHeartbeats 1000000 in
-- The volume-cell equalities transport the physical boundary and Sobolev data.
/-- On an actual conforming triangular $P_1$ space, piecewise constant wind
and source supply all the local hypotheses for (6.34)–(6.35). The partition
can carry the prescribed Neumann pieces. The two data fields can have
independent values on each open triangle. -/
theorem residualFreeBubbleCells_triangularP1 (mesh : Triangulation Ω)
    (M : Chapter01.PoissonElementPartition Ω σ mesh.elems)
    (hM : ∀ e, M.cell e = mesh.Kopens e) (w : Lp V ⊤ μ[Ω]) (f : L²[Ω])
    (wind : mesh.elems → V) (source : mesh.elems → ℝ)
    (hw : ∀ e, (w : V → V) =ᵐ[μ[M.cell e]] fun _ => wind e)
    (hf : ∀ e, (f : V → ℝ) =ᵐ[μ[M.cell e]] fun _ => source e) :
    ∃ B : StreamlineBrokenH2 M (mesh.polySpace 2 1), Nonempty (ResidualFreeBubbleCells M B w f) := by
  obtain ⟨B, hΔ⟩ := streamlineDiffusion_lowOrderSpace mesh M hM
  let geometry (e : mesh.elems) : Σ G : BoundaryData (M.cell e),
      G.TraceFamily × PLift (SobolevEuclidean.HasSmoothDensity 2 2 (M.cell e)) := by
    rw [hM e]
    let T := e.val
    exact ⟨mesh.elemBoundaryData e, mesh.elemTraceFamily e,
      ⟨EuclideanSpace.hasSmoothDensity_openTriangleOpens (T 0) (T 1) (T 2)
        (mesh.li e) ENNReal.ofNat_ne_top⟩⟩
  let G (e : mesh.elems) := (geometry e).1
  choose q hq using triangleP1_cell_streamline_const mesh M hM G w wind hw
  refine ⟨B, ⟨⟨G, fun e => (geometry e).2.1, fun e => (geometry e).2.2.down, wind,
    ?_, source, ?_, q, hq, hΔ⟩⟩⟩
  · intro e
    apply Lp.ext
    exact ((Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le e) le_rfl) w).trans
      (hw e)).trans (coeFn_closureWindLp (G e) continuousOn_const).symm
  · intro e
    let := (G e).isFiniteMeasure_volume_restrict
    apply Lp.ext
    exact ((Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le e) le_rfl) f).trans
      (hf e)).trans (Lp.coeFn_const (p := 2) μ[M.cell e] (source e)).symm

end TriangularBubbleCondensation

end AssemblyTopology

section TriangleQuadrature

open MvPolynomial EuclideanSpace

local notation "P" => MvPolynomial (Fin 2) ℝ

/-- Reference polynomial for the directional derivative on an affine triangle
with constant physical wind. The matrix transforms reference gradients. -/
noncomputable def triangleStreamlinePolynomial (M : Matrix (Fin 2) (Fin 2) ℝ)
    (w : FlowSpace 2) (p : P) : P :=
  ∑ i, C (w i) * Chapter01.triangleGradientPolynomial M p i

/-- Evaluation of the triangle streamline polynomial is given by its explicit polynomial formula. -/
theorem eval_triangleStreamlinePolynomial (M : Matrix (Fin 2) (Fin 2) ℝ)
    (w : FlowSpace 2) (p : P) (x : FlowSpace 2) :
    eval (WithLp.ofLp x) (triangleStreamlinePolynomial M w p) =
      ⟪w, M.toEuclideanLin (gradient (evalBasis (basisFun (Fin 2) ℝ).toBasis p) x)⟫_ℝ := by
  rw [EuclideanSpace.real_inner_eq_sum, triangleStreamlinePolynomial, map_sum]
  simp only [map_mul, eval_C, Chapter01.eval_triangleGradientPolynomial, mul_comm]

/-- The triangle streamline polynomial has total degree at most the asserted bound. -/
theorem totalDegree_triangleStreamlinePolynomial_le (M : Matrix (Fin 2) (Fin 2) ℝ)
    (w : FlowSpace 2) {p : P} {k : ℕ} (hp : p.totalDegree ≤ k) :
    (triangleStreamlinePolynomial M w p).totalDegree ≤ k - 1 := by
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Chapter01.triangleGradientPolynomial]
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_pderiv_le j p).trans (Nat.sub_le_sub_right hp 1)

/-- An exact rule of degree $r+(k-1)$ integrates a pulled-back degree-$r$
strong residual against the streamline derivative of a degree-$k$ test.
For affine tests and constant residual and wind, degree zero suffices. -/
theorem triangleStreamlineResidualQuadrature {K : Type*} [Fintype K] {ω : K → ℝ}
    {x : K → Fin 2 → ℝ} {k r : ℕ}
    (hexact : Approximation.IsExactOn (volume.restrict Quadrature.refTriangle) ω x (r + (k - 1)))
    (M : Matrix (Fin 2) (Fin 2) ℝ) (w : FlowSpace 2)
    {p residual : P} (hp : p.totalDegree ≤ k) (hr : residual.totalDegree ≤ r) :
    (∫ y in Quadrature.refTriangle, eval y residual *
      ⟪w, M.toEuclideanLin
        (gradient (evalBasis (basisFun (Fin 2) ℝ).toBasis p) (WithLp.toLp 2 y))⟫_ℝ) =
      ∑ i, ω i * (eval (x i) residual * eval (x i) (triangleStreamlinePolynomial M w p)) := by
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
    (Chapter01.triangleElementLoadQuadrature hexact
      (totalDegree_triangleStreamlinePolynomial_le M w hp) hr)
  exact congrArg (eval y residual * ·)
    (eval_triangleStreamlinePolynomial M w p (WithLp.toLp 2 y)).symm

end TriangleQuadrature


section IntervalBubble

open Filter Set
open scoped Interval Topology

/-- The analytic unit-load bubble of (6.45) on $[0,h]$ for positive
diffusivity and wind. -/
noncomputable def intervalBubble (h ε w x : ℝ) : ℝ :=
  x / w - (h / w) * ((Real.exp (w * x / ε) - 1) / (Real.exp (w * h / ε) - 1))

private theorem intervalBubble_exp_sub_one_pos {h ε w : ℝ} (hh : 0 < h)
    (hε : 0 < ε) (hw : 0 < w) :
    0 < Real.exp (w * h / ε) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))

private theorem intervalBubble_hasDerivAt_exp (ε w x : ℝ) :
    HasDerivAt (fun t => Real.exp (w * t / ε))
      ((w / ε) * Real.exp (w * x / ε)) x := by
  have hx : HasDerivAt (fun t : ℝ => w * t / ε) (w / ε) x := by
    simpa using ((hasDerivAt_id x).const_mul w).div_const ε
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (w * x / ε)).comp x hx

/-- The interval bubble has the stated derivative at every real point. -/
theorem intervalBubble_hasDerivAt (h ε w x : ℝ) :
    HasDerivAt (intervalBubble h ε w)
      (1 / w - (h / w) * (w / ε) * Real.exp (w * x / ε) /
        (Real.exp (w * h / ε) - 1)) x := by
  have hx : HasDerivAt (fun t : ℝ => t / w) (1 / w) x := (hasDerivAt_id x).div_const w
  have hg := ((((intervalBubble_hasDerivAt_exp ε w x).sub_const 1).div_const
    (Real.exp (w * h / ε) - 1)).const_mul (h / w))
  exact (hx.sub hg).congr_deriv (by ring)

/-- The derivative of the interval bubble is the displayed polynomial. -/
theorem intervalBubble_deriv (h ε w x : ℝ) :
    deriv (intervalBubble h ε w) x = 1 / w -
      (h / w) * (w / ε) * Real.exp (w * x / ε) / (Real.exp (w * h / ε) - 1) :=
  (intervalBubble_hasDerivAt h ε w x).deriv

/-- The second derivative of the interval bubble is the displayed polynomial. -/
theorem intervalBubble_deriv2 (h ε w x : ℝ) :
    deriv (deriv (intervalBubble h ε w)) x =
      -(h / w) * (w / ε)^2 * Real.exp (w * x / ε) / (Real.exp (w * h / ε) - 1) := by
  rw [show deriv (intervalBubble h ε w) = _ from funext (intervalBubble_deriv h ε w)]
  have hz := (intervalBubble_hasDerivAt_exp ε w x).const_mul ((h / w) * (w / ε))
  exact ((hasDerivAt_const x (1 / w)).sub
    (hz.div_const (Real.exp (w * h / ε) - 1))).deriv.trans (by ring)

/-- The interval bubble is twice continuously differentiable. -/
theorem intervalBubble_contDiff (h ε w : ℝ) (m : ℕ∞) :
    ContDiff ℝ m (intervalBubble h ε w) := by
  unfold intervalBubble
  fun_prop

/-- The exact bubble solves (6.45) and has the two zero endpoint values. -/
theorem intervalBubble_solves {h ε w : ℝ} (hh : 0 < h) (hε : 0 < ε) (hw : 0 < w) :
    intervalBubble h ε w 0 = 0 ∧ intervalBubble h ε w h = 0 ∧
      ∀ x : ℝ, -ε * deriv (deriv (intervalBubble h ε w)) x +
        w * deriv (intervalBubble h ε w) x = 1 := by
  have hE := (intervalBubble_exp_sub_one_pos hh hε hw).ne'
  refine ⟨by simp [intervalBubble], ?_, fun x => ?_⟩
  · simp [intervalBubble, hE]
  · rw [intervalBubble_deriv2, intervalBubble_deriv]
    field_simp [hε.ne', hw.ne']
    ring

/-- The unit-load profile is strictly positive on the open element. -/
theorem intervalBubble_pos {h ε w x : ℝ} (hε : 0 < ε) (hw : 0 < w)
    (hx₀ : 0 < x) (hx₁ : x < h) : 0 < intervalBubble h ε w x := by
  have hh := hx₀.trans hx₁
  have hE := intervalBubble_exp_sub_one_pos hh hε hw
  have hconc : StrictConcaveOn ℝ (Set.Icc 0 h) (intervalBubble h ε w) := by
    apply strictConcaveOn_of_deriv2_neg' (convex_Icc _ _)
      (intervalBubble_contDiff h ε w 1).continuous.continuousOn
    intro t ht
    change deriv (deriv (intervalBubble h ε w)) t < 0
    rw [intervalBubble_deriv2]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity))
        (sq_pos_of_pos (by positivity))) (Real.exp_pos _)) hE
  have h₁ : 0 < x / h := by positivity
  have h₂ : 0 < 1 - x/h := sub_pos.mpr ((div_lt_one hh).mpr hx₁)
  have hi := hconc.2 (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le)
    (ne_of_lt hh) h₂ h₁ (by ring : (1 - x/h) + x/h = 1)
  obtain ⟨ha, hb, _⟩ := intervalBubble_solves hh hε hw
  simp only [ha, hb, smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hh.ne'] at hi
  simpa only [zero_add] using hi

/-- The average on an interval of length $h$. -/
noncomputable def intervalAverage (h : ℝ) (u : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..h, u x) / h

private theorem intervalBubble_integral_exp {h ε w : ℝ} (hε : ε ≠ 0) (hw : w ≠ 0) :
    (∫ x in (0 : ℝ)..h, Real.exp (w * x / ε)) =
      (ε / w) * (Real.exp (w * h / ε) - 1) := by
  have he : ∀ x : ℝ, HasDerivAt (fun t => (ε / w) * Real.exp (w * t / ε))
      (Real.exp (w * x / ε)) x := by
    intro x
    refine ((intervalBubble_hasDerivAt_exp ε w x).const_mul (ε/w)).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => he x)
    (by exact (by fun_prop : Continuous fun x : ℝ => Real.exp (w*x/ε)).intervalIntegrable _ _)]
  simp
  ring

private theorem intervalBubble_integral {h ε w : ℝ} (hh : 0 < h)
    (hε : 0 < ε) (hw : 0 < w) :
    intervalAverage h (intervalBubble h ε w) =
      h/(2*w) - ε/w^2 + h/(w * (Real.exp (w*h/ε) - 1)) := by
  let C := h / w / (Real.exp (w*h/ε) - 1)
  have he : intervalBubble h ε w = fun x => x/w + C - C * Real.exp (w*x/ε) := by
    funext x
    dsimp [intervalBubble, C]
    ring
  have hx : Continuous (fun x : ℝ => x/w) := by fun_prop
  have hy : Continuous (fun x : ℝ => x/w + C) := by fun_prop
  have hz : Continuous (fun x : ℝ => C * Real.exp (w*x/ε)) := by fun_prop
  rw [intervalAverage, he, intervalIntegral.integral_sub (hy.intervalIntegrable _ _)
    (hz.intervalIntegrable _ _), intervalIntegral.integral_add (hx.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_div,
    integral_id, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalBubble_integral_exp hε.ne' hw.ne']
  have hC : C * ((ε / w) * (Real.exp (w*h/ε) - 1)) = (ε/w) * (h/w) := by
    calc
      _ = (ε/w) * (C * (Real.exp (w*h/ε) - 1)) := by ring
      _ = _ := by
        dsimp only [C]
        rw [div_mul_cancel₀ _ (intervalBubble_exp_sub_one_pos hh hε hw).ne']
  rw [hC]
  dsimp [C]
  simp only [sub_zero]
  field_simp [hh.ne', hw.ne']
  ring

/-- The exact bubble mean gives the Scharfetter–Gummel numerical viscosity
after multiplication by the square of the wind speed. -/
theorem intervalBubble_mean_eq_phiSG {h ε w : ℝ} (hh : 0 < h)
    (hε : 0 < ε) (hw : 0 < w) :
    intervalAverage h (intervalBubble h ε w) =
      (ε / w^2) * AdvectionDiffusion.phiSG (meshPecletNumber w h ε) := by
  rw [intervalBubble_integral hh hε hw, meshPecletNumber, AdvectionDiffusion.localPeclet,
    abs_of_pos hw, AdvectionDiffusion.phiSG]
  have ht : 2 * (w*h/(2*ε)) = w*h/ε := by ring
  rw [ht, AdvectionDiffusion.bernoulliFn_of_ne_zero (by positivity)]
  field_simp [hε.ne', hw.ne', (intervalBubble_exp_sub_one_pos hh hε hw).ne']

/-- The mean of the exact unit-load bubble, with $p=wh/(2\epsilon)$, is
$\frac{h}{2w}(\coth p-1/p)$. -/
theorem intervalBubble_mean {h ε w : ℝ} (hh : 0 < h) (hε : 0 < ε) (hw : 0 < w) :
    let p := meshPecletNumber w h ε
    intervalAverage h (intervalBubble h ε w) =
      h/(2*w) * (Real.cosh p / Real.sinh p - 1/p) := by
  have hp : 0 < meshPecletNumber w h ε :=
    AdvectionDiffusion.localPeclet_pos hw.ne' hh hε
  rw [intervalBubble_mean_eq_phiSG hh hε hw, AdvectionDiffusion.phiSG_eq hp.ne']
  dsimp only
  rw [meshPecletNumber, AdvectionDiffusion.localPeclet, abs_of_pos hw]
  field_simp [hε.ne', hw.ne', hh.ne']


/-- The optimal interval weight is strictly positive, as in Problem 6.4. -/
theorem intervalBubble_mean_pos {h ε w : ℝ} (hh : 0 < h)
    (hε : 0 < ε) (hw : 0 < w) :
    0 < intervalAverage h (intervalBubble h ε w) := by
  apply div_pos _ hh
  apply intervalIntegral.integral_pos hh
    (intervalBubble_contDiff h ε w 1).continuous.continuousOn
  · intro x hx
    rcases hx.2.eq_or_lt with hxe | hxl
    · rw [hxe, (intervalBubble_solves hh hε hw).2.1]
    · exact (intervalBubble_pos hε hw hx.1 hxl).le
  · refine ⟨h/2, ⟨by positivity, by linarith⟩, ?_⟩
    exact intervalBubble_pos hε hw (by positivity) (by linarith)

/-- Exact interval bubble elimination gives a strictly greater weight than
the smart parameter (6.44) at every finite positive Péclet number. -/
theorem streamlineDiffusionParameter_lt_intervalBubble_mean {h ε w : ℝ}
    (hh : 0 < h) (hε : 0 < ε) (hw : 0 < w) :
    streamlineDiffusionParameter w h ε < intervalAverage h (intervalBubble h ε w) := by
  let p := meshPecletNumber w h ε
  by_cases hp : 1 < p
  · rw [streamlineDiffusionParameter, ite_eq_left hp, abs_of_pos hw,
      intervalBubble_mean hh hε hw]
    change h / (2 * w) * (1 - 1 / p) <
      h / (2 * w) * (Real.cosh p / Real.sinh p - 1 / p)
    have hc : Real.sinh p < Real.cosh p := by
      rw [Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-p)]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact sub_lt_sub_right ((one_lt_div (Real.sinh_pos_iff.mpr (zero_lt_one.trans hp))).mpr hc) _
  · rw [streamlineDiffusionParameter, ite_eq_right hp]
    exact intervalBubble_mean_pos hh hε hw

/-- The piecewise-linear profile of Fig. 6.8, with transition point $c$. -/
noncomputable def intervalBubbleLinearProfile (h w c x : ℝ) : ℝ :=
  if x ≤ c then x/w else (c/w)/(h-c) * (h-x)

private theorem intervalBubbleLinearProfile_integral {h w c : ℝ}
    (hc : 0 < c) (hch : c < h) :
    (∫ x in (0 : ℝ)..h, intervalBubbleLinearProfile h w c x) = h*c/(2*w) := by
  have h₁ : (∫ x in (0 : ℝ)..c, intervalBubbleLinearProfile h w c x) =
      ∫ x in (0 : ℝ)..c, x/w := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hc.le] at hx
    simp [intervalBubbleLinearProfile, hx.2]
  have h₂ : (∫ x in c..h, intervalBubbleLinearProfile h w c x) =
      ∫ x in c..h, (c/w)/(h-c) * (h-x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hch.le] at hx
    rcases eq_or_lt_of_le hx.1 with he | he
    · subst x
      rw [intervalBubbleLinearProfile, ite_eq_left le_rfl]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hch.ne')).symm
    · simp [intervalBubbleLinearProfile, not_le_of_gt he]
  have hleft : IntervalIntegrable (intervalBubbleLinearProfile h w c) volume 0 c := by
    refine ((by fun_prop : Continuous (fun x : ℝ => x/w)).intervalIntegrable _ _).congr ?_
    intro x hx
    rw [uIoc_of_le hc.le] at hx
    have hxc : x ≤ c := hx.2
    simp [intervalBubbleLinearProfile, hxc]
  have hright : IntervalIntegrable (intervalBubbleLinearProfile h w c) volume c h := by
    refine ((by fun_prop : Continuous (fun x : ℝ => (c/w)/(h-c) * (h-x))).intervalIntegrable _ _).congr ?_
    intro x hx
    rw [uIoc_of_le hch.le] at hx
    have hxc : c < x := hx.1
    simp [intervalBubbleLinearProfile, not_le_of_gt hxc]
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright,
    h₁, h₂, intervalIntegral.integral_div, integral_id, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun _ : ℝ => h) (g := fun x : ℝ => x)
      (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  field_simp [sub_ne_zero.mpr hch.ne']
  ring

/-- Problem 6.6. The mean of the piecewise-linear approximate bubble is
(6.44) above the Péclet-one threshold. The reduced profile has mean $h/(2w)$. -/
theorem intervalBubble_piecewiseLinearMean {h ε w : ℝ}
    (hh : 0 < h) (hw : 0 < w) (hp : 1 < meshPecletNumber w h ε) :
    let c := h - h / meshPecletNumber w h ε
    intervalAverage h (intervalBubbleLinearProfile h w c) =
        streamlineDiffusionParameter w h ε ∧
      intervalAverage h (fun x => x/w) = h/(2*w) := by
  let p := meshPecletNumber w h ε
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hc : 0 < h - h/p := by
    rw [sub_pos, div_lt_iff₀ hp₀]
    simpa using mul_lt_mul_of_pos_left hp hh
  have hch : h - h/p < h := sub_lt_self _ (div_pos hh hp₀)
  dsimp only
  constructor
  · rw [intervalAverage, intervalBubbleLinearProfile_integral hc hch,
      streamlineDiffusionParameter, ite_eq_left hp, abs_of_pos hw]
    field_simp [hh.ne', hw.ne', hp₀.ne']
    ring
  · rw [intervalAverage, intervalIntegral.integral_div, integral_id]
    field_simp [hh.ne', hw.ne']
    ring


section WeakInterval

open EllipticInterval (constLinf coeFn_constLinf)

local notation "H" => SobolevInterval 1 0

/-- Constant coefficient advection–diffusion on the interval. -/
noncomputable def intervalConvectionDiffusionForm (h ε w : ℝ) : SesqForm ℝ (H h) :=
  EllipticInterval.form 0 h (constLinf 0 h ε) (constLinf 0 h w) 0

private noncomputable def intervalSmoothLift {h : ℝ} (hh : 0 < h) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) : H h :=
  EllipticInterval.ofContDiffMapIcc hh (ContDiffMapIcc.ofContDiff hh.le hu)

private theorem intervalSmoothLift_rep {h : ℝ} (hh : 0 < h) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) :
    EqOn (SobolevInterval.rep (intervalSmoothLift hh hu)) u (Icc 0 h) := by
  intro x hx
  rw [intervalSmoothLift, EllipticInterval.rep_ofContDiffMapIcc hh _ hx,
    ContDiffMapIcc.extend_of_mem _ hx, ContDiffMapIcc.coe_ofContDiff]

private theorem intervalSmooth_deriv_eqOn {h : ℝ} (hh : 0 < h) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) :
    EqOn (ContDiffMapIcc.ofContDiff hh.le hu).shift.extend (deriv u) (Icc 0 h) := by
  intro x hx
  rw [ContDiffMapIcc.extend_of_mem _ hx]
  change iteratedDeriv 1 u x = deriv u x
  rw [iteratedDeriv_one]

/-- The analytic bubble represented in $H^1(0,h)$. -/
noncomputable def intervalSobolevBubble (h ε w : ℝ) (hh : 0 < h) : H h :=
  intervalSmoothLift hh (intervalBubble_contDiff h ε w 2)

/-- The interval Sobolev bubble is represented by the corresponding polynomial function. -/
theorem intervalSobolevBubble_rep {h ε w : ℝ} (hh : 0 < h) :
    EqOn (SobolevInterval.rep (intervalSobolevBubble h ε w hh)) (intervalBubble h ε w)
      (Icc 0 h) :=
  intervalSmoothLift_rep hh (intervalBubble_contDiff h ε w 2)

/-- The interval Sobolev bubble has zero boundary trace. -/
theorem intervalSobolevBubble_mem_zero {h ε w : ℝ} (hh : 0 < h)
    (hε : 0 < ε) (hw : 0 < w) :
    intervalSobolevBubble h ε w hh ∈ SobolevIntervalZero 0 h := by
  obtain ⟨h₀, h₁, _⟩ := intervalBubble_solves hh hε hw
  exact SobolevIntervalZero.mem_of_rep_eq_zero hh _
    ((intervalSobolevBubble_rep hh (left_mem_Icc.mpr hh.le)).trans h₀)
    ((intervalSobolevBubble_rep hh (right_mem_Icc.mpr hh.le)).trans h₁)

private theorem intervalConvectionDiffusionForm_smooth_weak {h ε w f : ℝ} (hh : 0 < h)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hode : ∀ x : ℝ, -ε * deriv (deriv u) x + w * deriv u x = f)
    {v : H h} (hv : v ∈ SobolevIntervalZero 0 h) :
    intervalConvectionDiffusionForm h ε w (intervalSmoothLift hh hu) v =
      f * ∫ x in (0 : ℝ)..h, SobolevInterval.rep v x := by
  let U := ContDiffMapIcc.ofContDiff hh.le hu
  have hde : ∀ x ∈ Ioo 0 h, -deriv (fun t => ε * U.shift.extend t) x +
      w * U.shift.extend x + 0 * U.extend x = f := by
    intro x hx
    have hn : ∀ᶠ t in 𝓝 x, t ∈ Ioo 0 h := Ioo_mem_nhds hx.1 hx.2
    have he : U.shift.extend =ᶠ[𝓝 x] deriv u :=
      hn.mono fun t ht => intervalSmooth_deriv_eqOn hh hu (Ioo_subset_Icc_self ht)
    have hm : (fun t => ε * U.shift.extend t) =ᶠ[𝓝 x] (fun t => ε * deriv u t) :=
      he.mono fun t ht => congrArg (ε * ·) ht
    rw [hm.deriv_eq, deriv_const_mul_field, he.eq_of_nhds, zero_mul, add_zero]
    simpa [neg_mul] using hode x
  have hzero : (0 : Lp ℝ ⊤ (volume.restrict (Ioo 0 h))) =ᵐ[volume.restrict (Ioo 0 h)]
      (fun _ => 0 : ℝ → ℝ) :=
    Lp.coeFn_zero _ _ _
  change EllipticInterval.form 0 h (constLinf 0 h ε) (constLinf 0 h w) 0
    (EllipticInterval.ofContDiffMapIcc hh U) v = _
  rw [EllipticInterval.form_ofContDiffMapIcc_eq hh _ _ _ (coeFn_constLinf _ _ _)
    (coeFn_constLinf _ _ _) hzero contDiffOn_const continuousOn_const continuousOn_const U hde,
    SobolevIntervalZero.rep_left_eq_zero hh hv, SobolevIntervalZero.rep_right_eq_zero hh hv,
    zero_mul, zero_mul, sub_self, add_zero, integral_const_mul,
    intervalIntegral.integral_eq_setIntegral_Ioo hh.le]

/-- The exact unit-load bubble solves the local weak problem against every
homogeneous $H^1_0$ test. -/
theorem intervalSobolevBubble_weak {h ε w : ℝ} (hh : 0 < h) (hε : 0 < ε) (hw : 0 < w)
    {v : H h} (hv : v ∈ SobolevIntervalZero 0 h) :
    intervalConvectionDiffusionForm h ε w (intervalSobolevBubble h ε w hh) v =
      ∫ x in (0 : ℝ)..h, SobolevInterval.rep v x := by
  simpa [intervalSobolevBubble] using intervalConvectionDiffusionForm_smooth_weak hh
    (intervalBubble_contDiff h ε w 2) (intervalBubble_solves hh hε hw).2.2 hv

private theorem intervalConvectionDiffusionForm_zeroTrace_self {h ε w : ℝ} (hh : 0 < h)
    {v : H h} (hv : v ∈ SobolevIntervalZero 0 h) :
    intervalConvectionDiffusionForm h ε w v v = ε * SobolevInterval.seminorm 1 0 h v ^ 2 := by
  simpa [AdvectionDiffusion.stabilizedForm, AdvectionDiffusion.viscosity_zero,
    intervalConvectionDiffusionForm] using
    (AdvectionDiffusion.stabilizedForm_self hh (ε := ε) (β := w) (h := h) 0 hv)

private theorem intervalAffine_contDiff (l slope : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ => l + slope*t) := by fun_prop

/-- The affine nodal trial with left value $l$ and slope $s$. -/
noncomputable def intervalAffine (h l s : ℝ) (hh : 0 < h) : H h :=
  intervalSmoothLift hh (intervalAffine_contDiff l s)

/-- The interval affine Sobolev function is represented by its affine representative. -/
theorem intervalAffine_rep {h l s : ℝ} (hh : 0 < h) :
    EqOn (SobolevInterval.rep (intervalAffine h l s hh)) (fun t => l + s*t) (Icc 0 h) :=
  intervalSmoothLift_rep hh (intervalAffine_contDiff l s)

private theorem intervalAffine_weak {h ε w l s : ℝ} (hh : 0 < h)
    {v : H h} (hv : v ∈ SobolevIntervalZero 0 h) :
    intervalConvectionDiffusionForm h ε w (intervalAffine h l s hh) v =
      (w*s) * ∫ x in (0 : ℝ)..h, SobolevInterval.rep v x := by
  have hd : deriv (fun t : ℝ => l + s*t) = fun _ => s := by
    funext x
    simp
  apply intervalConvectionDiffusionForm_smooth_weak hh (intervalAffine_contDiff l s) ?_ hv
  intro x
  rw [hd, deriv_const, mul_zero, zero_add]

set_option maxHeartbeats 800000 in
/-- Local weak elimination in one dimension, (6.27)–(6.30). The correction
for a constant source on an affine trial is the exact unit-load bubble scaled
by the constant residual. Uniqueness is in the entire zero-trace Sobolev space. -/
theorem intervalResidualFreeBubble_eq_localSolution {h ε w : ℝ}
    (hh : 0 < h) (hε : 0 < ε) (hw : 0 < w) (f l s : ℝ) (b : H h) :
    (b ∈ SobolevIntervalZero 0 h ∧
      ∀ v ∈ SobolevIntervalZero 0 h,
        intervalConvectionDiffusionForm h ε w (intervalAffine h l s hh + b) v =
          f * ∫ x in (0 : ℝ)..h, SobolevInterval.rep v x) ↔
      b = (f - w*s) • intervalSobolevBubble h ε w hh := by
  let a := intervalConvectionDiffusionForm h ε w
  let d := (f - w*s) • intervalSobolevBubble h ε w hh
  have hdz : d ∈ SobolevIntervalZero 0 h :=
    Submodule.smul_mem _ _ (intervalSobolevBubble_mem_zero hh hε hw)
  have hd (v : H h) (hv : v ∈ SobolevIntervalZero 0 h) :
      a d v = (f - w*s) * ∫ x in (0 : ℝ)..h, SobolevInterval.rep v x := by
    simp only [d, map_smul, smul_apply, smul_eq_mul, a, intervalSobolevBubble_weak hh hε hw hv]
  constructor
  · rintro ⟨hb, hweak⟩
    have hxz : b - d ∈ SobolevIntervalZero 0 h := Submodule.sub_mem _ hb hdz
    have hv := hweak (b - d) hxz
    simp only [map_add, add_apply, intervalAffine_weak hh hxz] at hv
    have he : a (b - d) (b - d) = 0 := by
      rw [show a (b - d) = a b - a d from map_sub a b d, sub_apply, hd _ hxz]
      change intervalConvectionDiffusionForm h ε w b (b-d) - _ = _
      linarith
    have he' : ε * SobolevInterval.seminorm 1 0 h (b - d)^2 = 0 :=
      (intervalConvectionDiffusionForm_zeroTrace_self hh hxz).symm.trans he
    have hzero := sq_eq_zero_iff.mp ((mul_eq_zero.mp he').resolve_left hε.ne')
    exact sub_eq_zero.mp ((SobolevIntervalZero.seminorm_eq_zero_iff hh hxz).mp hzero)
  · intro hb
    change b = d at hb
    subst b
    refine ⟨hdz, fun v hv => ?_⟩
    rw [map_add, add_apply, intervalAffine_weak hh hv]
    change _ + a d v = _
    rw [hd v hv]
    ring


private theorem intervalConvectionDiffusionForm_smooth_apply {h ε w : ℝ}
    (hh : 0 < h) {u v : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    intervalConvectionDiffusionForm h ε w (intervalSmoothLift hh hu) (intervalSmoothLift hh hv) =
      ∫ x in (0 : ℝ)..h, ε * deriv u x * deriv v x + w * deriv u x * v x := by
  rw [intervalConvectionDiffusionForm, EllipticInterval.form_apply,
    intervalIntegral.integral_eq_setIntegral_Ioo hh.le]
  apply integral_congr_ae
  filter_upwards [coeFn_constLinf 0 h ε, coeFn_constLinf 0 h w,
    Lp.coeFn_zero ℝ ⊤ (volume.restrict (Ioo 0 h)),
    EllipticInterval.deriv_ofContDiffMapIcc_one hh (ContDiffMapIcc.ofContDiff hh.le hu),
    EllipticInterval.deriv_ofContDiffMapIcc_one hh (ContDiffMapIcc.ofContDiff hh.le hv),
    EllipticInterval.deriv_ofContDiffMapIcc_zero hh (ContDiffMapIcc.ofContDiff hh.le hv),
    ae_restrict_mem measurableSet_Ioo] with x h₁ h₂ h₃ h₄ h₅ h₆ hx
  simp only [intervalSmoothLift]
  rw [h₁, h₂, h₃, h₄, h₅, h₆]
  simp only [Pi.zero_apply, zero_mul, add_zero]
  rw [
    intervalSmooth_deriv_eqOn hh hu (Ioo_subset_Icc_self hx),
    intervalSmooth_deriv_eqOn hh hv (Ioo_subset_Icc_self hx),
    ContDiffMapIcc.extend_of_mem _ (Ioo_subset_Icc_self hx), ContDiffMapIcc.coe_ofContDiff]

private theorem intervalAffine_hasDerivAt (l s x : ℝ) :
    HasDerivAt (fun t : ℝ => l + s*t) s x := by
  simpa using (((hasDerivAt_id x).const_mul s).const_add l)

private theorem intervalBubble_affineTest {h ε w : ℝ} (hh : 0 < h)
    (hε : 0 < ε) (hw : 0 < w) (l s : ℝ) :
    intervalConvectionDiffusionForm h ε w (intervalSobolevBubble h ε w hh)
      (intervalAffine h l s hh) = -(w*s) * ∫ x in (0 : ℝ)..h, intervalBubble h ε w x := by
  let b := intervalBubble h ε w
  let v := fun x : ℝ => l+s*x
  have hbc : Continuous (deriv b) := by
    change Continuous (deriv (intervalBubble h ε w))
    rw [show deriv (intervalBubble h ε w) = _ from funext (intervalBubble_deriv h ε w)]
    fun_prop
  have hb (x : ℝ) : HasDerivAt b (deriv b x) x :=
    ((intervalBubble_hasDerivAt h ε w x).congr_deriv
      (intervalBubble_deriv h ε w x).symm)
  have hv (x : ℝ) : HasDerivAt v s x := intervalAffine_hasDerivAt l s x
  have hv' (x : ℝ) : deriv v x = s := (hv x).deriv
  have h₀ : b 0 = 0 := (intervalBubble_solves hh hε hw).1
  have h₁ : b h = 0 := (intervalBubble_solves hh hε hw).2.1
  have hD : (∫ x in (0 : ℝ)..h, deriv b x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hb x)
      (hbc.intervalIntegrable _ _), h₀, h₁, sub_self]
  have hBP : (∫ x in (0 : ℝ)..h, v x * deriv b x) =
      -(s * ∫ x in (0 : ℝ)..h, b x) := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hv x)
      (fun x _ => hb x) (continuous_const.intervalIntegrable _ _) (hbc.intervalIntegrable _ _),
      h₀, h₁, mul_zero, mul_zero, sub_self, zero_sub, intervalIntegral.integral_const_mul]
  rw [intervalSobolevBubble, intervalAffine, intervalConvectionDiffusionForm_smooth_apply]
  change (∫ x in (0 : ℝ)..h, ε * deriv b x * deriv v x + w * deriv b x * v x) = _
  simp only [hv']
  have he : (fun x => ε * deriv b x * s + w * deriv b x * v x) =
      fun x => (ε*s) * deriv b x + w * (v x * deriv b x) := by
    funext x
    ring
  have hL : Continuous (fun x => (ε*s) * deriv b x) := hbc.const_mul _
  have hR : Continuous (fun x => w * (v x * deriv b x)) :=
    (((intervalAffine_contDiff l s).continuous).mul hbc).const_mul _
  rw [he, intervalIntegral.integral_add (hL.intervalIntegrable _ _) (hR.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hD, hBP,
    mul_zero, zero_add]
  ring

/-- Local Schur elimination on an interval, (6.33)–(6.35). For a constant
source and affine trial and test functions, eliminating the full zero-trace
bubble space adds the streamline diffusion stiffness and the corresponding
source term with weight equal to the exact bubble mean. -/
theorem intervalStreamlineDiffusion_eq_bubbleElimination {h ε w : ℝ} (hh : 0 < h)
    (hε : 0 < ε) (hw : 0 < w) (f l s q t : ℝ) (b : H h)
    (hb : b ∈ SobolevIntervalZero 0 h)
    (he : ∀ v ∈ SobolevIntervalZero 0 h,
      intervalConvectionDiffusionForm h ε w (intervalAffine h l s hh + b) v =
        f * ∫ x in (0 : ℝ)..h, SobolevInterval.rep v x) :
    let δ := intervalAverage h (intervalBubble h ε w)
    intervalConvectionDiffusionForm h ε w (intervalAffine h l s hh + b)
        (intervalAffine h q t hh) =
      intervalConvectionDiffusionForm h ε w (intervalAffine h l s hh)
        (intervalAffine h q t hh) + δ * h * (w*s) * (w*t) - δ * h * f * (w*t) := by
  rw [(intervalResidualFreeBubble_eq_localSolution hh hε hw f l s b).mp ⟨hb, he⟩]
  dsimp only
  rw [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    intervalBubble_affineTest hh hε hw, intervalAverage]
  field_simp [hh.ne']
  ring

/-- The Sobolev bubble and its classical representative have the same cell
mean. This is the interval version of the parameter in (6.34). -/
theorem intervalSobolevBubble_mean {h ε w : ℝ} (hh : 0 < h) :
    intervalAverage h (SobolevInterval.rep (intervalSobolevBubble h ε w hh)) =
      intervalAverage h (intervalBubble h ε w) := by
  unfold intervalAverage
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hh.le]
  exact intervalSobolevBubble_rep hh

end WeakInterval


/-- The piecewise-linear interval bubble in Figure 6.8 obeys the diffusive cap
for the smart parameter. -/
theorem intervalBubble_piecewiseLinearMean_le {h ε w : ℝ}
    (hh : 0 < h) (hε : 0 < ε) (hw : 0 < w) (hp : 1 < meshPecletNumber w h ε) :
    let c := h - h / meshPecletNumber w h ε
    intervalAverage h (intervalBubbleLinearProfile h w c) ≤ h ^ 2 / (16 * ε) :=
  (intervalBubble_piecewiseLinearMean hh hw hp).1.trans_le
    (streamlineDiffusionParameter_le_sq_div w h ε hε)

end IntervalBubble


section IntervalStencil

open AdvectionDiffusion (meshWidth localPeclet centredSolution)
open EllipticInterval (constLinf)

/-- The one-dimensional streamline term is ordinary diffusion with weight
$\delta w^2$. This form is used on the continuous piecewise affine space. -/
noncomputable def intervalStreamlineDiffusionForm (h ε w δ : ℝ) :
    SesqForm ℝ (SobolevInterval 1 0 h) :=
  intervalConvectionDiffusionForm h (ε + δ*w^2) w

/-- Subtracting the streamline diffusion forms gives the stated bilinear form difference. -/
theorem intervalStreamlineDiffusionForm_sub (h ε w δ : ℝ)
    (u v : SobolevInterval 1 0 h) :
    intervalStreamlineDiffusionForm h ε w δ u v -
        intervalConvectionDiffusionForm h ε w u v =
      δ * w^2 * ⟪SobolevInterval.deriv u 1, SobolevInterval.deriv v 1⟫_ℝ := by
  simp only [intervalStreamlineDiffusionForm, intervalConvectionDiffusionForm,
    EllipticInterval.form_apply_inner, EllipticInterval.mulL_constLinf, real_inner_smul_left]
  ring

/-- Exact local condensation gives exponential fitting on the interval.
The coth-based weight is the viscosity of Scharfetter–Gummel. -/
theorem intervalBubble_effectiveViscosity {h ε w : ℝ} (hh : 0 < h)
    (hε : 0 < ε) (hw : 0 < w) :
    ε + intervalAverage h (intervalBubble h ε w) * w^2 =
      AdvectionDiffusion.viscosity ε w h AdvectionDiffusion.phiSG := by
  rw [intervalBubble_mean_eq_phiSG hh hε hw, AdvectionDiffusion.viscosity, meshPecletNumber]
  field_simp [hw.ne']

private theorem intervalSD_reflectedRecurrence {n : ℕ} {x : ℕ → ℝ}
    (hx : IsIntervalPartition 0 1 n x) (hn : 1 ≤ n)
    (huni : ∀ k < n, x (k + 1) - x k = meshWidth n)
    {ε δ : ℝ} (hD : 0 < ε + δ) {u : SobolevInterval 1 0 1}
    (hu : u ∈ FiniteElement.lagrangeSpace zero_lt_one n x 1)
    (h₀ : SobolevInterval.rep u 0 = 1) (h₁ : SobolevInterval.rep u 1 = 0)
    (hSD : ∀ v ∈ FiniteElement.lagrangeSpaceZero zero_lt_one n x 1,
      intervalStreamlineDiffusionForm 1 ε 1 δ u v = 0) :
    let p := localPeclet 1 (meshWidth n) (ε+δ)
    let c := fun j => 1 - SobolevInterval.rep u (x j)
    c 0 = 0 ∧ c n = 1 ∧
      ∀ j, j+2 ≤ n → (p-1)*c (j+2) + 2*c (j+1) - (p+1)*c j = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hh := AdvectionDiffusion.meshWidth_pos hn0
  let U (j : ℕ) := SobolevInterval.rep u (x j)
  have hexp : u = ∑ j ∈ Finset.range (n+1), U j • FiniteElement.hatFunction hx hn j :=
    FiniteElement.eq_of_rep_node_eq zero_lt_one hx hn hu
      (FiniteElement.sum_hatFunction_mem_lagrangeSpace zero_lt_one hx hn U)
      fun j hj => (FiniteElement.rep_sum_hatFunction zero_lt_one hx hn U hj).symm
  have hst := (FiniteElement.galerkin_iff_centredScheme zero_lt_one hx hn hh huni (ε+δ) 1 U).mp
    (fun v hv => by
      have hs := hSD v hv
      rw [intervalStreamlineDiffusionForm, intervalConvectionDiffusionForm, one_pow, mul_one,
        ← EllipticInterval.constLinf_zero, hexp] at hs
      exact hs)
  let C := fun j : ℕ => 1 - U j
  have hscheme : AdvectionDiffusion.viscosityScheme (ε+δ) 1 n 0 C := by
    apply (AdvectionDiffusion.viscosityScheme_iff_galerkinStencil hn0 C).mpr
    refine ⟨by simp [C,U,hx.first,h₀], by simp [C,U,hx.last,h₁], fun j hj => ?_⟩
    rw [AdvectionDiffusion.viscosity_zero]
    have hst' := hst (j+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hst'
    dsimp [C]
    linear_combination -hst'
  have hvol := (AdvectionDiffusion.viscosityScheme_iff_centredRecurrence (φ := 0)
    zero_lt_one hn0 hD.ne' (by rw [AdvectionDiffusion.viscosity_zero]; exact hD.ne') C).mp hscheme
  simpa only [AdvectionDiffusion.stabilizedPeclet, Pi.zero_apply, add_zero, div_one] using hvol

set_option maxHeartbeats 800000 in
/-- Problems 6.3 and 6.7. The actual uniform $P_1$ Galerkin equations have
the centered recurrence at viscosity $\epsilon+\delta$ for unit wind.
They give the reflected geometric solution away from effective Péclet one.
At Péclet one, every interior value equals its inflow value. -/
theorem intervalGalerkin_streamlineDiffusion_solution {n : ℕ} {x : ℕ → ℝ}
    (hx : IsIntervalPartition 0 1 n x) (hn : 1 ≤ n)
    (huni : ∀ k < n, x (k + 1) - x k = meshWidth n)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) {u : SobolevInterval 1 0 1}
    (hu : u ∈ FiniteElement.lagrangeSpace zero_lt_one n x 1)
    (h₀ : SobolevInterval.rep u 0 = 1) (h₁ : SobolevInterval.rep u 1 = 0)
    (hSD : ∀ v ∈ FiniteElement.lagrangeSpaceZero zero_lt_one n x 1,
      intervalStreamlineDiffusionForm 1 ε 1 δ u v = 0) :
    let p := localPeclet 1 (meshWidth n) (ε+δ)
    (p ≠ 1 → ∀ i ≤ n, SobolevInterval.rep u (x i) = 1 - centredSolution n p i) ∧
      (p = 1 → ∀ i < n, SobolevInterval.rep u (x i) = 1) := by
  let p := localPeclet 1 (meshWidth n) (ε+δ)
  have hD : 0 < ε+δ := by linarith
  have hn0 : n ≠ 0 := by omega
  have hp : 0 < p := AdvectionDiffusion.localPeclet_pos one_ne_zero
    (AdvectionDiffusion.meshWidth_pos hn0) hD
  obtain ⟨hc₀,hcn,hrec⟩ := intervalSD_reflectedRecurrence hx hn huni hD hu h₀ h₁ hSD
  dsimp only at hc₀ hcn hrec
  change (p ≠ 1 → _) ∧ (p = 1 → _)
  constructor
  · intro hp₁ i hi
    have he := AdvectionDiffusion.centredSolution_unique (u := fun j => 1 - SobolevInterval.rep u (x j))
      hp hp₁ hn0 hc₀ hcn hrec hi
    linarith
  · intro hp₁
    change p = 1 at hp₁
    change ∀ j, j+2 ≤ n → (p-1)*(1-SobolevInterval.rep u (x (j+2))) +
      2*(1-SobolevInterval.rep u (x (j+1))) - (p+1)*(1-SobolevInterval.rep u (x j)) = 0 at hrec
    rw [hp₁] at hrec
    intro i
    induction i with
    | zero => intro hi; linarith
    | succ i ih =>
      intro hi
      have hp := ih (by omega)
      have hr := hrec i (by omega)
      linarith

/-- For the sharp clipped weight in (6.44), effective Péclet is below one
in the subcritical regime and equals one from the threshold onward. -/
theorem intervalSmartStreamlineDiffusion_peclet {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    localPeclet 1 h (ε + streamlineDiffusionParameter 1 h ε) =
      min (localPeclet 1 h ε) 1 := by
  have he := streamlineDiffusionParameter_effectiveViscosity 1 h ε hε
  simp only [one_pow, mul_one, abs_one, one_mul] at he
  rw [he]
  unfold localPeclet
  simp only [abs_one, one_mul]
  by_cases hp : h/2 ≤ ε
  · rw [max_eq_left hp, min_eq_left]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · have hp' : ε ≤ h/2 := (lt_of_not_ge hp).le
    have H : 1 ≤ h / (2*ε) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [max_eq_right hp', min_eq_right H]
    field_simp [hh.ne']

/-- With the clipped parameter of Problem 6.7, supercritical data have
the inflow value at every node before outflow. -/
theorem intervalSmartStreamlineDiffusion_inflow_nodes {n : ℕ} {x : ℕ → ℝ}
    (hx : IsIntervalPartition 0 1 n x) (hn : 1 ≤ n)
    (huni : ∀ k < n, x (k+1) - x k = meshWidth n)
    {ε : ℝ} (hε : 0 < ε) (hp : 1 ≤ localPeclet 1 (meshWidth n) ε)
    {u : SobolevInterval 1 0 1} (hu : u ∈ FiniteElement.lagrangeSpace zero_lt_one n x 1)
    (h₀ : SobolevInterval.rep u 0 = 1) (h₁ : SobolevInterval.rep u 1 = 0)
    (hSD : ∀ v ∈ FiniteElement.lagrangeSpaceZero zero_lt_one n x 1,
      intervalStreamlineDiffusionForm 1 ε 1 (streamlineDiffusionParameter 1 (meshWidth n) ε) u v = 0) :
    ∀ i < n, SobolevInterval.rep u (x i) = 1 := by
  have hh := AdvectionDiffusion.meshWidth_pos (show n ≠ 0 by omega)
  have hδ := streamlineDiffusionParameter_nonneg 1 (meshWidth n) ε hh.le
  apply (intervalGalerkin_streamlineDiffusion_solution hx hn huni hε hδ hu h₀ h₁ hSD).2
  rw [intervalSmartStreamlineDiffusion_peclet hh hε, min_eq_right hp]

/-- The unstabilized stencil of Problem 6.3 has alternating nonzero
increments when the mesh Péclet number exceeds one. -/
theorem intervalGalerkin_oscillates {n : ℕ} {x : ℕ → ℝ}
    (hx : IsIntervalPartition 0 1 n x) (hn : 1 ≤ n)
    (huni : ∀ k < n, x (k+1) - x k = meshWidth n)
    {ε : ℝ} (hε : 0 < ε) (hp : 1 < localPeclet 1 (meshWidth n) ε)
    {u : SobolevInterval 1 0 1} (hu : u ∈ FiniteElement.lagrangeSpace zero_lt_one n x 1)
    (h₀ : SobolevInterval.rep u 0 = 1) (h₁ : SobolevInterval.rep u 1 = 0)
    (hG : ∀ v ∈ FiniteElement.lagrangeSpaceZero zero_lt_one n x 1,
      intervalConvectionDiffusionForm 1 ε 1 u v = 0) (i : ℕ) (hi : i+1 ≤ n) :
    let U := fun j => SobolevInterval.rep u (x j)
    0 < (-1 : ℝ)^i * (U (i+1) - U i) * (U 1 - U 0) := by
  let p := localPeclet 1 (meshWidth n) ε
  have hSD : ∀ v ∈ FiniteElement.lagrangeSpaceZero zero_lt_one n x 1,
      intervalStreamlineDiffusionForm 1 ε 1 0 u v = 0 := by
    simpa [intervalStreamlineDiffusionForm] using hG
  have hnodal : ∀ j ≤ n, SobolevInterval.rep u (x j) = 1 - centredSolution n p j := by
    have h := (intervalGalerkin_streamlineDiffusion_solution hx hn huni hε (le_refl 0)
      hu h₀ h₁ hSD).1
    exact (by simpa only [add_zero] using h : (p ≠ 1 → _)) (ne_of_gt hp)
  dsimp only
  rw [hnodal (i+1) hi, hnodal i (by omega), hnodal 1 hn, hnodal 0 (by omega)]
  convert AdvectionDiffusion.centredSolution_oscillates hp (show n ≠ 0 by omega) i using 1
  ring

set_option maxHeartbeats 800000 in
/-- With the exact bubble weight, the assembled uniform interval stencil is
exponentially fitted. For unit wind and endpoint values $(1,0)$ its nodal
values agree with the exact homogeneous solution. -/
theorem intervalGalerkin_exactBubble_nodal {n : ℕ} {x : ℕ → ℝ}
    (hx : IsIntervalPartition 0 1 n x) (hn : 1 ≤ n)
    (huni : ∀ k < n, x (k+1) - x k = meshWidth n)
    {ε : ℝ} (hε : 0 < ε) {u : SobolevInterval 1 0 1}
    (hu : u ∈ FiniteElement.lagrangeSpace zero_lt_one n x 1)
    (h₀ : SobolevInterval.rep u 0 = 1) (h₁ : SobolevInterval.rep u 1 = 0)
    (hSD : ∀ v ∈ FiniteElement.lagrangeSpaceZero zero_lt_one n x 1,
      intervalStreamlineDiffusionForm 1 ε 1
        (intervalAverage (meshWidth n) (intervalBubble (meshWidth n) ε 1)) u v = 0)
    {i : ℕ} (hi : i ≤ n) :
    SobolevInterval.rep u (x i) = 1 - AdvectionDiffusion.exactSolution ε 1 (x i) := by
  have hn₀ : n ≠ 0 := by omega
  have hh := AdvectionDiffusion.meshWidth_pos hn₀
  let δ := intervalAverage (meshWidth n) (intervalBubble (meshWidth n) ε 1)
  have hδ : 0 < δ := intervalBubble_mean_pos hh hε zero_lt_one
  have hD : 0 < ε+δ := add_pos hε hδ
  have he : ε+δ = AdvectionDiffusion.viscosity ε 1 (meshWidth n) AdvectionDiffusion.phiSG := by
    simpa only [one_pow, mul_one] using intervalBubble_effectiveViscosity hh hε zero_lt_one
  have hp : localPeclet 1 (meshWidth n) (ε+δ) =
      AdvectionDiffusion.stabilizedPeclet AdvectionDiffusion.phiSG
        (localPeclet 1 (meshWidth n) ε) := by
    rw [he, AdvectionDiffusion.localPeclet_viscosity hε.ne']
  let C := fun j : ℕ => 1 - SobolevInterval.rep u (x j)
  have hc := intervalSD_reflectedRecurrence hx hn huni hD hu h₀ h₁ hSD
  dsimp only at hc
  have hscheme : AdvectionDiffusion.viscosityScheme ε 1 n AdvectionDiffusion.phiSG C := by
    apply (AdvectionDiffusion.viscosityScheme_iff_centredRecurrence zero_lt_one hn₀ hε.ne'
      (by rw [← he]; exact hD.ne') C).mpr
    rw [← hp]
    exact hc
  have heq := AdvectionDiffusion.sg_nodal_exact hε zero_lt_one hn₀ hscheme hi
  have hnode : x i = (i : ℝ)*meshWidth n := by
    simpa only [zero_add] using hx.node_eq_of_uniform huni hi
  rw [← hnode] at heq
  change 1 - SobolevInterval.rep u (x i) = _ at heq
  linarith


/-- On the uniform interval mesh, the stabilized homogeneous weak equations
on P₁ functions are equivalent to the centered recurrence with effective
diffusivity $\epsilon+\delta$. -/
theorem intervalGalerkin_streamlineDiffusion_iff_stencil {n : ℕ} {x : ℕ → ℝ}
    (hx : IsIntervalPartition 0 1 n x) (hn : 1 ≤ n)
    (huni : ∀ k < n, x (k + 1) - x k = meshWidth n)
    {ε δ : ℝ} {u : SobolevInterval 1 0 1}
    (hu : u ∈ FiniteElement.lagrangeSpace zero_lt_one n x 1) :
    (∀ v ∈ FiniteElement.lagrangeSpaceZero zero_lt_one n x 1,
      intervalStreamlineDiffusionForm 1 ε 1 δ u v = 0) ↔
      let U := fun i => SobolevInterval.rep u (x i)
      ∀ i, 1 ≤ i → i < n →
        (ε + δ) / meshWidth n * (-U (i - 1) + 2 * U i - U (i + 1)) +
          (1 : ℝ) / 2 * (U (i + 1) - U (i - 1)) = 0 := by
  have hh := AdvectionDiffusion.meshWidth_pos (show n ≠ 0 by omega)
  let U (j : ℕ) := SobolevInterval.rep u (x j)
  have hexp : u = ∑ j ∈ Finset.range (n+1), U j • FiniteElement.hatFunction hx hn j :=
    FiniteElement.eq_of_rep_node_eq zero_lt_one hx hn hu
      (FiniteElement.sum_hatFunction_mem_lagrangeSpace zero_lt_one hx hn U)
      fun j hj => (FiniteElement.rep_sum_hatFunction zero_lt_one hx hn U hj).symm
  conv_lhs => rw [intervalStreamlineDiffusionForm, intervalConvectionDiffusionForm, one_pow,
    mul_one, ← EllipticInterval.constLinf_zero, hexp]
  exact FiniteElement.galerkin_iff_centredScheme zero_lt_one hx hn hh huni (ε + δ) 1 U

end IntervalStencil


section BubbleLimits

open Filter Set
open scoped Topology

private theorem intervalBubble_renormalized_den_pos {h ε w : ℝ}
    (hh : 0 < h) (hε : 0 < ε) (hw : 0 < w) :
    0 < 1 - Real.exp (-(w*h) / ε) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hw hh)) hε))

private theorem intervalBubble_exp_shift (h ε w x : ℝ) :
    Real.exp (w*(x-h)/ε) = Real.exp (w*x/ε) / Real.exp (w*h/ε) := by
  rw [show w*(x-h)/ε = w*x/ε - w*h/ε by ring, Real.exp_sub]

private theorem intervalBubble_exp_ratio {h ε w : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hw : 0 < w) (x : ℝ) :
    (Real.exp (w*x/ε) - 1) / (Real.exp (w*h/ε) - 1) =
      (Real.exp (w*(x-h)/ε) - Real.exp (-(w*h)/ε)) / (1 - Real.exp (-(w*h)/ε)) := by
  rw [intervalBubble_exp_shift, neg_div, Real.exp_neg]
  have hE := (intervalBubble_exp_sub_one_pos hh hε hw).ne'
  have hD := (intervalBubble_renormalized_den_pos hh hε hw).ne'
  rw [neg_div, Real.exp_neg] at hD
  rw [div_eq_div_iff hE hD]
  field_simp

/-- The exponential bubble is the forced layer profile of §6.1. This
version of the identity uses the normalization relative to the outflow. -/
theorem intervalBubble_eq_forcedIntervalLayer {h ε w : ℝ} (hh : 0 < h)
    (hε : 0 < ε) (hw : 0 < w) (x : ℝ) :
    intervalBubble h ε w x = forcedIntervalLayer ε w h x := by
  rw [intervalBubble, intervalBubble_exp_ratio hh hε hw, forcedIntervalLayer, outflowLayerProfile,
    show w/ε*(x-h) = w*(x-h)/ε by ring,
    show w/ε*(0-h) = -(w*h)/ε by ring]
  let A := Real.exp (w*(x-h)/ε)
  let B := Real.exp (-(w*h)/ε)
  change x/w - h/w * ((A-B)/(1-B)) = (x + h*((1-A)/(1-B)-1))/w
  have hd : 1-B ≠ 0 := (intervalBubble_renormalized_den_pos hh hε hw).ne'
  rw [div_sub_one hd]
  ring

private theorem intervalBubble_tendsto_exp_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun ε : ℝ => Real.exp (c/ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simp only [div_eq_mul_inv]
  exact Real.tendsto_exp_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hc)

/-- At every fixed point below the outflow, the bubble approaches the
reduced affine solution as diffusion tends to zero from above. -/
theorem intervalBubble_tendsto {h w x : ℝ} (hh : 0 < h) (hw : 0 < w) (hx : x < h) :
    Tendsto (fun ε => intervalBubble h ε w x) (𝓝[>] (0 : ℝ)) (𝓝 (x / w)) := by
  apply (forcedIntervalLayer_tendsto hw hh hx).congr'
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  exact hpos.mono fun ε hε => (intervalBubble_eq_forcedIntervalLayer hh hε hw x).symm

/-- The interior limit in Problem 6.1 is uniform on every closed interval
from inflow up to a fixed point strictly below outflow. -/
theorem intervalBubble_uniformInterior {h w ℓ : ℝ} (hh : 0 < h) (hw : 0 < w) (hℓ : ℓ < h) :
    TendstoUniformlyOn (fun ε x => intervalBubble h ε w x) (fun x => x/w)
      (𝓝[>] (0 : ℝ)) (Icc 0 ℓ) := by
  have hL := intervalBubble_tendsto_exp_neg (mul_neg_of_pos_of_neg hw (sub_neg.mpr hℓ))
  have hH := intervalBubble_tendsto_exp_neg (neg_neg_of_pos (mul_pos hw hh))
  have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
  have hbound : Tendsto (fun ε => h/w * (Real.exp (w*(ℓ-h)/ε) /
      (1 - Real.exp (-(w*h)/ε)))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [sub_zero, zero_div, mul_zero, Pi.div_def] using
      ((hL.div (hconst.sub hH) (by norm_num : (1 : ℝ)-0 ≠ 0)).const_mul (h/w))
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  filter_upwards [hbound.eventually_lt_const hη, hpos] with ε hηε hε
  intro x hx
  have hx₀ : 0 ≤ x := hx.1
  have hN : 0 ≤ Real.exp (w*x/ε) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr
      (div_nonneg (mul_nonneg hw.le hx₀) hε.le))
  have hDen := intervalBubble_exp_sub_one_pos hh hε hw
  have hnorm := intervalBubble_renormalized_den_pos hh hε hw
  rw [Real.dist_eq, intervalBubble, sub_sub_cancel,
    abs_of_nonneg (mul_nonneg (div_nonneg hh.le hw.le) (div_nonneg hN hDen.le)),
    intervalBubble_exp_ratio hh hε hw]
  apply lt_of_le_of_lt _ hηε
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hh.le hw.le)
  apply div_le_div_of_nonneg_right _ hnorm.le
  have he : Real.exp (w*(x-h)/ε) ≤ Real.exp (w*(ℓ-h)/ε) := by
    exact Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 _) hw.le)
        hε.le)
  linarith [Real.exp_pos (-(w*h)/ε)]

private theorem intervalBubble_outflow_deriv_le {h ε w : ℝ} (hh : 0 < h)
    (hε : 0 < ε) (hw : 0 < w) :
    deriv (intervalBubble h ε w) h ≤ 1/w - h/ε := by
  rw [intervalBubble_deriv, show (h/w)*(w/ε) = h/ε by field_simp [hw.ne', hε.ne'],
    mul_div_assoc]
  apply sub_le_sub_left
  calc
    h/ε = (h/ε) * 1 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [le_div_iff₀ (intervalBubble_exp_sub_one_pos hh hε hw)]
      linarith

/-- In Problem 6.1 the derivative diverges at the downstream endpoint
$x=L$. The printed evaluation at $x=1$ assumes the unit interval. -/
theorem intervalBubble_outflow_deriv_tendsto {h w : ℝ} (hh : 0 < h) (hw : 0 < w) :
    Tendsto (fun ε => deriv (intervalBubble h ε w) h) (𝓝[>] (0 : ℝ)) atBot := by
  have hT : Tendsto (fun ε : ℝ => h/ε) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hh
  refine tendsto_atBot.2 fun q => ?_
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  filter_upwards [tendsto_atTop.1 hT (1/w - q), hpos] with ε hq hε
  exact (intervalBubble_outflow_deriv_le hh hε hw).trans (by linarith)


/-- At interior points the bubble derivative converges to the reduced slope.
In particular the derivative at the printed point $x=1$ stays finite if $L>1$. -/
theorem intervalBubble_interior_deriv_tendsto {h w x : ℝ} (hh : 0 < h) (hw : 0 < w)
    (hx : x < h) :
    Tendsto (fun ε => deriv (intervalBubble h ε w) x) (𝓝[>] (0 : ℝ)) (𝓝 (1/w)) := by
  let c := w*(h-x)
  have hc : 0 < c := mul_pos hw (sub_pos.mpr hx)
  have ht : Tendsto (fun ε : ℝ => c/ε) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  have hf : Tendsto (fun y : ℝ => y * Real.exp (-y)) atTop (𝓝 0) := by
    simpa only [pow_one] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
  have hden := intervalBubble_tendsto_exp_neg (neg_lt_zero.mpr (mul_pos hw hh))
  have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
  have hu : Tendsto (fun ε : ℝ => (1/w) -
      (h/c) * ((c/ε) * Real.exp (-(c/ε)) / (1-Real.exp (-(w*h)/ε))))
        (𝓝[>] (0 : ℝ)) (𝓝 (1/w)) := by
    have h := ((hf.comp ht).div (hconst.sub hden) (by norm_num : (1 : ℝ)-0 ≠ 0)).const_mul (h/c)
    simpa only [Function.comp_apply, sub_zero, zero_div, mul_zero, Pi.div_def] using
      (tendsto_const_nhds (x := 1/w)).sub h
  apply hu.congr'
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  filter_upwards [hpos] with ε hε
  have hratio : Real.exp (w*x/ε) / (Real.exp (w*h/ε)-1) =
      Real.exp (w*(x-h)/ε) / (1-Real.exp (-(w*h)/ε)) := by
    rw [intervalBubble_exp_shift, neg_div, Real.exp_neg]
    have hD := (intervalBubble_renormalized_den_pos hh hε hw).ne'
    rw [neg_div, Real.exp_neg] at hD
    rw [div_eq_div_iff (intervalBubble_exp_sub_one_pos hh hε hw).ne' hD]
    field_simp
  have hε' : 0 < ε := hε
  rw [intervalBubble_deriv, show (h/w)*(w/ε) = h/ε by field_simp [hw.ne', hε'.ne'],
    mul_div_assoc (h/ε) (Real.exp (w*x/ε)) (Real.exp (w*h/ε)-1), hratio,
    show w*(x-h)/ε = -(c/ε) by dsimp [c]; ring]
  rw [← show h/c*(c/ε) = h/ε by field_simp [hc.ne']]
  ring

end BubbleLimits

end ElmanSilvesterWathen.Chapter06
