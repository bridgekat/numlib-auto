/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section04
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section04
import Numlib.Variational.AdvectionDiffusion

/-!
# The streamline diffusion discretization

Section 6.3 of [elman2014finite] adds an elementwise strong residual pairing to the
conforming Galerkin equations. The cellwise Laplacians come from compatible $H^2$
restrictions. The low-order stability result and the higher-order absorption estimate
apply to the affine discrete problem on its homogeneous test space.

## Deviations from the source

* **Equations (6.38)–(6.41)** (reading). The Neumann data are kept in the Galerkin load
  with the factor $\epsilon$ from (6.11). Only the extra streamline test is broken.
* **Equations (6.29)–(6.35)** (reading). Constant source and wind give a constant
  residual for affine shapes. A rectangular $Q_1$ directional derivative can vary,
  as shown by the counterexample to Remark 6.10.

## Not formalized

* The mesh-dependent inverse and estimator constants require separate geometric
  estimates. The higher-order stability result takes a local inverse bound as input.
* The global construction, positivity, and elimination of residual-free bubbles remain open.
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

/-- The conforming Galerkin problem (6.21) of [elman2014finite] on the affine space
obtained by adding a prescribed lift to the homogeneous discrete test space. -/
def IsConvectionDiffusionGalerkin (a : SesqForm ℝ V) (ℓ : V →L[ℝ] ℝ)
    (S : Submodule ℝ V) (lift u : V) : Prop :=
  u - lift ∈ S ∧ ∀ v ∈ S, a u v = ℓ v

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

theorem streamlineDiffusionEnergy_ge_grad (M : Mesh) (ε : ℝ)
    (w : Lp (FlowSpace n) ⊤ μ[Ω]) (δ : E → ℝ) (hδ : ∀ e, 0 ≤ δ e) (v : H[Ω]) :
    ε * gradNorm v ^ 2 ≤ streamlineDiffusionEnergy M ε w δ v :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => mul_nonneg (hδ e) (sq_nonneg _))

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

/-- The mesh Péclet number (6.24) includes the factor of two in the denominator. -/
noncomputable def meshPecletNumber (W h ε : ℝ) : ℝ := AdvectionDiffusion.localPeclet W h ε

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

/-- The local Péclet number from the centroid wind and the streamline length. -/
noncomputable def elementPecletNumber {n : ℕ} (w : FlowSpace n) (h ε : ℝ) : ℝ :=
  meshPecletNumber ‖w‖ h ε

/-- The parameter in (6.44), expressed using the speed (or signed interval wind). -/
noncomputable def streamlineDiffusionParameter (s h ε : ℝ) : ℝ :=
  if 1 < meshPecletNumber s h ε then
    (h / (2 * |s|)) * (1 - 1 / meshPecletNumber s h ε)
  else 0

theorem streamlineDiffusionParameter_zero_wind (h ε : ℝ) :
    streamlineDiffusionParameter 0 h ε = 0 := by
  simp [streamlineDiffusionParameter, meshPecletNumber, AdvectionDiffusion.localPeclet]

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

/-- The cell weight from (6.34) is the average of the unit-load bubble.
The same functional applies to an approximate bubble. -/
noncomputable def residualFreeBubbleParameter {n : ℕ} {T : Opens (FlowSpace n)}
    (d : H[T]) : ℝ := elementResidualMean (T := T) (weakDeriv d 0)

section TriangleQuadrature

open MvPolynomial EuclideanSpace

local notation "P" => MvPolynomial (Fin 2) ℝ

/-- Reference polynomial for the directional derivative on an affine triangle
with constant physical wind. The matrix transforms reference gradients. -/
noncomputable def triangleStreamlinePolynomial (M : Matrix (Fin 2) (Fin 2) ℝ)
    (w : FlowSpace 2) (p : P) : P :=
  ∑ i, C (w i) * Chapter01.triangleGradientPolynomial M p i

theorem eval_triangleStreamlinePolynomial (M : Matrix (Fin 2) (Fin 2) ℝ)
    (w : FlowSpace 2) (p : P) (x : FlowSpace 2) :
    eval (WithLp.ofLp x) (triangleStreamlinePolynomial M w p) =
      ⟪w, M.toEuclideanLin (gradient (evalBasis (basisFun (Fin 2) ℝ).toBasis p) x)⟫_ℝ := by
  rw [EuclideanSpace.real_inner_eq_sum, triangleStreamlinePolynomial, map_sum]
  simp only [map_mul, eval_C, Chapter01.eval_triangleGradientPolynomial, mul_comm]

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

end ElmanSilvesterWathen.Chapter06
