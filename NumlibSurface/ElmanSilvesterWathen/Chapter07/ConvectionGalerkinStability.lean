/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Variational.CompactGalerkinStability
import NumlibSurface.ElmanSilvesterWathen.Chapter07.ConvectionMultigridGeometry

/-! # Coarse Galerkin solvability for the convection–diffusion splitting -/

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter06 ContinuousLinearMap Filter MeasureTheory SobolevMultiIndex
open TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

noncomputable section

variable {d : ℕ} (Ω : Opens (FlowSpace d))

local notation "V" => FlowSpace d
local notation "H" => SobolevEuclidean d 1 2 Ω
local notation "μ" => volume.restrict (Ω : Set V)
local notation "I₂" =>
  fnL ℝ (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin d) ℝ)) 1 2 Ω volume
local notation "W" => Lp V ⊤ μ

private def volumeMassForm : SesqForm ℝ H :=
  SesqForm.ofOperator ((adjoint I₂) ∘L I₂)

private theorem volumeMassForm_apply (u v : H) :
    volumeMassForm Ω u v = ⟪I₂ u, I₂ v⟫_ℝ := by
  rw [volumeMassForm, SesqForm.ofOperator_apply]
  exact adjoint_inner_left I₂ v (I₂ u)

/-- The reaction–diffusion reference form in the variational multigrid analysis. -/
def convectionDiffusionReferenceForm (ε : ℝ) : SesqForm ℝ H :=
  ε • Elliptic.dirichletForm Ω + volumeMassForm Ω

/-- The lower-order perturbation in the variational multigrid analysis. -/
def convectionDiffusionLowerOrderForm (w : W) : SesqForm ℝ H :=
  convectionForm Ω w - volumeMassForm Ω

/-- The reference and lower-order forms sum to the actual weak operator. -/
theorem convectionDiffusionReferenceForm_add_lowerOrder (ε : ℝ) (w : W) :
    convectionDiffusionReferenceForm Ω ε + convectionDiffusionLowerOrderForm Ω w =
      convectionDiffusionForm Ω ε w := by
  ext u v
  rw [convectionDiffusionForm_apply]
  simp only [convectionDiffusionReferenceForm, convectionDiffusionLowerOrderForm,
    add_apply, smul_apply, smul_eq_mul, sub_apply]
  ring

/-- The reference form is coercive in the full physical $H^1$ norm. -/
theorem convectionDiffusionReferenceForm_coercive (ε : ℝ) :
    (convectionDiffusionReferenceForm Ω ε).IsCoerciveWith (min ε 1) := by
  intro u
  rw [convectionDiffusionReferenceForm]
  change min ε 1 * ‖u‖ ^ 2 ≤
    ε * Elliptic.dirichletForm Ω u u + volumeMassForm Ω u u
  rw [volumeMassForm_apply, real_inner_self_eq_norm_sq,
    Elliptic.dirichletForm_self_eq_gradNorm_sq, definition_1_4]
  rw [mul_add, add_comm]
  have hm : min ε 1 * ‖I₂ u‖ ^ 2 ≤ ‖I₂ u‖ ^ 2 := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (min_le_right ε 1) (sq_nonneg ‖I₂ u‖)
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) hm

set_option maxHeartbeats 1300000 in
-- Identify the adjoint factor under the two continuous linear compositions.
/-- Compactness of the scalar $H^1$ embedding makes the whole lower-order
form compact, for any bounded physical wind. The convection part factors
through the adjoint of the embedding. -/
theorem convectionDiffusionLowerOrderForm_isCompactOperator
    (hI : IsCompactOperator I₂) (w : W) :
    IsCompactOperator (convectionDiffusionLowerOrderForm Ω w) := by
  let R : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  have hMass : IsCompactOperator (volumeMassForm Ω) := by
    change IsCompactOperator (R ∘L ((adjoint I₂) ∘L I₂))
    exact (hI.clm_comp (adjoint I₂)).clm_comp R
  have hConv : IsCompactOperator (convectionForm Ω w) := by
    have he : convectionForm Ω w =
        R ∘L ((adjoint I₂) ∘L windDerivative Ω w) := by
      ext u v
      rw [convectionForm_apply_inner]
      exact (adjoint_inner_left _ _ _).symm
    rw [he]
    exact (hI.adjoint.comp_clm (windDerivative Ω w)).clm_comp R
  exact hConv.sub hMass

set_option maxHeartbeats 1400000 in
-- Restrict both arguments of the compact operator to the physical test space.
private theorem lowerOrderForm_restrict_isCompact (hI : IsCompactOperator I₂)
    (w : W) (X : Submodule ℝ H) :
    IsCompactOperator ((convectionDiffusionLowerOrderForm Ω w).restrict X) := by
  let restrictTest : (H →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ X H ℝ).flip X.subtypeL
  change IsCompactOperator
    (restrictTest ∘L (convectionDiffusionLowerOrderForm Ω w) ∘L X.subtypeL)
  exact ((convectionDiffusionLowerOrderForm_isCompactOperator Ω hI w).comp_clm
    X.subtypeL).clm_comp restrictTest

set_option maxHeartbeats 2500000 in
-- Restrict the continuous compact perturbation and coercive reference to the physical test space.
/-- **Section 7.3.4** of [elman2014finite]. For a closed physical $H^1$ test
space with compact embedding into $L^2$, sufficiently fine conforming
Galerkin spaces inherit an inf-sup bound from uniqueness of the continuous
problem. The argument admits arbitrary bounded physical wind and uses
density in the energy space. -/
theorem convectionDiffusion_galerkin_infSup_of_compactEmbedding
    (hI : IsCompactOperator I₂) {ε : ℝ} (hε : 0 < ε) (w : W)
    (X : Submodule ℝ H) [CompleteSpace X]
    (hker : ∀ u : X, (∀ v : X, convectionDiffusionForm Ω ε w u v = 0) → u = 0)
    (K : ℕ → Submodule ℝ X) [∀ j, CompleteSpace (K j)]
    (hK : ∀ (u : X) (δ : ℝ), 0 < δ → ∀ᶠ j in atTop, ∃ v ∈ K j, ‖u - v‖ < δ) :
    let F : SesqForm ℝ X := (convectionDiffusionForm Ω ε w).restrict X
    ∃ β > 0, ∀ᶠ j in atTop, ∀ u : K j, β * ‖u‖ ≤ ‖(F.restrict (K j)) u‖ := by
  intro F
  let a₀ := convectionDiffusionReferenceForm Ω ε
  let b₀ := convectionDiffusionLowerOrderForm Ω w
  let a : SesqForm ℝ X := a₀.restrict X
  let b : SesqForm ℝ X := b₀.restrict X
  have hsum : a + b = F := by
    ext u v
    change (convectionDiffusionReferenceForm Ω ε + convectionDiffusionLowerOrderForm Ω w)
      (u : H) (v : H) = convectionDiffusionForm Ω ε w (u : H) (v : H)
    rw [convectionDiffusionReferenceForm_add_lowerOrder Ω ε w]
  have ha : a.IsCoerciveWith (min ε 1) :=
    (convectionDiffusionReferenceForm_coercive Ω ε).restrict X
  have hb : IsCompactOperator b := lowerOrderForm_restrict_isCompact Ω hI w X
  have hk : ∀ u : X, (∀ v : X, (a + b) u v = 0) → u = 0 := by
    simpa only [hsum, F, SesqForm.restrict_apply] using hker
  obtain ⟨β, hβ, hβJ⟩ := SesqForm.exists_eventually_galerkin_infSup_of_isCompactOperator
    a b (lt_min hε zero_lt_one) ha hb hk K hK
  refine ⟨β, hβ, ?_⟩
  simpa only [hsum] using hβJ

end

end ElmanSilvesterWathen.Chapter07
