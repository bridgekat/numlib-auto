/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.MinSelection
import Numlib.Nonlinear.Newton.PiecewiseSmooth

/-!
# Minimum-based Newton iteration

The minimum method in §7.2.1 of [facchinei2003finite] chooses a Jacobian
row from each active branch of the componentwise minimum. With affine
branches, every sufficiently near step reaches the zero exactly.
-/

open Set Filter Metric Topology Complementarity
open scoped NNReal

namespace FacchineiPang.Chapter07

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The admissible linear models for the minimum Newton method. -/
noncomputable def minNewtonModels (F G : E → E) (x : E) : Set (E →L[ℝ] E) :=
  Newton.activeJacobians (minResidual F G) (minPiece F G)
    (minJacobian (fderiv ℝ F) (fderiv ℝ G)) x

/-- **Algorithm 7.2.17** of [facchinei2003finite]. At each step choose any admissible
row representative and solve the mixed linear system. -/
abbrev algorithm_7_2_17 (F G : E → E) :=
  Newton.IsLinearModelTrajectory (minResidual F G) (minNewtonModels F G)

/-- The minimum Newton models are the active row representatives. -/
theorem mem_minNewtonModels_iff {F G : E → E} {x : E} {M : E →L[ℝ] E} :
    M ∈ minNewtonModels F G x ↔
      IsActiveMinRowRepresentative F G (fderiv ℝ F) (fderiv ℝ G) x M := by
  rw [isActiveMinRowRepresentative_iff]
  constructor
  · rintro ⟨b, hb, he⟩
    exact ⟨b, hb, he.symm⟩
  · rintro ⟨b, hb, he⟩
    exact ⟨b, hb, he.symm⟩

/-- The affine case of **Theorem 7.2.18(b)** of [facchinei2003finite] reaches the root
after a single admissible step from any sufficiently close point. -/
theorem theorem_7_2_18_affine_step {F G : E → E} {Ω : Set E} {a : E}
    (hΩ : IsOpen Ω) (haΩ : a ∈ Ω) (ha : minResidual F G a = 0)
    (hreg : ∀ M : E →L[ℝ] E,
      IsActiveMinRowRepresentative F G (fderiv ℝ F) (fderiv ℝ G) a M → IsUnit M)
    {L₁ L₂ : E →L[ℝ] E} {c₁ c₂ : E}
    (hF : EqOn F (fun x ↦ L₁ x + c₁) Ω) (hG : EqOn G (fun x ↦ L₂ x + c₂) Ω) :
    ∀ᶠ x in 𝓝 a, ∀ y : E, ∀ M : E →L[ℝ] E,
      IsActiveMinRowRepresentative F G (fderiv ℝ F) (fderiv ℝ G) x M →
      minResidual F G x + M (y - x) = 0 → y = a := by
  have hFc : ContinuousOn F Ω := ((L₁.continuous.add continuous_const).continuousOn).congr hF
  have hGc : ContinuousOn G Ω := ((L₂.continuous.add continuous_const).continuousOn).congr hG
  have hsel := isFiniteSelectionOn_minResidual hFc hGc
  have hp (b : Fin n → Bool) : ContinuousOn (minPiece F G b) Ω :=
    (coordinateSelection b).continuous.continuousOn.comp (hFc.prodMk hGc) (mapsTo_univ _ _)
  have hactive := hsel.eventually_activePieces_subset hp haΩ
  rw [nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds haΩ)] at hactive
  have hJF (x : E) (hx : x ∈ Ω) : fderiv ℝ F x = L₁ :=
    ((L₁.hasFDerivAt.add_const c₁).congr_of_eventuallyEq
      (mem_of_superset (hΩ.mem_nhds hx) hF)).fderiv
  have hJG (x : E) (hx : x ∈ Ω) : fderiv ℝ G x = L₂ :=
    ((L₂.hasFDerivAt.add_const c₂).congr_of_eventuallyEq
      (mem_of_superset (hΩ.mem_nhds hx) hG)).fderiv
  filter_upwards [(show ∀ᶠ x in 𝓝 a, x ∈ Ω from hΩ.mem_nhds haΩ), hactive] with x hx hact
  intro y M hM hstep
  obtain ⟨b, hb, rfl⟩ := isActiveMinRowRepresentative_iff.mp hM
  let T := minJacobian (fderiv ℝ F) (fderiv ℝ G) b
  have hTa : IsUnit (T a) := hreg (T a)
    (isActiveMinRowRepresentative_iff.mpr ⟨b, hact hb, rfl⟩)
  have hTx : T x = T a := by
    simp only [T, minJacobian, hJF x hx, hJF a haΩ, hJG x hx, hJG a haΩ]
  obtain ⟨u, hu⟩ := hTx.symm ▸ hTa
  have hdiffF : F a - F x = fderiv ℝ F x (a - x) := by
    rw [hF haΩ, hF hx, hJF x hx, map_sub, add_sub_add_right_eq_sub]
  have hdiffG : G a - G x = fderiv ℝ G x (a - x) := by
    rw [hG haΩ, hG hx, hJG x hx, map_sub, add_sub_add_right_eq_sub]
  have hdiff : minPiece F G b a - minPiece F G b x = T x (a - x) := by
    change coordinateSelection b (F a, G a) - coordinateSelection b (F x, G x) =
      coordinateSelection b (fderiv ℝ F x (a - x), fderiv ℝ G x (a - x))
    rw [← map_sub]
    exact congrArg (coordinateSelection b) (Prod.ext hdiffF hdiffG)
  have hba := hact hb
  change minResidual F G a = minPiece F G b a at hba
  change minResidual F G x = minPiece F G b x at hb
  have hroot : minResidual F G x + T x (a - x) = 0 := by
    rw [hb, ← hdiff, ← hba, ha]
    abel
  have hnorm := Newton.norm_next_sub_le_of_linearModelStep
    (a := a) (ContinuousLinearEquiv.ofUnit u) hu hstep
  rw [hroot, norm_zero, mul_zero] at hnorm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

/-- **Theorem 7.2.18** of [facchinei2003finite]. Every nearby minimum-based trajectory
converges superlinearly, and locally Lipschitz Jacobians give quadratic convergence.
The trajectory is unique for prescribed row choices. For affine fields, every nearby
trajectory reaches the root after finitely many steps. -/
theorem theorem_7_2_18 {F G : E → E} {Ω : Set E} {a : E}
    (hΩ : IsOpen Ω) (haΩ : a ∈ Ω) (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω)
    (haCP : ∀ i, 0 ≤ F a i ∧ 0 ≤ G a i ∧ F a i * G a i = 0)
    (hreg : ∀ M : E →L[ℝ] E,
      IsActiveMinRowRepresentative F G (fderiv ℝ F) (fderiv ℝ G) a M → IsUnit M) :
    ∃ δ > 0, ball a δ ⊆ Ω ∧
      (∀ x₀ ∈ ball a δ, (∃ x, algorithm_7_2_17 F G x₀ x) ∧
        (∀ x, algorithm_7_2_17 F G x₀ x →
          (∀ j, x j ∈ ball a δ) ∧ ConvergesSuperlinearly x a ∧
          ((∃ U ∈ 𝓝 a, ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ F) U) →
            (∃ U ∈ 𝓝 a, ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ G) U) →
            ConvergesWithOrder x a 2) ∧
          ((∃ L₁ L₂ : E →L[ℝ] E, ∃ c₁ c₂ : E,
            EqOn F (fun y ↦ L₁ y + c₁) Ω ∧ EqOn G (fun y ↦ L₂ y + c₂) Ω) →
            ∃ j, x j = a))) ∧
      (∀ S : ℕ → E → E →L[ℝ] E, (∀ j x, x ∈ ball a δ →
        IsActiveMinRowRepresentative F G (fderiv ℝ F) (fderiv ℝ G) x (S j x)) →
        ∀ x₀ ∈ ball a δ, ∃! x, Newton.IsLinearModelTrajectoryFor (minResidual F G) S x₀ x) := by
  let H := minResidual F G
  let P := minPiece F G
  let J := minJacobian (fderiv ℝ F) (fderiv ℝ G)
  have ha : H a = 0 := minResidual_eq_zero_iff.mpr haCP
  have hsel := isFiniteSelectionOn_minResidual hF.continuousOn hG.continuousOn
  have hp (b : Fin n → Bool) : ContinuousOn (P b) Ω :=
    (coordinateSelection b).continuous.continuousOn.comp
      (hF.continuousOn.prodMk hG.continuousOn) (mapsTo_univ _ _)
  have hJ (b : Fin n → Bool) : ContinuousOn (J b) Ω :=
    minJacobian_continuousOn (hF.continuousOn_fderiv_of_isOpen hΩ (by norm_num))
      (hG.continuousOn_fderiv_of_isOpen hΩ (by norm_num)) b
  have hderiv (b : Fin n → Bool) (x : E) (hx : x ∈ Ω) : HasFDerivAt (P b) (J b x) x :=
    minPiece_hasFDerivAt
      ((hF x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt_one.hasFDerivAt
      ((hG x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt_one.hasFDerivAt b
  have hunit (b : Fin n → Bool) (hb : b ∈ activePieces H P a) : IsUnit (J b a) :=
    hreg _ (isActiveMinRowRepresentative_iff.mpr ⟨b, hb, rfl⟩)
  have happ := Newton.approximationAt_activeJacobians hsel hΩ haΩ hJ hderiv
  obtain ⟨K, hK, hinv⟩ :=
    Newton.eventually_uniformly_invertible_activeJacobians hsel hΩ haΩ hp hJ hunit
  obtain ⟨δ, hδ, hδΩ, hconv, huniq⟩ :=
    Newton.exists_linearModelTrajectory_and_convergence ha happ (hΩ.mem_nhds haΩ) hK hinv
  refine ⟨δ, hδ, hδΩ, ?_, fun S hS x₀ hx₀ ↦ ?_⟩
  · intro x₀ hx₀
    obtain ⟨hex, hrate⟩ := hconv x₀ hx₀
    refine ⟨hex, fun x hx ↦ ?_⟩
    obtain ⟨hball, hsuper, hquad⟩ := hrate x hx
    refine ⟨hball, hsuper, fun hLF hLG ↦ ?_, ?_⟩
    · exact hquad (Newton.strongApproximationAt_activeJacobians hsel hΩ haΩ hderiv
        (fun b _ ↦ minJacobian_eventually_lipschitzOnWith hLF hLG b))
    · rintro ⟨L₁, L₂, c₁, c₂, hFaff, hGaff⟩
      obtain ⟨j, hj⟩ := (hsuper.tendsto.eventually
        (theorem_7_2_18_affine_step hΩ haΩ ha hreg hFaff hGaff)).exists
      obtain ⟨M, hM, hstep⟩ := hx.2 j
      exact ⟨j + 1, hj (x (j + 1)) M (mem_minNewtonModels_iff.mp hM) hstep⟩
  · exact huniq S (fun j x hx ↦ mem_minNewtonModels_iff.mpr (hS j x hx)) x₀ hx₀

end FacchineiPang.Chapter07
