/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.GradientNewton
import Numlib.Analysis.Variational.Inequality.Gap.DGapStationarity
import Numlib.Optimization.LineSearch.GuardedNewton

/-!
# Global convergence of the D-gap safeguarded Newton line search
-/

open Bornology Constrained Filter LineSearch Set Topology

namespace DGap

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {g : κ → E → ℝ} {F : E → E} {a b ρ p γ : ℝ}
  {x d : ℕ → E} {i η : ℕ → ℕ} {y : E}

local notation "I" => ContinuousLinearMap.id ℝ E

/-- An infinite run of the Euclidean D-gap safeguarded Newton line search. -/
abbrev NewtonLineSearchRun (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (F : E → E) (a b ρ p γ : ℝ)
    (x d : ℕ → E) (i : ℕ → ℕ) : Prop :=
  GuardedNewtonArmijoRun (value (inequalityFeasible g) LinearMap.id F a b)
    (gradientNewtonModels hg hcv F a b) ρ p γ x d i

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem feasible_closed_convex (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) :
    IsClosed (inequalityFeasible g) ∧ Convex ℝ (inequalityFeasible g) := by
  have hK : inequalityFeasible g = ⋂ j, {p | g j p ≤ 0} := by
    ext v
    simp [inequalityFeasible]
  rw [hK]
  exact ⟨isClosed_iInter fun j => isClosed_le (hg j).continuous continuous_const,
    convex_iInter fun j => by simpa using (hcv j).convex_le 0⟩

omit [FiniteDimensional ℝ E] in
private theorem norm_regularizedGradientNewtonModel_le {c L : ℝ} (hc : 0 < c)
    {D A : E →L[ℝ] E} (hD : ‖D‖ ≤ L) (hA : ‖A‖ ≤ 1) :
    ‖regularizedGradientNewtonModel c D A‖ ≤ L + (L + c) * (2 + c⁻¹ * L) := by
  have hL : 0 ≤ L := (norm_nonneg D).trans hD
  have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hS : ‖I - c⁻¹ • D‖ ≤ 1 + c⁻¹ * L := by
    refine (norm_sub_le _ _).trans (add_le_add hI ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hc.le)]
    exact mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr hc.le)
  have hA' : ‖A.comp (I - c⁻¹ • D)‖ ≤ 1 + c⁻¹ * L :=
    (A.opNorm_comp_le _).trans ((mul_le_mul hA hS (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hR : ‖I - A.comp (I - c⁻¹ • D)‖ ≤ 2 + c⁻¹ * L :=
    (norm_sub_le _ _).trans ((add_le_add hI hA').trans_eq (by ring))
  have hB : ‖D.adjoint - c • I‖ ≤ L + c := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rwa [ContinuousLinearMap.adjoint.norm_map]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact (mul_le_mul_of_nonneg_left hI hc.le).trans_eq (mul_one c)
  rw [regularizedGradientNewtonModel]
  exact (norm_add_le _ _).trans (add_le_add hD
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hB hR (norm_nonneg _) (add_nonneg hL hc.le))))

private theorem gradientNewtonModels_bounded_on_subseq
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hF : ContDiff ℝ 1 F) (ha : 0 < a) (hab : a < b)
    (hy : Tendsto (x ∘ η) atTop (𝓝 y)) :
    ∃ C : ℝ, ∀ k, ∀ H ∈ gradientNewtonModels hg hcv F a b (x (η k)), ‖H‖ ≤ C := by
  have hDF := (hF.continuous_fderiv one_ne_zero).continuousAt.tendsto.comp hy
  obtain ⟨L, _, hL⟩ := (Metric.isBounded_range_of_tendsto _ hDF).exists_pos_norm_le
  let C (c : ℝ) := L + (L + c) * (2 + c⁻¹ * L)
  refine ⟨C a + C b, fun k H hH => ?_⟩
  obtain ⟨H₁, ⟨A, hA, rfl⟩, H₂, ⟨B, hB, rfl⟩, rfl⟩ := hH
  have hD : ‖fderiv ℝ F (x (η k))‖ ≤ L := hL _ (mem_range_self k)
  have h₁ := norm_regularizedGradientNewtonModel_le ha hD
    (projectionNewtonOperators_properties hg hcv _ hA).2.1
  have h₂ := norm_regularizedGradientNewtonModel_le (ha.trans hab) hD
    (projectionNewtonOperators_properties hg hcv _ hB).2.1
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

omit [CompleteSpace E] in
private theorem contDiff_value_of_inequalityFeasible (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (hne : (inequalityFeasible g).Nonempty)
    (hF : ContDiff ℝ 1 F) (ha : 0 < a) (hab : a < b) :
    ContDiff ℝ 1 (value (inequalityFeasible g) LinearMap.id F a b) := by
  obtain ⟨hcl, hconv⟩ := feasible_closed_convex hg hcv
  exact contDiffOn_univ.mp (contDiffOn_value hne hcl hconv
    isSymmetricCoercive_id.isCoercive isSymmetricCoercive_id.isSymmetric ha (ha.trans hab)
    hF.contDiffOn)

/-- An accumulation point of the D-gap line-search run is stationary. -/
theorem gradient_eq_zero_of_NewtonLineSearch_subseq
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hne : (inequalityFeasible g).Nonempty) (hF : ContDiff ℝ 1 F)
    (ha : 0 < a) (hab : a < b) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hrun : NewtonLineSearchRun hg hcv F a b ρ p γ x d i)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y)) :
    gradient (value (inequalityFeasible g) LinearMap.id F a b) y = 0 := by
  obtain ⟨_, hbd⟩ := gradientNewtonModels_bounded_on_subseq hg hcv hF ha hab hy
  exact hrun.gradient_eq_zero_of_tendsto_subseq hρ hp hγ
    (contDiff_value_of_inequalityFeasible hg hcv hne hF ha hab) hη hy (Eventually.of_forall hbd)

/-- At an accumulation point, the source pair-cone criterion implies the
original variational inequality. -/
theorem isSolution_of_NewtonLineSearch_subseq
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hne : (inequalityFeasible g).Nonempty) (hF : ContDiff ℝ 1 F)
    (ha : 0 < a) (hab : a < b) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hrun : NewtonLineSearchRun hg hcv F a b ρ p γ x d i)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y))
    (hreg : let K := inequalityFeasible g
      let T := RegularizedGap.pairCone K (F y) (bestApprox K (projectedInput F b y))
        (bestApprox K (projectedInput F a y))
      ∀ v ∈ T, -(fderiv ℝ F y).adjoint v ∈ PointedCone.dual (innerₗ E) T →
        inner ℝ (F y) v = 0) :
    IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) y := by
  obtain ⟨hcl, hconv⟩ := feasible_closed_convex hg hcv
  have hs := gradient_eq_zero_of_NewtonLineSearch_subseq hg hcv hne hF ha hab hρ hp hγ hrun hη hy
  have hcrit := stationarity_criteria hne hcl hconv isSymmetricCoercive_id.isCoercive
    isSymmetricCoercive_id.isSymmetric ha hab (hF.differentiable one_ne_zero y).hasFDerivAt hs
  apply hcrit.1.mpr
  apply hcrit.2.mpr
  rw [point_eq_bestApprox hne hcl hconv ha, point_eq_bestApprox hne hcl hconv (ha.trans hab)]
  exact hreg

/-- An isolated subsequential limit of a D-gap run is the limit of the
whole sequence. -/
theorem tendsto_of_isolated_NewtonLineSearch_subseqLimit
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hne : (inequalityFeasible g).Nonempty) (hF : ContDiff ℝ 1 F)
    (ha : 0 < a) (hab : a < b) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hrun : NewtonLineSearchRun hg hcv F a b ρ p γ x d i)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y))
    (hIso : ∃ r > 0, ∀ z, dist z y < r →
      (∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (x ∘ σ) atTop (𝓝 z)) → z = y) :
    Tendsto x atTop (𝓝 y) :=
  hrun.tendsto_of_isolated_subseqLimit hρ hp hγ
    (contDiff_value_of_inequalityFeasible hg hcv hne hF ha hab) hη hy hIso

end DGap
