/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.AffineSemistability
import Numlib.Analysis.Variational.Inequality.Gap.DGapErrorBound
import Numlib.Optimization.LineSearch.GuardedNewton

/-!
# Natural Newton approximations for affine constraints
-/

open Constrained Metric Set
open scoped Topology

namespace FacchineiPang.Chapter10

variable {n m : ℕ}
  {r : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {x : EuclideanSpace ℝ (Fin n)} {a : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "K" => inequalityFeasible (affineInequalities r b)

private theorem feasible_closed_convex :
    IsClosed K ∧ Convex ℝ K := by
  have he : K = ⋂ j, {v | affineInequalities r b j v ≤ 0} := by
    ext v
    simp [inequalityFeasible]
  rw [he]
  exact ⟨isClosed_iInter fun j =>
      isClosed_le (affineInequalities_contDiff r b j).continuous continuous_const,
    convex_iInter fun j => by simpa using (affineInequalities_convexOn r b j).convex_le 0⟩

/-- **Lemma 10.4.16** of [facchinei2003finite].
At a solution of the affinely constrained VI, the projection Newton family is
independent of the positive weight. The Schur formula is written as the orthogonal
projector onto the kernel of the selected constraint rows. -/
theorem lemma_10_4_16 (ha : 0 < a) (hx : IsVariationalInequalitySolution F 0 0 K x) :
    projectionNewtonOperators
        (affineInequalities_contDiff r b) (affineInequalities_convexOn r b)
        (DGap.projectedInput F a x) =
      {A | ∃ J ∈ supportedProjectionBlocks (affineInequalities r b) (DGap.projectedInput F 1 x),
        A = (affineBlockKernel r J).starProjection} := by
  obtain ⟨hcl, hconv⟩ := feasible_closed_convex (r := r) (b := b)
  exact DGap.projectionNewtonOperators_affine_projectedInput_eq hcl hconv ha hx

/-- **Proposition 10.4.17(a)** of [facchinei2003finite].
The source block-kernel condition implies nonsingularity of every natural residual model. -/
theorem proposition_10_4_17_a (ha : 0 < a) (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hn : ∀ J ∈ supportedProjectionBlocks (affineInequalities r b) (DGap.projectedInput F 1 x),
      ∀ v ∈ affineBlockKernel r J, v ≠ 0 →
        (affineBlockKernel r J).starProjection (fderiv ℝ F x v) ≠ 0)
    {H : E →L[ℝ] E} (hH : H ∈ DGap.naturalNewtonModels (affineInequalities_contDiff r b)
      (affineInequalities_convexOn r b) F a x) : Function.Bijective H := by
  obtain ⟨hcl, hconv⟩ := feasible_closed_convex (r := r) (b := b)
  have hinj : Function.Injective H :=
    DGap.naturalNewtonModels_injective_of_affineBlock hcl hconv ha hx
      (fun J hJ v hv hz => by_contra fun hnz => hn J hJ v hv hnz hz) hH
  have hsurj := LinearMap.injective_iff_surjective.mp
    (show Function.Injective H.toLinearMap from hinj)
  exact ⟨hinj, hsurj⟩

/-- **Proposition 10.4.17(b)** of [facchinei2003finite].
Nonsingularity on the supported row kernels gives semistability. The Hessian conclusion
uses the semismooth differentiability hypothesis needed by Proposition 10.3.10. -/
theorem proposition_10_4_17_b (hF : ContDiff ℝ 1 F)
    (ha : 0 < a) {c : ℝ} (hac : a < c) (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hn : ∀ J ∈ supportedProjectionBlocks (affineInequalities r b) (DGap.projectedInput F 1 x),
      ∀ v ∈ affineBlockKernel r J, v ≠ 0 →
        (affineBlockKernel r J).starProjection (fderiv ℝ F x v) ≠ 0) :
    let θ := DGap.value K LinearMap.id F a c
    IsVISemistableSolution K F x ∧
      (IsSemismoothDifferentiableAt θ x → ∀ v : E, v ≠ 0 →
        ∀ H ∈ directionalGeneralizedHessianWithin θ univ x (‖v‖⁻¹ • v), 0 < H v v) := by
  obtain ⟨hcl, hconv⟩ := feasible_closed_convex (r := r) (b := b)
  have hst := DGap.isVISemistableSolution_of_affineBlock hcl hconv hF hx
    (fun J hJ v hv hz => by_contra fun hnz => hn J hJ v hv hnz hz)
  refine ⟨hst, fun hSC v hv H hH => ?_⟩
  obtain ⟨L, U, hU, hL⟩ := hF.contDiffAt.exists_lipschitzOnWith (x := x)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hU
  exact DGap.positive_directionalGeneralizedHessian_of_semistable
    hcl hconv hF.continuous ha hac hst hδ (hL.mono hsub) hSC hv hH

/-- **Algorithm 10.4.18** of [facchinei2003finite].
The D-gap safeguarded search uses models of the natural residual in its Newton equation. -/
abbrev algorithm_10_4_18 (r : Fin m → E) (b : Fin m → ℝ) (F : E → E)
    (a c ρ p γ : ℝ) (x d : ℕ → E) (i : ℕ → ℕ) : Prop :=
  LineSearch.GuardedNewtonArmijoRun
    (DGap.value (inequalityFeasible (affineInequalities r b)) LinearMap.id F a c)
    (DGap.naturalNewtonModels
      (affineInequalities_contDiff r b) (affineInequalities_convexOn r b) F a)
    ρ p γ x d i

end FacchineiPang.Chapter10
