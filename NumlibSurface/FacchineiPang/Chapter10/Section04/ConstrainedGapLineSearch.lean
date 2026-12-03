/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.ConstrainedLineSearch

/-!
# Constrained line search for the regularized gap

The convergence statements assume a fallback that is consistent at limits of
interleaved iterations. The source instead stipulates convergence properties
of pure fallback orbits.
-/

open Filter Set Topology
open RegularizedGap

namespace FacchineiPang.Chapter10

variable {n : ℕ} {c ρ p γ : ℝ} {i η : ℕ → ℕ} {u : ℕ → Bool}
  {K : Set (EuclideanSpace ℝ (Fin n))}
  {F M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {x d : ℕ → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Algorithm 10.4.23** of [facchinei2003finite], for an infinite run.
The Boolean sequence records when a selected Newton direction is accepted. -/
abbrev algorithm_10_4_23 (K : Set E) (F M : E → E) (c ρ p γ : ℝ)
    (x d : ℕ → E) (i : ℕ → ℕ) (u : ℕ → Bool) : Prop :=
  ConstrainedNewtonLineSearchRun K F M c ρ p γ x d i u

/-- **Theorem 10.4.24(a)** of [facchinei2003finite], with fallback consistency.
Every accumulation point is constrained stationary for the gap merit. -/
theorem theorem_10_4_24_a (hcl : IsClosed K) (hcv : Convex ℝ K) (hF : ContDiff ℝ 1 F)
    (hc : 0 < c) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hrun : algorithm_10_4_23 K F M c ρ p γ x d i u)
    (hM : ConstrainedGapFallbackConsistent K F M c)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y)) :
    IsStationary K (c • LinearMap.id) F y :=
  (hrun.stationary_and_tendsto_steps_of_subseq ⟨x 0, hrun.feasible 0⟩
    hcl hcv hc hρ hp hγ hF hM hη hy).1

/-- **Theorem 10.4.24(b)** of [facchinei2003finite], with fallback consistency.
The negative-adjoint pair-cone test (10.2.7) ensures that a limit solves the VI. -/
theorem theorem_10_4_24_b (hcl : IsClosed K) (hcv : Convex ℝ K) (hF : ContDiff ℝ 1 F)
    (hc : 0 < c) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hrun : algorithm_10_4_23 K F M c ρ p γ x d i u)
    (hM : ConstrainedGapFallbackConsistent K F M c)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y))
    (hreg :
      let T := pairCone K (F y) y (bestApprox K (DGap.projectedInput F c y))
      ∀ v ∈ T, -(fderiv ℝ F y).adjoint v ∈ PointedCone.dual (innerₗ E) T → inner ℝ (F y) v = 0) :
    IsVariationalInequalitySolution F 0 0 K y := by
  have hne : K.Nonempty := ⟨x 0, hrun.feasible 0⟩
  have hI : (LinearMap.id : E →ₗ[ℝ] E).IsSymmetricCoercive := DGap.isSymmetricCoercive_id
  have hA := isCoercive_smul hI.isCoercive hc
  have hS := isSymmetric_smul hI.isSymmetric c
  refine (isSolution_iff_stationary_and_adjoint_criterion hne hcl hcv hA hS
    (hF.differentiable one_ne_zero y).hasFDerivAt).mpr
    ⟨theorem_10_4_24_a hcl hcv hF hc hρ hp hγ hrun hM hη hy, ?_⟩
  change ∀ v ∈ pairCone K (F y) y (DGap.point hne hcl hcv hI.isCoercive hc F y),
    -(fderiv ℝ F y).adjoint v ∈ PointedCone.dual (innerₗ E)
      (pairCone K (F y) y (DGap.point hne hcl hcv hI.isCoercive hc F y)) → inner ℝ (F y) v = 0
  rw [DGap.point_eq_bestApprox hne hcl hcv hc]
  exact hreg

/-- **Theorem 10.4.24(c)** of [facchinei2003finite], with fallback consistency.
An isolated accumulation point attracts the full sequence. -/
theorem theorem_10_4_24_c (hcl : IsClosed K) (hcv : Convex ℝ K) (hF : ContDiff ℝ 1 F)
    (hc : 0 < c) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hrun : algorithm_10_4_23 K F M c ρ p γ x d i u)
    (hM : ConstrainedGapFallbackConsistent K F M c)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y))
    (hIso : ∃ r > 0, ∀ z, dist z y < r →
      (∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (x ∘ σ) atTop (𝓝 z)) → z = y) :
    Tendsto x atTop (𝓝 y) := by
  obtain ⟨r, hr, hiso⟩ := hIso
  exact hrun.tendsto_of_isolated_subseqLimit ⟨x 0, hrun.feasible 0⟩ hcl hcv hc hρ hp hγ hF hM hη hy
    ⟨r, hr, fun _ hz hclust => hiso _ hz hclust.tendsto_subseq⟩

/-- **Theorem 10.4.24(d), convergence conclusion**, of [facchinei2003finite],
with fallback consistency. The sequence converges to its stable VI cluster point. -/
theorem theorem_10_4_24_d_convergence (hcl : IsClosed K) (hcv : Convex ℝ K) (hF : ContDiff ℝ 1 F)
    (hc : 0 < c) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hrun : algorithm_10_4_23 K F M c ρ p γ x d i u)
    (hM : ConstrainedGapFallbackConsistent K F M c)
    (hη : StrictMono η) (hy : Tendsto (x ∘ η) atTop (𝓝 y))
    (hst : IsVIStableSolution K F y) : Tendsto x atTop (𝓝 y) :=
  hrun.tendsto_of_semistable_subseqLimit hcl hcv hc hρ hp hγ hF hM hη hy hst.1

end FacchineiPang.Chapter10
