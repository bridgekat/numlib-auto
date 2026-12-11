/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Coercivity
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.CriticalInjectivity
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.PolyhedralStrongStability

/-!
# Strong NCP stability and Fischer–Burmeister models
-/

open Complementarity ConvexAnalysis Matrix Numlib.Optimization

namespace FacchineiPang.Chapter09

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Corollary 9.1.24** of [facchinei2003finite]. Strong stability of
the NCP solution gives nonsingularity for all jointly selected diagonal
models, with the paired coefficients from (9.1.3). Continuity of the
field is used by the strong stability perturbation interface. -/
theorem corollary_9_1_24 {F : E → E} {x : E}
    (hF : Continuous F) (hFd : ContDiffAt ℝ 1 F x)
    (hs : IsVIStronglyStableSolution (nonnegOrthant (Fin n)) F x)
    {H : E →L[ℝ] E} (hH : IsFischerBurmeisterLinearModel F x H) :
    IsUnit H := by
  have hx := isVariationalInequalitySolution_iff_isNonlinearSolution.mp hs.1
  have h := (FacchineiPang.Chapter05.theorem_5_3_17_stability_and_unique
    polyhedral_nonnegOrthant hF hFd hs.1).1.mp hs
  obtain ⟨e, he, _, _, _, _⟩ := h
  exact isUnit_fischerBurmeisterLinearModel_of_criticalNormalMap_injective hx hH
    (he ▸ e.injective)

/-- The matrix form of **Corollary 9.1.24** of [facchinei2003finite].
Both diagonal entries of each row come from a single admissible pair. -/
theorem corollary_9_1_24_diagonal {F : E → E} {x : E}
    (hF : Continuous F) (hFd : ContDiffAt ℝ 1 F x)
    (hs : IsVIStronglyStableSolution (nonnegOrthant (Fin n)) F x)
    {c : Fin n → ℝ × ℝ} (hc : ∀ i, IsFischerBurmeisterWeights (x i, F x i) (c i)) :
    IsUnit (diagonal (fun i => (c i).1) + diagonal (fun i => (c i).2) *
      Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap) := by
  let M := Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap
  let B := diagonal (fun i => (c i).1) + diagonal (fun i => (c i).2) * M
  let H := B.toEuclideanLin.toContinuousLinearMap
  have he (v : E) : M *ᵥ WithLp.ofLp v = WithLp.ofLp (fderiv ℝ F x v) :=
    congrArg WithLp.ofLp (LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply _) v)
  have hH : IsFischerBurmeisterLinearModel F x H := by
    refine ⟨c, hc, fun i v => ?_⟩
    change (B *ᵥ WithLp.ofLp v) i = _
    dsimp only [B]
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, he]
    simp only [Pi.add_apply, Matrix.mulVec_diagonal]
  have hU := ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mp
    (corollary_9_1_24 hF hFd hs hH)
  let e := (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).toRingEquiv
  have hB : e B = H.toLinearMap := rfl
  rw [← hB] at hU
  simpa only [RingEquiv.symm_apply_apply] using hU.map e.symm

end FacchineiPang.Chapter09
