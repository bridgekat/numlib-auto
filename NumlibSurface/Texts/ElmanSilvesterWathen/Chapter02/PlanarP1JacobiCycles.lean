/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.GalerkinSymmetricSmoothing
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.PlanarP1Jacobi

/-!
# Elman, Silvester and Wathen, Chapter 2: Physical planar multigrid with damped point Jacobi

One damping weight for the inverse of the assembled diagonal gives uniform smoothing and
smoothing-loss bounds. The exact Galerkin hierarchy and the physical inverse-defect estimate (2.54)
then give mesh-uniform W- and symmetric V-cycle contractions. This material accompanies Chapter 2 of
[elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 EuclideanSpace Matrix MeasureTheory Multigrid Set TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" U "]" => SobolevEuclidean 2 1 2 U
local notation "L" => Matrix.toEuclideanLin

variable {Ω : Opens V}

namespace PoissonP1RedHierarchy

variable {S : Submodule ℝ H[Ω]} (R : PoissonP1RedHierarchy Ω S)

/-- The W-cycle on the physical free nodal basis, with damped point Jacobi,
exact coarse solves at level zero, and independent sweep counts. -/
def pointJacobiWCycle (ω : ℝ) (k s n : ℕ) : Module.End ℝ (EuclideanSpace ℝ (R.level n).FreeNode) :=
  let B := fun i => L (poissonPointJacobiResponse ω (R.stiffness i))
  poissonWCycle (fun i => L (R.stiffness i)) B B
    (fun i => poissonEuclideanTransfer (R.prolong i)) k s (L (R.stiffness 0)⁻¹) n

/-- The symmetric V-cycle on the physical free nodal basis, with damped
point Jacobi and the same sweep count before and after coarse correction. -/
def pointJacobiVCycle (ω : ℝ) (k n : ℕ) : Module.End ℝ (EuclideanSpace ℝ (R.level n).FreeNode) :=
  let B := fun i => L (poissonPointJacobiResponse ω (R.stiffness i))
  algorithm_2_7 (fun i => L (R.stiffness i)) B B
    (fun i => poissonEuclideanTransfer (R.prolong i)) k k (L (R.stiffness 0)⁻¹) n

end PoissonP1RedHierarchy

variable {σD σN : Measure V} {traceD : H[Ω] →L[ℝ] Lp ℝ 2 σD}
  {traceN : H[Ω] →L[ℝ] Lp ℝ 2 σN}

set_option maxHeartbeats 5000000 in
-- Specialize the abstract diagonal comparison to each physical free nodal basis.
/-- One damping factor and one residual comparison constant give the
smoothing hypotheses on every physical red level. -/
theorem poissonP1RedFamily_pointJacobi_smoothing (R : PoissonP1RedHierarchy Ω traceD.ker)
    (hreg : definition_1_9 traceD traceN) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ D : ℝ, 0 < D ∧ ∀ n,
      SymmetricSmoother (L (R.stiffness n))
        (L (poissonPointJacobiResponse ω (R.stiffness n))) D := by
  have hb := @poissonP1RedFamily_stiffness_diagonal_comparison Ω σD σN traceD traceN R hreg
  obtain ⟨_, U, δ, _, hU, hδ, hbound⟩ := hb
  refine ⟨δ / U, div_pos hδ hU, U / (δ / U), by positivity, fun n => ?_⟩
  have hs := @PoissonP1RedHierarchy.stiffness_posDef Ω σD σN traceD traceN R hreg n
  exact poissonPointJacobi_symmetricSmoother (R.stiffness n) hs hU hδ (hbound n).2
    (fun x => ((hbound n).1 x).2)

set_option maxHeartbeats 9000000 in
-- Resolve the physical dependent matrix indices in the two-grid and W-cycle estimates.
/-- **Theorem 2.14** of [elman2014finite] for the physical planar red
hierarchy with damped point Jacobi. The presweep threshold is independent
of both the level and the number of postsweeps. -/
theorem theorem_2_14_planarP1Red_pointJacobi (R : PoissonP1RedHierarchy Ω traceD.ker)
    (hExt : IsSobolevExtensionDomainAll 2 Ω) (hreg : definition_1_9 traceD traceN) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ s n : ℕ, ∀ x u b : EuclideanSpace ℝ (R.level n).FreeNode,
        L (R.stiffness n) u = b →
          let A := L (R.stiffness n)
          let q := 5 / 3 * (C * Real.sqrt (D / ((k : ℝ) + 1)))
          energyNorm (𝕜 := ℝ) A (u - residualCorrection A (R.pointJacobiWCycle ω k s n) b x) ≤
            q * energyNorm (𝕜 := ℝ) A (u - x) ∧ q ≤ 1 / 3 := by
  have hSmooth := @poissonP1RedFamily_pointJacobi_smoothing Ω σD σN traceD traceN R hreg
  obtain ⟨ω, hω, D, hD, hs⟩ := hSmooth
  have hApprox := @PoissonP1RedHierarchy.approximation Ω σD σN traceD traceN R hExt hreg
  obtain ⟨C, hC, ha⟩ := hApprox
  refine ⟨ω, hω, D, hD, C, hC, ?_⟩
  let Grid : ℕ → Type := fun i => (R.level i).FreeNode
  let Ft (i : ℕ) : Fintype (Grid i) := inferInstanceAs (Fintype (R.level i).FreeNode)
  let De (i : ℕ) : DecidableEq (Grid i) := inferInstanceAs (DecidableEq (R.level i).FreeNode)
  let B (i : ℕ) := poissonPointJacobiResponse ω (R.stiffness i)
  have hA (i : ℕ) : (R.stiffness i).PosDef :=
    @PoissonP1RedHierarchy.stiffness_posDef Ω σD σN traceD traceN R hreg i
  have h := @theorem_2_14_symmetricSmoothing Grid Ft De R.stiffness B R.prolong
    hA R.coarseMatrix_assembly D C hC hs ha
  simpa only [PoissonP1RedHierarchy.pointJacobiWCycle, B] using h

set_option maxHeartbeats 9000000 in
-- Resolve the physical dependent matrix indices in the V-cycle loss estimate.
/-- **Theorem 2.15** of [elman2014finite] for the physical planar red
hierarchy with symmetric damped point-Jacobi smoothing. The energy
contraction $K/(K+k)$ holds with one $K$ on every level. -/
theorem theorem_2_15_planarP1Red_pointJacobi (R : PoissonP1RedHierarchy Ω traceD.ker)
    (hExt : IsSobolevExtensionDomainAll 2 Ω) (hreg : definition_1_9 traceD traceN) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ k n : ℕ, 0 < k →
      ∀ x u b : EuclideanSpace ℝ (R.level n).FreeNode,
        L (R.stiffness n) u = b →
          let A := L (R.stiffness n)
          energyNorm (𝕜 := ℝ) A (u - residualCorrection A (R.pointJacobiVCycle ω k n) b x) ≤
            K / (K + (k : ℝ)) * energyNorm (𝕜 := ℝ) A (u - x) ∧ K / (K + (k : ℝ)) < 1 := by
  have hSmooth := @poissonP1RedFamily_pointJacobi_smoothing Ω σD σN traceD traceN R hreg
  obtain ⟨ω, hω, D, hD, hs⟩ := hSmooth
  have hApprox := @PoissonP1RedHierarchy.approximation Ω σD σN traceD traceN R hExt hreg
  obtain ⟨C, _, ha⟩ := hApprox
  let K := D * C ^ 2
  have hK : 0 ≤ K := mul_nonneg hD.le (sq_nonneg C)
  refine ⟨ω, hω, K, hK, fun k n hk x u b hu => ?_⟩
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨?_, (div_lt_one (add_pos_of_nonneg_of_pos hK hk')).2 (lt_add_of_pos_right _ hk')⟩
  let Grid : ℕ → Type := fun i => (R.level i).FreeNode
  let Ft (i : ℕ) : Fintype (Grid i) := inferInstanceAs (Fintype (R.level i).FreeNode)
  let De (i : ℕ) : DecidableEq (Grid i) := inferInstanceAs (DecidableEq (R.level i).FreeNode)
  let B (i : ℕ) := poissonPointJacobiResponse ω (R.stiffness i)
  have hA (i : ℕ) : (R.stiffness i).PosDef :=
    @PoissonP1RedHierarchy.stiffness_posDef Ω σD σN traceD traceN R hreg i
  have h := @theorem_2_15_symmetricSmoothing Grid Ft De R.stiffness B R.prolong
    hA R.coarseMatrix_assembly D C hs ha k hk n (u - x)
  rw [residualCorrection_error _ _ hu x]
  simpa only [PoissonP1RedHierarchy.pointJacobiVCycle, B, K] using h

end
end ElmanSilvesterWathen.Chapter02
