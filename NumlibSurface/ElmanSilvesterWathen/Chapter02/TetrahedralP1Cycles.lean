/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.PlanarP1Multigrid
import NumlibSurface.ElmanSilvesterWathen.Chapter02.TetrahedralP1Multigrid

/-! # Physical scalar Jacobi cycles on fitted tetrahedral P₁ hierarchies -/

namespace ElmanSilvesterWathen.Chapter02

open Approximation Chapter01 EuclideanSpace Matrix MeasureTheory Multigrid Set SobolevMultiIndex
  TopologicalSpace
open scoped Matrix

noncomputable section

universe u

local notation "V" => FlowSpace 3
local notation "H[" Ω "]" => SobolevEuclidean 3 1 2 Ω
local notation "H₀[" Ω "]" => SobolevEuclideanZero 3 1 2 Ω
local notation "N[" M "]" => PoissonTetrahedralMesh.freeNodes M SimplexLagrange.p1Node
local notation "L" => Matrix.toEuclideanLin

variable {Ω : Opens V} {I : ℕ → Type u} (R : TetrahedralP1Hierarchy Ω I)
  [∀ n, Finite (I n)] [∀ n, Fintype N[R.level n]] [∀ n, DecidableEq N[R.level n]]

namespace TetrahedralP1Hierarchy

/-- The physical W-cycle with scalar Jacobi denominator $U h_n$
and independent pre- and postsweep counts. -/
def scalarWCycle (U : ℝ) (k s n : ℕ) : Module.End ℝ (EuclideanSpace ℝ N[R.level n]) :=
  let B (i : ℕ) : Matrix N[R.level i] N[R.level i] ℝ := (U * R.size i)⁻¹ • 1
  poissonWCycle (fun i => L (R.stiffness i)) (fun i => L (B i)) (fun i => L (B i))
    (fun i => poissonEuclideanTransfer (R.prolong i)) k s (L (R.stiffness 0)⁻¹) n

/-- The physical V-cycle with equal numbers of scalar Jacobi sweeps. -/
def scalarVCycle (U : ℝ) (k n : ℕ) : Module.End ℝ (EuclideanSpace ℝ N[R.level n]) :=
  let B (i : ℕ) : Matrix N[R.level i] N[R.level i] ℝ := (U * R.size i)⁻¹ • 1
  algorithm_2_7 (fun i => L (R.stiffness i)) (fun i => L (B i)) (fun i => L (B i))
    (fun i => poissonEuclideanTransfer (R.prolong i)) k k (L (R.stiffness 0)⁻¹) n

/-- The scalar Jacobi denominator scales linearly with the grid size.
One denominator constant and one quadratic spectral gap work on all levels. -/
theorem scalarJacobi_spectral :
    ∃ U κ : ℝ, 0 < U ∧ 0 < κ ∧ ∀ n (t : ℝ),
      Module.End.HasEigenvalue (L (1 - (U * R.size n)⁻¹ • R.stiffness n)) t →
        t ∈ Icc 0 (1 - κ * R.size n ^ 2) := by
  obtain ⟨c, U, hc, hU, hA⟩ := R.stiffness_bounds
  refine ⟨U, c / U, hU, div_pos hc hU, fun n t ht => ?_⟩
  have hh := R.size_pos n
  have hb := poissonScalarRelaxation_spectral_from_rayleigh
    (R.stiffness n) (mul_pos hU hh) (hA n).quadratic ht
  have he : c * R.size n ^ 3 / (U * R.size n) = c / U * R.size n ^ 2 := by
    field_simp [hh.ne', hU.ne']
  rwa [he] at hb

private theorem scalarJacobi_enclosure :
    ∃ U > 0, ∀ n (t : ℝ),
      Module.End.HasEigenvalue (L (1 - (U * R.size n)⁻¹ • R.stiffness n)) t →
        t ∈ Icc (-(0 : ℝ)) 1 := by
  obtain ⟨U, κ, hU, hκ, hs⟩ := R.scalarJacobi_spectral
  refine ⟨U, hU, fun n t ht => ?_⟩
  have hb := hs n t ht
  exact ⟨by simpa only [neg_zero] using hb.1,
    hb.2.trans (sub_le_self _ (mul_nonneg hκ.le (sq_nonneg _)))⟩

variable {σD σN : Measure V} {traceD : H[Ω] →L[ℝ] Lp ℝ 2 σD}
  {traceN : H[Ω] →L[ℝ] Lp ℝ 2 σN}

set_option maxHeartbeats 7500000 in
-- Resolve the finite, level-dependent physical coordinate spaces.
/-- **Theorem 2.14** of [elman2014finite] with scalar Jacobi on the fitted
tetrahedral hierarchy. The presweep threshold is uniform over all levels
and all postsweep counts. -/
theorem scalarWCycle_contracts
    (hΩ : interior (closure (Ω : Set V)) = Ω) (hExt : IsSobolevExtensionDomainAll 3 Ω)
    (htrace : traceD.ker = H₀[Ω]) (hreg : definition_1_9 traceD traceN) :
    ∃ U C : ℝ, 0 < U ∧ 0 ≤ C ∧ ∃ k₀ : ℕ,
      ∀ k ≥ k₀, ∀ s n : ℕ, ∀ x u b : EuclideanSpace ℝ N[R.level n],
        L (R.stiffness n) u = b →
        let A := L (R.stiffness n)
        let q := 5 / 3 * (C * Real.sqrt (U * poissonJacobiScalarBound 0 k))
        energyNorm A (u - residualCorrection A (R.scalarWCycle U k s n) b x) ≤
          q * energyNorm A (u - x) ∧ q ≤ 1 / 3 := by
  obtain ⟨U, hU, hs⟩ := R.scalarJacobi_enclosure
  obtain ⟨C, hC, ha⟩ := R.approximation hΩ hExt htrace hreg
  obtain ⟨_, _, _, _, hA⟩ := R.stiffness_bounds
  refine ⟨U, C, hU, hC, ?_⟩
  have hp (n : ℕ) : U * R.size n ≤ U * Real.sqrt (R.size n) ^ 2 := by
    rw [Real.sq_sqrt (R.size_pos n).le]
  have h := theorem_2_14_jacobi R.stiffness R.prolong (fun n => U * R.size n)
    (fun n => Real.sqrt (R.size n)) (fun n => (hA n).posDef) R.coarseMatrix_assembly
    (fun n => mul_pos hU (R.size_pos n)) (fun n => Real.sqrt_pos.mpr (R.size_pos n))
    hU.le le_rfl zero_lt_one hC hp hs ha
  simpa only [scalarWCycle] using h

set_option maxHeartbeats 7500000 in
-- Resolve the finite, level-dependent physical coordinate spaces.
/-- **Theorem 2.15** of [elman2014finite] with scalar Jacobi on the fitted
tetrahedral hierarchy. Equal positive sweep counts give a mesh-uniform
energy contraction. -/
theorem scalarVCycle_contracts
    (hΩ : interior (closure (Ω : Set V)) = Ω) (hExt : IsSobolevExtensionDomainAll 3 Ω)
    (htrace : traceD.ker = H₀[Ω]) (hreg : definition_1_9 traceD traceN) :
    ∃ U K : ℝ, 0 < U ∧ 0 ≤ K ∧ ∀ k n : ℕ, 0 < k →
      ∀ e : EuclideanSpace ℝ N[R.level n],
        let A := L (R.stiffness n)
        energyNorm A (residualError A (R.scalarVCycle U k n) e) ≤
          K / (K + (k : ℝ)) * energyNorm A e ∧ K / (K + (k : ℝ)) < 1 := by
  obtain ⟨U, hU, hs⟩ := R.scalarJacobi_enclosure
  obtain ⟨C, _, ha⟩ := R.approximation hΩ hExt htrace hreg
  obtain ⟨_, _, _, _, hA⟩ := R.stiffness_bounds
  let K := U * poissonJacobiLossConstant 0 * C ^ 2
  have hK : 0 ≤ K := by dsimp [K, poissonJacobiLossConstant]; positivity
  refine ⟨U, K, hU, hK, fun k n hk e => ?_⟩
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨?_, (div_lt_one (add_pos_of_nonneg_of_pos hK hk')).2 (lt_add_of_pos_right _ hk')⟩
  have hp (i : ℕ) : U * R.size i ≤ U * Real.sqrt (R.size i) ^ 2 := by
    rw [Real.sq_sqrt (R.size_pos i).le]
  have h := theorem_2_15 R.stiffness R.prolong (fun i => U * R.size i)
    (fun i => Real.sqrt (R.size i)) (fun i => (hA i).posDef) R.coarseMatrix_assembly
    (fun i => mul_pos hU (R.size_pos i)) (fun i => Real.sqrt_pos.mpr (R.size_pos i))
    hU.le le_rfl zero_lt_one hp hs ha k hk n e
  simpa only [scalarVCycle, K] using h

end TetrahedralP1Hierarchy
end
end ElmanSilvesterWathen.Chapter02
