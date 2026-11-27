/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.CubePoissonH2

/-! # Physical Jacobi cycles on the fitted unit-cube Kuhn hierarchy -/

namespace ElmanSilvesterWathen.Chapter02.KuhnTetrahedra

open Approximation Chapter01 Matrix Multigrid

noncomputable section

local notation "L" => Matrix.toEuclideanLin
local notation "F[" R "," n "]" =>
  PoissonTetrahedralMesh.freeNodes (TetrahedralP1Hierarchy.level R n) SimplexLagrange.p1Node

variable {N m : ℕ} (hN : 0 < N) (hm : 0 < m)

local instance freeFintype (n : ℕ) : Fintype F[hierarchy hN hm,n] :=
  ((hierarchy hN hm).level n).finite_freeNodes SimplexLagrange.p1Node |>.fintype

local instance freeDecidableEq (n : ℕ) : DecidableEq F[hierarchy hN hm,n] :=
  Classical.decEq _

/-- **Theorem 2.14** of [elman2014finite] on the concrete fitted unit-cube
tetrahedral family, with any positive initial count and integral stride.
The physical W-cycle uses the assembled point-Jacobi diagonal. -/
theorem pointJacobiWCycle_contracts :
    let R := hierarchy hN hm
    ∃ ω > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ s n : ℕ,
      ∀ x u b : EuclideanSpace ℝ F[R,n], L (R.stiffness n) u = b →
        let A := L (R.stiffness n)
        energyNorm A (u - residualCorrection A (R.pointJacobiWCycle ω k s n) b x) ≤
          (1 / 3 : ℝ) * energyNorm A (u - x) := by
  dsimp only
  obtain ⟨ω, D, C, hω, hD, hC, k₀, h⟩ := (hierarchy hN hm).pointJacobiWCycle_contracts
    unitCube_regularOpen unitCube_extension cubeTraceD_ker cube_dirichletH2
  refine ⟨ω, hω, k₀, fun k hk s n x u b hu => ?_⟩
  have hb := h k hk s n x u b hu
  exact hb.1.trans (mul_le_mul_of_nonneg_right hb.2 (energyNorm_nonneg _ _))

/-- **Theorem 2.15** of [elman2014finite] on the concrete fitted unit-cube
tetrahedral family with the assembled point-Jacobi diagonal. Equal pre- and
postsweep counts give the physical energy contraction $K/(K+k)$. -/
theorem pointJacobiVCycle_contracts :
    let R := hierarchy hN hm
    ∃ ω K : ℝ, 0 < ω ∧ 0 ≤ K ∧ ∀ k n : ℕ, 0 < k →
      ∀ e : EuclideanSpace ℝ F[R,n],
        let A := L (R.stiffness n)
        energyNorm A (residualError A (R.pointJacobiVCycle ω k n) e) ≤
          K / (K + (k : ℝ)) * energyNorm A e ∧ K / (K + (k : ℝ)) < 1 :=
  (hierarchy hN hm).pointJacobiVCycle_contracts
    unitCube_regularOpen unitCube_extension cubeTraceD_ker cube_dirichletH2

end
end ElmanSilvesterWathen.Chapter02.KuhnTetrahedra
