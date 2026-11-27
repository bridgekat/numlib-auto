/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TetrahedralP1NodalEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter02.GalerkinSymmetricSmoothing
import NumlibSurface.ElmanSilvesterWathen.Chapter02.PlanarP1Jacobi
import NumlibSurface.ElmanSilvesterWathen.Chapter02.TetrahedralP1Multigrid

/-! # Physical damped point Jacobi on nested fitted tetrahedral P₁ meshes -/

namespace ElmanSilvesterWathen.Chapter02.TetrahedralP1Hierarchy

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

private theorem diagonal_le_of_rayleigh {J : Type*} [Fintype J]
    (A : Matrix J J ℝ) {b : ℝ}
    (hb : ∀ x : J → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ b * (x ⬝ᵥ x)) (j : J) : A j j ≤ b := by
  classical
  have h := hb (Pi.single j (1 : ℝ))
  rwa [Matrix.mulVec_single_one, single_dotProduct, single_dotProduct, Pi.single_eq_same,
    one_mul, one_mul, mul_one] at h

/-- The physical diagonals are bounded above and below by positive
multiples of each level size using common constants. -/
theorem pointJacobi_diagonal_comparison :
    ∃ c U δ : ℝ, 0 < c ∧ 0 < U ∧ 0 < δ ∧ ∀ n,
      SpatialStiffnessBounds c U (R.size n) (R.stiffness n) ∧
      (∀ j : N[R.level n], δ * R.size n ≤ R.stiffness n j j ∧
        R.stiffness n j j ≤ U * R.size n) := by
  obtain ⟨c, U, hc, hU, hA⟩ := R.stiffness_bounds
  obtain ⟨θ, hθ, hs⟩ := R.scale
  let δ := (4 * Real.pi / 3) * (θ / 2) ^ 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨c, U, δ, hc, hU, hδ, fun n => ⟨hA n, fun j => ⟨?_, ?_⟩⟩⟩
  · change δ * R.size n ≤ (R.level n).p1Stiffness j j
    exact (R.level n).p1Stiffness_diagonal_lower hθ (hs n) j
  · exact diagonal_le_of_rayleigh (R.stiffness n) (fun x => ((hA n).quadratic x).2) j

private theorem damping_eq {δ U h : ℝ} (hh : 0 < h) :
    δ * h / (U * h) = δ / U := by
  rw [mul_div_mul_right _ _ hh.ne']

set_option maxHeartbeats 2000000 in
-- Resolve the physical level indices in the spectral comparison.
/-- A common positive damping of the actual assembled diagonal inverse
gives real eigenvalues in $[0,1-kappa h^2]$ on every level. -/
theorem pointJacobi_spectral :
    ∃ ω κ : ℝ, 0 < ω ∧ 0 < κ ∧ ∀ n (t : ℝ),
      Module.End.HasEigenvalue (L (1 - ω • ((diagPart (R.stiffness n))⁻¹ * R.stiffness n))) t →
        t ∈ Icc 0 (1 - κ * R.size n ^ 2) := by
  obtain ⟨c, U, δ, hc, hU, hδ, hA⟩ := R.pointJacobi_diagonal_comparison
  let ω := δ / U
  have hω : 0 < ω := div_pos hδ hU
  refine ⟨ω, ω * (c / U), hω, mul_pos hω (div_pos hc hU), fun n t ht => ?_⟩
  let h := R.size n
  have hh : 0 < h := R.size_pos n
  have hd : δ * h / (U * h) = ω := damping_eq hh
  have hb := poissonDampedJacobi_spectral_from_rayleigh (R.stiffness n)
    (show 0 ≤ c * h ^ 3 by positivity) (mul_pos hU hh) (mul_pos hδ hh)
    (hA n).2 (hA n).1.quadratic (t := t) (by rwa [hd])
  rw [hd] at hb
  have he : c * h ^ 3 / (U * h) = c / U * h ^ 2 := by field_simp [hU.ne', hh.ne']
  rw [he, ← mul_assoc] at hb
  exact hb

set_option maxHeartbeats 2000000 in
-- Resolve the physical level indices in the smoother comparison.
/-- A common damping yields symmetric residual smoothing on each physical
level with comparison constant $D h$ and the actual nodal diagonal inverse. -/
theorem pointJacobi_smoothing :
    ∃ ω D : ℝ, 0 < ω ∧ 0 < D ∧ ∀ n,
      SymmetricSmoother (L (R.stiffness n))
        (L (poissonPointJacobiResponse ω (R.stiffness n))) (D * R.size n) := by
  obtain ⟨_, U, δ, _, hU, hδ, hA⟩ := R.pointJacobi_diagonal_comparison
  let ω := δ / U
  have hω : 0 < ω := div_pos hδ hU
  refine ⟨ω, U / ω, hω, div_pos hU hω, fun n => ?_⟩
  let h := R.size n
  have hh : 0 < h := R.size_pos n
  have hd : δ * h / (U * h) = ω := damping_eq hh
  have hb := poissonPointJacobi_symmetricSmoother (R.stiffness n) (hA n).1.posDef
    (mul_pos hU hh) (mul_pos hδ hh) (hA n).2 (fun x => ((hA n).1.quadratic x).2)
  have hfactor : U * h / ω = U / ω * h := by ring
  rw [hd, hfactor] at hb
  exact hb

/-- The physical point-Jacobi W-cycle with independent pre- and postsweep counts. -/
def pointJacobiWCycle (ω : ℝ) (k s n : ℕ) : Module.End ℝ (EuclideanSpace ℝ N[R.level n]) :=
  let B (i : ℕ) := poissonPointJacobiResponse ω (R.stiffness i)
  poissonWCycle (fun i => L (R.stiffness i)) (fun i => L (B i)) (fun i => L (B i))
    (fun i => poissonEuclideanTransfer (R.prolong i)) k s (L (R.stiffness 0)⁻¹) n

/-- The physical point-Jacobi V-cycle with equal numbers of pre- and postsweeps. -/
def pointJacobiVCycle (ω : ℝ) (k n : ℕ) : Module.End ℝ (EuclideanSpace ℝ N[R.level n]) :=
  let B (i : ℕ) := poissonPointJacobiResponse ω (R.stiffness i)
  algorithm_2_7 (fun i => L (R.stiffness i)) (fun i => L (B i)) (fun i => L (B i))
    (fun i => poissonEuclideanTransfer (R.prolong i)) k k (L (R.stiffness 0)⁻¹) n

variable {σD σN : Measure V} {traceD : H[Ω] →L[ℝ] Lp ℝ 2 σD}
  {traceN : H[Ω] →L[ℝ] Lp ℝ 2 σN}

set_option maxHeartbeats 7500000 in
-- Resolve the physical, level-dependent nodal coordinates in the Galerkin cycle.
/-- **Theorem 2.14** of [elman2014finite] with damped point Jacobi on the
fitted tetrahedral hierarchy. A single presweep threshold works on all levels. -/
theorem pointJacobiWCycle_contracts
    (hΩ : interior (closure (Ω : Set V)) = Ω) (hExt : IsSobolevExtensionDomainAll 3 Ω)
    (htrace : traceD.ker = H₀[Ω]) (hreg : definition_1_9 traceD traceN) :
    ∃ ω D C : ℝ, 0 < ω ∧ 0 < D ∧ 0 ≤ C ∧ ∃ k₀ : ℕ,
      ∀ k ≥ k₀, ∀ s n : ℕ, ∀ x u b : EuclideanSpace ℝ N[R.level n],
        L (R.stiffness n) u = b →
        let A := L (R.stiffness n)
        let q := 5 / 3 * (C * Real.sqrt (D / ((k : ℝ) + 1)))
        energyNorm A (u - residualCorrection A (R.pointJacobiWCycle ω k s n) b x) ≤
          q * energyNorm A (u - x) ∧ q ≤ 1 / 3 := by
  obtain ⟨ω, D, hω, hD, hs⟩ := R.pointJacobi_smoothing
  obtain ⟨C, hC, ha⟩ := R.approximation hΩ hExt htrace hreg
  obtain ⟨_, _, _, _, hA⟩ := R.stiffness_bounds
  refine ⟨ω, D, C, hω, hD, hC, ?_⟩
  let B (i : ℕ) := poissonPointJacobiResponse ω (R.stiffness i)
  have h := theorem_2_14_symmetricSmoothing_scaled R.stiffness B R.prolong
    (fun i => (hA i).posDef) R.coarseMatrix_assembly hC (fun i => Real.sqrt (R.size i))
    (fun i => Real.sqrt_pos.mpr (R.size_pos i))
    (fun i => by rw [Real.sq_sqrt (R.size_pos i).le]; exact hs i) ha
  simpa only [pointJacobiWCycle, B] using h

set_option maxHeartbeats 7500000 in
-- Resolve the physical, level-dependent nodal coordinates in the energy-loss bound.
/-- **Theorem 2.15** of [elman2014finite] with damped point Jacobi on the
fitted tetrahedral hierarchy. With $k$ paired sweeps the energy contraction
is $K/(K+k)$ for a level-independent $K$. -/
theorem pointJacobiVCycle_contracts
    (hΩ : interior (closure (Ω : Set V)) = Ω) (hExt : IsSobolevExtensionDomainAll 3 Ω)
    (htrace : traceD.ker = H₀[Ω]) (hreg : definition_1_9 traceD traceN) :
    ∃ ω K : ℝ, 0 < ω ∧ 0 ≤ K ∧ ∀ k n : ℕ, 0 < k →
      ∀ e : EuclideanSpace ℝ N[R.level n],
        let A := L (R.stiffness n)
        energyNorm A (residualError A (R.pointJacobiVCycle ω k n) e) ≤
          K / (K + (k : ℝ)) * energyNorm A e ∧ K / (K + (k : ℝ)) < 1 := by
  obtain ⟨ω, D, hω, hD, hs⟩ := R.pointJacobi_smoothing
  obtain ⟨C, _, ha⟩ := R.approximation hΩ hExt htrace hreg
  obtain ⟨_, _, _, _, hA⟩ := R.stiffness_bounds
  let K := D * C ^ 2
  have hK := mul_nonneg hD.le (sq_nonneg C)
  refine ⟨ω, K, hω, hK, fun k n hk e => ?_⟩
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨?_, (div_lt_one (add_pos_of_nonneg_of_pos hK hk')).2 (lt_add_of_pos_right _ hk')⟩
  let B (i : ℕ) := poissonPointJacobiResponse ω (R.stiffness i)
  have h := theorem_2_15_symmetricSmoothing_scaled R.stiffness B R.prolong
    (fun i => (hA i).posDef) R.coarseMatrix_assembly (fun i => Real.sqrt (R.size i))
    (fun i => Real.sqrt_pos.mpr (R.size_pos i))
    (fun i => by rw [Real.sq_sqrt (R.size_pos i).le]; exact hs i) ha k hk n e
  simpa only [pointJacobiVCycle, B, K] using h

end
end ElmanSilvesterWathen.Chapter02.TetrahedralP1Hierarchy
