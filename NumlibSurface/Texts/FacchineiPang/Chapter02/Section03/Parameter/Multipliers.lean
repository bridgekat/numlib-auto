/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Polyhedral.Multipliers
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section02
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section03.Parameter

/-!
# Polyhedral multiplier sets

Proposition 2.3.12 of [facchinei2003finite] identifies the KKT multiplier set of a
linearly constrained variational inequality with a singleton field image. For a fixed
inequality representation of the feasible set, the multiplier set is the same nonempty
polyhedron at each solution and equals the optimal set of the dual linear program.

The objectives in Equations (2.3.11) and (2.3.12) are both written as minimizations.
The difference used in weak duality is the primal objective minus the negative of
the multiplier objective. It vanishes exactly under complementary slackness.
-/

open Set Matrix FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

variable {n m : ℕ}

local notation "Rⁿ" => EuclideanSpace ℝ (Fin n)
local notation "Rᵐ" => EuclideanSpace ℝ (Fin m)

/-- Equation (2.3.11) of [facchinei2003finite] is the optimal set of the problem
minimizing $b^\mathsf{T}\lambda$ subject to $w+A^\mathsf{T}\lambda=0$ and
$\lambda\ge0$. -/
noncomputable abbrev equation_2_3_11 (A : Matrix (Fin m) (Fin n) ℝ) (b : Rᵐ) (w : Rⁿ) : Set Rᵐ :=
  linearVIDualOptimalSet A.toEuclideanLin b w

/-- Equation (2.3.12) of [facchinei2003finite] is the optimal set of the problem
minimizing $y^\mathsf{T}w$ subject to $Ay\le b$. -/
def equation_2_3_12 (A : Matrix (Fin m) (Fin n) ℝ) (b : Rᵐ) (w : Rⁿ) : Set Rⁿ :=
  {x ∈ polyhedralInequalitySet A.toEuclideanLin b |
    IsMinOn (fun y => inner ℝ w y) (polyhedralInequalitySet A.toEuclideanLin b) x}

private theorem polyhedralVIMultiplierSet_nonempty (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Rᵐ) (F : Rⁿ → Rⁿ) {x : Rⁿ}
    (hx : x ∈ solutionSet (polyhedralInequalitySet A.toEuclideanLin b) F) :
    (polyhedralVIMultiplierSet A.toEuclideanLin b (F x) x).Nonempty := by
  let C : Matrix (Fin 0) (Fin n) ℝ := 0
  let d : EuclideanSpace ℝ (Fin 0) := 0
  have hK : equation_1_2_2 A b C d = polyhedralInequalitySet A.toEuclideanLin b := by
    ext y
    change (∀ i, A.toEuclideanLin y i ≤ b i) ∧ C.toEuclideanLin y = d ↔ _
    exact ⟨And.left, fun h => ⟨h, by ext i; exact Fin.elim0 i⟩⟩
  have hsol : definition_1_1_1 (equation_1_2_2 A b C d) F x := hK.symm ▸ hx
  obtain ⟨l, μ, hs, _, hn, _, hc⟩ := (proposition_1_2_1 A b C d F x).mp hsol
  have hz : Cᵀ.toEuclideanLin μ = 0 := by simp [C]
  rw [hz, add_zero] at hs
  refine ⟨l, mem_linearVIDualFeasibleSet.mpr ⟨?_, hn⟩,
    (isVariationalInequalitySolution_zero_zero_iff.mp hx).1, hc⟩
  rw [← Matrix.toEuclideanLin_transpose_eq_adjoint]
  exact hs.symm

/-- **Proposition 2.3.12**, multiplier clause of [facchinei2003finite]. Let $K$ be
a polyhedron with a fixed representation $Axle b$. If the field image of the
solution set is ${w}$, then the KKT multiplier set at each solution is exactly
the nonempty polyhedron of minimizers of Equation (2.3.11). -/
theorem proposition_2_3_12_multipliers (A : Matrix (Fin m) (Fin n) ℝ) (b : Rᵐ)
    {F : Rⁿ → Rⁿ} {w : Rⁿ}
    (h : F '' solutionSet (polyhedralInequalitySet A.toEuclideanLin b) F = {w}) :
    (equation_2_3_11 A b w).Nonempty ∧ ConvexAnalysis.Polyhedral (equation_2_3_11 A b w) ∧
      ∀ x ∈ solutionSet (polyhedralInequalitySet A.toEuclideanLin b) F,
        polyhedralVIMultiplierSet A.toEuclideanLin b (F x) x = equation_2_3_11 A b w := by
  have hsolutionSet : solutionSet (polyhedralInequalitySet A.toEuclideanLin b) F =
      F ⁻¹' {w} ∩ equation_2_3_12 A b w := proposition_2_3_12_solutionSet h
  have hm (x : Rⁿ) (hx : x ∈ solutionSet (polyhedralInequalitySet A.toEuclideanLin b) F) :
      F x = w := by
    rw [hsolutionSet] at hx
    exact mem_singleton_iff.mp hx.1
  have hne (x : Rⁿ) (hx : x ∈ solutionSet (polyhedralInequalitySet A.toEuclideanLin b) F) :
      (polyhedralVIMultiplierSet A.toEuclideanLin b w x).Nonempty :=
    hm x hx ▸ polyhedralVIMultiplierSet_nonempty A b F hx
  have hw : w ∈ F '' solutionSet (polyhedralInequalitySet A.toEuclideanLin b) F := by
    rw [h]
    exact mem_singleton w
  obtain ⟨x₀, hx₀, _⟩ := hw
  have h₀ := hne x₀ hx₀
  refine ⟨?_, polyhedral_linearVIDualOptimalSet h₀, fun x hx => ?_⟩
  · change (linearVIDualOptimalSet A.toEuclideanLin b w).Nonempty
    rwa [← polyhedralVIMultiplierSet_eq_dualOptimalSet h₀]
  · rw [hm x hx]
    exact polyhedralVIMultiplierSet_eq_dualOptimalSet (hne x hx)

end FacchineiPang.Chapter02
