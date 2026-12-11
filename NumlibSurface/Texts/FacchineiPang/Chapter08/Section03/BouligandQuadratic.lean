/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.LineSearch.BouligandQuadratic
import NumlibSurface.Texts.FacchineiPang.Chapter08.Section03.QuadraticDirections

/-!
# Section 8.3. Convergence of the B-differentiable line search
-/

open Filter Set Topology Optimization LineSearch Optimization.LineSearch
open scoped InnerProductSpace

namespace FacchineiPang.Chapter08

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => Matrix (Fin n) (Fin n) ℝ

private theorem dini_iff_directional {X : Set E} {θ : E → ℝ} {x : E}
    (hθ : BouligandDifferentiableAt θ x) :
    IsDiniStationary θ X x ↔ equation_8_2_2 X θ x := by
  have hD (d : E) : upperDiniDerivative θ x d = (bouligandDerivative θ x d : ℝ) :=
    upperDiniDerivative_eq_of_hasRightLineDerivAt (hθ.hasBouligandDerivativeAt.2 d)
  simp only [IsDiniStationary, equation_8_2_2, FacchineiPang.Chapter01.IsDirectionallyStationary,
    hD, EReal.coe_nonneg]
  rfl

/-- The infinite-run relation of **Algorithm 8.3.6** of [facchinei2003finite],
with minimizing quadratic directions and the least Armijo indices. -/
abbrev algorithm_8_3_6 (θ : E → ℝ) (X : Set E) (H : ℕ → M) (γ : ℝ)
    (x d : ℕ → E) (i : ℕ → ℕ) : Prop :=
  BouligandQuadraticArmijoRun θ X (fun k ↦ (Matrix.toEuclideanLin (H k)).toContinuousLinearMap)
    γ x d i

/-- A step of **Algorithm 8.3.6** of [facchinei2003finite] either detects
stationarity or admits a minimizing direction and a first Armijo index. -/
theorem algorithm_8_3_6_step {θ : E → ℝ} {X : Set E} {x : E} {H : M} {γ : ℝ}
    (hX : IsClosed X) (hXc : Convex ℝ X) (hx : x ∈ X) (hH : H.PosDef)
    (hθ : BouligandDifferentiableAt θ x) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    equation_8_2_2 X θ x ∨
      ∃ d ∈ subproblem_8_3_9 θ X x H, ∃ i,
        IsDiniArmijoIndex θ γ (-bouligandDerivative θ x d) x d i ∧
          x + dyadicStep i • d ∈ X := by
  by_cases hn : equation_8_2_2 X θ x
  · exact Or.inl hn
  obtain ⟨d, hd⟩ := (proposition_8_3_4 hX hXc hx hH hθ).1
  have hQ : ∀ v : E, 0 ≤ ⟪Matrix.toEuclideanLin H v, v⟫_ℝ := by
    obtain ⟨c, hc, h⟩ := hH.isSymmetricCoercive_toEuclideanLin.isCoercive
    exact fun v ↦ (mul_nonneg hc.le (sq_nonneg _)).trans (by simpa using h v)
  have hmin : DirectionalQuadraticMinimizer (bouligandDerivative θ x)
      (Matrix.toEuclideanLin H).toContinuousLinearMap X x d := hd
  have hnot : ¬ IsDiniStationary θ X x := fun h ↦ hn ((dini_iff_directional hθ).mp h)
  have hD := hθ.hasBouligandDerivativeAt
  have hpos := neg_pos.mpr (hmin.bouligand_neg hXc hx hD hQ hnot)
  have hDini : upperDiniDerivative θ x d ≤ (((- -bouligandDerivative θ x d) : ℝ) : EReal) := by
    rw [upperDiniDerivative_eq_of_hasRightLineDerivAt (hD.2 d), neg_neg]
  obtain ⟨i, hi, _⟩ := existsUnique_diniArmijoIndex hγ.2 hpos hDini
  exact Or.inr ⟨d, hd, i, hi, smul_mem_feasibleSteps hXc hx hmin.1
    (dyadicStep_pos i).le (dyadicStep_le_one i)⟩

/-- **Proposition 8.3.7** of [facchinei2003finite]. Uniform lower and upper
quadratic bounds on a convergent subsequence give directional stationarity
at a strictly Fréchet differentiable limit point. -/
theorem proposition_8_3_7 {θ : E → ℝ} {X : Set E} {a : E} {H : ℕ → M}
    {u d : ℕ → E} {i κ : ℕ → ℕ} {γ c C : ℝ} {L : E →L[ℝ] ℝ}
    (hX : IsClosed X) (hXc : Convex ℝ X) (hθ : ∀ x ∈ X, BouligandDifferentiableAt θ x)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hH : ∀ k, (H k).PosDef)
    (h : algorithm_8_3_6 θ X H γ u d i) (hκ : StrictMono κ)
    (hc : 0 < c) (_hC : 0 < C)
    (hbound : ∀ k (z : E), c * ‖z‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin (H (κ k)) z, z⟫_ℝ ∧
      ⟪Matrix.toEuclideanLin (H (κ k)) z, z⟫_ℝ ≤ C * ‖z‖ ^ 2)
    (hu : Tendsto (u ∘ κ) atTop (𝓝 a)) (hL : HasStrictFDerivAt θ L a) :
    equation_8_2_2 X θ a := by
  have hpos (k : ℕ) (z : E) : 0 ≤ ⟪Matrix.toEuclideanLin (H k) z, z⟫_ℝ := by
    obtain ⟨b, hb, hh⟩ := (hH k).isSymmetricCoercive_toEuclideanLin.isCoercive
    exact (mul_nonneg hb.le (sq_nonneg _)).trans (by simpa using hh z)
  have hstat := h.isDiniStationary_of_tendsto hX hXc hγ hθ hpos hκ hu hL hc hbound
  exact (dini_iff_directional (hθ a hstat.1)).mp hstat

end FacchineiPang.Chapter08
