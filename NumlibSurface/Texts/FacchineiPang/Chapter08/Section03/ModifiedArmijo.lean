/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.LineSearch.ModifiedDini
import NumlibSurface.Texts.FacchineiPang.Chapter08.Section03

/-!
# Section 8.3. Modified Armijo line search
-/

open Filter Set Topology Optimization LineSearch

namespace FacchineiPang.Chapter08

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The capped Armijo test **(8.3.23)** of [facchinei2003finite]. -/
abbrev equation_8_3_23 (θ : E → ℝ) (γ σ : ℝ) (x d : E) (t : ℝ) : Prop :=
  ModifiedDiniArmijo θ γ σ x d t

/-- The run of **Algorithm 8.3.2** with the modified Step 4′
of [facchinei2003finite]. -/
abbrev algorithm_8_3_2_modified (θ : E → ℝ) (X : Set E) (Ξ : E → Set E)
    (σ : E → E → ℝ) (γ : ℝ) (x d : ℕ → E) (i : ℕ → ℕ) : Prop :=
  ModifiedDiniArmijoRun θ X Ξ σ γ x d i

/-- **Theorem 8.3.17** of [facchinei2003finite]. Along a subsequence
satisfying (LS), the minimum of objective and forcing value tends to zero
for the capped line search on a nonnegative objective. -/
theorem theorem_8_3_17 {θ : E → ℝ} {X : Set E} {Ξ : E → Set E}
    {σ : E → E → ℝ} {γ : ℝ} {x d : ℕ → E} {i κ : ℕ → ℕ}
    (_hX : Convex ℝ X) (_hθ : LocallyLipschitzOn X θ) (_hΞ : IsDiniDirectionMap θ X Ξ)
    (h : algorithm_8_3_2_modified θ X Ξ σ γ x d i) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hθ₀ : ∀ y ∈ X, 0 ≤ θ y) (hσ : ∀ k, 0 < σ (x k) (d k))
    (hκ : StrictMono κ) (hLS : DiniLineSearchCondition θ σ x d κ) :
    Tendsto (fun k ↦ min (θ (x (κ k))) (σ (x (κ k)) (d (κ k)))) atTop (𝓝 0) :=
  h.tendsto_min_objective_forcing_of_limsup hγ hθ₀ hσ hκ hLS

end FacchineiPang.Chapter08
