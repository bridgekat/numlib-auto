/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.LineSearch.Dini
import NumlibSurface.Texts.FacchineiPang.Chapter08.Section02

/-!
# General line search and subsequential forcing convergence
-/

open Filter Set Topology Optimization LineSearch

namespace FacchineiPang.Chapter08

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Lemma 8.3.1** of [facchinei2003finite]. A positive forcing value
bounded above by the negative Dini derivative gives a full initial interval
of steps satisfying the Armijo decrease. -/
theorem lemma_8_3_1 {θ : E → ℝ} {X : Set E} {Ξ : E → Set E} {x d : E} {γ σ : ℝ}
    (_hX : Convex ℝ X) (_hLip : LocallyLipschitzOn X θ)
    (_hΞ : IsDiniDirectionMap θ X Ξ) (_hx : x ∈ X) (_hd : d ∈ Ξ x)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hD : upperDiniDerivative θ x d ≤ ((-σ : ℝ) : EReal)) :
    ∃ b ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 b,
      θ (x + t • d) ≤ θ x - γ * t * σ :=
  exists_armijo_interval_of_upperDiniDerivative_le hγ.2 hσ hD

/-- The relation describing an infinite execution of **Algorithm 8.3.2**
of [facchinei2003finite], with feasible iterates, admissible directions, and
the first accepted dyadic index at each step. -/
abbrev algorithm_8_3_2 (θ : E → ℝ) (X : Set E) (Ξ : E → Set E)
    (σ : E → E → ℝ) (γ : ℝ) (x d : ℕ → E) (i : ℕ → ℕ) : Prop :=
  DiniArmijoRun θ X Ξ σ γ x d i

/-- The stopping test and well-defined next step in **Algorithm 8.3.2**
of [facchinei2003finite]. -/
theorem algorithm_8_3_2_step {θ : E → ℝ} {X : Set E} {Ξ : E → Set E}
    {σ : E → E → ℝ} {γ : ℝ} {x : E}
    (hΞ : IsDiniDirectionMap θ X Ξ) (hX : Convex ℝ X) (hx : x ∈ X)
    (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hσ : ∀ {x d}, x ∈ X → d ∈ Ξ x →
      0 < σ x d ∧ upperDiniDerivative θ x d ≤ ((-σ x d : ℝ) : EReal)) :
    IsDiniStationary θ X x ∨
      ∃ d ∈ Ξ x, ∃ i, IsDiniArmijoIndex θ γ (σ x d) x d i ∧
        x + dyadicStep i • d ∈ X :=
  hΞ.stop_or_exists_step hX hx hγ.2 hσ

/-- **Theorem 8.3.3** of [facchinei2003finite]. If the objective values
on a subsequence of an infinite Armijo run are bounded below and (LS)
holds on that subsequence, its forcing values tend to zero. -/
theorem theorem_8_3_3 {θ : E → ℝ} {X : Set E} {Ξ : E → Set E}
    {σ : E → E → ℝ} {γ : ℝ} {x d : ℕ → E} {i κ : ℕ → ℕ}
    (_hX : Convex ℝ X) (_hLip : LocallyLipschitzOn X θ) (_hΞ : IsDiniDirectionMap θ X Ξ)
    (h : algorithm_8_3_2 θ X Ξ σ γ x d i) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hσ : ∀ {x d}, x ∈ X → d ∈ Ξ x →
      0 < σ x d ∧ upperDiniDerivative θ x d ≤ ((-σ x d : ℝ) : EReal))
    (hκ : StrictMono κ) (hb : BddBelow (range fun k => θ (x (κ k))))
    (hLS : DiniLineSearchCondition θ σ x d κ) :
    Tendsto (fun k => σ (x (κ k)) (d (κ k))) atTop (𝓝 0) :=
  h.tendsto_forcing_of_limsup hγ (fun k => (hσ (h.feasible k) (h.direction k)).1) hκ hb hLS

end FacchineiPang.Chapter08
