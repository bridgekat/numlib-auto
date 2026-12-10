/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.ParametricConstraints

/-!
# Projection onto a parametric set

Section 4.7 of [facchinei2003finite] studies feasibility and continuity as
constraints vary. In Proposition 4.7.1, a feasible sequence lift holds for
all sufficiently large indices. An early parameter in the sequence may
have an empty feasible set.

Corollary 4.7.3 uses joint continuity of the constraints over the parameter
domain to obtain continuity at every projection input. The printed local
smoothness hypothesis permits the following example. Take
$g(x,p)=\max(0,x-a(p))^3-1$, where $a(0)=1$ and $a(p)=2$ for $p\ne0$.
With input and reference projection both zero, the constraint is smooth
near the reference pair and strictly satisfied there. The projector
evaluated at input $3$ takes value $2$ at $p=0$ and $3$ at $p\ne0$.
-/

open Set Filter Metric Constrained
open scoped Topology ContDiff

namespace FacchineiPang.Chapter04

variable {n m l k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "X" => EuclideanSpace ℝ (Fin k)

/-- Equation (4.7.1) of [facchinei2003finite]. The parametric feasible set
consists of the points satisfying every inequality at the chosen parameter. -/
def equation_4_7_1 (g : Fin m → E × X → ℝ) (p : X) : Set E :=
  {x | ∀ j, g j (x, p) ≤ 0}

/-- Proposition 4.7.1 of [facchinei2003finite]. MFCQ gives eventual feasible
lifts along convergent parameter sequences. MFCQ on the whole reference
fiber gives the inner and outer limits of (4.7.2). -/
theorem proposition_4_7_1 {P : Set X} (hP : IsOpen P)
    (h : Fin l → E × X → ℝ) (g : Fin m → E × X → ℝ)
    (hh : ∀ i, ContDiffOn ℝ 1 (h i) (univ ×ˢ P))
    (hg : ∀ j, ContDiffOn ℝ 1 (g j) (univ ×ˢ P)) (p : P) :
    let K (q : P) := parametricFeasible h g q
    (∀ x : E, IsMFCQPoint (fun i y => h i (y, p)) (fun j y => g j (y, p)) x →
      ∀ pk : ℕ → P, Tendsto pk atTop (𝓝 p) →
        ∃ xk : ℕ → E, (∀ᶠ i in atTop, xk i ∈ K (pk i)) ∧ Tendsto xk atTop (𝓝 x)) ∧
    ((∀ x ∈ K p, IsMFCQPoint (fun i y => h i (y, p)) (fun j y => g j (y, p)) x) →
      Multifunction.innerLimit K p = K p ∧ Multifunction.outerLimit K p = K p) := by
  dsimp only
  constructor
  · intro x hx pk hpk
    have hm : (univ ×ˢ P : Set (E × X)) ∈ 𝓝 (x, (p : X)) :=
      (isOpen_univ.prod hP).mem_nhds ⟨mem_univ _, p.2⟩
    have hi := mem_innerLimit_of_isMFCQPoint
      (fun i => (hh i).contDiffAt hm) (fun j => (hg j).contDiffAt hm) hx
    have hxK : x ∈ parametricFeasible h g (p : X) := (isMFCQPoint_iff_direction.mp hx).1
    refine Multifunction.exists_seq_tendsto_of_mem_innerLimit
      (Φ := fun q : P => parametricFeasible h g q) hxK ?_ hpk
    intro ε hε
    exact (continuous_subtype_val.continuousAt.tendsto).eventually (hi ε hε)
  · exact setLimits_parametricFeasible_of_mfcq hP hh hg p

/-- Corollary 4.7.3 of [facchinei2003finite], with joint continuity on the
parameter domain. MFCQ at a reference projection yields a parameter
neighborhood of joint continuity for every projection input. -/
theorem corollary_4_7_3 {P : Set X} (g : Fin m → E × X → ℝ) (p : P) (z₀ : E)
    (hgc : ∀ j, ContinuousOn (g j) (univ ×ˢ P))
    (hcv : ∀ (q : P) (j : Fin m), ConvexOn ℝ univ (fun y => g j (y, q)))
    (hgd : ∀ j, ContDiffAt ℝ 1 (g j) (bestApprox (equation_4_7_1 g p) z₀, (p : X)))
    (hM : IsMFCQPoint (fun (i : Fin 0) _ => i.elim0) (fun j y => g j (y, p))
      (bestApprox (equation_4_7_1 g p) z₀)) :
    ∃ W : Set P, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, ∀ z : E,
      ContinuousAt (fun r : E × P => bestApprox (equation_4_7_1 g r.2) r.1) (z, q) := by
  obtain ⟨W, ho, hp, hproj⟩ :=
    exists_open_continuousAt_bestApprox_parametricFeasible_of_isMFCQPoint hgc hcv hgd hM
  refine ⟨W, ho, hp, fun q hq z => ?_⟩
  have hswap : Tendsto (fun r : E × P => r.swap) (𝓝 (z, q)) (𝓝 (q, z)) :=
    continuous_swap.continuousAt.tendsto
  exact (hproj q hq z).tendsto.comp hswap

end FacchineiPang.Chapter04
