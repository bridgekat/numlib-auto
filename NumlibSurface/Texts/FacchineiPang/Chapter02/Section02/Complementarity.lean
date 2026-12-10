/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Coercivity
import Numlib.Analysis.Variational.Inequality.Complementarity.Walrasian

/-!
# Facchinei and Pang, Section 2.2.1: Complementarity applications

The Walrasian model and two existence criteria for nonlinear complementarity illustrate
the applications of existence theory in [facchinei2003finite].

## Main definitions

* Equation (2.2.3), `FacchineiPang.Chapter02.equation_2_2_3` is nonlinear complementarity
  for an affine field plus a nonlinear term.

## Main results

* Proposition 2.2.11, `FacchineiPang.Chapter02.proposition_2_2_11` gives a Walrasian equilibrium.
* Proposition 2.2.12(a), `FacchineiPang.Chapter02.proposition_2_2_12_a` gives a nonempty bounded
  solution set under the positive semidefinite plus criterion.
* Proposition 2.2.12(b), `FacchineiPang.Chapter02.proposition_2_2_12_b` gives a nonempty bounded
  solution set under radial growth of the nonlinear term.

## Deviations from the source

* **Proposition 2.2.11** (typo). Walras' law is $p^\mathsf{T}d(p)=p^\mathsf{T}b$,
  as stated just before the proposition. Its printed statement has $d^\mathsf{T}b$ on the right.
-/

open Bornology Filter Complementarity

namespace FacchineiPang.Chapter02

variable {n m : ℕ}

local notation "Rⁿ" => EuclideanSpace ℝ (Fin n)
local notation "Rᵐ" => EuclideanSpace ℝ (Fin m)

/-- **Proposition 2.2.11** of [facchinei2003finite]. Let technology $A$ and demand $d$ be continuous
on the nonnegative price orthant. If costs $c$ are nonnegative and
$p^\mathsf{T}d(p)=p^\mathsf{T}b$ for all nonnegative prices $p$, then a Walrasian equilibrium
exists.

**Typo.** The printed statement has $d^\mathsf{T}b$ as the right side of Walras' law. The
preceding paragraph states the identity with $p^\mathsf{T}b$, which is also the identity needed
for cancellation in the source proof. -/
theorem proposition_2_2_11 {A : Rⁿ → Matrix (Fin m) (Fin n) ℝ}
    {d : Rⁿ → Rⁿ} {c : Rᵐ} {b : Rⁿ}
    (_hA : ContinuousOn A (nonnegOrthant (Fin n))) (hd : ContinuousOn d (nonnegOrthant (Fin n)))
    (hLaw : ∀ p ∈ nonnegOrthant (Fin n), inner ℝ p (d p) = inner ℝ p b)
    (hc : c ∈ nonnegOrthant (Fin m)) : ∃ y p, Walrasian.IsEquilibrium A d c b y p :=
  ⟨0, 0, Walrasian.isEquilibrium_zero_of_walrasLaw hd hLaw hc⟩

/-- **Equation (2.2.3)** of [facchinei2003finite]. For $q\in\mathbb R^n$,
$M\in\mathbb R^{n\times n}$ and $h:\mathbb R^n\to\mathbb R^n$, a solution is a vector $x$ with
$$0\le x\perp q+Mx+h(x)\ge 0.$$ -/
noncomputable def equation_2_2_3 (q : Rⁿ) (M : Matrix (Fin n) (Fin n) ℝ) (h : Rⁿ → Rⁿ)
    (x : Rⁿ) : Prop :=
  IsNonlinearSolution (fun y => q + M.toEuclideanLin y + h y) x

/-- **Proposition 2.2.12(a)** of [facchinei2003finite]. Let $h$ be continuous on the
nonnegative orthant and satisfy $x^\mathsf{T}h(x)\ge 0$ there. If $M$ is positive semidefinite
plus and there is a vector $z$ for which $q+Mz$ is strictly positive, then the solution set
of the nonlinear complementarity problem in Equation (2.2.3) is nonempty and bounded. -/
theorem proposition_2_2_12_a {q : Rⁿ} {M : Matrix (Fin n) (Fin n) ℝ} {h : Rⁿ → Rⁿ}
    (hh : ContinuousOn h (nonnegOrthant (Fin n)))
    (hrad : ∀ x ∈ nonnegOrthant (Fin n), 0 ≤ inner ℝ (h x) x)
    (hM : M.toEuclideanLin.IsPosSemidefPlus)
    (hz : ∃ z : Rⁿ, ∀ i, 0 < (q + M.toEuclideanLin z) i) :
    {x | equation_2_2_3 q M h x}.Nonempty ∧ IsBounded {x | equation_2_2_3 q M h x} := by
  obtain ⟨z, hz⟩ := hz
  obtain ⟨hne, hcp⟩ := compact_nonempty_isNonlinearSolution_of_posSemidefPlus
    (A := M.toEuclideanLin.toContinuousLinearMap) (z := z) hM hh hrad hz
  exact ⟨hne, hcp.isBounded⟩

/-- **Proposition 2.2.12(b)** of [facchinei2003finite]. Let $M$ have a nonnegative quadratic
form and $h$ be continuous on the nonnegative orthant. If $x^\mathsf{T}h(x)/\|x\|$ tends to
$+\infty$ as $\|x\|\to\infty$ in the orthant, the solution set of the nonlinear
complementarity problem in Equation (2.2.3) is nonempty and bounded. -/
theorem proposition_2_2_12_b {q : Rⁿ} {M : Matrix (Fin n) (Fin n) ℝ} {h : Rⁿ → Rⁿ}
    (hh : ContinuousOn h (nonnegOrthant (Fin n)))
    (hM : ∀ x, 0 ≤ inner ℝ (M.toEuclideanLin x) x)
    (hrad : Tendsto (fun x => inner ℝ (h x) x / ‖x‖)
      (cobounded Rⁿ ⊓ 𝓟 (nonnegOrthant (Fin n))) atTop) :
    {x | equation_2_2_3 q M h x}.Nonempty ∧ IsBounded {x | equation_2_2_3 q M h x} := by
  obtain ⟨hne, hcp⟩ := compact_nonempty_isNonlinearSolution_of_radial_tendsto
    (A := M.toEuclideanLin.toContinuousLinearMap) (q := q) hM hh hrad
  exact ⟨hne, hcp.isBounded⟩

end FacchineiPang.Chapter02
