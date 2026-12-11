/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Numlib.Analysis.Calculus.FDeriv.Bouligand
import Numlib.Analysis.Calculus.Rademacher

/-!
# Bouligand differentiable functions

Section 3.1 of [facchinei2003finite] begins with Rademacher's theorem for locally Lipschitz
functions, then defines the Bouligand derivative using right directional derivatives. The
normalized Bouligand approximation error tends to zero.

## Main results

* `FacchineiPang.Chapter03.theorem_3_1_1` gives almost-everywhere differentiability and density.
* `FacchineiPang.Chapter03.definition_3_1_2` and
  `FacchineiPang.Chapter03.stronglyBouligandDifferentiable` define both forms of differentiability.
* `FacchineiPang.Chapter03.proposition_3_1_3` gives the normalized approximation error limit.

## Deviations from the source

* **Typo.** Theorem 3.1.1 prints the range dimension as the dimension of the domain.
  The domain is an open subset of $\mathbb R^n$ and the range is $\mathbb R^m$.

## Implementation notes

* A function on an open domain is represented by an ambient function. Its behavior on a
  neighborhood of every domain point is determined by the restriction to the domain.
* Example 3.1.4 uses `ℝ × ℝ` for the real plane. Its product norm and the Euclidean norm
  give the same notions of differentiability and local Lipschitz continuity.
-/

namespace FacchineiPang.Chapter03

open Filter MeasureTheory Set
open scoped Topology

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- **Theorem 3.1.1** of [facchinei2003finite] (Rademacher's theorem). Let
$\mathcal D\subseteq\mathbb R^n$ be open and $f:\mathcal D\to\mathbb R^m$ be locally Lipschitz.
Let $\Omega$ be the set of points of $\mathcal D$ where $f$ is Fréchet differentiable.
Then $\mathcal D\setminus\Omega$ has Lebesgue measure zero and
$\mathcal D\subseteq\overline\Omega$.

**Typo.** The displayed type of $f$ in the source places $\mathcal D$ in $\mathbb R^m$.
The prose specifies that $\mathcal D$ is open in $\mathbb R^n$, which is the domain here.
-/
theorem theorem_3_1_1 {domain : Set E} (hopen : IsOpen domain)
    {f : E → F} (hf : LocallyLipschitzOn domain f) :
    let Ω := {x ∈ domain | DifferentiableAt ℝ f x}
    volume (domain \ Ω) = 0 ∧ domain ⊆ closure Ω := by
  let Ω := {x ∈ domain | DifferentiableAt ℝ f x}
  change volume (domain \ Ω) = 0 ∧ domain ⊆ closure Ω
  have hAE := hf.ae_differentiableAt_of_isOpen (μ := volume) hopen
  constructor
  · have he : domain \ Ω = {x | ¬ (x ∈ domain → DifferentiableAt ℝ f x)} := by
      ext x
      simp only [Ω, Set.mem_sdiff, mem_ofPred_eq, Classical.not_imp]
      tauto
    rw [he]
    exact ae_iff.mp hAE
  · have hd := Measure.dense_of_ae hAE
    intro x hx
    apply mem_closure_iff.2
    intro U hU hxU
    obtain ⟨y, ⟨hyU, hyd⟩, hy⟩ := hd.inter_open_nonempty (U ∩ domain)
      (hU.inter hopen) ⟨x, hxU, hx⟩
    exact ⟨y, hyU, hyd, hy hyd⟩

/-- **Definition 3.1.2** of [facchinei2003finite]. A function $f:\mathcal D\to\mathbb R^m$
is **Bouligand differentiable** at a point $x$ of its open domain if it is Lipschitz
on a neighborhood of $x$ and has a right directional derivative at $x$ in every direction.
-/
abbrev definition_3_1_2 (domain : Set E) (_hopen : IsOpen domain) (f : E → F) (x : E) : Prop :=
  x ∈ domain ∧ BouligandDifferentiableAt f x

/-- **Definition 3.1.2** of [facchinei2003finite], strong Bouligand differentiability.
At $x\in\mathcal D$ the **strong Bouligand derivative** gives a Bouligand approximation whose
error differences divided by the distance between their two arguments tend to zero as
both arguments tend to $x$. -/
abbrev stronglyBouligandDifferentiable (domain : Set E) (_hopen : IsOpen domain)
    (f : E → F) (x : E) : Prop :=
  x ∈ domain ∧ StronglyBouligandDifferentiableAt f x

/-- **Definition 3.1.2** of [facchinei2003finite], Bouligand differentiability near a point.
A function is Bouligand differentiable near $x$ if it is Bouligand differentiable at every
point of a neighborhood of $x$ contained in its domain. -/
abbrev bouligandDifferentiableNear (domain : Set E) (hopen : IsOpen domain)
    (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, definition_3_1_2 domain hopen f y

/-- **Proposition 3.1.3** of [facchinei2003finite]. For a Bouligand differentiable function
$f$, the normalized error
$\bigl(f(y)-f(x)-f'(x;y-x)\bigr)/\|y-x\|$ tends to zero as $y\ne x$ tends to $x$. -/
theorem proposition_3_1_3 {domain : Set E} (hopen : IsOpen domain) {f : E → F} {x : E}
    (hx : definition_3_1_2 domain hopen f x) :
    Tendsto (fun y ↦ ‖y - x‖⁻¹ • (f y - f x - bouligandDerivative f x (y - x)))
      (𝓝[≠] x) (𝓝 0) :=
  hx.2.hasBouligandDerivativeAt.tendsto_normalized_error

/-- **Example 3.1.4** of [facchinei2003finite]. The minimum of two real coordinates is
continuously differentiable off the diagonal. At $(a,a)$ its strong Bouligand derivative
in direction $(c,d)$ is $\min(c,d)$. -/
theorem example_3_1_4 (a b : ℝ) :
    (a ≠ b → ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ min p.1 p.2) (a, b)) ∧
      HasStrongBouligandDerivativeAt (fun p : ℝ × ℝ ↦ min p.1 p.2)
        (fun p : ℝ × ℝ ↦ min p.1 p.2) (a, a) :=
  ⟨contDiffAt_min_of_ne, hasStrongBouligandDerivativeAt_min_diag a⟩

end FacchineiPang.Chapter03
