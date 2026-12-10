/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.ClosedBall
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section01

/-!
# A projection example and the Bouligand chain rule

Section 3.1 of [facchinei2003finite] studies the joint dependence of projection onto a disk
on its radius and input vector. It also gives the chain rule for Bouligand derivatives and a
strong chain rule with a strictly Fréchet differentiable outer function.

## Main results

* `FacchineiPang.Chapter03.example_3_1_5` gives the regularity of the disk projection.
* `FacchineiPang.Chapter03.proposition_3_1_6_a` and
  `FacchineiPang.Chapter03.proposition_3_1_6_b` give the two chain rules.
-/

namespace FacchineiPang.Chapter03

open Set

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Triple" => WithLp 2 (ℝ × Plane)

/-- **Example 3.1.5** of [facchinei2003finite]. The projection of a planar vector $x$ onto
the disk of radius $r_+=\max(0,r)$ is $\min(r_+/\|x\|,1)x$. The value at $x=0$ is zero.
As a map of the Euclidean triple $(r,x_1,x_2)$, it is globally Lipschitz and Bouligand
differentiable everywhere. -/
theorem example_3_1_5 :
    let φ : Triple → Plane := fun p ↦ radialBallProjection (WithLp.ofLp p)
    (∃ K : NNReal, LipschitzWith K φ) ∧ ∀ p, BouligandDifferentiableAt φ p := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Plane).toContinuousLinearMap
  change (∃ K : NNReal, LipschitzWith K (radialBallProjection ∘ L)) ∧
    ∀ p, BouligandDifferentiableAt (radialBallProjection ∘ L) p
  refine ⟨⟨_, lipschitzWith_radialBallProjection.comp L.lipschitzWith⟩, fun p ↦ ?_⟩
  exact (bouligandDifferentiableAt_radialBallProjection (L p)).comp (f := L)
    ⟨L, L.hasStrictFDerivAt.hasStrongBouligandDerivativeAt.1⟩

variable {n m k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)
local notation "G" => EuclideanSpace ℝ (Fin k)

/-- **Proposition 3.1.6(a)** of [facchinei2003finite]. Let $f$ and $g$ be maps between Euclidean
spaces with open domains $\mathcal D$ and $\mathcal D'$ such that
$f(\mathcal D)\subseteq\mathcal D'$. If $f$ is Bouligand differentiable at
$x\in\mathcal D$ and $g$ is Bouligand differentiable at $f(x)\in\mathcal D'$, then
$g\circ f$ is Bouligand differentiable at $x$ with derivative
$(g\circ f)'(x;d)=g'(f(x);f'(x;d))$ for every $d$. -/
theorem proposition_3_1_6_a {domain : Set E} {target : Set F}
    (hopen : IsOpen domain) (htopen : IsOpen target) {f : E → F} {g : F → G} {x : E}
    (_hmap : MapsTo f domain target) (hf : definition_3_1_2 domain hopen f x)
    (hg : definition_3_1_2 target htopen g (f x)) :
    definition_3_1_2 domain hopen (g ∘ f) x ∧
      ∀ d, bouligandDerivative (g ∘ f) x d =
        bouligandDerivative g (f x) (bouligandDerivative f x d) := by
  have h := hg.2.hasBouligandDerivativeAt.comp hf.2.hasBouligandDerivativeAt
  exact ⟨⟨hf.1, ⟨_, h⟩⟩, fun d ↦ congrFun h.bouligandDerivative_eq d⟩

/-- **Proposition 3.1.6(b)** of [facchinei2003finite]. Let $f$ and $g$ be maps between Euclidean
spaces with open domains $\mathcal D$ and $\mathcal D'$ such that
$f(\mathcal D)\subseteq\mathcal D'$. If $f$ is strongly Bouligand differentiable at
$x\in\mathcal D$ and $g$ is strictly Fréchet differentiable at $f(x)\in\mathcal D'$,
then $g\circ f$ is strongly Bouligand differentiable at $x$. -/
theorem proposition_3_1_6_b {domain : Set E} {target : Set F}
    (hopen : IsOpen domain) (htopen : IsOpen target) {f : E → F} {g : F → G} {x : E}
    (_hmap : MapsTo f domain target) (hf : stronglyBouligandDifferentiable domain hopen f x)
    (_hg : definition_3_1_2 target htopen g (f x)) {L : F →L[ℝ] G}
    (hL : HasStrictFDerivAt g L (f x)) :
    stronglyBouligandDifferentiable domain hopen (g ∘ f) x := by
  obtain ⟨hx, D, hD⟩ := hf
  exact ⟨hx, L ∘ D, hD.comp_hasStrictFDerivAt hL⟩

end FacchineiPang.Chapter03
