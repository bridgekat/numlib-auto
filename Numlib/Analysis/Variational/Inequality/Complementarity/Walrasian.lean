/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Complementarity

/-!
# Walrasian complementarity

The Walrasian model of [facchinei2003finite] uses complementary activity and commodity
slacks. If demand is continuous at zero prices and obeys Walras' law on the nonnegative
orthant, then demand at zero equals the endowment. Consequently zero activity and price
are an equilibrium when activity costs are nonnegative.

## Main definitions

* `Walrasian.IsEquilibrium` describes the two complementarity blocks.

## Main results

* `Walrasian.demand_zero_of_walrasLaw` identifies demand at zero.
* `Walrasian.isEquilibrium_zero_of_walrasLaw` gives equilibrium at zero activity and price.
-/

open Complementarity Set Matrix

namespace Walrasian

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Given technology $A(p)$, demand $d(p)$, activity costs $c$ and endowment $b$, a
**Walrasian equilibrium** is an activity and price pair $(y,p)$ with
$$0\le y\perp c-A(p)p\ge 0,\qquad 0\le p\perp b+A(p)^\mathsf{T}y-d(p)\ge 0.$$
Each block consists of coordinatewise inequalities and orthogonality. -/
noncomputable def IsEquilibrium (A : EuclideanSpace ℝ κ → Matrix ι κ ℝ)
    (d : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (c : EuclideanSpace ℝ ι)
    (b : EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ ι) (p : EuclideanSpace ℝ κ) : Prop := by
  classical
  exact IsNonlinearSolution (fun _ => c - (A p).toEuclideanLin p) y ∧
    IsNonlinearSolution (fun q => b + (A q)ᵀ.toEuclideanLin y - d q) p

/-- Let demand $d$ be continuous on the nonnegative price orthant and let $b$ be the endowment.
If Walras' law $\langle p,d(p)\rangle=\langle p,b\rangle$ holds throughout the orthant,
then $d(0)=b$. On a strictly positive multiple of each coordinate vector the identity
fixes the corresponding demand component, and continuity gives its value at zero. -/
theorem demand_zero_of_walrasLaw {d : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {b : EuclideanSpace ℝ κ} (hd : ContinuousOn d (nonnegOrthant κ))
    (hLaw : ∀ p ∈ nonnegOrthant κ, inner ℝ p (d p) = inner ℝ p b) : d 0 = b := by
  classical
  ext i
  let e := EuclideanSpace.single i (1 : ℝ)
  let ray (t : ℝ) : EuclideanSpace ℝ κ := t • e
  have hray : Continuous ray := continuous_id.smul continuous_const
  have hmaps : MapsTo ray (Ici 0) (nonnegOrthant κ) := by
    intro t ht
    rw [mem_nonnegOrthant_iff]
    intro j
    rw [show ray t j = t * e j by rfl]
    apply mul_nonneg ht
    by_cases hij : j = i
    · subst j
      simp only [e, PiLp.single_eq_same, zero_le_one]
    · simp only [e, PiLp.single_eq_of_ne 2 hij, le_refl]
  have hcont : ContinuousOn (fun t => d (ray t) i) (Ici 0) :=
    (PiLp.continuous_apply 2 (fun _ : κ => ℝ) i).comp_continuousOn
      (hd.comp hray.continuousOn hmaps)
  have hraylaw : EqOn (fun t => d (ray t) i) (fun _ => b i) (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    have hh := hLaw (ray t) (hmaps ht'.le)
    simp only [ray, e, real_inner_smul_left, EuclideanSpace.inner_single_left,
      starRingEnd_apply, star_trivial, one_mul] at hh
    exact mul_left_cancel₀ ht'.ne' hh
  have hEq := hraylaw.of_subset_closure hcont continuousOn_const Ioi_subset_Ici_self (by
    rw [closure_Ioi])
  have h0 : (0 : ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
  simpa only [ray, zero_smul] using hEq h0

/-- Let demand be continuous on the nonnegative orthant and satisfy Walras' law there.
If activity costs are nonnegative, then zero activity with zero prices is a Walrasian
equilibrium for any technology matrix-valued function. -/
theorem isEquilibrium_zero_of_walrasLaw {A : EuclideanSpace ℝ κ → Matrix ι κ ℝ}
    {d : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {c : EuclideanSpace ℝ ι}
    {b : EuclideanSpace ℝ κ} (hd : ContinuousOn d (nonnegOrthant κ))
    (hLaw : ∀ p ∈ nonnegOrthant κ, inner ℝ p (d p) = inner ℝ p b)
    (hc : c ∈ nonnegOrthant ι) :
    IsEquilibrium A d c b 0 0 := by
  have hc' := mem_nonnegOrthant_iff.mp hc
  have hd₀ := demand_zero_of_walrasLaw hd hLaw
  rw [IsEquilibrium, isNonlinearSolution_iff, isNonlinearSolution_iff]
  simp only [map_zero, PiLp.zero_apply, sub_zero, add_zero, hd₀, sub_self, mul_zero,
    zero_mul, le_refl, true_and, and_true]
  exact ⟨hc', fun _ => trivial⟩

end Walrasian
