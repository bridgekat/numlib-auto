import Mathlib.FieldTheory.Minpoly.Field

/-!
# Minimal polynomials on invariant subspaces

The minimal polynomial of an endomorphism on an invariant subspace is the minimal polynomial of
its restriction to that subspace. Its multiples are precisely the polynomials whose evaluation
annihilates the subspace.

## Main definitions

* `LinearMap.minpolyOn`: the minimal polynomial of the restricted endomorphism.

## Main results

* `LinearMap.minpolyOn_dvd_iff`: characterization by annihilation on the subspace.
-/

open Polynomial

namespace LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The minimal polynomial of $A$ on its invariant subspace $W$ is the minimal polynomial
of $A$ restricted to $W$. -/
noncomputable def minpolyOn (A : Module.End K V) (W : Submodule K V)
    (hW : Set.MapsTo A W W) : K[X] :=
  minpoly K (A.restrict hW)

/-- Applying $p$ to the restriction of $A$ to $W$ agrees with applying $p(A)$ in the ambient
space and taking the resulting vector in $W$. -/
private theorem coe_aeval_restrict (A : Module.End K V) {W : Submodule K V}
    (hW : Set.MapsTo A W W) (p : K[X]) (v : W) :
    ((aeval (A.restrict hW) p v : W) : V) = aeval A p v := by
  have hpows (n : ℕ) : (((A.restrict hW ^ n) v : W) : V) = (A ^ n) (v : V) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ', mul_apply_eq_comp]
      exact congrArg A ih
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, ihp, ihq]
  | monomial n c =>
    simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
      Submodule.coe_smul, hpows]

/-- The minimal polynomial of $A$ on a finite-dimensional invariant subspace $W$ divides $p$
if and only if $p(A)v=0$ for every $v\in W$. -/
theorem minpolyOn_dvd_iff (A : Module.End K V) {W : Submodule K V} [FiniteDimensional K W]
    (hW : Set.MapsTo A W W) {p : K[X]} :
    A.minpolyOn W hW ∣ p ↔ ∀ v ∈ W, aeval A p v = 0 := by
  rw [minpolyOn, minpoly.dvd_iff]
  refine ⟨fun h v hv => ?_, fun h => ?_⟩
  · rw [← coe_aeval_restrict A hW p ⟨v, hv⟩, h]
    rfl
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact (coe_aeval_restrict A hW p v).trans (h v v.property)

end LinearMap
