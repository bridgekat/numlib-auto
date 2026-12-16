/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.NoZeroSMulDivisors.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Polarization of symmetric multilinear maps

Let $R$ be a commutative ring, $M$ and $N$ modules over $R$, and $A : M^n \to N$ a multilinear map
that is symmetric: $A(v \circ \tau) = A(v)$ for every permutation $\tau$ of $\{0, \dots, n-1\}$.
The **polarization identity** recovers $A$ from its diagonal $x \mapsto A[x]^n = A(x, \dots, x)$:
$$n!\, A(v_1, \dots, v_n) = \sum_{S \subseteq \{1, \dots, n\}} (-1)^{n - |S|}\,
  A\Big[\sum_{i \in S} v_i\Big]^n.$$
Hence, when $n!$ is not a zero divisor on $N$, a symmetric multilinear map whose diagonal vanishes
on a submodule $V$ vanishes on $V^n$.

## Main results

* `MultilinearMap.factorial_smul_eq_sum_apply_diagonal`: the polarization identity.
* `MultilinearMap.eq_zero_of_apply_diagonal_eq_zero`: a symmetric multilinear map is determined on
  $V^n$ by its diagonal on $V$.
-/

open Finset
open scoped Nat

/-- Inclusion–exclusion over supersets: for a finite set $T \subseteq \alpha$,
$$\sum_{T \subseteq S \subseteq \alpha} (-1)^{|\alpha \setminus S|} =
  \begin{cases} 1 & T = \alpha, \\ 0 & \text{otherwise.} \end{cases}$$ -/
theorem Finset.sum_superset_neg_one_pow_card_compl {α : Type*} [Fintype α] [DecidableEq α]
    (T : Finset α) :
    ∑ S ∈ (univ : Finset α).powerset with T ⊆ S, (-1 : ℤ) ^ #Sᶜ = if T = univ then 1 else 0 := by
  have h : ∑ S ∈ (univ : Finset α).powerset with T ⊆ S, (-1 : ℤ) ^ #Sᶜ =
      ∑ C ∈ Tᶜ.powerset, (-1 : ℤ) ^ #C :=
    Finset.sum_nbij' (fun S => Sᶜ) (fun C => Cᶜ)
      (fun S hS => by simpa using (mem_filter.1 hS).2)
      (fun C hC => by simpa [subset_compl_comm] using hC)
      (fun S _ => compl_compl S) (fun C _ => compl_compl C) (fun _ _ => rfl)
  rw [h, sum_powerset_neg_one_pow_card]
  simp

namespace MultilinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {n : ℕ}

/-- The **polarization identity**. Let $A : M^n \to N$ be a symmetric multilinear map over a
commutative ring and $v \in M^n$. Then
$$n!\, A(v) = \sum_{S \subseteq \{0, \dots, n-1\}} (-1)^{n - |S|}\,
  A\Big[\sum_{i \in S} v_i\Big]^n.$$ -/
theorem factorial_smul_eq_sum_apply_diagonal
    (A : MultilinearMap (RingHom.id R) (fun _ : Fin n => M) N)
    (hA : ∀ (τ : Equiv.Perm (Fin n)) (v : Fin n → M), A (v ∘ τ) = A v) (v : Fin n → M) :
    n ! • A v = ∑ S ∈ (univ : Finset (Fin n)).powerset,
      (-1 : ℤ) ^ (n - S.card) • A (fun _ => ∑ i ∈ S, v i) := by
  classical
  -- Expand each diagonal value over the maps $r : \mathrm{Fin}\,n \to S$.
  have hexp : ∀ S : Finset (Fin n), A (fun _ => ∑ i ∈ S, v i) =
      ∑ r : Fin n → Fin n, if univ.image r ⊆ S then A (fun i => v (r i)) else 0 := by
    intro S
    rw [A.map_sum_finset (fun _ i => v i) (fun _ => S), ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext r
    simp [Fintype.mem_piFinset, image_subset_iff]
  -- Exchange the sums; only the surjective maps survive.
  have hsum : ∑ S ∈ (univ : Finset (Fin n)).powerset,
      (-1 : ℤ) ^ (n - S.card) • A (fun _ => ∑ i ∈ S, v i) =
      ∑ r ∈ univ.filter (fun r : Fin n → Fin n => univ.image r = univ), A (fun i => v (r i)) := by
    simp_rw [hexp, smul_sum, smul_ite, smul_zero]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_filter, ← sum_smul]
    have hc : ∀ S : Finset (Fin n), n - #S = #Sᶜ := fun S => by
      rw [card_compl, Fintype.card_fin]
    simp_rw [hc, sum_superset_neg_one_pow_card_compl]
    split_ifs <;> simp
  -- The surjective self-maps of `Fin n` are the permutations.
  have hperm : ∑ r ∈ univ.filter (fun r : Fin n → Fin n => univ.image r = univ),
      A (fun i => v (r i)) = ∑ τ : Equiv.Perm (Fin n), A (v ∘ τ) := by
    refine (sum_bij (fun (τ : Equiv.Perm (Fin n)) _ => ⇑τ) (fun τ _ => ?_)
      (fun τ _ τ' _ h => Equiv.coe_fn_injective h)
      (fun r hr => ?_) (fun _ _ => rfl)).symm
    · simp [image_univ_equiv]
    · have hs : Function.Surjective r := by
        intro j
        have : j ∈ univ.image r := by rw [(mem_filter.1 hr).2]; exact mem_univ j
        simpa using this
      have hb : Function.Bijective r := ⟨Finite.injective_iff_surjective.2 hs, hs⟩
      exact ⟨Equiv.ofBijective r hb, mem_univ _, rfl⟩
  rw [hsum, hperm]
  simp [hA, Fintype.card_perm]

/-- A symmetric multilinear map is determined by its diagonal. Let $A : M^n \to N$ be symmetric,
let $n!$ not be a zero divisor on $N$, and let $V \subseteq M$ be a submodule with
$A[x]^n = 0$ for every $x \in V$. Then $A(v) = 0$ for every $v \in V^n$. -/
theorem eq_zero_of_apply_diagonal_eq_zero [NoZeroSMulDivisors ℕ N]
    (A : MultilinearMap (RingHom.id R) (fun _ : Fin n => M) N)
    (hA : ∀ (τ : Equiv.Perm (Fin n)) (v : Fin n → M), A (v ∘ τ) = A v) (V : Submodule R M)
    (hV : ∀ x ∈ V, A (fun _ => x) = 0) {v : Fin n → M} (hv : ∀ i, v i ∈ V) : A v = 0 := by
  have h := A.factorial_smul_eq_sum_apply_diagonal hA v
  rw [sum_eq_zero fun S _ => by rw [hV _ (V.sum_mem fun i _ => hv i), smul_zero]] at h
  exact (smul_eq_zero.1 h).resolve_left (Nat.factorial_ne_zero n)

end MultilinearMap
