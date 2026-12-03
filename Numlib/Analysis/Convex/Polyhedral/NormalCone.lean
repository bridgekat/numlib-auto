/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.LinearInequalities
import Numlib.Analysis.Convex.Subdifferential.Defs

/-!
# Normal cones of finite systems of linear constraints

At a feasible point of a polyhedron given by weak linear inequalities and linear equalities,
a normal vector is a linear combination of the equality normals and a nonnegative combination
of the inequality normals. Every inequality with positive slack has coefficient zero.

## Main results

* `ConvexAnalysis.mem_normalCone_halfspaces_iff` gives the formula for finitely many inequalities.
* `ConvexAnalysis.mem_normalCone_linearConstraints_iff` also allows finitely many equalities.

## Proof outline

A normal inequality is a consequence of the defining halfspaces and is tight at the base
point. The multiplier representation of a linear consequence gives nonnegative multipliers.
Tightness forces their weighted slacks to vanish. An equality is the conjunction of two
inequalities with opposite normals, whose multipliers combine by subtraction.
-/

open scoped BigOperators

namespace ConvexAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} [IsCompatiblePairing B.flip]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Let $E$ be a finite-dimensional real normed space and $F$ a real normed space, paired by
$B$ with compatible flip. Let $a_i \in F$ and $\alpha_i \in \mathbb{R}$ for finitely many $i$,
and let $x$ satisfy $B(x,a_i)\le \alpha_i$ for each $i$. A vector $v\in F$ belongs to the
normal cone at $x$ of the intersection of these halfspaces if and only if
$$v=\sum_i \lambda_i a_i,\qquad \lambda_i\ge 0,\qquad
  \lambda_i(\alpha_i-B(x,a_i))=0\quad\text{for every }i$$
for some real coefficients $\lambda_i$. -/
theorem mem_normalCone_halfspaces_iff {a : ι → F} {α : ι → ℝ} {x : E} {v : F}
    (hx : ∀ i, B x (a i) ≤ α i) :
    v ∈ normalCone B {y | ∀ i, B y (a i) ≤ α i} x ↔
      ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ (∑ i, l i • a i = v) ∧
        ∀ i, l i * (α i - B x (a i)) = 0 := by
  simp only [mem_normalCone, Set.mem_ofPred_eq, map_sub, LinearMap.sub_apply, sub_nonpos]
  rw [le_consequence_iff a α v (B x v) ⟨x, hx⟩]
  refine exists_congr fun l => and_congr_right fun hl => and_congr_right fun hsum => ?_
  rw [← hsum, pairing_sum_smul]
  have hslack : ∀ i, 0 ≤ l i * (α i - B x (a i)) :=
    fun i => mul_nonneg (hl i) (sub_nonneg.mpr (hx i))
  have heq : ∑ i, l i * (α i - B x (a i)) =
      (∑ i, l i * α i) - ∑ i, l i * B x (a i) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← sub_nonpos, ← heq]
  have hsum_nonneg : 0 ≤ ∑ i, l i * (α i - B x (a i)) :=
    Finset.sum_nonneg fun i _ => hslack i
  have hsum_zero : (∑ i, l i * (α i - B x (a i))) = 0 ↔
      ∑ i, l i * (α i - B x (a i)) ≤ 0 :=
    ⟨fun h => h.le, fun h => le_antisymm h hsum_nonneg⟩
  rw [← hsum_zero]
  have h := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hslack i) (s := Finset.univ)
  exact ⟨fun hz i => h.mp hz i (Finset.mem_univ i), fun hz => h.mpr fun i _ => hz i⟩

/-- Let $E$ be a finite-dimensional real normed space and $F$ a real normed space paired by
$B$ with compatible flip. Let $a_i,c_j\in F$ and $\alpha_i,\gamma_j\in\mathbb{R}$ for two
finite index sets. At a point $x$ with $B(x,a_i)\le\alpha_i$ and $B(x,c_j)=\gamma_j$ for all
$i,j$, a vector $v\in F$ is normal to the solution set of the system if and only if there
exist real coefficients $\lambda_i$ and $\mu_j$ satisfying
$$v=\sum_j\mu_j c_j+\sum_i\lambda_i a_i,\qquad
  \lambda_i\ge 0,\qquad \lambda_i(\alpha_i-B(x,a_i))=0\quad\text{for every }i.$$ -/
theorem mem_normalCone_linearConstraints_iff {a : ι → F} {α : ι → ℝ} {c : κ → F}
    {γ : κ → ℝ} {x : E} {v : F} (hxi : ∀ i, B x (a i) ≤ α i) (hxe : ∀ j, B x (c j) = γ j) :
    v ∈ normalCone B {y | (∀ i, B y (a i) ≤ α i) ∧ (∀ j, B y (c j) = γ j)} x ↔
      ∃ (l : ι → ℝ) (μ : κ → ℝ), (∀ i, 0 ≤ l i) ∧
        ((∑ j, μ j • c j) + ∑ i, l i • a i = v) ∧
        ∀ i, l i * (α i - B x (a i)) = 0 := by
  let a' : ι ⊕ (κ ⊕ κ) → F := Sum.elim a (Sum.elim c fun j => -c j)
  let α' : ι ⊕ (κ ⊕ κ) → ℝ := Sum.elim α (Sum.elim γ fun j => -γ j)
  have hset (y : E) : (∀ i, B y (a' i) ≤ α' i) ↔
      (∀ i, B y (a i) ≤ α i) ∧ (∀ j, B y (c j) = γ j) := by
    simp only [a', α', Sum.forall, Sum.elim_inl, Sum.elim_inr, map_neg, neg_le_neg_iff]
    exact and_congr_right fun _ =>
      ⟨fun h j => le_antisymm (h.1 j) (h.2 j), fun h => ⟨fun j => (h j).le, fun j => (h j).ge⟩⟩
  have hC : {y | (∀ i, B y (a i) ≤ α i) ∧ (∀ j, B y (c j) = γ j)} =
      {y | ∀ i, B y (a' i) ≤ α' i} :=
    Set.ext fun y => (hset y).symm
  constructor
  · intro hv
    rw [hC, mem_normalCone_halfspaces_iff ((hset x).2 ⟨hxi, hxe⟩)] at hv
    obtain ⟨l, hl, hsum, hslack⟩ := hv
    refine ⟨fun i => l (Sum.inl i), fun j => l (Sum.inr (Sum.inl j)) - l (Sum.inr (Sum.inr j)),
      fun i => hl _, ?_, fun i => hslack (Sum.inl i)⟩
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hsum
    simp only [a', Sum.elim_inl, Sum.elim_inr, smul_neg, Finset.sum_neg_distrib] at hsum
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [sub_eq_add_neg, add_comm]
    exact hsum
  · rintro ⟨l, μ, hl, rfl, hslack⟩
    rw [mem_normalCone]
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    rw [map_sub, LinearMap.sub_apply, sub_nonpos, map_add, map_add,
      pairing_sum_smul, pairing_sum_smul, pairing_sum_smul, pairing_sum_smul]
    simp only [hy.2, hxe]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    have hi := mul_le_mul_of_nonneg_left (hy.1 i) (hl i)
    linarith [hslack i]

end ConvexAnalysis
