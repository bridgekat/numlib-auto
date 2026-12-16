/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter10.Section02.NetworkPreconditioner

/-!
# Ye, Section 10.7: Exercise 10.1, eigenvalue bounds for network preconditioning

This module proves Exercise 10.1 of [ye1997interior]. Let $A$ be the reduced node-arc incidence
matrix of a network with $m + 1$ nodes, and let the selected arcs $\pi$ contain a spanning tree with
$D_{ii} \ge \beta \ge D_{jj}$ for $i \in \pi$, $j \notin \pi$. Then
$$A_\pi D_\pi^2 A_\pi^T \succeq \beta^2 m^{-2} I, \qquad
  A D^2 A^T - A_\pi D_\pi^2 A_\pi^T \preceq 2\beta^2 m\, I.$$
The upper estimate uses a bound on the number of omitted arcs incident to each node.

## Main results

* Exercise 10.1, `Ye.exercise_10_1`: both spectral inequalities for loopless networks with at most
  one arc between any two nodes.

## Deviations from the source

* **Exercise 10.1** (typo). The source prints the bounds $\beta m^{-2}$ and $2\beta m$; since the
  normal matrix uses $D^2$, they are $\beta^2 m^{-2}$ and $2\beta^2 m$. See `Ye.exercise_10_1`.
* **Exercise 10.1** (reading). The network is loopless with at most one arc between any two nodes.
  See `Ye.exercise_10_1`.
-/

open Matrix
open scoped Matrix MatrixOrder

namespace Ye

variable {m e : Type*} [Fintype m] [DecidableEq m] [Fintype e] [DecidableEq e]

/-- The number of arc incidences at a vertex in the omitted arc set.
A loop counts twice. -/
def networkOmittedDegree (tail head : e → Option m) (π : Finset e) (v : Option m) : ℕ :=
  (πᶜ.filter (fun a => tail a = v)).card + (πᶜ.filter (fun a => head a = v)).card

omit [Fintype e] [DecidableEq e] in
private theorem network_endpoint_sum (endp : e → Option m) (T : Finset e) (q : Option m → ℝ) :
    ∑ a ∈ T, q (endp a) ^ 2 =
      ∑ v : Option m, ((T.filter (fun a => endp a = v)).card : ℝ) * q v ^ 2 := by
  calc
    _ = ∑ a ∈ T, ∑ v : Option m, if endp a = v then q v ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      simp
    _ = ∑ v : Option m, ∑ a ∈ T, if endp a = v then q v ^ 2 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]

omit [Fintype e] in
/-- The lower spectral estimate in **Exercise 10.1** of [ye1997interior],
with the squared weight threshold required by Equation (10.5). -/
theorem exercise_10_1_selected_lower [Nonempty m] (tail head : e → Option m) (π : Finset e)
    (d : e → ℝ) {β : ℝ} (hβ : 0 < β)
    (hspan : LinearIndependent ℝ (selectedNetworkIncidence tail head π))
    (hweight : ∀ a ∈ π, β ≤ d a) :
    (β ^ 2 / (Fintype.card m : ℝ) ^ 2) • (1 : Matrix m m ℝ) ≤
      selectedNetworkNormal tail head π d := by
  let P := selectedNetworkNormal tail head π d
  let M : ℝ := Fintype.card m
  let c := β ^ 2 / M ^ 2
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : P.PosSemidef :=
    (selectedNetworkNormal_posDef tail head π d hspan
      (fun a ha => hβ.trans_le (hweight a ha))).posSemidef
  have hcone : (c • (1 : Matrix m m ℝ)).PosSemidef := Matrix.PosSemidef.one.smul (by positivity)
  apply Matrix.le_iff.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hpos.isHermitian.sub hcone.isHermitian)
  intro x
  have hconn := selectedNetworkGraph_connected tail head π hspan
  let q (v : Option m) := v.elim 0 x
  let f (a : e) := (q (head a) - q (tail a)) ^ 2
  let K := ∑ a ∈ π, f a
  have hcoord (i : m) : (x i) ^ 2 ≤ M * K := by
    have he := selectedNetwork_diff_sq_le tail head π hconn q none (some i)
    change (q (some i) - q none) ^ 2 ≤ M * K at he
    simpa only [show q (some i) = x i from rfl, show q none = 0 from rfl, sub_zero] using he
  have hxs : ∑ i, (x i) ^ 2 ≤ M ^ 2 * K := by
    have he := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hcoord i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
    change ∑ i, (x i) ^ 2 ≤ M * (M * K) at he
    rwa [pow_two, mul_assoc]
  have hPq : x ⬝ᵥ (P *ᵥ x) = ∑ a ∈ π, d a ^ 2 * f a := by
    unfold P selectedNetworkNormal selectedNetworkIncidence
    rw [scaledNormalMatrix_dotProduct]
    simp only [reducedNetworkIncidence_transpose_mulVec]
    exact Finset.sum_coe_sort π (fun a => d a ^ 2 * f a)
  have hc : c * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ (P *ᵥ x) := by
    rw [hPq]
    calc
      _ ≤ c * (M ^ 2 * K) := mul_le_mul_of_nonneg_left hxs (by positivity)
      _ = β ^ 2 * K := by
        dsimp only [c]
        rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hM.ne')]
      _ ≤ _ := by
        unfold K
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hβ.le (hweight a ha) 2) (sq_nonneg _)
  have hdot : x ⬝ᵥ x = ∑ i, (x i) ^ 2 := by simp only [dotProduct, pow_two]
  change 0 ≤ star x ⬝ᵥ ((P - c • (1 : Matrix m m ℝ)) *ᵥ x)
  simpa only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, hdot, sub_nonneg] using hc

/-- The upper spectral estimate in **Exercise 10.1** of [ye1997interior].
If each non-ground vertex has at most (m) omitted arc incidences, the
omitted matrix is bounded by (2eta^2m I). -/
theorem exercise_10_1_omitted_upper (tail head : e → Option m) (π : Finset e) (d : e → ℝ)
    {β : ℝ} (hweight : ∀ a ∉ π, 0 ≤ d a ∧ d a ≤ β)
    (hdegree : ∀ i : m, networkOmittedDegree tail head π (some i) ≤ Fintype.card m) :
    scaledNormalMatrix (reducedNetworkIncidence tail head) d -
      selectedNetworkNormal tail head π d ≤
        (2 * β ^ 2 * (Fintype.card m : ℝ)) • (1 : Matrix m m ℝ) := by
  let P := selectedNetworkNormal tail head π d
  let M := scaledNormalMatrix (reducedNetworkIncidence tail head) d
  let c := 2 * β ^ 2 * (Fintype.card m : ℝ)
  have hM : M.PosSemidef := scaledNormalMatrix_posSemidef _ _
  have hP : P.PosSemidef := scaledNormalMatrix_posSemidef _ _
  have hcone : (c • (1 : Matrix m m ℝ)).PosSemidef := Matrix.PosSemidef.one.smul (by positivity)
  apply Matrix.le_iff.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hcone.isHermitian.sub (hM.isHermitian.sub hP.isHermitian))
  intro x
  let q (v : Option m) := v.elim 0 x
  let f (a : e) := d a ^ 2 * (q (head a) - q (tail a)) ^ 2
  have hPq : x ⬝ᵥ (P *ᵥ x) = ∑ a ∈ π, f a := by
    unfold P selectedNetworkNormal selectedNetworkIncidence
    rw [scaledNormalMatrix_dotProduct]
    simp only [reducedNetworkIncidence_transpose_mulVec]
    exact Finset.sum_coe_sort π f
  have hMq : x ⬝ᵥ (M *ᵥ x) = (∑ a ∈ π, f a) + ∑ b ∈ πᶜ, f b := by
    unfold M
    rw [scaledNormalMatrix_dotProduct, Finset.sum_add_sum_compl π f]
    simp only [f, q, reducedNetworkIncidence_transpose_mulVec]
  have hterm (a : e) (ha : a ∈ πᶜ) : f a ≤ 2 * β ^ 2 * (q (tail a) ^ 2 + q (head a) ^ 2) := by
    have ha' := hweight a (Finset.mem_compl.mp ha)
    have hdiff : (q (head a) - q (tail a)) ^ 2 ≤ 2 * (q (tail a) ^ 2 + q (head a) ^ 2) := by
      nlinarith only [sq_nonneg (q (head a) + q (tail a))]
    calc
      f a ≤ β ^ 2 * (q (head a) - q (tail a)) ^ 2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ha'.1 ha'.2 2) (sq_nonneg _)
      _ ≤ β ^ 2 * (2 * (q (tail a) ^ 2 + q (head a) ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiff (sq_nonneg _)
      _ = _ := by ring
  have hsum : (∑ a ∈ πᶜ, f a) ≤ c * ∑ i, (x i) ^ 2 := by
    calc
      _ ≤ ∑ a ∈ πᶜ, 2 * β ^ 2 * (q (tail a) ^ 2 + q (head a) ^ 2) := Finset.sum_le_sum hterm
      _ = 2 * β ^ 2 * ∑ v, (networkOmittedDegree tail head π v : ℝ) * (q v) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, network_endpoint_sum,
          network_endpoint_sum, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [networkOmittedDegree, Nat.cast_add, add_mul]
      _ ≤ c * ∑ i, (x i) ^ 2 := by
        dsimp only [c]
        rw [Fintype.sum_option, mul_assoc (2 * β ^ 2) (Fintype.card m : ℝ)]
        simp only [q, Option.elim, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (hdegree i)) (sq_nonneg _)
  have hdot : x ⬝ᵥ x = ∑ i, (x i) ^ 2 := by simp only [dotProduct, pow_two]
  change 0 ≤ star x ⬝ᵥ ((c • (1 : Matrix m m ℝ) - (M - P)) *ᵥ x)
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, hdot, hMq, hPq]
  linarith only [hsum]


/-- The omitted degree bound of the exercise holds when the network has
no loops and at most one arc per unordered pair of vertices. -/
theorem networkOmittedDegree_le_of_simple (tail head : e → Option m) (π : Finset e)
    (hloop : ∀ a, tail a ≠ head a)
    (hsimple : ∀ a b, ((tail a = tail b ∧ head a = head b) ∨
      (tail a = head b ∧ head a = tail b)) → a = b) (v : Option m) :
    networkOmittedDegree tail head π v ≤ Fintype.card m := by
  let T : Finset e := πᶜ.filter (fun a => tail a = v)
  let H : Finset e := πᶜ.filter (fun a => head a = v)
  let U : Finset (Option m) := Finset.univ.erase v
  let f (a : e) := if tail a = v then head a else tail a
  have hdisj : Disjoint T H := by
    apply Finset.disjoint_left.mpr
    intro a ht hh
    exact hloop a ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hh).2.symm)
  have hinc (a : e) (ha : a ∈ T ∪ H) : tail a = v ∨ head a = v := by
    rcases Finset.mem_union.mp ha with hT | hH
    · exact Or.inl (Finset.mem_filter.mp hT).2
    · exact Or.inr (Finset.mem_filter.mp hH).2
  have hmap (a : e) (ha : a ∈ T ∪ H) : f a ∈ U := by
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    by_cases ht : tail a = v
    · simp only [f, ite_eq_left ht]
      exact fun hh => hloop a (ht.trans hh.symm)
    · simp only [f, ite_eq_right ht]
      exact ht
  have hinj : Set.InjOn f (↑(T ∪ H) : Set e) := by
    intro a ha b hb he
    by_cases hta : tail a = v <;> by_cases htb : tail b = v
    · simp only [f, ite_eq_left hta, ite_eq_left htb] at he
      exact hsimple a b (Or.inl ⟨hta.trans htb.symm, he⟩)
    · have hhb := (hinc b hb).resolve_left htb
      simp only [f, ite_eq_left hta, ite_eq_right htb] at he
      exact hsimple a b (Or.inr ⟨hta.trans hhb.symm, he⟩)
    · have hha := (hinc a ha).resolve_left hta
      simp only [f, ite_eq_right hta, ite_eq_left htb] at he
      exact hsimple a b (Or.inr ⟨he, hha.trans htb.symm⟩)
    · have hha := (hinc a ha).resolve_left hta
      have hhb := (hinc b hb).resolve_left htb
      simp only [f, ite_eq_right hta, ite_eq_right htb] at he
      exact hsimple a b (Or.inl ⟨he, hha.trans hhb.symm⟩)
  have hcard := Finset.card_le_card_of_injOn f hmap hinj
  have hU : U.card = Fintype.card m := by
    dsimp only [U]
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_option]
    omega
  change T.card + H.card ≤ Fintype.card m
  rw [← Finset.card_union_of_disjoint hdisj, ← hU]
  exact hcard

/-- **Exercise 10.1** of [ye1997interior]. Let $A$ be the incidence matrix of a network with $m + 1$
nodes and one row deleted, with $m \ge 1$, no loops and at most one arc between any two nodes. Let
$\beta > 0$, let the rows of the selected columns $A_\pi$ be independent, and let $D_{ii} \ge \beta$
for $i \in \pi$ and $0 \le D_{jj} \le \beta$ for $j \notin \pi$. Then
$$\frac{\beta^2}{m^2} I \preceq A_\pi D_\pi^2 A_\pi^T \quad\text{and}\quad
  A D^2 A^T - A_\pi D_\pi^2 A_\pi^T \preceq 2\beta^2 m\, I.$$

**Typo.** The source prints $\beta m^{-2}$ and $2\beta m$. The matrices are quadratic in $D$, so the
threshold enters squared.

**Reading.** The source does not say whether the network may have loops or parallel arcs. The
exercise is stated for loopless networks with at most one arc between any two nodes, as for
Theorem 10.1. -/
theorem exercise_10_1 [Nonempty m] (tail head : e → Option m) (π : Finset e)
    (d : e → ℝ) {β : ℝ} (hβ : 0 < β)
    (hspan : LinearIndependent ℝ (selectedNetworkIncidence tail head π))
    (hselected : ∀ a ∈ π, β ≤ d a) (homitted : ∀ a ∉ π, 0 ≤ d a ∧ d a ≤ β)
    (hloop : ∀ a, tail a ≠ head a)
    (hsimple : ∀ a b, ((tail a = tail b ∧ head a = head b) ∨
      (tail a = head b ∧ head a = tail b)) → a = b) :
    (β ^ 2 / (Fintype.card m : ℝ) ^ 2) • (1 : Matrix m m ℝ) ≤
        selectedNetworkNormal tail head π d ∧
      scaledNormalMatrix (reducedNetworkIncidence tail head) d -
          selectedNetworkNormal tail head π d ≤
        (2 * β ^ 2 * (Fintype.card m : ℝ)) • (1 : Matrix m m ℝ) :=
  ⟨exercise_10_1_selected_lower tail head π d hβ hspan hselected,
    exercise_10_1_omitted_upper tail head π d homitted
      (fun i => networkOmittedDegree_le_of_simple tail head π hloop hsimple (some i))⟩

end Ye
