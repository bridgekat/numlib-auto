/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Order
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import NumlibSurface.Texts.Ye.Chapter10.Section02

/-!
# Ye, Section 10.2.4: Network preconditioning

This module proves Theorem 10.1 of [ye1997interior]. Let $A$ be the node-arc incidence matrix of a
network with $m + 1$ nodes and one row deleted, let $D$ be a positive diagonal scale, and let the
selected arcs $\pi$ contain a basis of $A$ with $D_{ii} \ge D_{jj}$ for $i \in \pi$, $j \notin \pi$.
Then the preconditioned normal matrix
$N = (A_\pi D_\pi^2 A_\pi^T)^{-1/2} (A D^2 A^T) (A_\pi D_\pi^2 A_\pi^T)^{-1/2}$ satisfies
$$I \preceq N \preceq (2m^3 + 1) I.$$
The upper bound holds for networks with at most one arc for each ordered pair of endpoints, and more
generally whenever at most $2m^2$ arcs are omitted.

## Main definitions

* `Ye.reducedNetworkIncidence`: the incidence matrix with the ground row indexed by `none` deleted.
* `Ye.networkPreconditionedNormal`: the matrix $N$.

## Main results

* Theorem 10.1, `Ye.theorem_10_1`: the Loewner bounds for loopless networks without parallel arcs.
* `Ye.theorem_10_1_of_arc_count`: the same bounds when at most $2m^2$ arcs are omitted.
* `Ye.theorem_10_1_parallel_arc_counterexample`: the upper bound fails with parallel arcs.

## Deviations from the source

* **Theorem 10.1** (correction). The upper bound $(2m^3 + 1)I$ needs a bound on the number of
  omitted arcs; it fails for parallel arcs. See `Ye.theorem_10_1_parallel_arc_counterexample`.
-/

open Matrix
open scoped Matrix MatrixOrder

namespace Ye

variable {m e : Type*}

/-- The grounded node-incidence matrix of a directed network. Each column
is the head indicator minus the tail indicator, with the ground removed. -/
def reducedNetworkIncidence [DecidableEq m] (tail head : e → Option m) : Matrix m e ℝ :=
  Matrix.of fun i a =>
    (if head a = some i then 1 else 0) - (if tail a = some i then 1 else 0)

private theorem networkIndicator_dot [Fintype m] [DecidableEq m]
    (v : Option m) (x : m → ℝ) :
    (∑ i, (if v = some i then (1 : ℝ) else 0) * x i) = v.elim 0 x := by
  cases v with
  | none => simp
  | some i => simp

/-- Multiplying by the transposed incidence matrix gives differences of
vertex potentials, with the potential at the ground set to zero. -/
theorem reducedNetworkIncidence_transpose_mulVec [Fintype m] [DecidableEq m]
    (tail head : e → Option m) (x : m → ℝ) (a : e) :
    ((reducedNetworkIncidence tail head)ᵀ *ᵥ x) a =
      (head a).elim 0 x - (tail a).elim 0 x := by
  simp only [reducedNetworkIncidence, mulVec, dotProduct, transpose_apply, of_apply, sub_mul,
    Finset.sum_sub_distrib, networkIndicator_dot]

/-- The incidence matrix restricted to the selected arcs. -/
def selectedNetworkIncidence [DecidableEq m] (tail head : e → Option m) (π : Finset e) :
    Matrix m π ℝ :=
  reducedNetworkIncidence (fun a : π => tail a) (fun a : π => head a)

/-- The undirected graph obtained from the selected arcs, ignoring loops and
parallel copies for purposes of reachability. -/
def selectedNetworkGraph (tail head : e → Option m) (π : Finset e) : SimpleGraph (Option m) where
  Adj u v := u ≠ v ∧ ∃ a ∈ π, (tail a = u ∧ head a = v) ∨ (head a = u ∧ tail a = v)
  symm := by
    constructor
    intro u v h
    obtain ⟨a, ha, ha'⟩ := h.2
    exact ⟨h.1.symm, a, ha, ha'.elim (fun hh => Or.inr ⟨hh.2, hh.1⟩)
      (fun hh => Or.inl ⟨hh.2, hh.1⟩)⟩
  loopless := by
    constructor
    intro u h
    exact h.1 rfl

/-- If the selected incidence rows are independent, the selected arc graph
is connected. Otherwise the indicator of the vertices unreachable from
the ground is a nonzero vector in the transpose kernel. -/
theorem selectedNetworkGraph_connected [Finite m] [DecidableEq m]
    (tail head : e → Option m) (π : Finset e)
    (hspan : LinearIndependent ℝ (selectedNetworkIncidence tail head π)) :
    (selectedNetworkGraph tail head π).Connected := by
  classical
  let _ := Fintype.ofFinite m
  let G := selectedNetworkGraph tail head π
  have hArc (a : π) : G.Reachable (tail a) (head a) := by
    by_cases h : tail a = head a
    · rw [h]
    · exact SimpleGraph.Adj.reachable
        (show G.Adj (tail a) (head a) from ⟨h, a, a.property, Or.inl ⟨rfl, rfl⟩⟩)
  let x (i : m) : ℝ := if G.Reachable none (some i) then 0 else 1
  have hx (v : Option m) : v.elim 0 x = if G.Reachable none v then 0 else 1 := by
    cases v with
    | none => simp
    | some i => rfl
  have hker : (selectedNetworkIncidence tail head π)ᵀ *ᵥ x = 0 := by
    funext a
    change ((reducedNetworkIncidence (fun b : π => tail b) (fun b : π => head b))ᵀ *ᵥ x) a = 0
    rw [reducedNetworkIncidence_transpose_mulVec, hx, hx]
    have hi : G.Reachable none (head a) ↔ G.Reachable none (tail a) :=
      ⟨fun h => h.trans (hArc a).symm, fun h => h.trans (hArc a)⟩
    rw [hi, sub_self]
  have hinj := Matrix.mulVec_injective_iff.mpr hspan
  have hzero : x = 0 := hinj (hker.trans (Matrix.mulVec_zero _).symm)
  have hroot (v : Option m) : G.Reachable none v := by
    cases v with
    | none => rfl
    | some i =>
      by_contra h
      have hi := congrFun hzero i
      simp only [x, ite_eq_right h, Pi.zero_apply, one_ne_zero] at hi
  exact ⟨fun u v => (hroot u).symm.trans (hroot v)⟩

private theorem selectedNetworkWalk_edges {tail head : e → Option m} {π : Finset e}
    (q : Option m → ℝ) {u v : Option m} (p : (selectedNetworkGraph tail head π).Walk u v)
    (hp : p.IsPath) :
    ∃ T : Finset e, T ⊆ π ∧ T.card = p.length ∧
      (∀ a ∈ T, tail a ∈ p.support ∧ head a ∈ p.support) ∧
      |q v - q u| ≤ ∑ a ∈ T, |q (head a) - q (tail a)| := by
  classical
  induction p with
  | nil => exact ⟨∅, Finset.empty_subset _, rfl, by simp, by simp⟩
  | @cons u w v h p ih =>
    have hp' := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hp'
    obtain ⟨T, hT, hc, hpT, hdiff⟩ := ih (SimpleGraph.Walk.IsPath.mk' hp'.2)
    obtain ⟨a, ha, ha'⟩ := h.2
    have hna : a ∉ T := by
      intro hh
      obtain ⟨ht, hh'⟩ := hpT a hh
      exact hp'.1 (ha'.elim (fun he => he.1 ▸ ht) (fun he => he.1 ▸ hh'))
    refine ⟨insert a T, ?_, ?_, ?_, ?_⟩
    · exact Finset.insert_subset_iff.mpr ⟨ha, hT⟩
    · rw [Finset.card_insert_of_notMem hna, hc, SimpleGraph.Walk.length_cons]
    · intro b hb
      rw [SimpleGraph.Walk.support_cons]
      rcases Finset.mem_insert.mp hb with rfl | hb
      · have hw : w ∈ p.support := p.start_mem_support
        rcases ha' with ⟨ht, hh⟩ | ⟨hh, ht⟩
        · constructor
          · rw [ht]
            exact List.mem_cons_self
          · rw [hh]
            exact List.mem_cons_of_mem _ hw
        · constructor
          · rw [ht]
            exact List.mem_cons_of_mem _ hw
          · rw [hh]
            exact List.mem_cons_self
      · exact ⟨List.mem_cons_of_mem _ (hpT b hb).1, List.mem_cons_of_mem _ (hpT b hb).2⟩
    · have he : |q w - q u| = |q (head a) - q (tail a)| := by
        rcases ha' with ⟨ht, hh⟩ | ⟨hh, ht⟩
        · rw [ht, hh]
        · rw [ht, hh, abs_sub_comm]
      rw [Finset.sum_insert hna, ← he]
      calc
        |q v - q u| = |(q w - q u) + (q v - q w)| := by congr 1; ring
        _ ≤ |q w - q u| + |q v - q w| := abs_add_le _ _
        _ ≤ _ := add_le_add le_rfl hdiff

/-- Along selected arcs, a single unselected endpoint difference is
controlled by at most one path of length no greater than the number of
non-ground vertices. -/
theorem selectedNetwork_diff_sq_le [Fintype m]
    (tail head : e → Option m) (π : Finset e)
    (hconn : (selectedNetworkGraph tail head π).Connected)
    (q : Option m → ℝ) (u v : Option m) :
    (q v - q u) ^ 2 ≤ (Fintype.card m : ℝ) *
      ∑ a ∈ π, (q (head a) - q (tail a)) ^ 2 := by
  obtain ⟨p, hp⟩ := hconn.exists_isPath u v
  obtain ⟨T, hT, hc, _, hdiff⟩ := selectedNetworkWalk_edges q p hp
  have hcard : T.card ≤ Fintype.card m := by
    have hlen := hp.length_lt
    rw [Fintype.card_option, ← hc] at hlen
    exact Nat.le_of_lt_succ hlen
  have hC : (T.card : ℝ) ≤ Fintype.card m := Nat.cast_le.mpr hcard
  calc
    (q v - q u) ^ 2 = |q v - q u| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ a ∈ T, |q (head a) - q (tail a)|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    _ ≤ (T.card : ℝ) * ∑ a ∈ T, (q (head a) - q (tail a)) ^ 2 := by
      simpa only [sq_abs] using
        (sq_sum_le_card_mul_sum_sq (s := T) (f := fun a => |q (head a) - q (tail a)|))
    _ ≤ _ := mul_le_mul hC
      (Finset.sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)


variable [Fintype m] [DecidableEq m] [Fintype e] [DecidableEq e]

/-- The weighted normal matrix on exactly the selected arcs. -/
noncomputable def selectedNetworkNormal (tail head : e → Option m) (π : Finset e) (d : e → ℝ) :
    Matrix m m ℝ :=
  scaledNormalMatrix (selectedNetworkIncidence tail head π) (fun a : π => d a)

omit [DecidableEq m] in
/-- The quadratic form of the weighted normal matrix is the sum of
squared scaled transposed coordinates. -/
theorem scaledNormalMatrix_dotProduct {j : Type*} [Fintype j] [DecidableEq j]
    (A : Matrix m j ℝ) (d : j → ℝ) (x : m → ℝ) :
    x ⬝ᵥ (scaledNormalMatrix A d *ᵥ x) = ∑ a, d a ^ 2 * ((Aᵀ *ᵥ x) a) ^ 2 := by
  rw [scaledNormalMatrix, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The normalized normal matrix in Theorem 10.1. -/
noncomputable def networkPreconditionedNormal (tail head : e → Option m) (π : Finset e)
    (d : e → ℝ) : Matrix m m ℝ :=
  let P := selectedNetworkNormal tail head π d
  let U := (CFC.sqrt P)⁻¹
  U * scaledNormalMatrix (reducedNetworkIncidence tail head) d * U

omit [Fintype m] [Fintype e] in
/-- On a reduced network the selected normal matrix is positive definite
when the selected arcs span the rows and their weights are positive. -/
theorem selectedNetworkNormal_posDef [Finite m] (tail head : e → Option m)
    (π : Finset e) (d : e → ℝ)
    (hspan : LinearIndependent ℝ (selectedNetworkIncidence tail head π))
    (hd : ∀ a ∈ π, 0 < d a) : (selectedNetworkNormal tail head π d).PosDef :=
  scaledNormalMatrix_posDef _ _ hspan fun a => hd a a.property

private theorem networkNormal_comparison (tail head : e → Option m) (π : Finset e) (d : e → ℝ)
    (hspan : LinearIndependent ℝ (selectedNetworkIncidence tail head π))
    (hd : ∀ a, 0 < d a) (hweight : ∀ a ∈ π, ∀ b ∉ π, d b ≤ d a) :
    let P := selectedNetworkNormal tail head π d
    let M := scaledNormalMatrix (reducedNetworkIncidence tail head) d
    let C := 1 + (Fintype.card m : ℝ) * (πᶜ.card : ℝ)
    P ≤ M ∧ M ≤ C • P := by
  let P := selectedNetworkNormal tail head π d
  let M := scaledNormalMatrix (reducedNetworkIncidence tail head) d
  let C := 1 + (Fintype.card m : ℝ) * (πᶜ.card : ℝ)
  have hP : P.PosSemidef :=
    (selectedNetworkNormal_posDef tail head π d hspan (fun a _ => hd a)).posSemidef
  have hM : M.PosSemidef := scaledNormalMatrix_posSemidef (reducedNetworkIncidence tail head) d
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hconn := selectedNetworkGraph_connected tail head π hspan
  have henergy (x : m → ℝ) :
      x ⬝ᵥ (P *ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) ∧
        x ⬝ᵥ (M *ᵥ x) ≤ C * (x ⬝ᵥ (P *ᵥ x)) := by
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
    rw [hPq, hMq]
    refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity), ?_⟩
    have hcoord (b : e) (hb : b ∈ πᶜ) :
        f b ≤ (Fintype.card m : ℝ) * ∑ a ∈ π, f a := by
      have hdiff := selectedNetwork_diff_sq_le tail head π hconn q (tail b) (head b)
      have hnorm (a : e) (ha : a ∈ π) : d b ^ 2 ≤ d a ^ 2 :=
        pow_le_pow_left₀ (hd b).le (hweight a ha b (Finset.mem_compl.mp hb)) 2
      calc
        f b ≤ d b ^ 2 * ((Fintype.card m : ℝ) * ∑ a ∈ π, (q (head a) - q (tail a)) ^ 2) :=
          mul_le_mul_of_nonneg_left hdiff (sq_nonneg _)
        _ = (Fintype.card m : ℝ) * ∑ a ∈ π, d b ^ 2 * (q (head a) - q (tail a)) ^ 2 := by
          rw [← Finset.mul_sum]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hnorm a ha) (sq_nonneg _))
          (Nat.cast_nonneg _)
    have hsum := Finset.sum_le_sum hcoord
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    dsimp only [C]
    linarith only [hsum]
  constructor
  · apply Matrix.le_iff.mpr
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hM.isHermitian.sub hP.isHermitian)
    intro x
    simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using (henergy x).1
  · apply Matrix.le_iff.mpr
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((hP.smul hC).isHermitian.sub hM.isHermitian)
    intro x
    simpa only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg] using (henergy x).2

/-- For an arbitrary finite directed network, the preconditioned normal
matrix lies between the identity and (1+m|pi^{mathrm c}|) times the
identity. Parallel arcs count separately in the upper bound. -/
theorem networkPreconditionedNormal_bounds (tail head : e → Option m) (π : Finset e)
    (d : e → ℝ) (hspan : LinearIndependent ℝ (selectedNetworkIncidence tail head π))
    (hd : ∀ a, 0 < d a) (hweight : ∀ a ∈ π, ∀ b ∉ π, d b ≤ d a) :
    let N := networkPreconditionedNormal tail head π d
    1 ≤ N ∧ N ≤ (1 + (Fintype.card m : ℝ) * (πᶜ.card : ℝ)) • 1 := by
  let P := selectedNetworkNormal tail head π d
  let M := scaledNormalMatrix (reducedNetworkIncidence tail head) d
  let B := CFC.sqrt P
  let U := B⁻¹
  let C := 1 + (Fintype.card m : ℝ) * (πᶜ.card : ℝ)
  have hP : P.PosDef := selectedNetworkNormal_posDef tail head π d hspan (fun a _ => hd a)
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hBsquare : B * B = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hBunit : IsUnit B := isUnit_mul_self_iff.mp (hBsquare.symm ▸ hP.isUnit)
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hBunit
  have hleft : U * B = 1 := Matrix.nonsing_inv_mul B hdet
  have hright : B * U = 1 := Matrix.mul_nonsing_inv B hdet
  have hnorm : U * P * U = 1 := by
    rw [← hBsquare, ← Matrix.mul_assoc U B B, hleft, Matrix.one_mul, hright]
  obtain ⟨hlo, hhi⟩ := networkNormal_comparison tail head π d hspan hd hweight
  change P ≤ M at hlo
  change M ≤ C • P at hhi
  have hU : U.IsHermitian := hB.inv.isHermitian
  have hlo' := (Matrix.le_iff.mp hlo).conjTranspose_mul_mul_same U
  have hhi' := (Matrix.le_iff.mp hhi).conjTranspose_mul_mul_same U
  change 1 ≤ U * M * U ∧ U * M * U ≤ C • 1
  refine ⟨Matrix.le_iff.mpr ?_, Matrix.le_iff.mpr ?_⟩
  · simpa only [hU.eq, Matrix.mul_sub, Matrix.sub_mul, hnorm] using hlo'
  · simpa only [hU.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      hnorm] using hhi'

/-- **Theorem 10.1** of [ye1997interior] under a bound on the omitted arcs. With the hypotheses of
Theorem 10.1 on $A$, $D$ and $\pi$, for an arbitrary finite network, if at most $2m^2$ arcs are
omitted from $\pi$, then the preconditioned normal matrix $N$ satisfies
$I \preceq N \preceq (2m^3 + 1) I$. -/
theorem theorem_10_1_of_arc_count (tail head : e → Option m) (π : Finset e) (d : e → ℝ)
    (hspan : LinearIndependent ℝ (selectedNetworkIncidence tail head π))
    (hd : ∀ a, 0 < d a) (hweight : ∀ a ∈ π, ∀ b ∉ π, d b ≤ d a)
    (hcount : πᶜ.card ≤ 2 * (Fintype.card m) ^ 2) :
    let N := networkPreconditionedNormal tail head π d
    1 ≤ N ∧ N ≤ (2 * (Fintype.card m : ℝ) ^ 3 + 1) • 1 := by
  let C := 1 + (Fintype.card m : ℝ) * (πᶜ.card : ℝ)
  obtain ⟨hb, ht⟩ := networkPreconditionedNormal_bounds tail head π d hspan hd hweight
  refine ⟨hb, ht.trans (Matrix.le_iff.mpr ?_)⟩
  have hc : (πᶜ.card : ℝ) ≤ 2 * (Fintype.card m : ℝ) ^ 2 := by exact_mod_cast hcount
  have hdim : 0 ≤ (Fintype.card m : ℝ) := Nat.cast_nonneg _
  have hcm := mul_le_mul_of_nonneg_left hc hdim
  have hh : C ≤ 2 * (Fintype.card m : ℝ) ^ 3 + 1 := by
    unfold C
    linarith only [hcm]
  change ((2 * (Fintype.card m : ℝ) ^ 3 + 1) • (1 : Matrix m m ℝ) - C • 1).PosSemidef
  rw [← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hh)

omit [DecidableEq m] in
private theorem network_arc_count_of_injective (tail head : e → Option m) (π : Finset e)
    (hloop : ∀ a, tail a ≠ head a) (hsimple : Function.Injective fun a => (tail a, head a)) :
    πᶜ.card ≤ 2 * (Fintype.card m) ^ 2 := by
  let S : Finset (Option m) := Finset.univ
  have hcard := Finset.card_le_card_of_injOn (s := πᶜ) (t := S.offDiag)
    (fun a => (tail a, head a)) (fun a _ => Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _, hloop a⟩) hsimple.injOn
  simp only [Finset.offDiag_card, S, Finset.card_univ, Fintype.card_option] at hcard
  let M := Fintype.card m
  change πᶜ.card ≤ 2 * M ^ 2
  change πᶜ.card ≤ (M + 1) * (M + 1) - (M + 1) at hcard
  rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel] at hcard
  apply hcard.trans
  cases M with
  | zero => simp
  | succ k =>
    have h : k + 1 + 1 ≤ 2 * (k + 1) := by omega
    calc
      _ ≤ (2 * (k + 1)) * (k + 1) := Nat.mul_le_mul_right _ h
      _ = _ := by ring

/-- **Theorem 10.1** of [ye1997interior]. Let $A$ be the incidence matrix of a network with $m + 1$
nodes and one row deleted, without loops and with at most one arc for each ordered pair of
endpoints. Let $D$ be a positive diagonal scale, and let the selected arcs $\pi$ have independent
incidence rows with $D_{ii} \ge D_{jj}$ for $i \in \pi$, $j \notin \pi$. Then
$$I \preceq (A_\pi D_\pi^2 A_\pi^T)^{-1/2} (A D^2 A^T) (A_\pi D_\pi^2 A_\pi^T)^{-1/2}
  \preceq (2m^3 + 1) I.$$

**Correction.** The source states the bounds for every network. With parallel arcs the upper bound
fails: see `Ye.theorem_10_1_parallel_arc_counterexample`. The hypothesis on the arcs bounds the
number of omitted arcs by $2m^2$, which `Ye.theorem_10_1_of_arc_count` requires. -/
theorem theorem_10_1 (tail head : e → Option m) (π : Finset e) (d : e → ℝ)
    (hspan : LinearIndependent ℝ (selectedNetworkIncidence tail head π))
    (hd : ∀ a, 0 < d a) (hweight : ∀ a ∈ π, ∀ b ∉ π, d b ≤ d a)
    (hloop : ∀ a, tail a ≠ head a) (hsimple : Function.Injective fun a => (tail a, head a)) :
    let N := networkPreconditionedNormal tail head π d
    1 ≤ N ∧ N ≤ (2 * (Fintype.card m : ℝ) ^ 3 + 1) • 1 :=
  theorem_10_1_of_arc_count tail head π d hspan hd hweight
    (network_arc_count_of_injective tail head π hloop hsimple)


private theorem unitMatrix_normal_energy (M : Matrix Unit Unit ℝ) :
    (fun _ => (1 : ℝ)) ⬝ᵥ (M *ᵥ (fun _ => 1)) = M () () := by
  simp [mulVec, dotProduct]

/-- Counterexample to **Theorem 10.1** of [ye1997interior] for networks with parallel arcs. With one
non-ground node and four unit-weight arcs from the ground to it, selecting one arc satisfies the
hypotheses of the theorem, but the preconditioned normal matrix is $4 > 2m^3 + 1 = 3$. -/
theorem theorem_10_1_parallel_arc_counterexample :
    let tail : Fin 4 → Option Unit := fun _ => none
    let head : Fin 4 → Option Unit := fun _ => some ()
    let π : Finset (Fin 4) := {0}
    let d : Fin 4 → ℝ := fun _ => 1
    LinearIndependent ℝ (selectedNetworkIncidence tail head π) ∧
      (∀ a, 0 < d a) ∧ (∀ a ∈ π, ∀ b ∉ π, d b ≤ d a) ∧
      ¬ networkPreconditionedNormal tail head π d ≤
        (2 * (Fintype.card Unit : ℝ) ^ 3 + 1) • 1 := by
  let tail : Fin 4 → Option Unit := fun _ => none
  let head : Fin 4 → Option Unit := fun _ => some ()
  let π : Finset (Fin 4) := {0}
  let d : Fin 4 → ℝ := fun _ => 1
  let A := reducedNetworkIncidence tail head
  let Ap := selectedNetworkIncidence tail head π
  let P := selectedNetworkNormal tail head π d
  let M := scaledNormalMatrix A d
  have hA (x : Unit → ℝ) (a : Fin 4) : (Aᵀ *ᵥ x) a = x () := by
    simp only [A, reducedNetworkIncidence_transpose_mulVec, tail, head, Option.elim, sub_zero]
  have hAp (x : Unit → ℝ) (a : π) : (Apᵀ *ᵥ x) a = x () := hA x a
  have hspan : LinearIndependent ℝ Ap := by
    apply Matrix.mulVec_injective_iff.mp
    intro x y h
    have he := congrFun h (⟨0, Finset.mem_singleton_self _⟩ : π)
    change (Apᵀ *ᵥ x) _ = (Apᵀ *ᵥ y) _ at he
    rw [hAp, hAp] at he
    funext i
    cases i
    exact he
  refine ⟨hspan, fun a => zero_lt_one, fun a ha b hb => le_rfl, ?_⟩
  have hp : P = 1 := by
    have h := scaledNormalMatrix_dotProduct Ap (fun a : π => d a) (fun _ => 1)
    change (fun _ => 1) ⬝ᵥ (P *ᵥ (fun _ => 1)) = _ at h
    simp only [unitMatrix_normal_energy, hAp, d, one_pow, mul_one] at h
    have hone : (∑ _a : π, (1 : ℝ)) = 1 := by
      calc
        (∑ _a : π, (1 : ℝ)) = ∑ _a ∈ π, (1 : ℝ) :=
          Finset.sum_coe_sort π (fun _ : Fin 4 => (1 : ℝ))
        _ = 1 := Finset.sum_singleton _ _
    rw [hone] at h
    ext i j
    cases i
    cases j
    simpa only [Matrix.one_apply_eq] using h
  have hm : M () () = 4 := by
    have h := scaledNormalMatrix_dotProduct A d (fun _ => 1)
    change (fun _ => 1) ⬝ᵥ (M *ᵥ (fun _ => 1)) = _ at h
    simp only [unitMatrix_normal_energy, hA, d, one_pow, mul_one] at h
    norm_num at h
    exact h
  intro hn
  change ((CFC.sqrt P)⁻¹ * M * (CFC.sqrt P)⁻¹) ≤ _ at hn
  rw [hp, CFC.sqrt_one, inv_one, Matrix.one_mul, Matrix.mul_one] at hn
  have hz := (Matrix.le_iff.mp hn).diag_nonneg (i := ())
  norm_num [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, hm] at hz

end Ye
