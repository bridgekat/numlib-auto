/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fintype.Powerset
import Numlib.Analysis.Variational.Inequality.Complementarity.Existence
import NumlibSurface.Texts.Ye.Chapter01.Section03

/-!
# Ye, Section 1.3.7: The monotone linear complementarity theorem

A monotone affine complementarity problem has a solution whenever it is feasible. Its
solution set is convex, and a maximal solution contains the primal and slack supports of
all solutions [ye1997interior].

## Main definitions

* `Ye.lcpSolutionSet` is the set of complementary feasible pairs.
* `Ye.lcpSupport` is the support of the sum of the primal vector and its slack.
* `Ye.IsMaximalLCPSolution` specifies a solution with both supports maximal.

## Main results

* Theorem 1.16(i), `Ye.monotone_lcp_theorem_1_16_i`: feasibility implies solvability.
* Theorem 1.16(ii), `Ye.monotone_lcp_theorem_1_16_ii`: the pair solution set is convex.
* Theorem 1.16(iii), `Ye.lcp_maximalSupport_iff` and `Ye.monotone_lcp_theorem_1_16_iii`:
  maximal solutions exist when the solution set is nonempty, and all of them share the same
  primal and slack supports.

## Deviations from the source

* **Theorem 1.16(iii)** (reading). The existence of a maximal pair assumes a nonempty solution
  set. See `Ye.monotone_lcp_theorem_1_16_iii`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {n : Type*} [Fintype n]

/-- **Section 1.3.7** of [ye1997interior]. The **solution set** of the affine linear
complementarity problem with data $(M,q)$ consists of the feasible pairs $(x,s)$ for which
all products $x_j s_j$ vanish. -/
def lcpSolutionSet (M : Matrix n n ℝ) (q : n → ℝ) : Set ((n → ℝ) × (n → ℝ)) :=
  {p | LinearComplementaritySolution M q p.1 p.2}

/-- **Theorem 1.16(iii)** of [ye1997interior]. The support of the vector $x+s$ of a pair
$(x,s)$ consists of the indices with $x_j+s_j>0$. -/
noncomputable def lcpSupport (p : (n → ℝ) × (n → ℝ)) : Finset n := by
  classical
  exact Finset.univ.filter fun i ↦ 0 < p.1 i + p.2 i

/-- An index $i$ belongs to the support of the pair $(x,s)$ exactly when $x_i+s_i>0$. -/
@[simp]
theorem mem_lcpSupport {p : (n → ℝ) × (n → ℝ)} {i : n} :
    i ∈ lcpSupport p ↔ 0 < p.1 i + p.2 i := by
  classical
  simp [lcpSupport]

/-- **Theorem 1.16(iii)** of [ye1997interior]. A **maximal complementarity solution** is a
solution whose primal and slack supports contain the corresponding supports of every solution. -/
def IsMaximalLCPSolution (M : Matrix n n ℝ) (q x s : n → ℝ) : Prop :=
  LinearComplementaritySolution M q x s ∧
    ∀ z t, LinearComplementaritySolution M q z t →
      (∀ j, 0 < z j → 0 < x j) ∧ ∀ j, 0 < t j → 0 < s j

private theorem polyhedralCone_nonnegOrthant :
    ConvexAnalysis.PolyhedralCone (Complementarity.nonnegOrthant n) := by
  classical
  let f (i : n) : EuclideanSpace ℝ n →ₗ[ℝ] ℝ := -PiLp.projₗ 2 (fun _ : n ↦ ℝ) i
  refine ⟨Finset.univ.image f, ?_⟩
  ext x
  simp [Complementarity.nonnegOrthant, f, PiLp.projₗ]

/-- **Theorem 1.16(i)** of [ye1997interior]. For a monotone matrix $M$, if $s=Mx+q$ is
feasible with $x,s\geq0$, then some feasible pair has $x^Ts=0$, equivalently all coordinate
products vanish. -/
theorem monotone_lcp_theorem_1_16_i {M : Matrix n n ℝ} {q : n → ℝ}
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d)
    (hf : ∃ x s, LinearComplementarityFeasible M q x s) :
    (lcpSolutionSet M q).Nonempty := by
  classical
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := n)
  let A : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n :=
    e.symm.toLinearMap.comp (M.mulVecLin.comp e.toLinearMap)
  let F : EuclideanSpace ℝ n → EuclideanSpace ℝ n := fun x ↦ e.symm q + A x
  have hA (x : EuclideanSpace ℝ n) : 0 ≤ inner ℝ (A x) x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact hM (e x)
  have hF (x : EuclideanSpace ℝ n) : e (F x) = M *ᵥ e x + q := by
    change e (e.symm q + e.symm (M *ᵥ e x)) = M *ᵥ e x + q
    simp only [map_add, e.apply_symm_apply, add_comm]
  obtain ⟨x, s, hs, hx, hsn⟩ := hf
  have hfx : F (e.symm x) = e.symm s := by
    apply e.injective
    rw [hF]
    simpa only [e.apply_symm_apply] using hs.symm
  have hfeas : (Complementarity.feasibleSet (Complementarity.nonnegOrthant n) F).Nonempty := by
    refine ⟨e.symm x, Complementarity.mem_feasibleSet_iff.mpr ⟨hx, ?_⟩⟩
    change F (e.symm x) ∈ (PointedCone.dual (innerₗ (EuclideanSpace ℝ n))
      (Complementarity.nonnegOrthant n) : Set (EuclideanSpace ℝ n))
    rw [Complementarity.dual_nonnegOrthant, hfx]
    exact hsn
  obtain ⟨a, ha⟩ := (Complementarity.exists_isSolution_add_linearMap_iff
    polyhedralCone_nonnegOrthant (e.symm q) A hA).mpr hfeas
  have ac := Complementarity.isNonlinearSolution_iff.mp ha
  exact ⟨(e a, e (F a)), ⟨⟨hF a, fun i ↦ (ac i).1, fun i ↦ (ac i).2.1⟩, fun i ↦ (ac i).2.2⟩⟩

/-- The affine field $x\mapsto Mx+q$ is monotone when $d^TMd\geq0$ for every vector $d$. -/
theorem lcpAffine_monotone {M : Matrix n n ℝ} (q : n → ℝ)
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d) (x z : n → ℝ) :
    0 ≤ ((M *ᵥ x + q) - (M *ᵥ z + q)) ⬝ᵥ (x - z) := by
  rw [add_sub_add_right_eq_sub, ← mulVec_sub, dotProduct_comm]
  exact hM _

/-- For two feasible pairs of a monotone affine LCP, the sum of the two cross-pairings
is at most the sum of their complementarity gaps. -/
theorem lcp_cross_dotProduct_le {M : Matrix n n ℝ} {q x s z t : n → ℝ}
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d)
    (h : LinearComplementarityFeasible M q x s) (h' : LinearComplementarityFeasible M q z t) :
    x ⬝ᵥ t + z ⬝ᵥ s ≤ x ⬝ᵥ s + z ⬝ᵥ t := by
  have hm := lcpAffine_monotone q hM x z
  rw [← h.1, ← h'.1, dotProduct_comm, sub_dotProduct, dotProduct_sub, dotProduct_sub] at hm
  linarith only [hm]

/-- The complementarity gap of any affine LCP solution is zero. -/
theorem lcpSolution_dotProduct_eq_zero {M : Matrix n n ℝ} {q x s : n → ℝ}
    (h : LinearComplementaritySolution M q x s) : x ⬝ᵥ s = 0 := by
  simp only [dotProduct, h.2, Finset.sum_const_zero]

/-- Two solutions of a monotone affine LCP have zero cross-pairings in both orders. -/
theorem lcpSolution_cross_zero {M : Matrix n n ℝ} {q x s z t : n → ℝ}
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d)
    (h : LinearComplementaritySolution M q x s) (h' : LinearComplementaritySolution M q z t) :
    x ⬝ᵥ t = 0 ∧ z ⬝ᵥ s = 0 := by
  have hcross := lcp_cross_dotProduct_le hM h.1 h'.1
  rw [lcpSolution_dotProduct_eq_zero h, lcpSolution_dotProduct_eq_zero h', add_zero] at hcross
  have hnn₁ := dotProduct_nonneg_of_nonneg h.1.2.1 h'.1.2.2
  have hnn₂ := dotProduct_nonneg_of_nonneg h'.1.2.1 h.1.2.2
  exact ⟨le_antisymm (by linarith only [hcross, hnn₂]) hnn₁,
    le_antisymm (by linarith only [hcross, hnn₁]) hnn₂⟩

/-- **Theorem 1.16(ii)** of [ye1997interior]. The set of solution pairs of a monotone
affine linear complementarity problem is convex. -/
theorem monotone_lcp_theorem_1_16_ii {M : Matrix n n ℝ} {q : n → ℝ}
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d) : Convex ℝ (lcpSolutionSet M q) := by
  rintro ⟨x, s⟩ hx ⟨z, t⟩ hz a b ha hb hab
  have hxs : LinearComplementaritySolution M q x s := hx
  have hzt : LinearComplementaritySolution M q z t := hz
  have hcross := lcpSolution_cross_zero hM hxs hzt
  have hxnn : 0 ≤ a • x + b • z := fun i ↦ add_nonneg
    (mul_nonneg ha (hxs.1.2.1 i)) (mul_nonneg hb (hzt.1.2.1 i))
  have hsnn : 0 ≤ a • s + b • t := fun i ↦ add_nonneg
    (mul_nonneg ha (hxs.1.2.2 i)) (mul_nonneg hb (hzt.1.2.2 i))
  have hg : a • s + b • t = M *ᵥ (a • x + b • z) + q := by
    rw [hxs.1.1, hzt.1.1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [smul_add]
    rw [add_add_add_comm, ← add_smul, hab, one_smul]
  have hsum : (a • x + b • z) ⬝ᵥ (a • s + b • t) = 0 := by
    simp [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      lcpSolution_dotProduct_eq_zero hxs, lcpSolution_dotProduct_eq_zero hzt, hcross]
  refine ⟨⟨hg, hxnn, hsnn⟩, ?_⟩
  exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hxnn j) (hsnn j)).mp
    hsum i (Finset.mem_univ i)

private theorem lcpSupport_subset_midpoint {M : Matrix n n ℝ} {q : n → ℝ}
    {p z : (n → ℝ) × (n → ℝ)} (hp : p ∈ lcpSolutionSet M q) (hz : z ∈ lcpSolutionSet M q) :
    ∀ i, i ∈ lcpSupport p ∨ i ∈ lcpSupport z →
      i ∈ lcpSupport ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • z) := by
  classical
  have hp' : LinearComplementaritySolution M q p.1 p.2 := hp
  have hz' : LinearComplementaritySolution M q z.1 z.2 := hz
  intro i hi
  simp only [mem_lcpSupport] at hi
  rw [mem_lcpSupport]
  change 0 < ((1 / 2 : ℝ) * p.1 i + (1 / 2 : ℝ) * z.1 i) +
    ((1 / 2 : ℝ) * p.2 i + (1 / 2 : ℝ) * z.2 i)
  rcases hi with h | h
  · have hz₁ : 0 ≤ z.1 i := hz'.1.2.1 i
    have hz₂ : 0 ≤ z.2 i := hz'.1.2.2 i
    linarith only [h, hz₁, hz₂]
  · have hp₁ : 0 ≤ p.1 i := hp'.1.2.1 i
    have hp₂ : 0 ≤ p.2 i := hp'.1.2.2 i
    linarith only [h, hp₁, hp₂]

private theorem lcpPositivePrimal_of_mem_lcpSupport {M : Matrix n n ℝ} {q : n → ℝ}
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d) {x s z t : n → ℝ}
    (hx : LinearComplementaritySolution M q x s) (hz : LinearComplementaritySolution M q z t)
    {j : n} (hi : j ∈ lcpSupport (x, s)) (hj : 0 < z j) : 0 < x j := by
  have hzxs := (lcpSolution_cross_zero hM hx hz).2
  have hnn (i : n) := mul_nonneg (hz.1.2.1 i) (hx.1.2.2 i)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnn i)).mp hzxs j (Finset.mem_univ j)
  have hs0 := (mul_eq_zero.mp hterm).resolve_left hj.ne'
  simpa [hs0] using (mem_lcpSupport.mp hi)

private theorem lcpPositiveSlack_of_mem_lcpSupport {M : Matrix n n ℝ} {q : n → ℝ}
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d) {x s z t : n → ℝ}
    (hx : LinearComplementaritySolution M q x s) (hz : LinearComplementaritySolution M q z t)
    {j : n} (hi : j ∈ lcpSupport (x, s)) (hj : 0 < t j) : 0 < s j := by
  have hxzt := (lcpSolution_cross_zero hM hx hz).1
  have hnn (i : n) := mul_nonneg (hx.1.2.1 i) (hz.1.2.2 i)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnn i)).mp hxzt j (Finset.mem_univ j)
  have hx0 := (mul_eq_zero.mp hterm).resolve_right hj.ne'
  simpa [hx0] using (mem_lcpSupport.mp hi)

/-- **Theorem 1.16(iii)** of [ye1997interior], maximality criterion. The support of $x+s$ of
a solution has maximal cardinality exactly when both its primal and its slack support contain
the respective support of every solution. -/
theorem lcp_maximalSupport_iff {M : Matrix n n ℝ} {q : n → ℝ}
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d) {p : (n → ℝ) × (n → ℝ)} (hp : p ∈ lcpSolutionSet M q) :
    IsMaximalLCPSolution M q p.1 p.2 ↔
      ∀ z ∈ lcpSolutionSet M q, (lcpSupport z).card ≤ (lcpSupport p).card := by
  classical
  constructor
  · intro h z hz
    have hz' : LinearComplementaritySolution M q z.1 z.2 := hz
    have hdom := h.2 _ _ hz'
    apply Finset.card_le_card
    intro i hi
    have hv := mem_lcpSupport.mp hi
    rw [mem_lcpSupport]
    by_cases hi' : 0 < z.1 i
    · exact add_pos_of_pos_of_nonneg (hdom.1 i hi') (h.1.1.2.2 i)
    · exact add_pos_of_nonneg_of_pos (h.1.1.2.1 i)
        (hdom.2 i (by linarith only [le_of_not_gt hi', hv]))
  · intro h
    refine ⟨hp, fun z t hz ↦ ?_⟩
    let r := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (z, t)
    have hr : r ∈ lcpSolutionSet M q := monotone_lcp_theorem_1_16_ii hM hp hz
      (by norm_num) (by norm_num) (by norm_num)
    have hsub := lcpSupport_subset_midpoint hp (show (z, t) ∈ lcpSolutionSet M q from hz)
    have hpsub : lcpSupport p ⊆ lcpSupport r := fun i hi ↦ hsub i (Or.inl hi)
    have hEq := Finset.eq_of_subset_of_card_le hpsub (h r hr)
    have hcontain : lcpSupport (z, t) ⊆ lcpSupport p := by
      intro i hi
      rw [hEq]
      exact hsub i (Or.inr hi)
    exact ⟨fun i hi ↦ lcpPositivePrimal_of_mem_lcpSupport hM hp hz
      (hcontain (mem_lcpSupport.mpr (add_pos_of_pos_of_nonneg hi (hz.1.2.2 i)))) hi,
      fun i hi ↦ lcpPositiveSlack_of_mem_lcpSupport hM hp hz
        (hcontain (mem_lcpSupport.mpr (add_pos_of_nonneg_of_pos (hz.1.2.1 i) hi))) hi⟩

/-- **Theorem 1.16(iii)** of [ye1997interior]. A nonempty monotone LCP solution set has
a maximal complementarity pair. All maximal pairs have identical primal and slack supports.

**Reading.** The source states the existence of a maximal pair without a hypothesis. An
infeasible problem has no solution, so the statement assumes a nonempty solution set, which
part (i) supplies for a feasible problem. -/
theorem monotone_lcp_theorem_1_16_iii {M : Matrix n n ℝ} {q : n → ℝ}
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d) (hne : (lcpSolutionSet M q).Nonempty) :
    ∃ p : (n → ℝ) × (n → ℝ), IsMaximalLCPSolution M q p.1 p.2 ∧
      ∀ a b : (n → ℝ) × (n → ℝ),
        IsMaximalLCPSolution M q a.1 a.2 → IsMaximalLCPSolution M q b.1 b.2 →
        (∀ j, 0 < a.1 j ↔ 0 < b.1 j) ∧ ∀ j, 0 < a.2 j ↔ 0 < b.2 j := by
  classical
  let T := lcpSupport '' lcpSolutionSet M q
  let U := T.toFinite.toFinset
  have hmemU (B : Finset n) : B ∈ U ↔ B ∈ T := T.toFinite.mem_toFinset
  have hUne : U.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨lcpSupport x, (hmemU _).mpr ⟨x, hx, rfl⟩⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image U Finset.card hUne
  obtain ⟨p, hp, hpB⟩ := (hmemU _).mp hB
  have hpmax := (lcp_maximalSupport_iff hM hp).mpr (fun z hz ↦ by
    rw [hpB]
    exact hmax _ ((hmemU _).mpr ⟨z, hz, rfl⟩))
  refine ⟨p, hpmax, fun a b ha hb ↦ ?_⟩
  have hab := hb.2 _ _ ha.1
  have hba := ha.2 _ _ hb.1
  exact ⟨fun j ↦ ⟨hab.1 j, hba.1 j⟩, fun j ↦ ⟨hab.2 j, hba.2 j⟩⟩

end Ye
