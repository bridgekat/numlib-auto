/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Monotonicity
import Numlib.Analysis.Variational.Inequality.Product.Coercivity

/-!
# P properties of maps on finite products

Blockwise pairings define the P, P₀, P* and uniform P properties. The P property
gives uniqueness of a product variational inequality, and the uniform P property
also provides an existence bound. A P₀ solution gives a reference point whose
strict blockwise radial sublevel consists only of that point.
-/

open Set Metric Bornology
open scoped BigOperators

namespace ProductVI

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

local notation "V" => PiLp 2 E

/-- The contribution of a block to the monotonicity pairing of a field at two profiles. -/
def blockPairing (F : V → V) (x y : V) (i : ι) : ℝ :=
  inner ℝ (F x i - F y i) (x i - y i)

/-- The P₀ property requires a nonnegative pairing in some block with nonzero displacement. -/
def IsPZeroOn (F : V → V) (D : Set V) : Prop :=
  ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ D → x ≠ y →
    ∃ i, x i ≠ y i ∧ 0 ≤ blockPairing F x y i

/-- The P* property bounds the full pairing below by minus a positive multiple of
the sum of its positive block contributions. -/
def IsPStarOnWith (F : V → V) (D : Set V) (σ : ℝ) : Prop :=
  0 < σ ∧ ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ D →
    -σ * (∑ i, max 0 (blockPairing F x y i)) ≤ inner ℝ (F x - F y) (x - y)

/-- The P property requires a positive pairing in some block for every distinct pair. -/
def IsPOn (F : V → V) (D : Set V) : Prop :=
  ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ D → x ≠ y → ∃ i, 0 < blockPairing F x y i

/-- The uniform P property bounds a block's pairing below by a positive constant
times the squared norm of the entire displacement. -/
def IsUniformlyPOn (F : V → V) (D : Set V) : Prop :=
  ∃ μ > (0 : ℝ), ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ D →
    ∃ i, μ * ‖x - y‖ ^ 2 ≤ blockPairing F x y i

/-- Summing the block pairings gives the monotonicity pairing on the entire product. -/
theorem sum_blockPairing (F : V → V) (x y : V) :
    (∑ i, blockPairing F x y i) = inner ℝ (F x - F y) (x - y) := by
  rw [PiLp.inner_apply]
  rfl

/-- A uniform P function is P. -/
theorem IsUniformlyPOn.isPOn {F : V → V} {D : Set V} (h : IsUniformlyPOn F D) : IsPOn F D := by
  obtain ⟨μ, hμ, h⟩ := h
  intro x hx y hy hxy
  obtain ⟨i, hi⟩ := h hx hy
  exact ⟨i, (mul_pos hμ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) 2)).trans_le hi⟩

omit [Fintype ι] in
/-- A P function is P₀. -/
theorem IsPOn.isPZeroOn {F : V → V} {D : Set V} (h : IsPOn F D) : IsPZeroOn F D := by
  intro x hx y hy hxy
  obtain ⟨i, hi⟩ := h hx hy hxy
  exact ⟨i, fun he => by simp [blockPairing, he] at hi, hi.le⟩

/-- A monotone field satisfies the P* inequality for every positive parameter. -/
theorem isPStarOnWith_of_monotone {F : V → V} {D : Set V} {σ : ℝ}
    (hF : IsMonotoneOperatorOn F D) (hσ : 0 < σ) : IsPStarOnWith F D σ := by
  refine ⟨hσ, fun x hx y hy => ?_⟩
  exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le)
    (Finset.sum_nonneg fun _ _ => le_max_left _ _)).trans
    (isMonotoneOperatorOn_iff.mp hF hx hy)

/-- A P* field is P₀. -/
theorem IsPStarOnWith.isPZeroOn {F : V → V} {D : Set V} {σ : ℝ} (h : IsPStarOnWith F D σ) :
    IsPZeroOn F D := by
  classical
  intro x hx y hy hxy
  by_contra! hn
  have hlt (i : ι) (hi : x i ≠ y i) : blockPairing F x y i < 0 := hn i hi
  have hle (i : ι) : blockPairing F x y i ≤ 0 := by
    by_cases he : x i = y i
    · simp [blockPairing, he]
    · exact (hlt i he).le
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! he
    exact hxy (PiLp.ext he)
  have hsum : (∑ j, blockPairing F x y j) < ∑ _j : ι, (0 : ℝ) :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt i hi⟩
  rw [Finset.sum_const_zero, sum_blockPairing] at hsum
  have hstar := h.2 hx hy
  simp only [max_eq_left (hle _), Finset.sum_const_zero, mul_zero] at hstar
  exact hsum.not_ge hstar

/-- Strict monotonicity implies the P property. -/
theorem isPOn_of_strictlyMonotoneOn {F : V → V} {D : Set V} (h : IsStrictlyMonotoneOn F D) :
    IsPOn F D := by
  intro x hx y hy hxy
  by_contra! hn
  exact (h hx hy hxy).not_ge
    (sum_blockPairing F x y ▸ Finset.sum_nonpos fun i _ => hn i)

/-- Strong monotonicity implies a uniform P bound, by taking a block at least as
large as the average of all block pairings. -/
theorem isUniformlyPOn_of_stronglyMonotoneOn [Nonempty ι] {F : V → V} {D : Set V}
    (h : IsStronglyMonotoneOn F D) : IsUniformlyPOn F D := by
  classical
  obtain ⟨_, c, hc, hmono⟩ := h
  let k : ℝ := Fintype.card ι
  have hk : 0 < k := by
    change 0 < (Fintype.card ι : ℝ)
    exact_mod_cast Fintype.card_pos (α := ι)
  refine ⟨c / k, div_pos hc hk, fun x hx y hy => ?_⟩
  have hlower : c * ‖x - y‖ ^ 2 ≤ ∑ i, blockPairing F x y i := by
    rw [sum_blockPairing]
    simpa only [Real.rpow_two] using hmono hx hy
  by_contra! hn
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hsum : (∑ j, blockPairing F x y j) < ∑ _j : ι, c / k * ‖x - y‖ ^ 2 :=
    Finset.sum_lt_sum (fun j _ => (hn j).le) ⟨i, Finset.mem_univ i, hn i⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hk.ne']
    at hsum
  exact hsum.not_ge hlower

omit [Fintype ι] in
/-- Adding a multiple of the identity adds that multiple of the squared block displacement
to each block pairing. -/
theorem blockPairing_regularization (F : V → V) (ε : ℝ) (x y : V) (i : ι) :
    blockPairing (fun z => F z + ε • z) x y i =
      blockPairing F x y i + ε * ‖x i - y i‖ ^ 2 := by
  simp only [blockPairing, PiLp.add_apply, PiLp.smul_apply]
  have he : F x i + ε • x i - (F y i + ε • y i) =
      (F x i - F y i) + ε • (x i - y i) := by module
  rw [he, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

omit [Fintype ι] in
/-- Positive identity regularization turns a P₀ field into a P field. -/
theorem IsPZeroOn.isPOn_regularization {F : V → V} {D : Set V} {ε : ℝ}
    (h : IsPZeroOn F D) (hε : 0 < ε) : IsPOn (fun x => F x + ε • x) D := by
  intro x hx y hy hxy
  obtain ⟨i, hi, hp⟩ := h hx hy hxy
  refine ⟨i, ?_⟩
  rw [blockPairing_regularization]
  exact add_pos_of_nonneg_of_pos hp
    (mul_pos hε (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hi)) 2))

/-- Every product VI with a P field has at most one solution. -/
theorem IsPOn.subsingleton_solutions {K : ∀ i, Set (E i)} {F : V → V}
    (h : IsPOn F (feasible K)) :
    {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}.Subsingleton := by
  intro x hx y hy
  have hx' := isVariationalInequalitySolution_zero_zero_pi_iff.mp hx
  have hy' := isVariationalInequalitySolution_zero_zero_pi_iff.mp hy
  by_contra hxy
  obtain ⟨i, hi⟩ := h (fun j => (hx' j).1) (fun j => (hy' j).1) hxy
  have htestx := (hx' i).2 (y i) (hy' i).1
  have htesty := (hy' i).2 (x i) (hx' i).1
  rw [← neg_sub (x i) (y i), inner_neg_right, neg_nonneg] at htestx
  rw [blockPairing, inner_sub_left, sub_pos] at hi
  exact (hi.trans_le htestx).not_ge htesty

/-- A uniform P bound controls the norm of the weak radial sublevel. -/
theorem IsUniformlyPOn.isBounded_weakRadialSublevel {K : ∀ i, Set (E i)} {F : V → V}
    {u : V} (h : IsUniformlyPOn F (feasible K)) (hu : u ∈ feasible K) :
    Bornology.IsBounded (weakRadialSublevel K F u) := by
  obtain ⟨μ, hμ, h⟩ := h
  refine isBounded_closedBall.subset
    (t := closedBall u (‖F u‖ / μ)) (fun x hx => ?_)
  rw [mem_closedBall, dist_eq_norm]
  by_cases hxu : x = u
  · simp [hxu, div_nonneg (norm_nonneg _) hμ.le]
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hxu)
  obtain ⟨i, hi⟩ := h hx.1 hu
  rw [blockPairing, inner_sub_left] at hi
  have hestimate : -inner ℝ (F u i) (x i - u i) ≤ ‖F u‖ * ‖x - u‖ := by
    calc
      _ ≤ |inner ℝ (F u i) (x i - u i)| := neg_le_abs _
      _ ≤ ‖F u i‖ * ‖x i - u i‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖F u‖ * ‖x - u‖ := mul_le_mul (PiLp.norm_apply_le _ _)
        (by simpa only [PiLp.sub_apply] using PiLp.norm_apply_le (x - u) i)
        (norm_nonneg _) (norm_nonneg _)
  have hineq : μ * ‖x - u‖ ^ 2 ≤ ‖F u‖ * ‖x - u‖ := by
    linarith only [hi, hx.2 i, hestimate]
  apply (le_div_iff₀ hμ).mpr
  apply (mul_le_mul_iff_left₀ hd).mp
  nlinarith only [hineq]

/-- A continuous uniformly P field on a nonempty closed convex finite product has
a unique solution. -/
theorem IsUniformlyPOn.existsUnique_solution [∀ i, FiniteDimensional ℝ (E i)]
    {K : ∀ i, Set (E i)} {F : V → V} (h : IsUniformlyPOn F (feasible K))
    (hne : (feasible K).Nonempty) (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (feasible K)) :
    ∃! x, IsVariationalInequalitySolution F 0 0 (feasible K) x := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨x, hx⟩ := (compact_nonempty_solutions_of_isBounded_weakRadialSublevel
    hcl hc hF hu (h.isBounded_weakRadialSublevel hu)).1
  exact ⟨x, hx, fun y hy => h.isPOn.subsingleton_solutions hy hx⟩

/-- At a solution of a P₀ product VI the strict radial sublevel is the singleton
of the reference solution. -/
theorem IsPZeroOn.strictRadialSublevel_eq_singleton_of_solution
    {K : ∀ i, Set (E i)} {F : V → V} {u : V} (h : IsPZeroOn F (feasible K))
    (hu : IsVariationalInequalitySolution F 0 0 (feasible K) u) :
    strictRadialSublevel K F u = {u} := by
  have hu' := isVariationalInequalitySolution_zero_zero_pi_iff.mp hu
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨fun j => (hu' j).1, fun _ hn => (hn rfl).elim⟩, ?_⟩
  intro x hx
  by_contra hxu
  obtain ⟨i, hi, hP⟩ := h hx.1 (fun j => (hu' j).1) hxu
  have hsol := (hu' i).2 (x i) (hx.1 i)
  rw [blockPairing, inner_sub_left, sub_nonneg] at hP
  exact (hx.2 i hi).not_ge (hsol.trans hP)

end ProductVI
