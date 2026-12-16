/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section02.EncodedSize
import Numlib.Analysis.Convex.Function.Representation
import Numlib.Analysis.Convex.Set.Face

/-!
# Ye, Section 5.3.2: An integer lower bound for a positive coordinate

For an integral system $Ax = b$, $x \ge 0$, a coordinate that is positive at some feasible point is
at least an inverse power of two at some feasible point, with exponent the total binary width of the
nonzero entries. This sparse width bound serves the integer-data part of Theorem 5.10 of
[ye1997interior].

## Main definitions

* `Ye.sparseIntegerWidth`: the binary width of an integer, zero for zero.

## Main results

* `Ye.exists_integer_standardForm_coordinate_ge`: the lower bound on a positive coordinate.
-/

open Matrix Set ConvexAnalysis
open scoped BigOperators

namespace Ye

/-- Binary magnitude width for an already located matrix entry. Structural
zeros contribute zero. -/
def sparseIntegerWidth (z : ℤ) : ℕ := if z = 0 then 0 else z.natAbs.log2 + 1

/-- Zero has width zero. -/
@[simp] theorem sparseIntegerWidth_zero : sparseIntegerWidth 0 = 0 := by simp [sparseIntegerWidth]
/-- One has width one. -/
@[simp] theorem sparseIntegerWidth_one : sparseIntegerWidth 1 = 1 := by simp [sparseIntegerWidth]
/-- Negation preserves the width. -/
@[simp] theorem sparseIntegerWidth_neg (z : ℤ) :
    sparseIntegerWidth (-z) = sparseIntegerWidth z := by
  simp [sparseIntegerWidth]

private theorem one_add_abs_le_pow_sparseIntegerWidth (z : ℤ) :
    1 + |(z : ℝ)| ≤ 2 ^ sparseIntegerWidth z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [sparseIntegerWidth, ite_eq_right hz, ← Int.cast_abs, ← Int.natCast_natAbs,
    Int.cast_natCast, Nat.log2_eq_log_two]
  have h : 1 + z.natAbs ≤ 2 ^ (Nat.log 2 z.natAbs + 1) := by
    simpa only [Nat.succ_eq_add_one, Nat.add_comm] using
      (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two z.natAbs))
  exact_mod_cast h

private theorem sqrt_sum_sq_le_prod {k : Type*} [Fintype k] (u : k → ℝ)
    (hu : ∀ j, 0 ≤ u j) :
    Real.sqrt (∑ j, u j ^ 2) ≤ ∏ j, (1 + u j) := by
  have hsum : ∑ j, u j ^ 2 ≤ (∑ j, u j) ^ 2 := by
    rw [pow_two, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun i _ ↦ hu i) (Finset.mem_univ j)) (hu j)
  have hp (s : Finset k) : 1 + (∑ j ∈ s, u j) ≤ ∏ j ∈ s, (1 + u j) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by linarith only [hu j]))
      have hs : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg fun i _ ↦ hu i
      nlinarith only [mul_nonneg (hu j) hs]
  exact ((Real.sqrt_le_iff).mpr ⟨Finset.sum_nonneg fun j _ ↦ hu j, hsum⟩).trans
    ((le_add_of_nonneg_left zero_le_one).trans (hp Finset.univ))

/-- A real-cast integer minor is bounded by the total width of the
ambient matrix's nonzero magnitudes. -/
theorem abs_det_le_pow_sum_sparseIntegerWidth
    {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℤ) (r : k ↪ m) (c : k ↪ n) :
    |((A.submatrix r c).map (Int.castRingHom ℝ)).det| ≤
      2 ^ (∑ i, ∑ j, sparseIntegerWidth (A i j)) := by
  classical
  let : LinearOrder k := LinearOrder.lift' (Fintype.equivFin k) (Fintype.equivFin k).injective
  let M := (A.submatrix r c).map (Int.castRingHom ℝ)
  change |M.det| ≤ _
  rw [← det_transpose M, ← Real.norm_eq_abs]
  apply (norm_det_le_prod_sqrt_sum_norm_sq Mᵀ).trans
  have hrow (i : k) :
      Real.sqrt (∑ j, ‖Mᵀ j i‖ ^ 2) ≤
        (2 : ℝ) ^ (∑ j, sparseIntegerWidth (A (r i) (c j))) := by
    simp only [Real.norm_eq_abs, transpose_apply, M, map_apply, submatrix_apply,
      Int.coe_castRingHom]
    refine (sqrt_sum_sq_le_prod (fun j ↦ |(A (r i) (c j) : ℝ)|)
      (fun _ ↦ abs_nonneg _)).trans ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      (fun j _ ↦ one_add_abs_le_pow_sparseIntegerWidth (A (r i) (c j)))
  refine (Finset.prod_le_prod₀ (fun i _ ↦ Real.sqrt_nonneg _) (fun i _ ↦ hrow i)).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  apply pow_le_pow_right₀ (by norm_num)
  calc
    _ ≤ ∑ i, ∑ j, sparseIntegerWidth (A (r i) j) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_map (f := fun j ↦ sparseIntegerWidth (A (r i) j))]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := by
      rw [← Finset.sum_map (f := fun i ↦ ∑ j, sparseIntegerWidth (A i j))]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem basicFeasible_integer_abs_ge {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) (b : m → ℤ) {x : n → ℝ} {B : Set n}
    (hx : (⟨A.map (Int.castRingHom ℝ), (fun i ↦ b i), 0⟩ :
      LinearProgram m n).IsBasicFeasible B x)
    {j : n} (hj : x j ≠ 0) :
    ((2 : ℝ) ^ (∑ i, ∑ j, sparseIntegerWidth (A i j)))⁻¹ ≤ |x j| := by
  classical
  let P : LinearProgram m n := ⟨A.map (Int.castRingHom ℝ), (fun i ↦ b i), 0⟩
  have hB : P.IsColumnBasis B := hx.1
  obtain ⟨e⟩ := EncodedLinearProgram.exists_basis_equiv hB
  let f : m ↪ n := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let C₀ := A.submatrix id f
  let C := C₀.map (Int.castRingHom ℝ)
  let z (i : m) := x (f i)
  have hC : C.det ≠ 0 := by
    have hLI : LinearIndependent ℝ Cᵀ.row := hB.1.linearIndependent.comp e e.injective
    exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det C).mp
      (mulVec_injective_iff_isUnit.mp (mulVec_injective_iff.mpr hLI)))
  have hf (i : n) : i ∈ Finset.univ.map f ↔ i ∈ B := by
    rw [Finset.mem_map]
    refine ⟨fun ⟨k, _, hk⟩ ↦ hk ▸ (e k).2,
      fun hi ↦ ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, ?_⟩⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
  have hz : C *ᵥ z = P.b := by
    funext i
    change ∑ k, (A i (f k) : ℝ) * x (f k) = b i
    rw [← Finset.sum_map (f := fun k ↦ (A i k : ℝ) * x k)]
    rw [Finset.sum_subset (Finset.subset_univ (Finset.univ.map f)) (fun k _ hk ↦ by
      rw [hx.2.2 k (fun h ↦ hk ((hf k).mpr h)), mul_zero])]
    exact congrFun hx.2.1.1 i
  have hCramer : C.cramer P.b = C.det • z := by
    rw [cramer_eq_adjugate_mulVec, ← hz, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have hjB : j ∈ B := not_not.mp fun hn ↦ hj (hx.2.2 _ hn)
  let k := e.symm ⟨j, hjB⟩
  have hk : f k = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hjB⟩)
  have hvalue := congrFun hCramer k
  rw [cramer_apply] at hvalue
  change (C.updateCol k P.b).det = C.det * x (f k) at hvalue
  rw [hk] at hvalue
  have he : ((C₀.updateCol k b).det : ℝ) = (C.updateCol k P.b).det := by
    rw [Int.cast_det]
    congr 1
    ext i l
    by_cases hl : l = k
    · subst l
      simp [P]
    · simp [C, hl]
  have hnum : (C₀.updateCol k b).det ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero, hvalue] at he
    exact (mul_ne_zero hC hj) he.symm
  have hnum₁ : (1 : ℝ) ≤ |((C₀.updateCol k b).det : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hnum)
  rw [he, hvalue, abs_mul] at hnum₁
  have hden : |C.det| ≤ (2 : ℝ) ^ (∑ i, ∑ j, sparseIntegerWidth (A i j)) :=
    abs_det_le_pow_sum_sparseIntegerWidth A (Function.Embedding.refl _) f
  apply (inv_le_iff_one_le_mul₀ (by positivity)).mpr
  exact hnum₁.trans (by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hden (abs_nonneg (x j)))

/-- A positive bounded coordinate on an integral nonnegative system has a
feasible witness at least an inverse power of two. One identity column
per equation supplies a full-row-rank extension, and their zero face
keeps the witness feasible for the original equations. -/
theorem exists_integer_standardForm_coordinate_ge
    {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) (b : m → ℤ) (j : n) {x : n → ℝ}
    (hx : A.map (Int.castRingHom ℝ) *ᵥ x = fun i ↦ (b i : ℝ))
    (hx₀ : 0 ≤ x) (hxj : 0 < x j)
    (hbounded : ∃ M : ℝ, ∀ v : n → ℝ,
      A.map (Int.castRingHom ℝ) *ᵥ v = (fun i ↦ (b i : ℝ)) → 0 ≤ v → v j ≤ M) :
    ∃ v : n → ℝ, A.map (Int.castRingHom ℝ) *ᵥ v = (fun i ↦ (b i : ℝ)) ∧ 0 ≤ v ∧
      ((2 : ℝ) ^ ((∑ i, ∑ j, sparseIntegerWidth (A i j)) + Fintype.card m))⁻¹ ≤ v j := by
  classical
  let P : LinearProgram m n := ⟨A.map (Int.castRingHom ℝ), fun i ↦ b i, 0⟩
  let f : (n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  have hclosed := (P.polyhedral_primalFeasible.image f).isClosed
  obtain ⟨M, hM⟩ := hbounded
  have hb : BddAbove (f '' P.primalFeasible) := ⟨M, by
    rintro _ ⟨v, hv, rfl⟩
    exact hM v hv.1 hv.2⟩
  obtain ⟨v, hv, hvmax⟩ := hclosed.csSup_mem (Set.Nonempty.image f ⟨x, hx, hx₀⟩) hb
  have hm (u : n → ℝ) (hu : u ∈ P.primalFeasible) : u j ≤ v j := by
    have he := le_csSup hb (mem_image_of_mem f hu)
    exact he.trans_eq hvmax.symm
  let A' := fromCols A (1 : Matrix m m ℤ)
  let Q : LinearProgram m (n ⊕ m) := ⟨A'.map (Int.castRingHom ℝ), fun i ↦ b i, 0⟩
  let u₀ := Sum.elim v (0 : m → ℝ)
  have hQeq (u : n ⊕ m → ℝ) :
      Q.A *ᵥ u = P.A *ᵥ (u ∘ Sum.inl) + (u ∘ Sum.inr) := by
    have hA : Q.A = fromCols P.A (1 : Matrix m m ℝ) := by
      ext i (k | k)
      · rfl
      · by_cases h : i = k <;> simp [Q, A', h]
    rw [hA, fromCols_mulVec, one_mulVec]
  have hu₀ : u₀ ∈ Q.primalFeasible := by
    refine ⟨?_, ?_⟩
    · rw [hQeq]
      change P.A *ᵥ v + 0 = P.b
      rw [add_zero]
      exact hv.1
    · rintro (k | k)
      · exact hv.2 k
      · exact le_rfl
  let g : (n ⊕ m → ℝ) →ₗ[ℝ] ℝ := -(∑ k : m, LinearMap.proj (Sum.inr k))
  have hg (u : n ⊕ m → ℝ) : g u = -(∑ k : m, u (Sum.inr k)) := by simp [g]
  have hg₀ : g u₀ = 0 := by simp [hg, u₀]
  have hQconv := Q.polyhedral_primalFeasible.convex
  let F := Q.primalFeasible ∩ {u | g u = g u₀}
  have hF : IsFace Q.primalFeasible F :=
    hQconv.isFace_inter_setOf_eq (g := g) (α := g u₀) (fun u hu ↦ by
      rw [hg, hg₀, neg_nonpos]
      exact Finset.sum_nonneg fun k _ ↦ hu.2 _)
  have hFun (u : n ⊕ m → ℝ) (hu : u ∈ F) : u ∘ Sum.inl ∈ P.primalFeasible := by
    have he : ∑ k : m, u (Sum.inr k) = 0 := by
      have hh := hu.2
      change g u = g u₀ at hh
      rw [hg, hg₀, neg_eq_zero] at hh
      exact hh
    have hzero : u ∘ Sum.inr = 0 := funext fun k ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hu.1.2 (Sum.inr k))).mp he k
        (Finset.mem_univ k)
    have hh := hu.1.1
    change Q.A *ᵥ u = P.b at hh
    rw [hQeq, hzero, add_zero] at hh
    exact ⟨hh, fun k ↦ hu.1.2 (Sum.inl k)⟩
  let ℓ : (n ⊕ m → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (Sum.inl j)
  let G := F ∩ {u | ℓ u = ℓ u₀}
  have hG : IsFace F G :=
    hF.convex.isFace_inter_setOf_eq (g := ℓ) (α := ℓ u₀) fun u hu ↦ hm _ (hFun u hu)
  have hG₀ : u₀ ∈ G := ⟨⟨hu₀, rfl⟩, rfl⟩
  have hGcl : IsClosed G := (Q.polyhedral_primalFeasible.isClosed.inter
    (isClosed_eq g.continuous_of_finiteDimensional continuous_const)).inter
    (isClosed_eq ℓ.continuous_of_finiteDimensional continuous_const)
  have hnoline : ConvexAnalysis.ContainsNoLine G := by
    intro a d hd
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra! hn
      exact hd (funext hn)
    let t := (-a i - 1) / d i
    refine ⟨t, fun ht ↦ ?_⟩
    have hp := ht.1.1.2 i
    change 0 ≤ a i + t * d i at hp
    rw [show t * d i = -a i - 1 from div_mul_cancel₀ _ hi] at hp
    linarith only [hp]
  obtain ⟨w, hw⟩ := ConvexAnalysis.extremePoints_nonempty_of_containsNoLine hG.convex
    hGcl hnoline ⟨u₀, hG₀⟩
  have hw' : w ∈ Q.primalFeasible.extremePoints ℝ :=
    isFace_singleton.mp ((hF.trans hG).trans (isFace_singleton.mpr hw))
  have hsurj : Function.Surjective Q.A.mulVecLin := by
    intro a
    refine ⟨Sum.elim (0 : n → ℝ) a, ?_⟩
    change Q.A *ᵥ Sum.elim (0 : n → ℝ) a = a
    rw [hQeq]
    change P.A *ᵥ 0 + a = a
    rw [mulVec_zero, zero_add]
  obtain ⟨B, hwB⟩ := (Q.exists_basicFeasible_iff_mem_extremePoints hsurj).mpr hw'
  have hwj : w (Sum.inl j) = v j := hw.1.2
  have hwj₀ : 0 < w (Sum.inl j) := hwj ▸ hxj.trans_le (hm x ⟨hx, hx₀⟩)
  have hd := basicFeasible_integer_abs_ge A' b hwB hwj₀.ne'
  rw [abs_of_pos hwj₀] at hd
  have hwidth :
      (∑ i, ∑ k, sparseIntegerWidth (A' i k)) =
        (∑ i, ∑ k, sparseIntegerWidth (A i k)) + Fintype.card m := by
    have hrow (i : m) : ∑ k : m, sparseIntegerWidth ((1 : Matrix m m ℤ) i k) = 1 := by
      simp [Matrix.one_apply, apply_ite]
    simp only [A', Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr,
      hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, mul_one]
  rw [hwidth] at hd
  have hwP := hFun w hw.1.1
  exact ⟨w ∘ Sum.inl, hwP.1, hwP.2, hd⟩

end Ye
