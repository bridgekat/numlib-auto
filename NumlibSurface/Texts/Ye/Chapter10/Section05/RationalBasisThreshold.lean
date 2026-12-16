/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section02.EncodedTermination
import NumlibSurface.Texts.Ye.Chapter10.Section05.BasisPerturbation

/-!
# Ye, Section 10.5.2: Binary thresholds for optimal-basis identification

This module proves the rational part of Theorem 10.3 of [ye1997interior]. For integer data of binary
size $L$, the signed basic coordinates that are nonzero are bounded away from zero by $2^{-O(L)}$,
so perturbations smaller than this separation after sensitivity amplification cannot make a new
basis optimal. Combined with the gap-to-data estimate at the correct strict complementarity
partition, a gap below $2^{-t}$ with $t \le 36L$ suffices.

## Main results

* Exercise 10.3, `Ye.optimalBasis_stable_binary`: a binary radius for the stability of optimal
  bases.
* Theorem 10.3, `Ye.basisIdentificationExponent_spec` and `Ye.theorem_10_3_rational_threshold`: the
  threshold $\bar t \le 36L$ for rational data.

## Deviations from the source

* **Theorem 10.3** (correction). As in the small-gap part, the partition guess is the strict
  complementarity partition. See `Ye.theorem_10_3_wrongPartition_counterexample`.
-/

open Matrix Set
open scoped Matrix

namespace Ye
open LinearProgram

namespace EncodedLinearProgram

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem mulVec_norm_le_of_abs_entries {i j : Type*} [Fintype i] [Fintype j]
    (A : Matrix i j ℝ) {K : ℝ} (hK : 0 ≤ K) (hA : ∀ a b, |A a b| ≤ K) (x : j → ℝ) :
    ‖A *ᵥ x‖ ≤ (Fintype.card j : ℝ) * K * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ∑ b, |A a b * x b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : j, K * ‖x‖ := by
      apply Finset.sum_le_sum
      intro b _
      rw [abs_mul]
      exact mul_le_mul (hA a b) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x b)
        (abs_nonneg _) hK
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

private theorem abs_matrix_entry_le_binary (D : EncodedLinearProgram m n) (i : m) (j : n) :
    |D.toLinearProgram.A i j| ≤ (2 : ℝ) ^ D.bitSize := by
  apply (D.A i j).abs_value_le_pow.trans
  apply pow_le_pow_right₀ (by norm_num)
  have hi : (∑ k, (D.A i k).bitSize) ≤ ∑ l, ∑ k, (D.A l k).bitSize :=
    Finset.single_le_sum (f := fun l ↦ ∑ k, (D.A l k).bitSize)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hj : (D.A i j).bitSize ≤ ∑ k, (D.A i k).bitSize :=
    Finset.single_le_sum (f := fun k ↦ (D.A i k).bitSize)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  unfold bitSize
  exact (hj.trans hi).trans (by omega)

private theorem card_cast_le_pow (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
  exact_mod_cast k.lt_two_pow_self.le

private theorem mulVec_norm_encoded (D : EncodedLinearProgram m n) (x : n → ℝ) :
    ‖D.toLinearProgram.A *ᵥ x‖ ≤ (2 : ℝ) ^ D.conditionExponent * ‖x‖ := by
  apply (mulVec_norm_le_of_abs_entries _ (by positivity) (D.abs_matrix_entry_le_binary) x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ (2 : ℝ) ^ Fintype.card n * 2 ^ D.bitSize :=
      mul_le_mul_of_nonneg_right (card_cast_le_pow _) (by positivity)
    _ = (2 : ℝ) ^ (Fintype.card n + D.bitSize) := by rw [pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold conditionExponent; omega)

private theorem transpose_mulVec_norm_encoded (D : EncodedLinearProgram m n) (x : m → ℝ) :
    ‖D.toLinearProgram.Aᵀ *ᵥ x‖ ≤ (2 : ℝ) ^ D.conditionExponent * ‖x‖ := by
  have hA (i : n) (j : m) : |D.toLinearProgram.Aᵀ i j| ≤ (2 : ℝ) ^ D.bitSize :=
    D.abs_matrix_entry_le_binary j i
  apply (mulVec_norm_le_of_abs_entries _ (by positivity) hA x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ (2 : ℝ) ^ Fintype.card m * 2 ^ D.bitSize :=
      mul_le_mul_of_nonneg_right (card_cast_le_pow _) (by positivity)
    _ = (2 : ℝ) ^ (Fintype.card m + D.bitSize) := by rw [pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold conditionExponent; omega)

private theorem inverse_mulVec_norm_encoded (D : EncodedLinearProgram m n)
    (f : m ↪ n) (C : Matrix m m ℝ) (hC : C = D.toLinearProgram.A.submatrix id f)
    [DecidableEq m] (hdet : C.det ≠ 0) (x : m → ℝ) :
    ‖C⁻¹ *ᵥ x‖ ≤ (2 : ℝ) ^ D.conditionExponent * ‖x‖ ∧
      ‖(Cᵀ)⁻¹ *ᵥ x‖ ≤ (2 : ℝ) ^ D.conditionExponent * ‖x‖ := by
  let I := Fintype.card m ^ 2 + 3 * Fintype.card m + D.bitSize
  have hb (i j : m) : |C⁻¹ i j| ≤ (2 : ℝ) ^ I := by
    rw [hC]
    exact D.inverseEntry_le (Function.Embedding.refl m) f (hC ▸ hdet) i j
  have hb' (i j : m) : |(Cᵀ)⁻¹ i j| ≤ (2 : ℝ) ^ I := by
    rw [← transpose_nonsing_inv]
    exact hb j i
  have h := mulVec_norm_le_of_abs_entries C⁻¹ (by positivity : 0 ≤ (2 : ℝ) ^ I) hb x
  have h' := mulVec_norm_le_of_abs_entries (Cᵀ)⁻¹ (by positivity : 0 ≤ (2 : ℝ) ^ I) hb' x
  have hE : (Fintype.card m : ℝ) * 2 ^ I ≤ (2 : ℝ) ^ D.conditionExponent := by
    calc
      _ ≤ (2 : ℝ) ^ Fintype.card m * 2 ^ I :=
        mul_le_mul_of_nonneg_right (card_cast_le_pow _) (by positivity)
      _ = (2 : ℝ) ^ (Fintype.card m + I) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold I conditionExponent; omega)
  exact ⟨h.trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _)),
    h'.trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))⟩

private theorem nonneg_of_close_of_abs_ge {x y r : ℝ} (hy : 0 ≤ y)
    (hclose : |y - x| < r) (hsep : x ≠ 0 → r ≤ |x|) : 0 ≤ x := by
  by_contra! hx
  have hs := hsep hx.ne
  rw [abs_of_neg hx] at hs
  have he : -x ≤ |y - x| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hx.le.trans hy))]
    linarith only [hy]
  exact (hs.trans he).not_gt hclose

/-- A binary exponent for a data neighborhood in which every optimal
basis of a perturbed LP is optimal for the encoded original LP. -/
def optimalBasisRadiusExponent (D : EncodedLinearProgram m n) : ℕ :=
  D.complementarityExponent + 2 * D.conditionExponent + 2

/-- Quantitative **Exercise 10.3** of [ye1997interior]. Data errors within
the inverse binary radius preserve optimality of every perturbed basis. -/
theorem optimalBasis_stable_binary (D : EncodedLinearProgram m n)
    (b' : m → ℝ) (c' : n → ℝ)
    (hb' : ‖b' - D.toLinearProgram.b‖ ≤ ((2 : ℝ) ^ D.optimalBasisRadiusExponent)⁻¹)
    (hc' : ‖c' - D.toLinearProgram.c‖ ≤ ((2 : ℝ) ^ D.optimalBasisRadiusExponent)⁻¹)
    (B : Set n) (hB : (LinearProgram.mk D.toLinearProgram.A b' c').IsOptimalBasis B) :
    D.toLinearProgram.IsOptimalBasis B := by
  classical
  let P := D.toLinearProgram
  let G := (2 : ℝ) ^ D.conditionExponent
  let r := ((2 : ℝ) ^ D.complementarityExponent)⁻¹
  let ε := ((2 : ℝ) ^ D.optimalBasisRadiusExponent)⁻¹
  have hG : 1 ≤ G := one_le_pow₀ (by norm_num)
  have hG₀ : 0 < G := zero_lt_one.trans_le hG
  have hr : 0 < r := by dsimp only [r]; positivity
  have hε : ε = r / (4 * G ^ 2) := by
    have he : (2 : ℝ) ^ D.optimalBasisRadiusExponent =
        (2 : ℝ) ^ D.complementarityExponent * (4 * G ^ 2) := by
      unfold optimalBasisRadiusExponent
      rw [pow_add, pow_add, Nat.mul_comm 2 D.conditionExponent, pow_mul]
      change (2 : ℝ) ^ D.complementarityExponent * G ^ 2 * 2 ^ 2 = _
      ring
    unfold ε r
    rw [he, mul_inv, div_eq_mul_inv]
  have hbudget : (1 + G ^ 2) * ε < r := by
    rw [hε, ← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 4 * G ^ 2)).mpr
    have hG₂ : 1 ≤ G ^ 2 := one_le_pow₀ hG
    nlinarith only [mul_le_mul_of_nonneg_right hG₂ hr.le,
      mul_pos (sq_pos_of_pos hG₀) hr]
  have hbudget' : G * ε < r := by
    have hle : G ≤ 1 + G ^ 2 := by nlinarith only [sq_nonneg (G - 1 / 2)]
    exact (mul_le_mul_of_nonneg_right hle (by dsimp only [ε]; positivity)).trans_lt hbudget
  obtain ⟨x', hx', ⟨y', s'⟩, hy', hs'B⟩ := hB
  have hbasis : P.IsColumnBasis B := hx'.1
  obtain ⟨e⟩ := exists_basis_equiv hbasis
  let f : m ↪ n := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let C : Matrix m m ℝ := P.A.submatrix id f
  have hLI : LinearIndependent ℝ Cᵀ.row := hbasis.1.linearIndependent.comp e e.injective
  have hC : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hLI))
  have hCT : IsUnit Cᵀ.det := by rwa [det_transpose]
  have hCu : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr hC
  have hCTu : IsUnit Cᵀ := (Matrix.isUnit_iff_isUnit_det Cᵀ).mpr hCT
  have hdet := isUnit_iff_ne_zero.mp hC
  have hmap (j : n) : j ∈ Finset.univ.map f ↔ j ∈ B := by
    rw [Finset.mem_map]
    refine ⟨?_, fun hj => ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _, ?_⟩⟩
    · rintro ⟨i, _, rfl⟩
      exact (e i).property
    · exact congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
  have hrestrict (x : n → ℝ) (hs : ∀ j ∉ B, x j = 0) :
      C *ᵥ (fun i => x (f i)) = P.A *ᵥ x := by
    funext i
    change (∑ k, P.A i (f k) * x (f k)) = ∑ j, P.A i j * x j
    rw [← Finset.sum_map (f := fun j => P.A i j * x j)]
    exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
      rw [hs j (fun h => hj ((hmap j).mpr h)), mul_zero])
  have hrestrictDual (y : m → ℝ) (i : m) : (Cᵀ *ᵥ y) i = (P.Aᵀ *ᵥ y) (f i) := rfl
  let v := C⁻¹ *ᵥ P.b
  let x : n → ℝ := fun j => if hj : j ∈ B then v (e.symm ⟨j, hj⟩) else 0
  let y := (Cᵀ)⁻¹ *ᵥ (fun i => P.c (f i))
  let s := P.c - P.Aᵀ *ᵥ y
  have hxF (i : m) : x (f i) = v i := by
    have hi : f i ∈ B := (e i).property
    simp only [x, dite_eq_left hi]
    change v (e.symm (e i)) = v i
    rw [Equiv.symm_apply_apply]
  have hxoff (j : n) (hj : j ∉ B) : x j = 0 := by simp only [x, dite_eq_right hj]
  have hx : P.IsBasicSolution B x := by
    refine ⟨hbasis, ?_, hxoff⟩
    rw [← hrestrict x hxoff, show (fun i => x (f i)) = v from funext hxF]
    exact mulVec_nonsing_inv_mulVec hCu _
  have hyB : P.IsDualBasicSolution B y := by
    refine ⟨hbasis, fun j hj => ?_⟩
    let i := e.symm ⟨j, hj⟩
    have he : f i = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
    have hsolve : Cᵀ *ᵥ y = (fun i => P.c (f i)) :=
      mulVec_nonsing_inv_mulVec hCTu _
    simpa only [hrestrictDual, he] using congrFun hsolve i
  have hs : P.Aᵀ *ᵥ y + s = P.c := by simp only [s, add_sub_cancel]
  have hx'B : C *ᵥ (fun i => x' (f i)) = b' :=
    (hrestrict x' hx'.2.2).trans hx'.2.1.1
  have hy'B : Cᵀ *ᵥ y' = (fun i => c' (f i)) := by
    funext i
    have he := congrFun hy'.1 (f i)
    change (P.Aᵀ *ᵥ y') (f i) + s' (f i) = c' (f i) at he
    have hzero : s' (f i) = 0 := hs'B (f i) (e i).property
    simpa only [hzero, add_zero, hrestrictDual] using he
  have hxb : (fun i => x' (f i)) - v = C⁻¹ *ᵥ (b' - P.b) := by
    rw [mulVec_sub, ← hx'B, nonsing_inv_mulVec_mulVec hCu]
  have hyb : y' - y = (Cᵀ)⁻¹ *ᵥ (fun i => (c' - P.c) (f i)) := by
    rw [show (fun i => (c' - P.c) (f i)) = (fun i => c' (f i)) - (fun i => P.c (f i)) from rfl,
      mulVec_sub, ← hy'B, nonsing_inv_mulVec_mulVec hCTu]
  have hX : ‖(fun i => x' (f i)) - v‖ ≤ G * ε := by
    rw [hxb]
    exact ((D.inverse_mulVec_norm_encoded f C rfl hdet _).1).trans
      (mul_le_mul_of_nonneg_left hb' hG₀.le)
  have hY : ‖y' - y‖ ≤ G * ε := by
    rw [hyb]
    apply ((D.inverse_mulVec_norm_encoded f C rfl hdet _).2).trans
    apply mul_le_mul_of_nonneg_left _ hG₀.le
    have hnorm : ‖(fun i => (c' - P.c) (f i))‖ ≤ ‖c' - P.c‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm _ (f i)
    exact hnorm.trans hc'
  have hSb : s' - s = (c' - P.c) - P.Aᵀ *ᵥ (y' - y) := by
    have he : s' = c' - P.Aᵀ *ᵥ y' := eq_sub_of_add_eq' hy'.1
    rw [he, show s = P.c - P.Aᵀ *ᵥ y from rfl, mulVec_sub]
    abel
  have hS : ‖s' - s‖ ≤ (1 + G ^ 2) * ε := by
    rw [hSb]
    calc
      _ ≤ ‖c' - P.c‖ + ‖P.Aᵀ *ᵥ (y' - y)‖ := norm_sub_le _ _
      _ ≤ ε + G * (G * ε) := add_le_add hc'
        ((D.transpose_mulVec_norm_encoded _).trans (mul_le_mul_of_nonneg_left hY hG₀.le))
      _ = _ := by ring
  have hxn (j : n) : 0 ≤ x j := by
    by_cases hj : j ∈ B
    · let i := e.symm ⟨j, hj⟩
      have he : f i = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
      have hval : |x' j - x j| ≤ G * ε := by
        have hh : ‖((fun k => x' (f k)) - v) i‖ ≤ G * ε :=
          (norm_le_pi_norm _ i).trans hX
        simpa only [Real.norm_eq_abs, Pi.sub_apply, ← hxF i, he] using hh
      exact nonneg_of_close_of_abs_ge (hx'.2.1.2 j) (hval.trans_lt hbudget')
        (fun hn => D.basicPrimalCoordinate_abs_ge_of_ne_zero hx hn)
    · rw [hxoff j hj]
  have hsn (j : n) : 0 ≤ s j := by
    have hval : |s' j - s j| ≤ (1 + G ^ 2) * ε := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using (norm_le_pi_norm (s' - s) j).trans hS
    exact nonneg_of_close_of_abs_ge (hy'.2 j) (hval.trans_lt hbudget)
      (fun hn => D.basicDualSlack_abs_ge_of_ne_zero (ys := (y, s)) hyB hs hn)
  refine ⟨x, ⟨hbasis, ⟨hx.2.1, hxn⟩, hxoff⟩, ⟨y, s⟩, ⟨hs, hsn⟩, fun j hj => ?_⟩
  change P.c j - (P.Aᵀ *ᵥ y) j = 0
  rw [hyB.2 j hj, sub_self]


variable [Nonempty n]

private theorem basisIdentificationPerturbation_norm_le_binary (D : EncodedLinearProgram m n)
    (hA : LinearIndependent ℝ D.toLinearProgram.A) (q₀ : PrimalDualPotentialState D.toLinearProgram)
    {x₀ x : n → ℝ} {ys₀ ys : (m → ℝ) × (n → ℝ)}
    (h₀ : D.toLinearProgram.strictlyComplementary x₀ ys₀)
    (hx : x ∈ D.toLinearProgram.primalFeasible) (hy : ys ∈ D.toLinearProgram.dualFeasible) :
    let S := (complementarityPartition x₀ ys₀.2).1
    let Q := basisIdentificationPerturbation D.toLinearProgram S x ys
    let r := ((2 : ℝ) ^ D.complementarityExponent)⁻¹
    let G := (2 : ℝ) ^ D.conditionExponent
    ‖Q.b - D.toLinearProgram.b‖ ≤ G * ((x ⬝ᵥ ys.2) / r) ∧
      ‖Q.c - D.toLinearProgram.c‖ ≤ (x ⬝ᵥ ys.2) / r := by
  classical
  let P := D.toLinearProgram
  let S := (complementarityPartition x₀ ys₀.2).1
  let Q := basisIdentificationPerturbation P S x ys
  let r := ((2 : ℝ) ^ D.complementarityExponent)⁻¹
  let g := x ⬝ᵥ ys.2
  have hr : 0 < r := by unfold r; positivity
  have hξ := D.strictComplementaritySize_ge_binary q₀ hA
  obtain ⟨_, hp, hd⟩ := strictComplementaritySize_spec q₀ (Matrix.mulVec_injective_iff.mpr hA) h₀
  have hx₀ : 0 ≤ x := hx.2
  have hy₀ : 0 ≤ ys.2 := hy.2
  have hg : 0 ≤ g := dotProduct_nonneg_of_nonneg hx₀ hy₀
  have hxsmall (j : n) (hj : j ∉ S) : x j ≤ g / r := by
    have hsj : 0 < ys₀.2 j := by
      have hh := h₀.2.2.2 j
      have hnon : ¬ 0 < x₀ j := hj
      linarith only [le_of_not_gt hnon, hh]
    obtain ⟨v, hv, hlarge⟩ := hd j hsj
    have hprod : x j * v.2 j ≤ x ⬝ᵥ v.2 :=
      Finset.single_le_sum (fun i _ => mul_nonneg (hx₀ i) (hv.1.2 i)) (Finset.mem_univ j)
    have hdot : x ⬝ᵥ v.2 ≤ g := by
      have hval : P.dualObjective ys ≤ P.dualObjective v := hv.2 hy
      have h₁ := P.dualityGap_eq_dotProduct hx hv.1
      have h₂ := P.dualityGap_eq_dotProduct hx hy
      unfold LinearProgram.dualityGap at h₁ h₂
      change x ⬝ᵥ v.2 ≤ x ⬝ᵥ ys.2
      linarith only [hval, h₁, h₂]
    apply (le_div_iff₀ hr).mpr
    exact (mul_le_mul_of_nonneg_left (hξ.trans hlarge) (hx₀ j)).trans (hprod.trans hdot)
  have hssmall (j : n) (hj : j ∈ S) : ys.2 j ≤ g / r := by
    obtain ⟨v, hv, hlarge⟩ := hp j hj
    have hprod : v j * ys.2 j ≤ v ⬝ᵥ ys.2 :=
      Finset.single_le_sum (fun i _ => mul_nonneg (hv.1.2 i) (hy₀ i)) (Finset.mem_univ j)
    have hdot : v ⬝ᵥ ys.2 ≤ g := by
      have hval : P.primalObjective v ≤ P.primalObjective x := hv.2 hx
      have h₁ := P.dualityGap_eq_dotProduct hv.1 hy
      have h₂ := P.dualityGap_eq_dotProduct hx hy
      unfold LinearProgram.dualityGap at h₁ h₂
      change v ⬝ᵥ ys.2 ≤ x ⬝ᵥ ys.2
      linarith only [hval, h₁, h₂]
    apply (le_div_iff₀ hr).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (hξ.trans hlarge) (hy₀ j)).trans (hprod.trans hdot)
  have hxS : ‖Sᶜ.indicator x‖ ≤ g / r := by
    apply (pi_norm_le_iff_of_nonneg (div_nonneg hg hr.le)).mpr
    intro j
    by_cases hj : j ∈ S
    · simpa [indicator_apply, hj] using div_nonneg hg hr.le
    · simpa [indicator_apply, hj, Real.norm_eq_abs, abs_of_nonneg (hx₀ j)] using hxsmall j hj
  have hsS : ‖S.indicator ys.2‖ ≤ g / r := by
    apply (pi_norm_le_iff_of_nonneg (div_nonneg hg hr.le)).mpr
    intro j
    by_cases hj : j ∈ S
    · simpa [indicator_apply, hj, Real.norm_eq_abs, abs_of_nonneg (hy₀ j)] using hssmall j hj
    · simpa [indicator_apply, hj] using div_nonneg hg hr.le
  have hcomp (V : Set n) (u : n → ℝ) : V.indicator u - u = -Vᶜ.indicator u := by
    ext i
    by_cases hi : i ∈ V <;> simp [hi]
  have hb : Q.b - P.b = -(P.A *ᵥ Sᶜ.indicator x) := by
    change P.A *ᵥ S.indicator x - P.b = _
    rw [← hx.1, ← mulVec_sub, hcomp, mulVec_neg]
  have hc : Q.c - P.c = -S.indicator ys.2 := by
    change P.Aᵀ *ᵥ ys.1 + Sᶜ.indicator ys.2 - P.c = _
    rw [← hy.1, add_sub_add_left_eq_sub, hcomp, compl_compl]
  change ‖Q.b - P.b‖ ≤ (2 : ℝ) ^ D.conditionExponent * (g / r) ∧ ‖Q.c - P.c‖ ≤ g / r
  rw [hb, hc, norm_neg, norm_neg]
  exact ⟨(D.mulVec_norm_encoded _).trans
    (mul_le_mul_of_nonneg_left hxS (by positivity)), hsS⟩

/-- The exponent used by the binary gap test in Theorem 10.3. -/
def basisIdentificationExponent (D : EncodedLinearProgram m n) : ℕ :=
  D.optimalBasisRadiusExponent + D.complementarityExponent + D.conditionExponent + 1

/-- For full row rank, the exponent is at most thirty-six times the dense
binary input length. -/
theorem basisIdentificationExponent_le_bitSize (D : EncodedLinearProgram m n)
    (hA : LinearIndependent ℝ D.toLinearProgram.A) :
    D.basisIdentificationExponent ≤ 36 * D.bitSize := by
  have hc := D.complementarityExponent_le_bitSize hA
  have he := D.conditionExponent_le_bitSize hA
  have hpos : 1 ≤ D.bitSize :=
    (Nat.succ_le_of_lt Fintype.card_pos).trans D.card_variables_le_bitSize
  unfold basisIdentificationExponent optimalBasisRadiusExponent
  omega

/-- **Theorem 10.3** of [ye1997interior]. Under the correct strict
complementarity partition, a gap bounded by an inverse power of two
whose exponent is linear in the encoded input length suffices to recover
an optimal basis of the original LP. The strict reference state supplies
the compactness hypotheses for the coordinate-size estimate. -/
theorem basisIdentificationExponent_spec (D : EncodedLinearProgram m n)
    (hA : LinearIndependent ℝ D.toLinearProgram.A) (q₀ : PrimalDualPotentialState D.toLinearProgram)
    {x₀ : n → ℝ} {ys₀ : (m → ℝ) × (n → ℝ)} (h₀ : D.toLinearProgram.strictlyComplementary x₀ ys₀) :
    let t := D.basisIdentificationExponent
    0 < t ∧ t ≤ 36 * D.bitSize ∧
    ∀ {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)},
      x ∈ D.toLinearProgram.primalFeasible → ys ∈ D.toLinearProgram.dualFeasible →
      x ⬝ᵥ ys.2 ≤ ((2 : ℝ) ^ t)⁻¹ → ∀ B : Set n,
      (basisIdentificationPerturbation D.toLinearProgram
        (complementarityPartition x₀ ys₀.2).1 x ys).IsOptimalBasis B →
      D.toLinearProgram.IsOptimalBasis B := by
  have ht : 0 < D.basisIdentificationExponent := by unfold basisIdentificationExponent; omega
  refine ⟨ht, D.basisIdentificationExponent_le_bitSize hA, fun {x ys} hx hy hgap B hB => ?_⟩
  let P := D.toLinearProgram
  let Q := basisIdentificationPerturbation P (complementarityPartition x₀ ys₀.2).1 x ys
  let ε := ((2 : ℝ) ^ D.optimalBasisRadiusExponent)⁻¹
  let r := ((2 : ℝ) ^ D.complementarityExponent)⁻¹
  let G := (2 : ℝ) ^ D.conditionExponent
  have hG : 1 ≤ G := one_le_pow₀ (by norm_num)
  have hG₀ : 0 < G := zero_lt_one.trans_le hG
  have hr : 0 < r := by unfold r; positivity
  have hε : 0 < ε := by unfold ε; positivity
  have hmax : G * (((2 : ℝ) ^ D.basisIdentificationExponent)⁻¹ / r) = ε / 2 := by
    have hp : (2 : ℝ) ^ D.basisIdentificationExponent =
        (2 : ℝ) ^ D.optimalBasisRadiusExponent * 2 ^ D.complementarityExponent * G * 2 := by
      simp only [basisIdentificationExponent, pow_add, pow_one, G]
    rw [hp]
    let U := (2 : ℝ) ^ D.optimalBasisRadiusExponent
    let V := (2 : ℝ) ^ D.complementarityExponent
    have hU : 0 < U := by unfold U; positivity
    have hV : 0 < V := by unfold V; positivity
    change G * ((U * V * G * 2)⁻¹ / V⁻¹) = U⁻¹ / 2
    field_simp [hG₀.ne', hU.ne', hV.ne']
  have hsmall : G * ((x ⬝ᵥ ys.2) / r) ≤ ε := by
    have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgap hr.le) hG₀.le
    rw [hmax] at h
    exact h.trans (half_le_self hε.le)
  have hgap₀ : 0 ≤ x ⬝ᵥ ys.2 := dotProduct_nonneg_of_nonneg hx.2 hy.2
  have hc' : (x ⬝ᵥ ys.2) / r ≤ ε :=
    (le_mul_of_one_le_left (div_nonneg hgap₀ hr.le) hG).trans hsmall
  obtain ⟨hb, hc⟩ := D.basisIdentificationPerturbation_norm_le_binary hA q₀ h₀ hx hy
  exact D.optimalBasis_stable_binary Q.b Q.c (hb.trans hsmall) (hc.trans hc') B hB

end EncodedLinearProgram

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The rational threshold of Theorem 10.3, stated as an existential
positive exponent bounded linearly by the input width. -/
theorem theorem_10_3_rational_threshold [Nonempty n] (D : EncodedLinearProgram m n)
    (hA : LinearIndependent ℝ D.toLinearProgram.A) (q₀ : PrimalDualPotentialState D.toLinearProgram)
    {x₀ : n → ℝ} {ys₀ : (m → ℝ) × (n → ℝ)} (h₀ : D.toLinearProgram.strictlyComplementary x₀ ys₀) :
    ∃ t : ℕ, 0 < t ∧ t ≤ 36 * D.bitSize ∧
    ∀ {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)},
      x ∈ D.toLinearProgram.primalFeasible → ys ∈ D.toLinearProgram.dualFeasible →
      x ⬝ᵥ ys.2 ≤ ((2 : ℝ) ^ t)⁻¹ → ∀ B : Set n,
      (basisIdentificationPerturbation D.toLinearProgram
        (complementarityPartition x₀ ys₀.2).1 x ys).IsOptimalBasis B →
      D.toLinearProgram.IsOptimalBasis B :=
  ⟨D.basisIdentificationExponent, D.basisIdentificationExponent_spec hA q₀ h₀⟩

end Ye
