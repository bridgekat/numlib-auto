/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section02.Encoding
import NumlibSurface.Texts.Ye.Chapter05.Section02.BasicCoordinates

/-!
# Ye, Section 5.2.2: A binary lower bound on the strict complementarity size

Exercise 5.4 of [ye1997interior] asks to prove $\xi(A, b, c) \ge 2^{-L}$ for integral data of size
$L$. This module defines linear programs with encoded rational data and proves the bound for
positive coordinates of basic optimal points, and hence for $\xi$.

## Main definitions

* `Ye.EncodedLinearProgram`: a linear program with encoded rational data.

## Main results

* Exercise 5.4, `Ye.EncodedLinearProgram.basicPrimalCoordinate_ge_of_pos`: a positive basic primal
  coordinate is at least the inverse binary determinant bound.
* Exercise 5.4, `Ye.EncodedLinearProgram.basicDualSlack_ge_of_pos`: the same for dual slacks.
* Exercise 5.4, `Ye.EncodedLinearProgram.strictComplementaritySize_ge_binary`: $\xi$ is at least an
  inverse power of two given by the encoding.

## Deviations from the source

* **Exercise 5.4, the bound on $\xi$** (reading). The exponent is computed from the given encoding
  in place of $L$. See `Ye.EncodedLinearProgram.strictComplementaritySize_ge_binary`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

/-- A linear program with explicitly encoded rational data. -/
structure EncodedLinearProgram (m n : Type*) where
  A : m → n → BinaryRational
  b : m → BinaryRational
  c : n → BinaryRational

namespace EncodedLinearProgram

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The linear program represented by the encoded data. -/
noncomputable def toLinearProgram (D : EncodedLinearProgram m n) : LinearProgram m n :=
  ⟨fun i j ↦ (D.A i j).value, fun i ↦ (D.b i).value, fun j ↦ (D.c j).value⟩

/-- Total dense entry width, including numerator signs and denominator magnitudes. -/
def bitSize (D : EncodedLinearProgram m n) : ℕ :=
  (∑ i, ∑ j, (D.A i j).bitSize) + (∑ i, (D.b i).bitSize) + (∑ j, (D.c j).bitSize)

/-- A binary exponent covering the determinant bound for a basis and one
additional slack row. -/
def complementarityExponent (D : EncodedLinearProgram m n) : ℕ :=
  Fintype.card m ^ 2 + 2 * D.bitSize

private theorem sum_embedding_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) (f : κ → ℕ) : ∑ i, f (e i) ≤ ∑ i, f i := by
  classical
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private def primalSystem (D : EncodedLinearProgram m n) (e : m ↪ n) :
    EncodedSquareSystem m :=
  fun i j ↦ j.elim (D.b i) (fun k ↦ D.A i (e k))

private def dualRow (D : EncodedLinearProgram m n) (j : n) : Option m → BinaryRational :=
  fun i ↦ i.elim (D.c j) (fun k ↦ D.A k j)

private def dualSystem (D : EncodedLinearProgram m n) (e : m ↪ n) :
    EncodedSquareSystem m := fun i ↦ D.dualRow (e i)

private theorem primalSystem_exp_le (D : EncodedLinearProgram m n) (e : m ↪ n) :
    (D.primalSystem e).determinantExponent ≤ Fintype.card m ^ 2 + D.bitSize := by
  unfold EncodedSquareSystem.determinantExponent bitSize
  gcongr
  simp only [Fintype.sum_option, primalSystem, Option.elim_none, Option.elim_some,
    Finset.sum_add_distrib]
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    sum_embedding_le e (fun j ↦ (D.A i j).bitSize)
  omega

private theorem dualRow_sum_le (D : EncodedLinearProgram m n) :
    ∑ j, ∑ i, (D.dualRow j i).bitSize ≤ D.bitSize := by
  unfold bitSize
  simp only [Fintype.sum_option, dualRow, Option.elim_none, Option.elim_some,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset n)) (t := (Finset.univ : Finset m))]
  omega

private theorem dualSystem_exp_le (D : EncodedLinearProgram m n) (e : m ↪ n) :
    (D.dualSystem e).determinantExponent ≤ Fintype.card m ^ 2 + D.bitSize :=
  Nat.add_le_add_left ((sum_embedding_le e _).trans D.dualRow_sum_le) _

private theorem dualRow_width_le (D : EncodedLinearProgram m n) (j : n) :
    (∑ i, (D.dualRow j i).bitSize) ≤ D.bitSize :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans D.dualRow_sum_le

omit [Fintype m] [Fintype n] in
/-- A column basis has as many elements as there are rows. -/
theorem exists_basis_equiv [Finite m] [Finite n] {P : LinearProgram m n} {B : Set n}
    (hB : P.IsColumnBasis B) : Nonempty (m ≃ B) := by
  classical
  let := Fintype.ofFinite m
  let := Fintype.ofFinite B
  let BS : Module.Basis B ℝ (m → ℝ) := Module.Basis.mk hB.1.linearIndependent
    (by
      have hr : Set.range (fun j : B ↦ P.Aᵀ j) = P.Aᵀ '' B := by
        ext z
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, j.2, hj⟩, fun ⟨j, hj, he⟩ ↦ ⟨⟨j, hj⟩, he⟩⟩
      rw [hr, hB.2])
  have hc := Module.finrank_eq_card_basis BS
  rw [Module.finrank_fintype_fun_eq_card] at hc
  exact ⟨Fintype.equivOfCardEq hc⟩

omit [Fintype n] in
private theorem primalSystem_det_ne_zero (D : EncodedLinearProgram m n) [DecidableEq m]
    {B : Set n} (hB : D.toLinearProgram.IsColumnBasis B) (e : m ≃ B) :
    (D.primalSystem (e.toEmbedding.trans
      ⟨Subtype.val, Subtype.val_injective⟩)).coefficients.det ≠ 0 := by
  let C := (D.primalSystem (e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩)).coefficients
  have hLI : LinearIndependent ℝ Cᵀ.row := hB.1.linearIndependent.comp e e.injective
  exact isUnit_iff_ne_zero.mp (Matrix.isUnit_iff_isUnit_det C |>.mp
    (Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hLI)))

/-- A signed basic primal solution has a common integer denominator.
The coordinate numerators and denominator obey the determinant bound. -/
theorem basicPrimal_commonDenominator (D : EncodedLinearProgram m n)
    {B : Set n} {x : n → ℝ} (hx : D.toLinearProgram.IsBasicSolution B x) :
    ∃ den : ℤ, den ≠ 0 ∧ |(den : ℝ)| ≤ 2 ^ (Fintype.card m ^ 2 + D.bitSize) ∧
      ∃ num : n → ℤ, ∀ j, |(num j : ℝ)| ≤ 2 ^ (Fintype.card m ^ 2 + D.bitSize) ∧
        x j = (num j : ℝ) / (den : ℝ) := by
  classical
  obtain ⟨e⟩ := exists_basis_equiv hx.1
  let f : m ↪ n := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let a := D.primalSystem f
  let v : m → ℝ := fun i ↦ x (f i)
  have hdet : a.coefficients.det ≠ 0 := D.primalSystem_det_ne_zero hx.1 e
  have hf (i : n) : i ∈ Finset.univ.map f ↔ i ∈ B := by
    rw [Finset.mem_map]
    refine ⟨?_, fun hi ↦ ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, ?_⟩⟩
    · rintro ⟨k, _, rfl⟩
      exact (e k).property
    · exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
  have hv : a.coefficients *ᵥ v = a.rhs := by
    funext i
    change ∑ k, (D.A i (f k)).value * x (f k) = (D.b i).value
    rw [← Finset.sum_map (f := fun k ↦ (D.A i k).value * x k)]
    rw [Finset.sum_subset (Finset.subset_univ (Finset.univ.map f)) (fun k _ hk ↦ by
      rw [hx.2.2 k (fun h ↦ hk ((hf k).mpr h)), mul_zero])]
    exact congrFun hx.2.1 i
  have hbound : (2 : ℝ) ^ a.determinantExponent ≤ 2 ^ (Fintype.card m ^ 2 + D.bitSize) :=
    pow_le_pow_right₀ (by norm_num) (D.primalSystem_exp_le f)
  obtain ⟨den, hden, hdenBound, hrep⟩ := a.exists_cramerRepresentation hdet hv
  refine ⟨den, hden, hdenBound.trans hbound, ?_⟩
  have hcoord (j : n) :
      ∃ num : ℤ, |(num : ℝ)| ≤ 2 ^ (Fintype.card m ^ 2 + D.bitSize) ∧
        x j = (num : ℝ) / (den : ℝ) := by
    by_cases hj : j ∈ B
    · let k := e.symm ⟨j, hj⟩
      have hkj : v k = x j := congrArg x (congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩))
      obtain ⟨num, hnum, hval⟩ := hrep k
      exact ⟨num, hnum.trans hbound, hkj ▸ hval⟩
    · exact ⟨0, by simp, by simp [hx.2.2 j hj]⟩
  choose num hnum using hcoord
  exact ⟨num, hnum⟩

/-- A nonzero coordinate of a signed primal basic solution has magnitude at
least the inverse binary determinant estimate. -/
theorem basicPrimalCoordinate_abs_ge_of_ne_zero (D : EncodedLinearProgram m n)
    {B : Set n} {x : n → ℝ} (hx : D.toLinearProgram.IsBasicSolution B x) {j : n}
    (hj : x j ≠ 0) : ((2 : ℝ) ^ D.complementarityExponent)⁻¹ ≤ |x j| := by
  obtain ⟨den, hden, hsize, num, hnum⟩ := D.basicPrimal_commonDenominator hx
  obtain ⟨_, he⟩ := hnum j
  have hN : num j ≠ 0 := fun h ↦ hj (by simp [he, h])
  have hDpos : 0 < |(den : ℝ)| := abs_pos.mpr (by exact_mod_cast hden)
  have hNabs : (1 : ℝ) ≤ |(num j : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hN)
  rw [he, abs_div]
  calc
    _ ≤ |(den : ℝ)|⁻¹ := inv_anti₀ hDpos (hsize.trans
      (pow_le_pow_right₀ (by norm_num) (by unfold complementarityExponent; omega)))
    _ ≤ _ := by rw [← one_div]; exact div_le_div_of_nonneg_right hNabs hDpos.le

/-- **Exercise 5.4** of [ye1997interior]. A positive basic primal coordinate is
bounded below by the inverse binary determinant estimate. -/
theorem basicPrimalCoordinate_ge_of_pos (D : EncodedLinearProgram m n)
    {B : Set n} {x : n → ℝ} (hx : D.toLinearProgram.IsBasicFeasible B x) {j : n}
    (hj : 0 < x j) : ((2 : ℝ) ^ D.complementarityExponent)⁻¹ ≤ x j := by
  simpa only [abs_of_pos hj] using D.basicPrimalCoordinate_abs_ge_of_ne_zero
    ⟨hx.1, hx.2.1.1, hx.2.2⟩ hj.ne'

private theorem slack_repr {ι : Type*} [Fintype ι]
    (a : Option ι → BinaryRational) {y : ι → ℝ} {D : ℤ} (hD : D ≠ 0)
    (hy : ∀ i, ∃ N : ℤ, y i = (N : ℝ) / D) :
    ∃ W : ℤ, (D : ℝ) * (BinaryRational.rowDenominator a : ℝ) *
      ((a none).value - ∑ i, (a (some i)).value * y i) = (W : ℝ) := by
  classical
  choose N hN using hy
  refine ⟨D * BinaryRational.clearedEntry a none -
    ∑ i, BinaryRational.clearedEntry a (some i) * N i, ?_⟩
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, BinaryRational.cast_clearedEntry]
  have hNi (i : ι) : (N i : ℝ) = (D : ℝ) * y i := by
    rw [hN i]
    field_simp
  simp only [hNi, mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- A nonzero residual slack of a dual basic solution has magnitude at
least the inverse binary determinant estimate. -/
theorem basicDualSlack_abs_ge_of_ne_zero (D : EncodedLinearProgram m n)
    {B : Set n} {ys : (m → ℝ) × (n → ℝ)} (hb : D.toLinearProgram.IsDualBasicSolution B ys.1)
    (hys : D.toLinearProgram.Aᵀ *ᵥ ys.1 + ys.2 = D.toLinearProgram.c)
    {j : n} (hj : ys.2 j ≠ 0) : ((2 : ℝ) ^ D.complementarityExponent)⁻¹ ≤ |ys.2 j| := by
  classical
  obtain ⟨e⟩ := exists_basis_equiv hb.1
  let f : m ↪ n := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let a := D.dualSystem f
  have hdet : a.coefficients.det ≠ 0 := by
    change ((D.primalSystem f).coefficients)ᵀ.det ≠ 0
    rw [det_transpose]
    exact D.primalSystem_det_ne_zero hb.1 e
  have hsolve : a.coefficients *ᵥ ys.1 = a.rhs := by
    funext i
    exact hb.2 (f i) (e i).property
  obtain ⟨Q, hQ, hQabs, hrep⟩ := a.exists_cramerRepresentation hdet hsolve
  let row := D.dualRow j
  let R : ℝ := BinaryRational.rowDenominator row
  have hR : 0 < R := by
    dsimp only [R]
    exact_mod_cast BinaryRational.rowDenominator_pos row
  obtain ⟨W, hW⟩ := slack_repr row hQ (fun i ↦
    let ⟨N, _, hn⟩ := hrep i
    ⟨N, hn⟩)
  have he : (row none).value - ∑ i, (row (some i)).value * ys.1 i = ys.2 j := by
    have h := congrFun hys j
    change (∑ i, (row (some i)).value * ys.1 i) + ys.2 j = (row none).value at h
    linarith only [h]
  rw [he] at hW
  change (Q : ℝ) * R * ys.2 j = (W : ℝ) at hW
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ
  have hW' : W ≠ 0 := by
    intro hw
    rw [hw, Int.cast_zero] at hW
    exact (mul_ne_zero (mul_ne_zero hQ' hR.ne') hj) hW
  have hWabs : (1 : ℝ) ≤ |(W : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hW')
  rw [← hW, abs_mul, abs_mul, abs_of_pos hR] at hWabs
  have hProd : |(Q : ℝ)| * R ≤ (2 : ℝ) ^ D.complementarityExponent := by
    have hr : R ≤ (2 : ℝ) ^ D.bitSize :=
      (BinaryRational.rowDenominator_le_pow row).trans
        (pow_le_pow_right₀ (by norm_num) (D.dualRow_width_le j))
    have ha : |(Q : ℝ)| ≤ (2 : ℝ) ^ (Fintype.card m ^ 2 + D.bitSize) :=
      hQabs.trans (pow_le_pow_right₀ (by norm_num) (D.dualSystem_exp_le f))
    rw [complementarityExponent, two_mul, ← Nat.add_assoc, pow_add]
    gcongr
  have hbnd : (1 : ℝ) ≤ (2 : ℝ) ^ D.complementarityExponent * |ys.2 j| :=
    hWabs.trans (mul_le_mul_of_nonneg_right hProd (abs_nonneg _))
  exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by simpa only [mul_comm] using hbnd)

/-- **Exercise 5.4** of [ye1997interior]. A positive slack at a dual basic
feasible point satisfies the complementary binary lower bound. -/
theorem basicDualSlack_ge_of_pos (D : EncodedLinearProgram m n)
    {B : Set n} {ys : (m → ℝ) × (n → ℝ)} (hb : D.toLinearProgram.IsDualBasicSolution B ys.1)
    (hys : ys ∈ D.toLinearProgram.dualFeasible) {j : n} (hj : 0 < ys.2 j) :
    ((2 : ℝ) ^ D.complementarityExponent)⁻¹ ≤ ys.2 j := by
  simpa only [abs_of_pos hj] using D.basicDualSlack_abs_ge_of_ne_zero hb hys.1 hj.ne'

variable [Nonempty n]

/-- **Exercise 5.4** of [ye1997interior]. For explicitly encoded rational data,
the strict complementarity size is at least the inverse power of two with
exponent equal to the square of the row count plus twice the dense entry width.

**Reading.** The source asks for $\xi(A, b, c) \ge 2^{-L}$ with $L$ the size of the binary LP
data, without fixing the encoding. The exponent here is
`Ye.EncodedLinearProgram.complementarityExponent` of the given encoding, which is linear in
its dense entry width when the constraint rows are independent
(`Ye.EncodedLinearProgram.complementarityExponent_le_bitSize`). -/
theorem strictComplementaritySize_ge_binary (D : EncodedLinearProgram m n)
    (q : PrimalDualPotentialState D.toLinearProgram)
    (hA : LinearIndependent ℝ D.toLinearProgram.A) :
    ((2 : ℝ) ^ D.complementarityExponent)⁻¹ ≤ strictComplementaritySize D.toLinearProgram := by
  classical
  let P := D.toLinearProgram
  have hinj : Function.Injective P.Aᵀ.mulVec := by
    change Function.Injective (fun v : m → ℝ ↦ P.Aᵀ *ᵥ v)
    simpa only [mulVec_transpose] using Matrix.vecMul_injective_of_linearIndependent hA
  obtain ⟨x, ys, h⟩ := (P.strict_complementarity_theorem_1_14
    ⟨q.x, q.primalInterior.1⟩ ⟨q.ys, q.dualInterior.1⟩).1
  obtain ⟨hpos, hp, hd⟩ := strictComplementaritySize_spec q hinj h
  unfold strictComplementaritySize
  refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ ?_
  by_cases hj : 0 < x j
  · obtain ⟨z, hz, hzv⟩ := hp j hj
    obtain ⟨B, w, hw, hwo, he⟩ := exists_basic_primalOptimalCoordinateMax q hA j
    obtain ⟨⟨u, _, hu, hum⟩, _⟩ := exists_lpOptimalCoordinateMax q hinj j
    have hwpos : 0 < w j := by
      rw [he, ← hu]
      exact hpos.trans_le (hzv.trans (hum z hz))
    exact le_max_of_le_left (he ▸ D.basicPrimalCoordinate_ge_of_pos hw hwpos)
  · have hj' : 0 < ys.2 j := by linarith only [le_of_not_gt hj, h.2.2.2 j]
    obtain ⟨zs, hzs, hzv⟩ := hd j hj'
    obtain ⟨B, ws, hw, hwo, he⟩ := exists_basic_dualOptimalCoordinateMax q hA j
    obtain ⟨_, ⟨us, _, hu, hum⟩⟩ := exists_lpOptimalCoordinateMax q hinj j
    have hwpos : 0 < ws.2 j := by
      rw [he, ← hu]
      exact hpos.trans_le (hzv.trans (hum zs hzs))
    exact le_max_of_le_right (he ▸ D.basicDualSlack_ge_of_pos hw hwo.1 hwpos)

end EncodedLinearProgram

end Ye
