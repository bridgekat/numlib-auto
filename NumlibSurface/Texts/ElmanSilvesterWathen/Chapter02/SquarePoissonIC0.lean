/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PoissonMatrixRayleigh
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.SquareP1Transport

/-!
# Elman, Silvester and Wathen, Chapter 2: Incomplete Cholesky for the five-point Dirichlet square

This file treats standard IC(0) for the naturally ordered model in §2.2.1 of [elman2014finite]. The
five-point stencil is the existing tensor sum, and the factor is the successful output of exact
Algorithm 2.3. The estimates provide the standard IC(0) side of the comparison in Computational
Exercise 2.4. The triangle-free graph and the two-neighbour counts give a uniform Gram comparison.
The tensor sine modes give the mesh dependence. The reference cited in the text is I. Gustafsson,
BIT 18 (1978), 142–156, DOI 10.1007/BF01931691.
-/

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Chapter07

noncomputable section

variable {n : ℕ}

local notation "Idx" => Fin (n * n)
local notation "Mat" => Matrix Idx Idx ℝ
local notation "Coord" => Fin n × Fin n
local notation "grid" => (finProdFinEquiv : Coord ≃ Idx)
local notation "pt" => (Equiv.symm (finProdFinEquiv : Coord ≃ Idx))

/-- The square five-point Dirichlet stencil in row-major order.
The second coordinate runs fastest. The common mesh-size scale is omitted. -/
def poissonSquareIC0Matrix (n : ℕ) : Matrix (Fin (n * n)) (Fin (n * n)) ℝ :=
  (squareP1StiffnessStencil n).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

local notation "A" => poissonSquareIC0Matrix n

/-- The two possible earlier grid neighbours in row-major order. -/
def poissonSquareIC0Predecessor (i j : Idx) : Prop :=
  ((pt j).1.val + 1 = (pt i).1.val ∧ (pt j).2.val = (pt i).2.val) ∨
    ((pt j).1.val = (pt i).1.val ∧ (pt j).2.val + 1 = (pt i).2.val)

local notation "pred" => poissonSquareIC0Predecessor

instance (i j : Idx) : Decidable (poissonSquareIC0Predecessor i j) := by
  unfold poissonSquareIC0Predecessor
  infer_instance

private theorem pred_lt {i j : Idx} (h : pred i j) : j < i := by
  have hi : i.val = (pt i).2.val + n * (pt i).1.val := by
    have e := congrArg Fin.val ((grid).apply_symm_apply i)
    exact e.symm
  have hj : j.val = (pt j).2.val + n * (pt j).1.val := by
    have e := congrArg Fin.val ((grid).apply_symm_apply j)
    exact e.symm
  change j.val < i.val
  rw [hi, hj]
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [← h₁, ← h₂, Nat.mul_succ]
    have hn := (pt i).2.isLt
    omega
  · rw [h₁]
    omega

private theorem pred_no_triangle {i j k : Idx}
    (hij : pred i j) (hik : pred i k) (hjk : pred j k) : False := by
  rcases hij with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rcases hik with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;>
    rcases hjk with ⟨h₅, h₆⟩ | ⟨h₅, h₆⟩ <;> omega

private theorem point_eq {i j : Idx}
    (h₁ : (pt i).1.val = (pt j).1.val) (h₂ : (pt i).2.val = (pt j).2.val) : i = j :=
  (grid).symm.injective (Prod.ext (Fin.ext h₁) (Fin.ext h₂))

private def predSet (i : Idx) := Finset.univ.filter (pred i)

private def succSet (i : Idx) := Finset.univ.filter (pred · i)

private theorem predSet_card (i : Idx) : (predSet i).card ≤ 2 := by
  let f (j : Idx) : Bool := decide ((pt j).1.val = (pt i).1.val)
  have h := Finset.card_le_card_of_injOn f (s := predSet i)
    (t := (Finset.univ : Finset Bool)) (fun _ _ => Finset.mem_univ _) (by
      intro j hj k hk hef
      have hj' : pred i j := (Finset.mem_filter.mp hj).2
      have hk' : pred i k := (Finset.mem_filter.mp hk).2
      have he : ((pt j).1.val = (pt i).1.val) ↔ ((pt k).1.val = (pt i).1.val) :=
        by
          change decide _ = decide _ at hef
          exact ⟨fun h => of_decide_eq_true (hef.symm.trans (decide_eq_true h)),
            fun h => of_decide_eq_true (hef.trans (decide_eq_true h))⟩
      rcases hj' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        rcases hk' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
      · exact point_eq (by omega) (by omega)
      · have := he.mpr h₃
        omega
      · have := he.mp h₁
        omega
      · exact point_eq (by omega) (by omega))
  simpa using h

private theorem succSet_card (i : Idx) : (succSet i).card ≤ 2 := by
  let f (j : Idx) : Bool := decide ((pt j).1.val = (pt i).1.val)
  have h := Finset.card_le_card_of_injOn f (s := succSet i)
    (t := (Finset.univ : Finset Bool)) (fun _ _ => Finset.mem_univ _) (by
      intro j hj k hk hef
      have hj' : pred j i := (Finset.mem_filter.mp hj).2
      have hk' : pred k i := (Finset.mem_filter.mp hk).2
      have he : ((pt j).1.val = (pt i).1.val) ↔ ((pt k).1.val = (pt i).1.val) :=
        by
          change decide _ = decide _ at hef
          exact ⟨fun h => of_decide_eq_true (hef.symm.trans (decide_eq_true h)),
            fun h => of_decide_eq_true (hef.trans (decide_eq_true h))⟩
      rcases hj' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        rcases hk' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
      · exact point_eq (by omega) (by omega)
      · have := he.mpr h₃.symm
        omega
      · have := he.mp h₁.symm
        omega
      · exact point_eq (by omega) (by omega))
  simpa using h

private theorem stencil_entry (i j : Idx) :
    A i j = if i = j then 4 else if pred i j ∨ pred j i then -1 else 0 := by
  classical
  by_cases he : i = j
  · subst j
    norm_num [poissonSquareIC0Matrix, squareP1StiffnessStencil, kroneckerMap_apply]
  rw [ite_eq_right he]
  let p := pt i
  let q := pt j
  let K := symmTridiagonalToeplitz n (-1 : ℝ) 2
  change K p.1 q.1 * (1 : Matrix (Fin n) (Fin n) ℝ) p.2 q.2 +
    (1 : Matrix (Fin n) (Fin n) ℝ) p.1 q.1 * K p.2 q.2 = _
  change _ = if ((q.1.val + 1 = p.1.val ∧ q.2.val = p.2.val) ∨
    (q.1.val = p.1.val ∧ q.2.val + 1 = p.2.val)) ∨
      ((p.1.val + 1 = q.1.val ∧ p.2.val = q.2.val) ∨
        (p.1.val = q.1.val ∧ p.2.val + 1 = q.2.val)) then -1 else 0
  have hne : ¬(p.1.val = q.1.val ∧ p.2.val = q.2.val) :=
    fun h => he (point_eq h.1 h.2)
  simp only [K, symmTridiagonalToeplitz_apply', Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> norm_num <;> omega

/-- The naturally ordered square stencil is a Stieltjes matrix. -/
theorem poissonSquareIC0Matrix_isStieltjes (m : ℕ) : (poissonSquareIC0Matrix m).IsStieltjes := by
  constructor
  · have hK := posDef_symmTridiagonalToeplitz_neg_one_two m
    change ((squareP1StiffnessStencil m).submatrix
      (finProdFinEquiv : Fin m × Fin m ≃ Fin (m * m)).symm
      (finProdFinEquiv : Fin m × Fin m ≃ Fin (m * m)).symm).PosDef
    exact (posDef_kroneckerSum hK hK).submatrix (Equiv.injective
      (finProdFinEquiv : Fin m × Fin m ≃ Fin (m * m)).symm)
  · intro i j h
    rw [stencil_entry, ite_eq_right h]
    split <;> norm_num

private theorem factor_support {G : Mat} (hG : (A).IsIC0 G) {i j : Idx} (hij : i ≠ j)
    (h : ¬ pred i j) : G i j = 0 := by
  by_cases hj : pred j i
  · exact hG.l_eq_zero_of_lt i j (pred_lt hj)
  · apply hG.l_eq_zero_of_mem
    rw [mem_zeroPattern, stencil_entry, ite_eq_right hij, ite_eq_right (not_or.mpr ⟨h, hj⟩)]
    exact ⟨rfl, hij⟩

private theorem factor_mul_diag {G : Mat} (hG : (A).IsIC0 G) {i j : Idx} (hij : pred i j) :
    G i j * G j j = -1 := by
  have hn := (pred_lt hij).ne'
  have ha : A i j = -1 := by rw [stencil_entry, ite_eq_right hn, ite_eq_left (Or.inl hij)]
  have he := hG.agree i j (by simp [mem_zeroPattern, ha])
  rw [ha, Matrix.mul_apply] at he
  simp only [transpose_apply] at he
  rw [Finset.sum_eq_single j] at he
  · exact he
  · intro k _ hk
    by_cases hkj : pred j k
    · have hki : i ≠ k := ((pred_lt hkj).trans (pred_lt hij)).ne'
      rw [factor_support hG hki (fun hik => pred_no_triangle hij hik hkj), zero_mul]
    · rw [factor_support hG hk.symm hkj, mul_zero]
  · simp

private theorem factor_diagonal_sum {G : Mat} (hG : (A).IsIC0 G) (i : Idx) :
    (G i i) ^ 2 + ∑ j ∈ predSet i, (G i j) ^ 2 = 4 := by
  have he := hG.agree i i (diag_notMem_zeroPattern A i)
  rw [stencil_entry, ite_eq_left rfl, Matrix.mul_apply] at he
  simp only [transpose_apply, ← pow_two] at he
  have hn : i ∉ predSet i := fun h => (lt_irrefl i) (pred_lt (Finset.mem_filter.mp h).2)
  rw [← Finset.sum_insert (f := fun j : Idx => (G i j) ^ 2) hn]
  calc
    _ = ∑ j : Idx, (G i j) ^ 2 := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have he : j ≠ i := fun h => hj (Finset.mem_insert.mpr (Or.inl h))
      have hp : ¬ pred i j := fun hp =>
        hj (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)))
      rw [factor_support hG he.symm hp, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    _ = _ := he

private theorem factor_pivot_bounds {G : Mat} (hG : (A).IsIC0 G) :
    ∀ i : Idx, 3 ≤ (G i i) ^ 2 ∧ (G i i) ^ 2 ≤ 4 := by
  intro i
  refine (measure (fun i : Idx => i.val)).wf.induction
    (C := fun i => 3 ≤ (G i i) ^ 2 ∧ (G i i) ^ 2 ≤ 4) i fun i ih => ?_
  have he := factor_diagonal_sum hG i
  have hs : (∑ j ∈ predSet i, (G i j) ^ 2) ≤ (2 : ℝ) / 3 := by
    calc
      _ ≤ ∑ j ∈ predSet i, (1 / 3 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hp : pred i j := (Finset.mem_filter.mp hj).2
        have hd := (ih j (pred_lt hp)).1
        have hf := congrArg (fun t : ℝ => t ^ 2) (factor_mul_diag hG hp)
        rw [mul_pow] at hf
        have h : 3 * (G i j) ^ 2 ≤ 1 := by
          have hle := mul_le_mul_of_nonneg_right hd (sq_nonneg (G i j))
          nlinarith only [hle, hf]
        linarith only [h]
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc : ((predSet i).card : ℝ) ≤ 2 := by exact_mod_cast predSet_card i
        linarith only [hc]
  have h0 : 0 ≤ ∑ j ∈ predSet i, (G i j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor <;> linarith only [he, hs, h0]

/-- Every successful exact run on the Dirichlet square has squared pivots in $[3,4]$.
The lower retained entries are the reciprocal negative pivots of their column. -/
theorem poissonSquareIC0_factor_entries {G : Mat} (hr : algorithm_2_3 A = .ok G) :
    (∀ i, 3 ≤ (G i i) ^ 2 ∧ (G i i) ^ 2 ≤ 4) ∧
      ∀ i j, i ≠ j → G i j = if pred i j then -(G j j)⁻¹ else 0 := by
  have hA := poissonSquareIC0Matrix_isStieltjes n
  obtain ⟨hG, hp⟩ := (algorithm_2_3_eq_ok_iff hA.posDef.isSymm).mp hr
  refine ⟨factor_pivot_bounds hG, fun i j hn => ?_⟩
  split
  · rename_i hij
    have h := factor_mul_diag hG hij
    rw [← eq_div_iff (hp j).ne', div_eq_mul_inv, neg_one_mul] at h
    exact h
  · exact factor_support hG hn ‹¬ pred i j›

private theorem supported_sum_le {i : Type*} [Fintype i] {s : Finset i} {f : i → ℝ}
    (hs : s.card ≤ 2) (hf : ∀ j ∉ s, f j = 0) (hb : ∀ j ∈ s, f j ≤ 3 / 5) :
    (∑ j, f j) ≤ 6 / 5 := by
  classical
  have h := Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => hf j hj)
  rw [← h]
  calc
    _ ≤ ∑ _j ∈ s, (3 / 5 : ℝ) := Finset.sum_le_sum hb
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (s.card : ℝ) ≤ 2 := by exact_mod_cast hs
      linarith only [hc]

private theorem factor_offDiag_norm {G : Mat} (hr : algorithm_2_3 A = .ok G) :
    ‖G - diagonal G.diag‖ ≤ 6 / 5 := by
  let U := G - diagonal G.diag
  obtain ⟨hd, he⟩ := poissonSquareIC0_factor_entries hr
  have hA := poissonSquareIC0Matrix_isStieltjes n
  have hp := ((algorithm_2_3_eq_ok_iff hA.posDef.isSymm).mp hr).2
  have habs (i j : Idx) :
      ‖U i j‖ = if pred i j then (G j j)⁻¹ else 0 := by
    by_cases h : i = j
    · subst j
      have hn : ¬ pred i i := fun h => (lt_irrefl i) (pred_lt h)
      simp [U, Matrix.diag, hn]
    · have hd : (diagonal G.diag) i j = 0 := diagonal_apply_ne _ h
      rw [show U i j = G i j - (diagonal G.diag) i j from rfl, hd, sub_zero, he i j h]
      split
      · rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hp j).le)]
      · exact norm_zero
  have hub (j : Idx) : (G j j)⁻¹ ≤ 3 / 5 := by
    apply (inv_le_iff_one_le_mul₀ (hp j)).mpr
    have h : (5 / 3 : ℝ) ≤ G j j := by
      apply (sq_le_sq₀ (by norm_num) (hp j).le).mp
      exact (show (5 / 3 : ℝ) ^ 2 ≤ 3 by norm_num).trans (hd j).1
    linarith only [h]
  have hrow (i : Idx) : (∑ j, ‖U i j‖) ≤ 6 / 5 := by
    refine supported_sum_le (predSet_card i) (fun j hj => ?_) (fun j hj => ?_)
    · rw [habs, ite_eq_right (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]
    · rw [habs, ite_eq_left (Finset.mem_filter.mp hj).2]
      exact hub j
  have hcol (j : Idx) : (∑ i, ‖U i j‖) ≤ 6 / 5 := by
    refine supported_sum_le (succSet_card j) (fun i hi => ?_) (fun i hi => ?_)
    · rw [habs, ite_eq_right (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]
    · rw [habs, ite_eq_left (Finset.mem_filter.mp hi).2]
      exact hub j
  have hnorm₁ : lpOpNorm 1 U ≤ 6 / 5 := lpOpNorm_one_le_of_forall_sum_le (by norm_num) hcol
  have hnorm₀ : lpOpNorm ⊤ U ≤ 6 / 5 := by
    open scoped Matrix.Norms.Operator in
    rw [lpOpNorm_top]
    exact linfty_opNorm_le_of_forall_sum_le (B := U) (by norm_num)
      (fun i => by simpa only [Real.norm_eq_abs] using hrow i)
  have hs := l2_opNorm_sq_le_lpOpNorm_one_mul_linfty_opNorm U
  rw [lpOpNorm_two] at hs
  exact (sq_le_sq₀ (norm_nonneg U) (by norm_num)).mp
    (hs.trans (by
      rw [pow_two]
      exact mul_le_mul hnorm₁ hnorm₀ (lpOpNorm_nonneg _ _) (by norm_num)))

/-- The exact square IC(0) Gram matrix is uniformly comparable to the identity. -/
theorem poissonSquareIC0_preconditioner_rayleigh {G : Mat} (hr : algorithm_2_3 A = .ok G)
    (x : Idx → ℝ) :
    (1 / 4) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (ic0PreconditionerMatrix G *ᵥ x) ∧
      x ⬝ᵥ (ic0PreconditionerMatrix G *ᵥ x) ≤ 16 * (x ⬝ᵥ x) := by
  let D := diagonal G.diag
  let U := G - D
  let z : EuclideanSpace ℝ Idx := WithLp.toLp 2 x
  let v := toEuclideanLin Gᵀ z
  let d := toEuclideanLin D z
  let u := toEuclideanLin Uᵀ z
  have hA := poissonSquareIC0Matrix_isStieltjes n
  have hp := ((algorithm_2_3_eq_ok_iff hA.posDef.isSymm).mp hr).2
  have hD (i : Idx) : (17 / 10 : ℝ) ≤ G i i ∧ G i i ≤ 2 := by
    have h := (poissonSquareIC0_factor_entries hr).1 i
    have hlo : (17 / 10 : ℝ) ^ 2 ≤ 3 := by norm_num
    exact ⟨(sq_le_sq₀ (by norm_num) (hp i).le).mp (hlo.trans h.1),
      (sq_le_sq₀ (hp i).le (by norm_num)).mp (by norm_num; exact h.2)⟩
  have hd : (17 / 10 : ℝ) * ‖z‖ ≤ ‖d‖ ∧ ‖d‖ ≤ 2 * ‖z‖ := by
    have hpoint (a : Idx) : ((17 / 10 : ℝ) * x a) ^ 2 ≤ (G a a * x a) ^ 2 ∧
        (G a a * x a) ^ 2 ≤ (2 * x a) ^ 2 := by
      simp only [mul_pow]
      exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (hD a).1 _)
        (sq_nonneg _), mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp a).le (hD a).2 _)
        (sq_nonneg _)⟩
    have he : d = WithLp.toLp 2 (fun i => G i i * x i) := by
      dsimp only [d, z]
      rw [toEuclideanLin_toLp]
      congr 1
      funext i
      exact mulVec_diagonal _ _ _
    constructor
    · apply (sq_le_sq₀ (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _)).mp
      rw [mul_pow, he, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Finset.mul_sum]
      simpa only [mul_pow, WithLp.ofLp_toLp, z] using Finset.sum_le_sum fun i _ => (hpoint i).1
    · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp
      rw [mul_pow, he, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Finset.mul_sum]
      simpa only [mul_pow, WithLp.ofLp_toLp, z] using Finset.sum_le_sum fun i _ => (hpoint i).2
  have hu : ‖u‖ ≤ (6 / 5 : ℝ) * ‖z‖ := by
    have h := factor_offDiag_norm hr
    change ‖U‖ ≤ 6 / 5 at h
    have ht : ‖Uᵀ‖ = ‖U‖ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose U
    exact (l2_opNorm_mulVec Uᵀ z).trans (mul_le_mul_of_nonneg_right (ht.symm ▸ h) (norm_nonneg _))
  have hv : v = d + u := by
    have he : G = D + U := by dsimp only [U]; abel
    change toEuclideanLin Gᵀ z = toEuclideanLin D z + toEuclideanLin Uᵀ z
    rw [he, transpose_add, show Dᵀ = D from diagonal_transpose _, map_add, LinearMap.add_apply]
  have hv₁ : (1 / 2 : ℝ) * ‖z‖ ≤ ‖v‖ := by
    have he : d = v - u := by rw [hv, add_sub_cancel_right]
    have h := norm_sub_le v u
    rw [← he] at h
    linarith only [h, hd.1, hu]
  have hv₂ : ‖v‖ ≤ 4 * ‖z‖ := by
    rw [hv]
    have h := norm_add_le d u
    linarith only [h, hd.2, hu, norm_nonneg z]
  have he : x ⬝ᵥ (ic0PreconditionerMatrix G *ᵥ x) = ‖v‖ ^ 2 := by
    rw [ic0PreconditionerMatrix, ← mulVec_mulVec, ← dotProduct_transpose_mulVec,
      dotProduct_self_eq_norm_sq]
    rfl
  have hzx : ‖z‖ ^ 2 = x ⬝ᵥ x := (dotProduct_self_eq_norm_sq x).symm
  constructor
  · rw [he, ← hzx]
    have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (norm_nonneg z)) hv₁ 2
    nlinarith only [h]
  · rw [he, ← hzx]
    have h := pow_le_pow_left₀ (norm_nonneg v) hv₂ 2
    nlinarith only [h]


local notation "width" => ((n : ℝ) + 1)⁻¹

private theorem square_angle_bounds (m : ℕ) :
    let h := ((m : ℝ) + 1)⁻¹
    let freq := 4 - 4 * Real.cos (Real.pi / ((m : ℝ) + 1))
    8 * h ^ 2 ≤ freq ∧ freq ≤ 2 * Real.pi ^ 2 * h ^ 2 := by
  dsimp only
  let a : ℝ := (m : ℝ) + 1
  let t := Real.pi / (2 * a)
  have ha : 1 ≤ a := by
    dsimp only [a]
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have htπ : t ≤ Real.pi / 2 := by
    dsimp only [t]
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
    linarith only [ha]
  have he : 2 / Real.pi * t = a⁻¹ := by
    dsimp only [t]
    field_simp [Real.pi_ne_zero, ha'.ne']
  have hs := Real.mul_le_sin ht htπ
  rw [he] at hs
  have ht' : t = (Real.pi / 2) * a⁻¹ := by
    dsimp only [t]
    field_simp [ha'.ne']
  have hlo := pow_le_pow_left₀ (inv_nonneg.mpr ha'.le) hs 2
  have hhi := pow_le_pow_left₀ ((inv_nonneg.mpr ha'.le).trans hs) (Real.sin_le ht) 2
  have hcos := Real.two_sub_two_mul_cos (Real.pi / a)
  rw [div_div, mul_comm a 2] at hcos
  change 2 - 2 * Real.cos (Real.pi / a) = 4 * Real.sin t ^ 2 at hcos
  rw [ht', mul_pow] at hhi
  change 8 * a⁻¹ ^ 2 ≤ 4 - 4 * Real.cos (Real.pi / a) ∧
    4 - 4 * Real.cos (Real.pi / a) ≤ 2 * Real.pi ^ 2 * a⁻¹ ^ 2
  constructor
  · linarith only [hlo, hcos]
  · rw [ht'] at hcos
    nlinarith only [hhi, hcos]

private theorem square_stencil_rayleigh (x : Idx → ℝ) :
    8 * width ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) ∧
      x ⬝ᵥ (A *ᵥ x) ≤ 8 * (x ⬝ᵥ x) := by
  let x' : Coord → ℝ := x ∘ grid
  let z : EuclideanSpace ℝ Coord := WithLp.toLp 2 x'
  let K := symmTridiagonalToeplitz n (-1 : ℝ) 2
  let S := squareP1StiffnessStencil n
  have hK := isSymmetricBoundedBy_symmTridiagonalToeplitz n (-1) 2
  have hS := isSymmetricBoundedBy_kroneckerSum hK hK
  have hq : x ⬝ᵥ (A *ᵥ x) = x' ⬝ᵥ (S *ᵥ x') := by
    rw [poissonSquareIC0Matrix, submatrix_mulVec_equiv]
    exact dotProduct_comp_equiv_symm x (S *ᵥ x') grid
  have hnorm : ‖z‖ ^ 2 = x ⬝ᵥ x := by
    rw [show ‖z‖ ^ 2 = x' ⬝ᵥ x' from (dotProduct_self_eq_norm_sq _).symm]
    exact comp_equiv_dotProduct_comp_equiv x x grid
  have he : inner ℝ (toEuclideanLin (K ⊕ₖ K) z) z = x ⬝ᵥ (A *ᵥ x) := by
    rw [hq]
    change inner ℝ (toEuclideanLin S (WithLp.toLp 2 x')) (WithLp.toLp 2 x') = _
    rw [toEuclideanLin_toLp, EuclideanSpace.inner_toLp_toLp_real, dotProduct_comm]
  have hl := hS.le_re_inner z
  have hu := hS.re_inner_le z
  change (_ : ℝ) ≤ RCLike.re (inner ℝ (toEuclideanLin (K ⊕ₖ K) z) z) at hl
  change RCLike.re (inner ℝ (toEuclideanLin (K ⊕ₖ K) z) z) ≤ (_ : ℝ) at hu
  simp only [RCLike.re_to_real, he, hnorm, abs_neg, abs_one, mul_one] at hl hu
  have hn : 0 ≤ x ⬝ᵥ x := by rw [← hnorm]; positivity
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right (square_angle_bounds n).1 hn) ?_
    convert hl using 1
    ring
  · refine hu.trans (mul_le_mul_of_nonneg_right ?_ hn)
    linarith only [Real.cos_le_one (Real.pi / ((n : ℝ) + 1))]

private theorem square_first_sine (hn : 0 < n) :
    ∃ x : Idx → ℝ, x ≠ 0 ∧ A *ᵥ x =
      (4 - 4 * Real.cos (Real.pi / ((n : ℝ) + 1))) • x := by
  let i : Fin n := ⟨0, hn⟩
  let v := sineVec n i
  let y := kroneckerVec v v
  let x := y ∘ pt
  let K := symmTridiagonalToeplitz n (-1 : ℝ) 2
  have hv : K *ᵥ v = (2 - 2 * Real.cos (Real.pi / ((n : ℝ) + 1))) • v := by
    have h := symmTridiagonalToeplitz_mulVec_sineVec (-1) 2 i
    simp only [i, Nat.cast_zero, zero_add, one_mul] at h
    simpa only [mul_neg, mul_one, sub_eq_add_neg, neg_mul] using h
  have hK := kroneckerSum_mulVec_kroneckerVec_of_mulVec_eq_smul hv hv
  change squareP1StiffnessStencil n *ᵥ y = _ at hK
  have hv₀ : 0 < v i := by
    change 0 < sineVec n i i
    rw [sineVec_apply]
    simp only [i, Nat.cast_zero, zero_add, one_mul]
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    apply div_lt_self Real.pi_pos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    linarith only [hn']
  refine ⟨x, ?_, ?_⟩
  · intro hx
    have hy := congrFun hx (grid (i, i))
    change y (pt (grid (i, i))) = 0 at hy
    rw [Equiv.symm_apply_apply] at hy
    change v i * v i = 0 at hy
    exact (mul_pos hv₀ hv₀).ne' hy
  · rw [poissonSquareIC0Matrix, submatrix_mulVec_equiv]
    have hcomp : x ∘ grid = y := by funext j; exact congrArg y (Equiv.symm_apply_apply _ j)
    change (squareP1StiffnessStencil n *ᵥ (x ∘ grid)) ∘ pt = _
    rw [hcomp, hK]
    have ht : (2 - 2 * Real.cos (Real.pi / ((n : ℝ) + 1))) +
        (2 - 2 * Real.cos (Real.pi / ((n : ℝ) + 1))) =
        4 - 4 * Real.cos (Real.pi / ((n : ℝ) + 1)) := by ring
    rw [ht]
    rfl

private theorem ic0_congruence_quadratic {G : Mat} (hG : IsUnit G) (x : Idx → ℝ) :
    let B := G⁻¹ * A * (Gᵀ)⁻¹
    let y := Gᵀ *ᵥ x
    y ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ (A *ᵥ x) ∧ y ⬝ᵥ y = x ⬝ᵥ (ic0PreconditionerMatrix G *ᵥ x) := by
  intro B y
  have ht := (Matrix.isUnit_transpose G).mpr hG
  have hcancel : (Gᵀ)⁻¹ *ᵥ y = x := nonsing_inv_mulVec_mulVec ht x
  have hy : B *ᵥ y = G⁻¹ *ᵥ (A *ᵥ x) := by
    dsimp only [B]
    rw [← mulVec_mulVec, ← mulVec_mulVec, hcancel]
  constructor
  · rw [hy, dotProduct_comm y, show y = Gᵀ *ᵥ x from rfl, dotProduct_transpose_mulVec,
      mulVec_nonsing_inv_mulVec hG]
  · rw [ic0PreconditionerMatrix, ← mulVec_mulVec, ← dotProduct_transpose_mulVec,
      transpose_transpose]

private theorem ic0_eigenvalue_rayleigh {B : Mat} (hB : B.PosDef) (x : Idx → ℝ) :
    (⨅ i, hB.isHermitian.eigenvalues i) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) ∧
      x ⬝ᵥ (B *ᵥ x) ≤ (⨆ i, hB.isHermitian.eigenvalues i) * (x ⬝ᵥ x) := by
  let eig := hB.isHermitian.eigenvalues
  have hf := Set.finite_range eig
  have hh := hB.isHermitian.isSymmetricBoundedBy_toEuclideanLin
    (fun i => ⟨ciInf_le hf.bddBelow i, le_ciSup hf.bddAbove i⟩)
  let z : EuclideanSpace ℝ Idx := WithLp.toLp 2 x
  have hq : inner ℝ (toEuclideanLin B z) z = x ⬝ᵥ (B *ᵥ x) := by
    rw [show z = WithLp.toLp 2 x from rfl, toEuclideanLin_toLp,
      EuclideanSpace.inner_toLp_toLp_real, dotProduct_comm]
  have hz : ‖z‖ ^ 2 = x ⬝ᵥ x := (dotProduct_self_eq_norm_sq x).symm
  exact ⟨by simpa only [RCLike.re_to_real, hq, hz] using hh.le_re_inner z,
    by simpa only [RCLike.re_to_real, hq, hz] using hh.re_inner_le z⟩

/-- **Section 2.2.1** of [elman2014finite]. On the square Dirichlet grid
with mesh width $h=1/(n+1)$, exact standard IC(0) preserves the order
$h^{-2}$ of the spectral condition number. The estimate is for the
symmetric representative of the actual left-preconditioned system. -/
theorem poissonSquareIC0_conditionScaling (hn : 0 < n) {G : Mat}
    (hr : algorithm_2_3 A = .ok G) :
    let B := G⁻¹ * A * (Gᵀ)⁻¹
    B.PosDef ∧ spectrum ℝ ((ic0PreconditionerMatrix G)⁻¹ * A) = spectrum ℝ B ∧
      ((n : ℝ) + 1) ^ 2 / (8 * Real.pi ^ 2) ≤ poissonMatrixConditionNumber B ∧
      poissonMatrixConditionNumber B ≤ 64 * ((n : ℝ) + 1) ^ 2 := by
  intro B
  let _ : Nonempty Idx := ⟨⟨0, Nat.mul_pos hn hn⟩⟩
  have hA := (poissonSquareIC0Matrix_isStieltjes n).posDef
  obtain ⟨hG, hgpos⟩ := (algorithm_2_3_eq_ok_iff hA.isSymm).mp hr
  have hUnit : IsUnit G :=
    (show G.IsLowerTriangular from hG.l_eq_zero_of_lt).isUnit_iff.mpr fun i => (hgpos i).ne'
  obtain ⟨hB, hspec, _⟩ := poissonCongruence_energy_spectrum hA hUnit
    (show ic0PreconditionerMatrix G = G * Gᵀ from rfl)
  change B.PosDef at hB
  refine ⟨hB, hspec, ?_, ?_⟩
  · let emin := ⨅ i, hB.isHermitian.eigenvalues i
    let emax := ⨆ i, hB.isHermitian.eigenvalues i
    have hmin : 0 < emin := by
      obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := hB.isHermitian.eigenvalues)
      change hB.isHermitian.eigenvalues i = emin at hi
      rw [← hi]
      exact hB.eigenvalues_pos i
    have hmax : 1 ≤ emax := by
      let i : Idx := ⟨0, Nat.mul_pos hn hn⟩
      let x : Idx → ℝ := Pi.single i 1
      let y := Gᵀ *ᵥ x
      obtain ⟨hq, hm⟩ := ic0_congruence_quadratic hUnit x
      have h₂ : x ⬝ᵥ (A *ᵥ x) = 4 := by
        simp only [x, mulVec_single_one, single_dotProduct, one_mul, col_apply]
        rw [stencil_entry, ite_eq_left rfl]
      have h₄ : x ⬝ᵥ (ic0PreconditionerMatrix G *ᵥ x) = 4 := by
        simp only [x, mulVec_single_one, single_dotProduct, one_mul, col_apply]
        rw [ic0PreconditionerMatrix, hG.agree i i (diag_notMem_zeroPattern A i),
          stencil_entry, ite_eq_left rfl]
      have hh := (ic0_eigenvalue_rayleigh hB y).2
      change y ⬝ᵥ (B *ᵥ y) ≤ emax * (y ⬝ᵥ y) at hh
      rw [hq, hm, h₂, h₄] at hh
      linarith only [hh]
    have hsmall : emin ≤ 8 * Real.pi ^ 2 * width ^ 2 := by
      obtain ⟨x, hx, hAx⟩ := square_first_sine hn
      let y := Gᵀ *ᵥ x
      obtain ⟨hq, hm⟩ := ic0_congruence_quadratic hUnit x
      have hxp : 0 < x ⬝ᵥ x := by
        rw [dotProduct_self_eq_norm_sq]
        exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (fun h => hx (congrArg WithLp.ofLp h)))
      have hlow := (ic0_eigenvalue_rayleigh hB y).1
      change emin * (y ⬝ᵥ y) ≤ y ⬝ᵥ (B *ᵥ y) at hlow
      rw [hm, hq, hAx, dotProduct_smul, smul_eq_mul] at hlow
      have hc := mul_le_mul_of_nonneg_left (poissonSquareIC0_preconditioner_rayleigh hr x).1 hmin.le
      have hfreq := mul_le_mul_of_nonneg_right (square_angle_bounds n).2 hxp.le
      have hh : (emin / 4) * (x ⬝ᵥ x) ≤
          (2 * Real.pi ^ 2 * width ^ 2) * (x ⬝ᵥ x) := by
        convert hc.trans (hlow.trans hfreq) using 1
        ring
      have := le_of_mul_le_mul_right hh hxp
      linarith only [this]
    rw [poissonMatrixConditionNumber_eq_eigenvalues hB]
    change _ ≤ emax / emin
    have ha : 0 < (n : ℝ) + 1 := by positivity
    calc
      _ = 1 / (8 * Real.pi ^ 2 * width ^ 2) := by field_simp [ha.ne', Real.pi_ne_zero]
      _ ≤ 1 / emin := one_div_le_one_div_of_le hmin hsmall
      _ ≤ emax / emin := div_le_div_of_nonneg_right hmax hmin.le
  · have hh : 0 < width := by positivity
    refine (poissonMatrixConditionNumber_le_of_rayleigh hB
      (show 0 < (1 / 2 : ℝ) * width ^ 2 by positivity) (show (0 : ℝ) ≤ 32 by norm_num)
      (fun y => ?_)).trans_eq ?_
    · let x := (Gᵀ)⁻¹ *ᵥ y
      have ht := (Matrix.isUnit_transpose G).mpr hUnit
      have hy : Gᵀ *ᵥ x = y := mulVec_nonsing_inv_mulVec ht y
      obtain ⟨hq, hm⟩ := ic0_congruence_quadratic hUnit x
      rw [hy] at hq hm
      rw [hq, hm]
      obtain ⟨hl, hu⟩ := square_stencil_rayleigh x
      obtain ⟨hmlo, hmhi⟩ := poissonSquareIC0_preconditioner_rayleigh hr x
      constructor
      · have hs := mul_le_mul_of_nonneg_left hmhi (show 0 ≤ (1 / 2 : ℝ) * width ^ 2 by positivity)
        nlinarith only [hs, hl]
      · linarith only [hu, hmlo]
    · have ha : 0 < (n : ℝ) + 1 := by positivity
      field_simp [ha.ne']
      ring

/-- The exact algorithm succeeds for every square grid and returns the uniquely
specified positive-diagonal factor. -/
theorem poissonSquareIC0_exists (m : ℕ) :
    ∃! G, algorithm_2_3 (poissonSquareIC0Matrix m) = .ok G := by
  obtain ⟨G, hg⟩ := (algorithm_2_3_stieltjes (poissonSquareIC0Matrix_isStieltjes m)).exists
  exact ⟨G, hg.1, fun _ h => Except.ok.inj (h.symm.trans hg.1)⟩

/-- The actual squared pivot subtracts the reciprocals of the earlier squared pivots. -/
theorem poissonSquareIC0_pivot_recurrence {G : Mat} (hr : algorithm_2_3 A = .ok G) (i : Idx) :
    (G i i) ^ 2 =
      4 - ∑ j ∈ Finset.univ.filter (poissonSquareIC0Predecessor i), ((G j j)⁻¹) ^ 2 := by
  have hA := (poissonSquareIC0Matrix_isStieltjes n).posDef
  have hG := ((algorithm_2_3_eq_ok_iff hA.isSymm).mp hr).1
  have he := factor_diagonal_sum hG i
  have hsum : (∑ j ∈ predSet i, (G i j) ^ 2) = ∑ j ∈ predSet i, ((G j j)⁻¹) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hp := (Finset.mem_filter.mp hj).2
    rw [(poissonSquareIC0_factor_entries hr).2 i j (pred_lt hp).ne', ite_eq_left hp, neg_sq]
  change _ = 4 - ∑ j ∈ predSet i, ((G j j)⁻¹) ^ 2
  linarith only [he, hsum]

/-- Scaling the five-point stencil by a positive constant scales the exact
factor by its square root and preserves the symmetric preconditioned matrix.
This includes the finite-difference normalization $h^{-2}$. -/
theorem poissonSquareIC0_positive_scale {G : Mat} (hr : algorithm_2_3 A = .ok G)
    {c : ℝ} (hc : 0 < c) :
    let Gc := Real.sqrt c • G
    algorithm_2_3 (c • A) = .ok Gc ∧
      Gc⁻¹ * (c • A) * (Gcᵀ)⁻¹ = G⁻¹ * A * (Gᵀ)⁻¹ := by
  intro Gc
  have hA := (poissonSquareIC0Matrix_isStieltjes n).posDef
  obtain ⟨hG, hp⟩ := (algorithm_2_3_eq_ok_iff hA.isSymm).mp hr
  let r := Real.sqrt c
  have hrp : 0 < r := Real.sqrt_pos.mpr hc
  have hrc : r * r = c := Real.mul_self_sqrt hc.le
  have hpattern : (c • A).zeroPattern = (A).zeroPattern := by
    ext p
    simp only [mem_zeroPattern, Matrix.smul_apply, smul_eq_mul, mul_eq_zero, hc.ne', false_or]
  have hmul (a b : ℝ) (X Y : Mat) : (a • X) * (b • Y) = (a * b) • (X * Y) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hgram : Gc * Gcᵀ = c • (G * Gᵀ) := by
    change (r • G) * (r • G)ᵀ = _
    rw [transpose_smul, hmul, hrc]
  refine ⟨(algorithm_2_3_eq_ok_iff (hA.isSymm.smul c)).mpr ⟨?_, ?_⟩, ?_⟩
  · constructor
    · intro i j hij
      change r * G i j = 0
      rw [hG.l_eq_zero_of_lt i j hij, mul_zero]
    · intro i j hij
      rw [hpattern] at hij
      change r * G i j = 0
      rw [hG.l_eq_zero_of_mem i j hij, mul_zero]
    · intro i j hij
      rw [hpattern] at hij
      rw [hgram]
      change c * (G * Gᵀ) i j = c * A i j
      rw [hG.agree i j hij]
  · intro i
    exact mul_pos hrp (hp i)
  · have hU : IsUnit G :=
      (show G.IsLowerTriangular from hG.l_eq_zero_of_lt).isUnit_iff.mpr fun i => (hp i).ne'
    have hInv (H : Mat) (hH : IsUnit H) : (r • H)⁻¹ = r⁻¹ • H⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [hmul, mul_inv_cancel₀ hrp.ne', one_smul,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hH)]
    have hU' := (Matrix.isUnit_transpose G).mpr hU
    have hc' : r⁻¹ * c * r⁻¹ = 1 := by
      rw [← hrc, ← mul_assoc, inv_mul_cancel₀ hrp.ne', one_mul, mul_inv_cancel₀ hrp.ne']
    change (r • G)⁻¹ * (c • A) * ((r • G)ᵀ)⁻¹ = _
    rw [transpose_smul, hInv G hU, hInv Gᵀ hU', hmul, hmul, hc', one_smul]


end

end ElmanSilvesterWathen.Chapter02
