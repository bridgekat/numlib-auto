/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Chebyshev
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.BrickJacobi

/-!
# Elman, Silvester and Wathen, Chapter 2: Cubic multigrid approximation and contraction

Trilinear prolongation groups fine sine modes into families of at most eight. For a vector
orthogonal to the coarse space in the stiffness inner product, each low-frequency coefficient is
controlled by its high-frequency partners. This proves the algebraic approximation property (2.58)
and the cubic cases of Theorems 2.14 and 2.15 in [elman2014finite].
-/

open Matrix Set
open scoped Matrix Kronecker

namespace ElmanSilvesterWathen.Chapter02

open Multigrid

noncomputable section

/-- The normalized cubic stiffness symbol is the sum of three directional energies. -/
theorem poissonBrickQ1Symbol_eq_directional (x y z : ℝ) :
    poissonBrickQ1Symbol x y z =
      (2 * (1 - x)) * ((2 + y) / 3) * ((2 + z) / 3) +
      ((2 + x) / 3) * (2 * (1 - y)) * ((2 + z) / 3) +
      ((2 + x) / 3) * ((2 + y) / 3) * (2 * (1 - z)) := by
  unfold poissonBrickQ1Symbol
  ring

/-- Modewise domination by the three one-dimensional second differences. -/
theorem poissonBrickQ1Symbol_ge_sum {x y z : ℝ}
    (hx : x ∈ Icc (-1) 1) (hy : y ∈ Icc (-1) 1) (hz : z ∈ Icc (-1) 1) :
    (2 / 9 : ℝ) * ((1 - x) + (1 - y) + (1 - z)) ≤ poissonBrickQ1Symbol x y z := by
  have hlo (x : ℝ) (hx : x ∈ Icc (-1) 1) : (1 / 3 : ℝ) ≤ (2 + x) / 3 := by
    linarith [hx.1]
  have h (a b c : ℝ) (ha : a ∈ Icc (-1) 1) (hb : b ∈ Icc (-1) 1) (hc : c ∈ Icc (-1) 1) :
      (2 / 9 : ℝ) * (1 - a) ≤ (2 * (1 - a)) * ((2 + b) / 3) * ((2 + c) / 3) := by
    have hmid := mul_le_mul (hlo b hb) (hlo c hc) (by norm_num)
      ((show (0 : ℝ) ≤ 1 / 3 by norm_num).trans (hlo b hb))
    have hz := mul_le_mul_of_nonneg_left hmid
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr ha.2))
    nlinarith only [hz]
  rw [poissonBrickQ1Symbol_eq_directional]
  nlinarith only [h x y z hx hy hz, h y x z hy hx hz, h z x y hz hx hy]

private theorem brickFineCos (m : ℕ) (i : Fin m) :
    poissonSineCos (fineIndex i) = Real.cos (modeAngle m i) := by
  unfold poissonSineCos modeAngle fineIndex
  congr 1
  push_cast
  ring

private theorem brickAliasCos (m : ℕ) (i : Fin m) :
    poissonSineCos (aliasIndex i) = -Real.cos (modeAngle m i) := by
  rw [poissonSineCos, angle_aliasIndex]
  exact Real.cos_pi_sub _

private def brickModeIndex {m : ℕ} (i : Fin m) (a : Fin 2) : Fin (2 * m + 1) :=
  if a = 0 then fineIndex i else aliasIndex i

private def brickModeWeight {m : ℕ} (i : Fin m) (a : Fin 2) : ℝ :=
  if a = 0 then Real.cos (modeAngle m i / 2) ^ 2 else -Real.sin (modeAngle m i / 2) ^ 2

private def brickBlockIndex {m : ℕ} (i : Fin m × Fin m × Fin m) (e : Fin 2 × Fin 2 × Fin 2) :
    Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1) :=
  (brickModeIndex i.1 e.1, brickModeIndex i.2.1 e.2.1, brickModeIndex i.2.2 e.2.2)

private def brickBlockWeight {m : ℕ} (i : Fin m × Fin m × Fin m)
    (e : Fin 2 × Fin 2 × Fin 2) : ℝ :=
  brickModeWeight i.1 e.1 * brickModeWeight i.2.1 e.2.1 * brickModeWeight i.2.2 e.2.2

private theorem brickQ1Prolong_sine_modes (m : ℕ) (i : Fin m × Fin m × Fin m) :
    poissonBrickQ1Prolong m *ᵥ poissonBrickSineMode m i =
      ∑ e : Fin 2 × Fin 2 × Fin 2,
        brickBlockWeight i e • poissonBrickSineMode (2 * m + 1) (brickBlockIndex i e) := by
  simp only [poissonBrickQ1Prolong, poissonBrickSineMode, kronecker_mulVec,
    linearInterpolation_mulVec_sineVec, Fintype.sum_prod_type, Fin.sum_univ_two]
  funext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, kroneckerVec, brickBlockIndex,
    brickBlockWeight, brickModeIndex, brickModeWeight, one_ne_zero, ite_true, ite_false]
  ring

private def brickNormalizedEigenvalue (n : ℕ) (i : Fin n × Fin n × Fin n) : ℝ :=
  poissonBrickQ1Symbol (poissonSineCos i.1) (poissonSineCos i.2.1) (poissonSineCos i.2.2)

private theorem brickNormalizedEigenvalue_ge_high (n : ℕ) (i : Fin n × Fin n × Fin n)
    (hh : poissonSineCos i.1 ≤ 0 ∨ poissonSineCos i.2.1 ≤ 0 ∨ poissonSineCos i.2.2 ≤ 0) :
    2 / 9 ≤ brickNormalizedEigenvalue n i := by
  have hcos (j : Fin n) : poissonSineCos j ∈ Icc (-1) 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  exact (by norm_num : (2 / 9 : ℝ) ≤ 4 / 3).trans
    (poissonBrickQ1Symbol_high_mem_Icc (hcos i.1) (hcos i.2.1) (hcos i.2.2) hh).1

private theorem brickModeWeight_abs_le_one {m : ℕ} (i : Fin m) (e : Fin 2) :
    |brickModeWeight i e| ≤ 1 := by
  have h := Real.sin_sq_add_cos_sq (modeAngle m i / 2)
  by_cases he : e = 0
  · simp only [brickModeWeight, he, ite_true,
      abs_of_nonneg (sq_nonneg (Real.cos (modeAngle m i / 2)))]
    linarith only [h, sq_nonneg (Real.sin (modeAngle m i / 2))]
  · simp only [brickModeWeight, he, ite_false, abs_neg,
      abs_of_nonneg (sq_nonneg (Real.sin (modeAngle m i / 2)))]
    linarith only [h, sq_nonneg (Real.cos (modeAngle m i / 2))]

private theorem brickModeWeight_low_ge_half {m : ℕ} (i : Fin m) :
    1 / 2 ≤ brickModeWeight i 0 := by
  have hc : 0 ≤ Real.cos (modeAngle m i) := Real.cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans (modeAngle_pos i).le,
      (modeAngle_lt_pi_div_two i).le⟩
  have ht := Real.cos_two_mul (modeAngle m i / 2)
  rw [show 2 * (modeAngle m i / 2) = modeAngle m i by ring] at ht
  simp only [brickModeWeight, ite_true]
  linarith only [hc, ht]

private theorem brickBlockWeight_low_ge (m : ℕ) (i : Fin m × Fin m × Fin m) :
    1 / 8 ≤ brickBlockWeight i (0, 0, 0) := by
  have h₁ := brickModeWeight_low_ge_half i.1
  have h₂ := brickModeWeight_low_ge_half i.2.1
  have h₃ := brickModeWeight_low_ge_half i.2.2
  have half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h := mul_le_mul h₁ h₂ half_nonneg (half_nonneg.trans h₁)
  have hh := mul_le_mul h h₃ half_nonneg ((by norm_num : (0 : ℝ) ≤ (1 / 2) * (1 / 2)).trans h)
  norm_num at hh
  exact hh

private theorem brickModeWeight_abs_eq_of_alias {m : ℕ} (j : Fin m) (e : Fin 2) (he : e ≠ 0) :
    |brickModeWeight j e| = (1 - Real.cos (modeAngle m j)) / 2 := by
  simp only [brickModeWeight, he, ite_false, abs_neg,
    abs_of_nonneg (sq_nonneg (Real.sin (modeAngle m j / 2)))]
  have ht := Real.cos_two_mul (modeAngle m j / 2)
  rw [show 2 * (modeAngle m j / 2) = modeAngle m j by ring] at ht
  nlinarith only [ht, Real.sin_sq_add_cos_sq (modeAngle m j / 2)]

private theorem brickBlockWeight_abs_le_eigenvalue (m : ℕ) (i : Fin m × Fin m × Fin m)
    (e : Fin 2 × Fin 2 × Fin 2) (he : e ≠ (0, 0, 0)) :
    |brickBlockWeight i e| ≤ (9 / 4 : ℝ) *
      brickNormalizedEigenvalue (2 * m + 1) (brickBlockIndex i (0, 0, 0)) := by
  let x := Real.cos (modeAngle m i.1)
  let y := Real.cos (modeAngle m i.2.1)
  let z := Real.cos (modeAngle m i.2.2)
  let L := brickNormalizedEigenvalue (2 * m + 1) (brickBlockIndex i (0, 0, 0))
  have hx : x ∈ Icc (-1) 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hy : y ∈ Icc (-1) 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hz : z ∈ Icc (-1) 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hL : (2 / 9 : ℝ) * ((1 - x) + (1 - y) + (1 - z)) ≤ L := by
    simpa only [L, brickNormalizedEigenvalue, brickBlockIndex, brickModeIndex, ite_true,
      brickFineCos,
      x, y, z] using poissonBrickQ1Symbol_ge_sum hx hy hz
  have hb {a b c t : ℝ} (ha : |a| ≤ t) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
      |a * b * c| ≤ t := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (|a| * 1) * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) hc (abs_nonneg _) (by positivity)
      _ ≤ _ := by simpa only [mul_one] using ha
  have he' : e.1 ≠ 0 ∨ e.2.1 ≠ 0 ∨ e.2.2 ≠ 0 := by
    by_contra! hn
    exact he (Prod.ext hn.1 (Prod.ext hn.2.1 hn.2.2))
  rcases he' with h | h | h
  · have hb₁ : |brickModeWeight i.1 e.1| ≤ (9 / 4 : ℝ) * L := by
      rw [brickModeWeight_abs_eq_of_alias _ _ h]
      change (1 - x) / 2 ≤ _
      linarith only [hL, hy.2, hz.2]
    exact hb hb₁ (brickModeWeight_abs_le_one _ _) (brickModeWeight_abs_le_one _ _)
  · have hb₂ : |brickModeWeight i.2.1 e.2.1| ≤ (9 / 4 : ℝ) * L := by
      rw [brickModeWeight_abs_eq_of_alias _ _ h]
      change (1 - y) / 2 ≤ _
      linarith only [hL, hx.2, hz.2]
    simpa only [brickBlockWeight, mul_comm (brickModeWeight i.2.1 e.2.1)
      (brickModeWeight i.1 e.1)] using
      hb hb₂ (brickModeWeight_abs_le_one i.1 e.1) (brickModeWeight_abs_le_one i.2.2 e.2.2)
  · have hb₃ : |brickModeWeight i.2.2 e.2.2| ≤ (9 / 4 : ℝ) * L := by
      rw [brickModeWeight_abs_eq_of_alias _ _ h]
      change (1 - z) / 2 ≤ _
      linarith only [hL, hx.2, hy.2]
    simpa only [brickBlockWeight, mul_comm, mul_left_comm, mul_assoc] using
      hb hb₃ (brickModeWeight_abs_le_one i.1 e.1) (brickModeWeight_abs_le_one i.2.1 e.2.1)

private theorem brickSineMode_dot_repr (n : ℕ) (v : Fin n × Fin n × Fin n → ℝ)
    (i : Fin n × Fin n × Fin n) :
    v ⬝ᵥ poissonBrickSineMode n i =
      (((n : ℝ) + 1) / 2) ^ 3 * (poissonBrickSineBasis n).repr v i := by
  let b := poissonBrickSineBasis n
  calc
    _ = (∑ j, b.repr v j • b j) ⬝ᵥ poissonBrickSineMode n i := by rw [b.sum_repr]
    _ = _ := by
      rw [sum_dotProduct]
      simp only [smul_dotProduct, b, poissonBrickSineBasis_apply, poissonBrickSineMode_dot]
      rw [Finset.sum_eq_single i]
      · simp only [ite_true]
        ring
      · intro j _ hj
        rw [ite_eq_right hj, smul_zero]
      · simp

private theorem brickSineMode_dot_stiffness (n : ℕ) (h : ℝ) (hh : 0 < h)
    (v : Fin n × Fin n × Fin n → ℝ) (i : Fin n × Fin n × Fin n) :
    poissonBrickSineMode n i ⬝ᵥ (poissonBrickQ1Stencil n h *ᵥ v) =
      (h * (((n : ℝ) + 1) / 2) ^ 3) *
        (brickNormalizedEigenvalue n i * (poissonBrickSineBasis n).repr v i) := by
  have hAt : (poissonBrickQ1Stencil n h)ᵀ = poissonBrickQ1Stencil n h := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (poissonBrickQ1Stencil_posDef n hh).isHermitian.eq
  calc
    _ = v ⬝ᵥ (poissonBrickQ1Stencil n h *ᵥ poissonBrickSineMode n i) := by
      simpa only [hAt] using dotProduct_transpose_mulVec (poissonBrickQ1Stencil n h)
        (poissonBrickSineMode n i) v
    _ = _ := by
      rw [poissonBrickSineMode, poissonBrickQ1Stencil_sine, ← poissonBrickSineMode,
        dotProduct_smul, brickSineMode_dot_repr]
      simp only [brickNormalizedEigenvalue]
      ring

private theorem brickCoarseOrthogonal_alias_constraint (m : ℕ) {h : ℝ} (hh : 0 < h)
    (v : Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1) → ℝ)
    (hv : (poissonBrickQ1Prolong m)ᵀ *ᵥ (poissonBrickQ1Stencil (2 * m + 1) h *ᵥ v) = 0)
    (i : Fin m × Fin m × Fin m) :
    ∑ e : Fin 2 × Fin 2 × Fin 2,
      brickBlockWeight i e * brickNormalizedEigenvalue (2 * m + 1) (brickBlockIndex i e) *
        (poissonBrickSineBasis (2 * m + 1)).repr v (brickBlockIndex i e) = 0 := by
  have he := congrArg (fun x => poissonBrickSineMode m i ⬝ᵥ x) hv
  rw [dotProduct_transpose_mulVec, brickQ1Prolong_sine_modes,
    dotProduct_comm (poissonBrickQ1Stencil (2 * m + 1) h *ᵥ v),
    sum_dotProduct, dotProduct_zero] at he
  simp only [smul_dotProduct, brickSineMode_dot_stiffness _ _ hh] at he
  let c := h * ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) ^ 3
  have hc : 0 < c := by dsimp [c]; positivity
  have hmul : c * (∑ e : Fin 2 × Fin 2 × Fin 2,
      brickBlockWeight i e * brickNormalizedEigenvalue (2 * m + 1) (brickBlockIndex i e) *
        (poissonBrickSineBasis (2 * m + 1)).repr v (brickBlockIndex i e)) = 0 := by
    rw [Finset.mul_sum]
    convert he using 1
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [c]
    ring
  exact (mul_eq_zero.mp hmul).resolve_left hc.ne'

private theorem brickGridCos_lt_one {n : ℕ} (i : Fin n) : poissonSineCos i < 1 := by
  let θ := (((i : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθπ : θ ≤ Real.pi := by
    have hi : (i : ℕ) ≤ n := i.isLt.le
    have hc : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
    exact (mul_le_mul_of_nonneg_right (add_le_add_left hc 1) Real.pi_pos.le).trans_eq (mul_comm _ _)
  simpa only [poissonSineCos, θ, Real.cos_zero] using
    Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) hθπ hθ

private theorem brickNormalizedEigenvalue_pos (n : ℕ) (i : Fin n × Fin n × Fin n) :
    0 < brickNormalizedEigenvalue n i := by
  have hc (j : Fin n) : poissonSineCos j ∈ Icc (-1) 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have h := poissonBrickQ1Symbol_ge_sum (hc i.1) (hc i.2.1) (hc i.2.2)
  have hp : 0 < (2 / 9 : ℝ) *
      ((1 - poissonSineCos i.1) + (1 - poissonSineCos i.2.1) + (1 - poissonSineCos i.2.2)) := by
    apply mul_pos (by norm_num)
    linarith only [brickGridCos_lt_one i.1, (hc i.2.1).2, (hc i.2.2).2]
  exact hp.trans_le h

private theorem brickNormalizedEigenvalue_le_four (n : ℕ) (i : Fin n × Fin n × Fin n) :
    brickNormalizedEigenvalue n i ≤ 4 := by
  have hc (j : Fin n) : poissonSineCos j ∈ Icc (-1) 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  exact (poissonBrickQ1Symbol_mem_Icc (hc i.1) (hc i.2.1) (hc i.2.2)).2

private theorem brickCoarseOrthogonal_low_sq (m : ℕ) {h : ℝ} (hh : 0 < h)
    (v : Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1) → ℝ)
    (hv : (poissonBrickQ1Prolong m)ᵀ *ᵥ (poissonBrickQ1Stencil (2 * m + 1) h *ᵥ v) = 0)
    (i : Fin m × Fin m × Fin m) :
    let c (e : Fin 2 × Fin 2 × Fin 2) :=
      (poissonBrickSineBasis (2 * m + 1)).repr v (brickBlockIndex i e)
    c (0, 0, 0) ^ 2 ≤ (8 * 72 ^ 2 : ℝ) *
      ∑ e ∈ (Finset.univ.erase (0, 0, 0) : Finset (Fin 2 × Fin 2 × Fin 2)), c e ^ 2 := by
  classical
  intro c
  let z : Fin 2 × Fin 2 × Fin 2 := (0, 0, 0)
  let s := (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)).erase z
  let W := brickBlockWeight i
  let lam (e : Fin 2 × Fin 2 × Fin 2) :=
    brickNormalizedEigenvalue (2 * m + 1) (brickBlockIndex i e)
  let f (e : Fin 2 × Fin 2 × Fin 2) := W e * lam e * c e
  have hsum : ∑ e, f e = 0 := brickCoarseOrthogonal_alias_constraint m hh v hv i
  have hsum' : ∑ e ∈ s, f e = -f z := by
    have h := Finset.sum_erase_add (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)) f
      (Finset.mem_univ z)
    change (∑ e ∈ s, f e) + f z = _ at h
    rw [hsum] at h
    linarith only [h]
  have hAbs : |f z| ≤ ∑ e ∈ s, |f e| := by
    rw [← abs_neg (f z), ← hsum']
    exact Finset.abs_sum_le_sum_abs _ _
  have hLam : 0 < lam z := brickNormalizedEigenvalue_pos _ _
  have hw : 1 / 8 ≤ W z := brickBlockWeight_low_ge m i
  have hw₀ : 0 ≤ W z := (by norm_num : (0 : ℝ) ≤ 1 / 8).trans hw
  have hcoef (e : Fin 2 × Fin 2 × Fin 2) (he : e ∈ s) : |f e| ≤ (9 * lam z) * |c e| := by
    have he' : e ≠ z := Finset.ne_of_mem_erase he
    have hb : |W e| ≤ (9 / 4 : ℝ) * lam z :=
      brickBlockWeight_abs_le_eigenvalue m i e he'
    have hLe : lam e ≤ 4 := brickNormalizedEigenvalue_le_four _ _
    have hpos : 0 < lam e := brickNormalizedEigenvalue_pos _ _
    have h₁ := mul_le_mul hb hLe hpos.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4) hLam.le)
    have h₂ : |W e| * lam e ≤ 9 * lam z := by linarith only [h₁]
    dsimp only [f]
    rw [abs_mul, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
  have ha : lam z / 8 * |c z| ≤ (9 * lam z) * (∑ e ∈ s, |c e|) := calc
    _ ≤ W z * lam z * |c z| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      calc
        lam z / 8 = (1 / 8) * lam z := by ring
        _ ≤ W z * lam z := mul_le_mul_of_nonneg_right hw hLam.le
    _ = |f z| := by
      dsimp only [f]
      rw [abs_mul, abs_mul, abs_of_nonneg hw₀, abs_of_pos hLam]
    _ ≤ ∑ e ∈ s, |f e| := hAbs
    _ ≤ _ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hcoef
  have hab : |c z| ≤ 72 * ∑ e ∈ s, |c e| := by
    apply le_of_mul_le_mul_left _ hLam
    linear_combination 8 * ha
  have hcs : (∑ e ∈ s, |c e|) ^ 2 ≤ (8 : ℝ) * ∑ e ∈ s, c e ^ 2 := by
    have hh := sq_sum_le_card_mul_sum_sq (s := s) (f := fun e => |c e|)
    simp only [sq_abs] at hh
    have hc8 : (s.card : ℝ) ≤ 8 := by
      have h₁ := Finset.card_le_univ s
      norm_num [Fintype.card_prod, Fintype.card_fin] at h₁
      exact_mod_cast h₁
    exact hh.trans (mul_le_mul_of_nonneg_right hc8 (Finset.sum_nonneg fun e _ => sq_nonneg _))
  change c z ^ 2 ≤ (8 * 72 ^ 2 : ℝ) * ∑ e ∈ s, c e ^ 2
  calc
    _ = |c z| ^ 2 := (sq_abs _).symm
    _ ≤ (72 * ∑ e ∈ s, |c e|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
    _ ≤ _ := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg (72 : ℝ))).trans_eq (by ring)

private theorem brickModeIndex_injective (m : ℕ) (e : Fin 2) :
    Function.Injective (fun i : Fin m => brickModeIndex i e) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  have hv := congrArg Fin.val h
  by_cases he : e = 0
  · simpa only [brickModeIndex, he, ite_true, fineIndex] using hv
  · simp only [brickModeIndex, he, ite_false, aliasIndex] at hv
    omega

private theorem brickBlockIndex_injective (m : ℕ) (e : Fin 2 × Fin 2 × Fin 2) :
    Function.Injective (fun i : Fin m × Fin m × Fin m => brickBlockIndex i e) := by
  intro i j h
  exact Prod.ext (brickModeIndex_injective m e.1 (congrArg Prod.fst h))
    (Prod.ext (brickModeIndex_injective m e.2.1 (congrArg (fun v => v.2.1) h))
      (brickModeIndex_injective m e.2.2 (congrArg (fun v => v.2.2) h)))

private def brickBlockEmbedding (m : ℕ) (e : Fin 2 × Fin 2 × Fin 2) :
    (Fin m × Fin m × Fin m) ↪ (Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1)) :=
  ⟨fun i => brickBlockIndex i e, brickBlockIndex_injective m e⟩

private def brickLowModes (m : ℕ) :
    Finset (Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1)) :=
  Finset.univ.map (brickBlockEmbedding m (0, 0, 0))

private theorem brickLowModes_mem_iff (m : ℕ)
    (j : Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1)) :
    j ∈ brickLowModes m ↔ (j.1 : ℕ) < m ∧ (j.2.1 : ℕ) < m ∧ (j.2.2 : ℕ) < m := by
  rw [brickLowModes, Finset.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ⟨i.1.isLt, i.2.1.isLt, i.2.2.isLt⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨(⟨j.1, h₁⟩, ⟨j.2.1, h₂⟩, ⟨j.2.2, h₃⟩), Finset.mem_univ _, ?_⟩
    exact Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))

private def brickHighModes (m : ℕ) :
    Finset (Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1)) :=
  Finset.univ \ brickLowModes m

private theorem brickBlockIndex_mem_high (m : ℕ) (i : Fin m × Fin m × Fin m)
    (e : Fin 2 × Fin 2 × Fin 2) (he : e ≠ (0, 0, 0)) :
    brickBlockIndex i e ∈ brickHighModes m := by
  refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => ?_⟩
  have hlt := (brickLowModes_mem_iff m _).1 h
  have hc (j : Fin m) (p : Fin 2) (hp : (brickModeIndex j p : ℕ) < m) : p = 0 := by
    by_contra! hn
    rw [brickModeIndex, ite_eq_right hn] at hp
    have hj := j.isLt
    change 2 * m - (j : ℕ) < m at hp
    omega
  exact he (Prod.ext (hc i.1 e.1 hlt.1) (Prod.ext
    (hc i.2.1 e.2.1 hlt.2.1) (hc i.2.2 e.2.2 hlt.2.2)))

private theorem brickGridCos_nonpos_of_ge_middle (m : ℕ) (j : Fin (2 * m + 1))
    (hj : m ≤ (j : ℕ)) : poissonSineCos j ≤ 0 := by
  have hj₁ : (m : ℝ) ≤ (j : ℕ) := by exact_mod_cast hj
  have hj₂' : (j : ℕ) ≤ 2 * m := by have := j.isLt; omega
  have hj₂ : ((j : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hj₂'
  have hden : 0 < ((2 * m + 1 : ℕ) : ℝ) + 1 := by positivity
  apply Real.cos_nonpos_of_pi_div_two_le_of_le
  · apply (le_div_iff₀ hden).2
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hj₁ Real.pi_pos.le]
  · apply (div_le_iff₀ hden).2
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hj₂ Real.pi_pos.le, Real.pi_pos.le]

private theorem brickNormalizedEigenvalue_ge_of_mem_high (m : ℕ)
    (j : Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1)) (hj : j ∈ brickHighModes m) :
    2 / 9 ≤ brickNormalizedEigenvalue (2 * m + 1) j := by
  apply brickNormalizedEigenvalue_ge_high
  have ho := (Finset.mem_sdiff.1 hj).2
  rw [brickLowModes_mem_iff] at ho
  by_cases h₁ : (j.1 : ℕ) < m
  · by_cases h₂ : (j.2.1 : ℕ) < m
    · exact Or.inr (Or.inr (brickGridCos_nonpos_of_ge_middle m _
        (Nat.le_of_not_gt fun h₃ => ho ⟨h₁, h₂, h₃⟩)))
    · exact Or.inr (Or.inl (brickGridCos_nonpos_of_ge_middle m _ (Nat.le_of_not_gt h₂)))
  · exact Or.inl (brickGridCos_nonpos_of_ge_middle m _ (Nat.le_of_not_gt h₁))

private theorem brickHighModes_sum_alias_le (m : ℕ) (e : Fin 2 × Fin 2 × Fin 2)
    (he : e ≠ (0, 0, 0))
    (f : Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1) → ℝ)
    (hf : ∀ j, 0 ≤ f j) :
    (∑ i : Fin m × Fin m × Fin m, f (brickBlockIndex i e)) ≤
      ∑ j ∈ brickHighModes m, f j := by
  calc
    _ = ∑ j ∈ Finset.univ.map (brickBlockEmbedding m e), f j :=
      (Finset.sum_map Finset.univ (brickBlockEmbedding m e) f).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hf j)
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hj
      exact brickBlockIndex_mem_high m i e he

private theorem brickCoarseOrthogonal_coeff_sq_bound (m : ℕ) {h : ℝ} (hh : 0 < h)
    (v : Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1) → ℝ)
    (hv : (poissonBrickQ1Prolong m)ᵀ *ᵥ (poissonBrickQ1Stencil (2 * m + 1) h *ᵥ v) = 0) :
    let c := (poissonBrickSineBasis (2 * m + 1)).repr v
    (∑ j, c j ^ 2) ≤ ((1 + 8 * 8 * 72 ^ 2) * (9 / 2) : ℝ) *
      ∑ j, brickNormalizedEigenvalue (2 * m + 1) j * c j ^ 2 := by
  classical
  intro c
  let f (j : Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1)) := c j ^ 2
  let s : Finset (Fin 2 × Fin 2 × Fin 2) := Finset.univ.erase (0, 0, 0)
  let d : ℝ := 8 * 72 ^ 2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hf (j : Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1)) : 0 ≤ f j :=
    sq_nonneg _
  have hcard : (s.card : ℝ) ≤ 8 := by
    have h := Finset.card_le_univ s
    norm_num [Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast h
  have hlow : (∑ j ∈ brickLowModes m, f j) ≤ d * (8 * ∑ j ∈ brickHighModes m, f j) := calc
    _ = ∑ i : Fin m × Fin m × Fin m, f (brickBlockIndex i (0, 0, 0)) := by
      rw [brickLowModes, Finset.sum_map]
      rfl
    _ ≤ d * (∑ i : Fin m × Fin m × Fin m, ∑ e ∈ s, f (brickBlockIndex i e)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => brickCoarseOrthogonal_low_sq m hh v hv i
    _ = d * (∑ e ∈ s, ∑ i : Fin m × Fin m × Fin m, f (brickBlockIndex i e)) := by
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hd
      calc
        _ ≤ ∑ _e ∈ s, ∑ j ∈ brickHighModes m, f j := Finset.sum_le_sum fun e he =>
          brickHighModes_sum_alias_le m e (Finset.ne_of_mem_erase he) f hf
        _ = (s.card : ℝ) * ∑ j ∈ brickHighModes m, f j := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun j _ => hf j)
  have hfull : (∑ j, f j) ≤ (1 + 8 * d) * ∑ j ∈ brickHighModes m, f j := by
    rw [← Finset.sum_sdiff (Finset.subset_univ (brickLowModes m))]
    change (∑ j ∈ brickHighModes m, f j) + (∑ j ∈ brickLowModes m, f j) ≤ _
    linarith only [hlow]
  have hhigh :
      (2 / 9 : ℝ) * (∑ j ∈ brickHighModes m, f j) ≤
        ∑ j, brickNormalizedEigenvalue (2 * m + 1) j * f j := calc
    _ ≤ ∑ j ∈ brickHighModes m, brickNormalizedEigenvalue (2 * m + 1) j * f j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
        (brickNormalizedEigenvalue_ge_of_mem_high m j hj) (hf j)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
      mul_nonneg (brickNormalizedEigenvalue_pos _ _).le (hf j)
  have hd' : (1 + 8 * 8 * 72 ^ 2) * (9 / 2) = (1 + 8 * d) * (9 / 2) := by
    dsimp only [d]
    ring
  rw [hd']
  calc
    _ ≤ (1 + 8 * d) * ∑ j ∈ brickHighModes m, f j := hfull
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hhigh (show 0 ≤ (1 + 8 * d) * (9 / 2) by positivity)
      convert hh using 1
      ring

private theorem brickSineMode_quadratic_identities (n : ℕ) {h : ℝ} (hh : 0 < h)
    (v : Fin n × Fin n × Fin n → ℝ) :
    let c := (poissonBrickSineBasis n).repr v
    let D := (((n : ℝ) + 1) / 2) ^ 3
    v ⬝ᵥ v = D * ∑ i, c i ^ 2 ∧
      v ⬝ᵥ (poissonBrickQ1Stencil n h *ᵥ v) =
        (h * D) * ∑ i, brickNormalizedEigenvalue n i * c i ^ 2 := by
  classical
  intro c D
  let b := poissonBrickSineBasis n
  constructor
  · calc
      _ = v ⬝ᵥ (∑ i, c i • b i) := by rw [show (∑ i, c i • b i) = v from b.sum_repr v]
      _ = _ := by
        rw [dotProduct_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [dotProduct_smul, b, poissonBrickSineBasis_apply, brickSineMode_dot_repr,
          smul_eq_mul, c, D]
        ring
  · calc
      _ = (∑ i, c i • b i) ⬝ᵥ (poissonBrickQ1Stencil n h *ᵥ v) := by
        rw [show (∑ i, c i • b i) = v from b.sum_repr v]
      _ = _ := by
        rw [sum_dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [smul_dotProduct, b, poissonBrickSineBasis_apply,
          brickSineMode_dot_stiffness _ _ hh, smul_eq_mul, c, D]
        ring

/-- A dimensionless constant for the cubic coarse inverse-defect bound. -/
def poissonBrickQ1ApproximationConstant : ℝ := Real.sqrt ((1 + 8 * 8 * 72 ^ 2) * (9 / 2))

/-- On the orthogonal complement of the trilinear coarse space, the cubic
stiffness controls the Euclidean norm at the scale $sqrt h$. -/
theorem poissonBrickQ1_coarseOrthogonal_norm (m : ℕ) {h : ℝ} (hh : 0 < h)
    (v : Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1) → ℝ)
    (hv : (poissonBrickQ1Prolong m)ᵀ *ᵥ (poissonBrickQ1Stencil (2 * m + 1) h *ᵥ v) = 0) :
    let A := Matrix.toEuclideanLin (poissonBrickQ1Stencil (2 * m + 1) h)
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ
      (Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1)))‖ ≤
      (poissonBrickQ1ApproximationConstant / Real.sqrt h) * energyNorm A (WithLp.toLp 2 v) := by
  intro A
  let n := 2 * m + 1
  let D := (((n : ℝ) + 1) / 2) ^ 3
  let c := (poissonBrickSineBasis n).repr v
  let u : EuclideanSpace ℝ (Fin n × Fin n × Fin n) := WithLp.toLp 2 v
  let K : ℝ := (1 + 8 * 8 * 72 ^ 2) * (9 / 2)
  let a := ∑ j, brickNormalizedEigenvalue n j * c j ^ 2
  obtain ⟨hn, he⟩ := brickSineMode_quadratic_identities n hh v
  have hnorm : ‖u‖ ^ 2 = D * ∑ j, c j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact hn
  have henergy : energyNorm A u ^ 2 = (h * D) * a := by
    change energyNorm (Matrix.toEuclideanLin (poissonBrickQ1Stencil n h)) u ^ 2 = _
    rw [(poissonBrickQ1Stencil_posDef n hh).isSymmetricCoercive_toEuclideanLin.energyNorm_sq,
      ← Matrix.toQuadraticForm'_ofLp]
    simpa only [u, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply'] using he
  have hcoef : (∑ j, c j ^ 2) ≤ K * a := brickCoarseOrthogonal_coeff_sq_bound m hh v hv
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hscale : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  change ‖u‖ ≤ poissonBrickQ1ApproximationConstant / Real.sqrt h * energyNorm A u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hscale.le)
    (energyNorm_nonneg _ _))).1
  calc
    _ = D * ∑ j, c j ^ 2 := hnorm
    _ ≤ D * (K * a) := mul_le_mul_of_nonneg_left hcoef hD
    _ = _ := by
      rw [mul_pow, div_pow, Real.sq_sqrt (show 0 ≤ (1 + 8 * 8 * 72 ^ 2) * (9 / 2 : ℝ) from hK),
        Real.sq_sqrt hh.le, henergy]
      field_simp [hh.ne']
      dsimp only [K]
      ring

section

local notation "L" => Matrix.toEuclideanLin

/-- Controlling the Euclidean norm by the stiffness energy on the
fine-energy orthogonal complement gives the coarse inverse-defect bound. -/
theorem poissonInverseDefect_bound_of_coarse_orthogonality {F C : Type*}
    [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]
    (A : Matrix F F ℝ) (P : Matrix F C ℝ) (hA : A.PosDef)
    (hAc : (poissonCoarseMatrix A P).PosDef) {c : ℝ} (hc : 0 ≤ c)
    (horth : ∀ v : F → ℝ, Pᵀ *ᵥ (A *ᵥ v) = 0 →
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ F)‖ ≤ c * energyNorm (L A) (WithLp.toLp 2 v))
    (y : EuclideanSpace ℝ F) :
    energyNorm (L A) (L (A⁻¹ - poissonCoarseResponse A P) y) ≤ c * ‖y‖ := by
  let Ac := poissonCoarseMatrix A P
  let x := A⁻¹ *ᵥ y.ofLp
  let w := Ac⁻¹ *ᵥ (Pᵀ *ᵥ y.ofLp)
  let z := x - P *ᵥ w
  let Z : EuclideanSpace ℝ F := WithLp.toLp 2 z
  have hAx : A *ᵥ x = y.ofLp := by
    dsimp only [x]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit),
      one_mulVec]
  have hAw : Ac *ᵥ w = Pᵀ *ᵥ y.ofLp := by
    dsimp only [w]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hAc.isUnit), one_mulVec]
  have hAz : A *ᵥ z = y.ofLp - A *ᵥ (P *ᵥ w) := by
    dsimp only [z]
    rw [Matrix.mulVec_sub, hAx]
  have hzorth : Pᵀ *ᵥ (A *ᵥ z) = 0 := by
    rw [hAz, Matrix.mulVec_sub, mulVec_mulVec, mulVec_mulVec]
    change Pᵀ *ᵥ y.ofLp - Ac *ᵥ w = 0
    rw [hAw, sub_self]
  have hAt : Aᵀ = A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hzP : z ⬝ᵥ (A *ᵥ (P *ᵥ w)) = 0 := by
    calc
      _ = (P *ᵥ w) ⬝ᵥ (A *ᵥ z) := by
        simpa only [hAt] using dotProduct_transpose_mulVec A z (P *ᵥ w)
      _ = w ⬝ᵥ (Pᵀ *ᵥ (A *ᵥ z)) := by
        rw [dotProduct_transpose_mulVec P w, dotProduct_comm]
      _ = 0 := by rw [hzorth, dotProduct_zero]
  have he : energyNorm (L A) Z ^ 2 = z ⬝ᵥ y.ofLp := by
    rw [hA.isSymmetricCoercive_toEuclideanLin.energyNorm_sq,
      ← Matrix.toQuadraticForm'_ofLp]
    simp only [Z, Matrix.toQuadraticForm',
      LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
    rw [hAz, dotProduct_sub, hzP, sub_zero]
  have hZ : L (A⁻¹ - poissonCoarseResponse A P) y = Z := by
    apply WithLp.ofLp_injective
    change (A⁻¹ - poissonCoarseResponse A P) *ᵥ y.ofLp = z
    dsimp only [z, x, w, poissonCoarseResponse, Ac]
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [hZ]
  by_cases hz : energyNorm (L A) Z = 0
  · rw [hz]
    exact mul_nonneg hc (norm_nonneg _)
  have hzp : 0 < energyNorm (L A) Z := lt_of_le_of_ne (energyNorm_nonneg _ _) (Ne.symm hz)
  have hdot : z ⬝ᵥ y.ofLp ≤ ‖Z‖ * ‖y‖ := by
    have h := real_inner_le_norm Z y
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
    exact h
  have h : energyNorm (L A) Z * energyNorm (L A) Z ≤
      (c * ‖y‖) * energyNorm (L A) Z := calc
    _ = z ⬝ᵥ y.ofLp := by rw [← pow_two, he]
    _ ≤ ‖Z‖ * ‖y‖ := hdot
    _ ≤ (c * energyNorm (L A) Z) * ‖y‖ :=
      mul_le_mul_of_nonneg_right (horth z hzorth) (norm_nonneg _)
    _ = _ := by ring
  exact le_of_mul_le_mul_right h hzp


end

/-- The cubic inverse-defect bound has the scale in (2.58), uniformly in
the grid size. -/
theorem poissonBrickQ1Approximation (m : ℕ) {h : ℝ} (hh : 0 < h)
    (y : EuclideanSpace ℝ (Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1))) :
    let A := poissonBrickQ1Stencil (2 * m + 1) h
    let P := poissonBrickQ1Prolong m
    energyNorm (Matrix.toEuclideanLin A)
      (Matrix.toEuclideanLin (A⁻¹ - poissonCoarseResponse A P) y) ≤
      (poissonBrickQ1ApproximationConstant / Real.sqrt h) * ‖y‖ := by
  intro A P
  have hA : A.PosDef := poissonBrickQ1Stencil_posDef _ hh
  have hAc : (poissonCoarseMatrix A P).PosDef := by
    change (poissonCoarseMatrix (poissonBrickQ1Stencil (2 * m + 1) h)
      (poissonBrickQ1Prolong m)).PosDef
    have heq := poissonBrickQ1CoarseMatrix m (2 * h)
    rw [show (2 * h) / 2 = h by ring] at heq
    rw [heq]
    exact poissonBrickQ1Stencil_posDef m (by positivity)
  exact poissonInverseDefect_bound_of_coarse_orthogonality A P hA hAc
    (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (fun v hv => poissonBrickQ1_coarseOrthogonal_norm m hh v hv) y

/-- Interior vertex triples in a dyadic cubic hierarchy. -/
abbrev poissonBrickLevel (m l : ℕ) :=
  let I := Fin (poissonSquareLevelSize m l)
  I × I × I

/-- The assembled cubic stiffness of a level of the unit-cube hierarchy. -/
def poissonBrickLevelMatrix (m l : ℕ) :
    Matrix (poissonBrickLevel m l) (poissonBrickLevel m l) ℝ :=
  poissonBrickQ1Stencil (poissonSquareLevelSize m l) (poissonSquareLevelWidth m l 1)

/-- Trilinear prolongation of each coarse cubic level to its next level. -/
def poissonBrickLevelProlong (m l : ℕ) :
    Matrix (poissonBrickLevel m (l + 1)) (poissonBrickLevel m l) ℝ :=
  poissonBrickQ1Prolong (poissonSquareLevelSize m l)

/-- Assembling the two successive cubic grids gives the exact Galerkin identity. -/
theorem poissonBrickLevel_galerkin (m l : ℕ) :
    poissonBrickLevelMatrix m l =
      poissonCoarseMatrix (poissonBrickLevelMatrix m (l + 1)) (poissonBrickLevelProlong m l) := by
  change poissonBrickQ1Stencil (poissonSquareLevelSize m l) (poissonSquareLevelWidth m l 1) =
    poissonCoarseMatrix (poissonBrickQ1Stencil (2 * poissonSquareLevelSize m l + 1)
      (poissonSquareLevelWidth m (l + 1) 1)) (poissonBrickQ1Prolong (poissonSquareLevelSize m l))
  rw [show poissonSquareLevelWidth m (l + 1) 1 = poissonSquareLevelWidth m l 1 / 2
    from poissonSquareLevelSize_meshWidth m l 1, poissonBrickQ1CoarseMatrix]

private theorem poissonBrickLevelWidth_pos (m l : ℕ) : 0 < poissonSquareLevelWidth m l 1 := by
  unfold poissonSquareLevelWidth
  positivity

private def poissonBrickLevelScale (m l : ℕ) : ℝ := Real.sqrt (poissonSquareLevelWidth m l 1)

private theorem poissonBrickLevelScale_pos (m l : ℕ) : 0 < poissonBrickLevelScale m l :=
  Real.sqrt_pos.2 (poissonBrickLevelWidth_pos m l)

/-- The scale of the coarse inverse-defect bound in the cubic hierarchy is
the square root of the fine cell width. -/
theorem poissonBrickLevel_approximation (m : ℕ) :
    poissonApproximationProperty (fun l => poissonBrickLevelMatrix m (l + 1))
      (poissonBrickLevelProlong m) (fun l => Real.sqrt (poissonSquareLevelWidth m (l + 1) 1))
      poissonBrickQ1ApproximationConstant := by
  intro l y
  exact poissonBrickQ1Approximation (poissonSquareLevelSize m l)
    (poissonBrickLevelWidth_pos m (l + 1)) y

private def poissonBrickLevelDamping (m l : ℕ) : ℝ := 8 * poissonSquareLevelWidth m l 1 / 3

private theorem poissonBrickLevelDamping_pos (m l : ℕ) : 0 < poissonBrickLevelDamping m l :=
  div_pos (mul_pos (by norm_num) (poissonBrickLevelWidth_pos m l)) (by norm_num)

private theorem poissonBrickLevelMatrix_posDef (m l : ℕ) : (poissonBrickLevelMatrix m l).PosDef :=
  poissonBrickQ1Stencil_posDef _ (poissonBrickLevelWidth_pos m l)

private def poissonBrickLevelSmoother (m l : ℕ) :
    Module.End ℝ (EuclideanSpace ℝ (poissonBrickLevel m l)) :=
  Matrix.toEuclideanLin ((poissonBrickLevelDamping m l)⁻¹ • 1)

private theorem poissonBrickLevelDamping_le (m l : ℕ) :
    poissonBrickLevelDamping m l ≤ (8 / 3 : ℝ) * (poissonBrickLevelScale m l) ^ 2 := by
  unfold poissonBrickLevelScale poissonBrickLevelDamping
  rw [Real.sq_sqrt (poissonBrickLevelWidth_pos m l).le]
  linarith

private theorem poissonBrickLevelJacobi_spectral_interval (m l : ℕ) (t : ℝ)
    (ht : Module.End.HasEigenvalue (Matrix.toEuclideanLin
      (1 - (poissonBrickLevelDamping m l)⁻¹ • poissonBrickLevelMatrix m l)) t) :
    t ∈ Set.Icc (-(1 / 2)) 1 :=
  poissonBrickQ1Jacobi_spectral_interval _ (poissonBrickLevelWidth_pos m l) t ht

/-- The assembled cubic V-cycle with paired Jacobi sweeps. -/
def poissonBrickQ1VCycle (m k l : ℕ) :
    Module.End ℝ (EuclideanSpace ℝ (poissonBrickLevel m l)) :=
  let A := poissonBrickLevelMatrix m
  let S := poissonBrickLevelSmoother m
  algorithm_2_7 (fun i => Matrix.toEuclideanLin (A i)) S S
    (fun i => poissonEuclideanTransfer (poissonBrickLevelProlong m i)) k k
    (Matrix.toEuclideanLin (A 0)⁻¹) l

/-- Theorem 2.15 on the assembled cubic $Q_1$ hierarchy. The contraction
factor is independent of the number of levels and the coarsest grid size. -/
theorem theorem_2_15_assembledBrickQ1 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m k, 0 < k → ∀ l,
      ∀ v : EuclideanSpace ℝ (poissonBrickLevel m l),
        let A := Matrix.toEuclideanLin (poissonBrickLevelMatrix m l)
        energyNorm A (residualError A (poissonBrickQ1VCycle m k l) v) ≤
          K / (K + (k : ℝ)) * energyNorm A v ∧ K / (K + (k : ℝ)) < 1 := by
  let C := poissonBrickQ1ApproximationConstant
  let K := (8 / 3 : ℝ) * poissonJacobiLossConstant (1 / 2) * C ^ 2
  have hK : 0 ≤ K := by
    dsimp [K, C, poissonJacobiLossConstant, poissonBrickQ1ApproximationConstant]
    positivity
  refine ⟨K, hK, fun m k hk l v => ?_⟩
  have h := theorem_2_15 (poissonBrickLevelMatrix m) (poissonBrickLevelProlong m)
    (poissonBrickLevelDamping m) (poissonBrickLevelScale m) (poissonBrickLevelMatrix_posDef m)
    (poissonBrickLevel_galerkin m) (poissonBrickLevelDamping_pos m) (poissonBrickLevelScale_pos m)
    (Θ := 8 / 3) (σ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (poissonBrickLevelDamping_le m) (poissonBrickLevelJacobi_spectral_interval m)
    (poissonBrickLevel_approximation m) k hk l v
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  exact ⟨h, (div_lt_one (add_pos_of_nonneg_of_pos hK hk')).2
    (lt_add_of_pos_right _ hk')⟩

/-- The cubic W-cycle with independently chosen pre- and postsweep counts. -/
def poissonBrickQ1WCycle (m k s l : ℕ) :
    Module.End ℝ (EuclideanSpace ℝ (poissonBrickLevel m l)) :=
  let A := poissonBrickLevelMatrix m
  let S := poissonBrickLevelSmoother m
  poissonWCycle (fun i => Matrix.toEuclideanLin (A i)) S S
    (fun i => poissonEuclideanTransfer (poissonBrickLevelProlong m i)) k s
    (Matrix.toEuclideanLin (A 0)⁻¹) l

/-- Theorem 2.14 on the assembled cubic $Q_1$ hierarchy. A single presweep
threshold covers every finer level and postsweep count. -/
theorem theorem_2_14_assembledBrickQ1 (m : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ s l : ℕ,
      ∀ x u b : EuclideanSpace ℝ (poissonBrickLevel m l),
        Matrix.toEuclideanLin (poissonBrickLevelMatrix m l) u = b →
        let A := Matrix.toEuclideanLin (poissonBrickLevelMatrix m l)
        let q := 5 / 3 * (poissonBrickQ1ApproximationConstant *
          Real.sqrt ((8 / 3) * poissonJacobiScalarBound (1 / 2) k))
        energyNorm A (u - residualCorrection A (poissonBrickQ1WCycle m k s l) b x) ≤
          q * energyNorm A (u - x) ∧ q ≤ 1 / 3 := by
  exact theorem_2_14_jacobi (poissonBrickLevelMatrix m) (poissonBrickLevelProlong m)
    (poissonBrickLevelDamping m) (poissonBrickLevelScale m) (poissonBrickLevelMatrix_posDef m)
    (poissonBrickLevel_galerkin m) (poissonBrickLevelDamping_pos m) (poissonBrickLevelScale_pos m)
    (Θ := 8 / 3) (σ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (Real.sqrt_nonneg _)
    (poissonBrickLevelDamping_le m) (poissonBrickLevelJacobi_spectral_interval m)
    (poissonBrickLevel_approximation m)

end
end ElmanSilvesterWathen.Chapter02
