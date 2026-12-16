/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section04.CorrectedEnvelope
import NumlibSurface.Texts.Ye.Chapter05.Section04.CorrectedNewton

/-!
# Ye, Section 5.4: Bounds on the Newton direction of the corrected Algorithm 5.2

Section 5.4 of [ye1997interior] bounds the scaled directions by $O(n\sqrt\mu)$ when
$\|(x, s)\|_1 \le 2x^Ts/(\theta\rho)$ and an affine reference point is bounded by $\rho$. This
module proves the bound $10n\sqrt\mu$, bounds the quadratic terms by $200n^2\mu$, and derives a
uniform step of order $1/n^2$ for the corrected envelope.

## Main definitions

* `Ye.IsBoundedInfeasibleAffineReference`: an affine reference point bounded by $\rho$.
* `Ye.correctedInfeasibleStepSize`: the uniform step.

## Main results

* §5.4, `Ye.correctedInfeasibleNewton_scaled_bound`: the bound on the scaled directions.
* Lemma 5.15, `Ye.correctedInfeasibleStep_admissible`: the uniform step is admissible for the
  corrected envelope.
-/

open Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

local notation "E" => (WithLp.toLp 2 : (n → ℝ) → EuclideanSpace ℝ n)

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
private theorem euclidean_le_sum_abs (v : n → ℝ) : ‖E v‖ ≤ ∑ j, |v j| := by
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [← dotProduct_self_eq_norm_sq, pow_two, Finset.sum_mul]
  unfold dotProduct
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← pow_two, ← sq_abs (v i), pow_two]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)) (abs_nonneg _)

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
private theorem symmetric_idempotent_mulVec_norm_le (K : Matrix n n ℝ)
    (hs : Kᵀ = K) (hi : K * K = K) (v : n → ℝ) :
    ‖E (K *ᵥ v)‖ ≤ ‖E v‖ := by
  let a := K *ᵥ v
  have ho : a ⬝ᵥ (v - a) = 0 := by
    rw [dotProduct_comm a]
    change (v - a) ⬝ᵥ (K *ᵥ v) = 0
    rw [← hs, dotProduct_transpose_mulVec, mulVec_sub]
    have he : K *ᵥ a = a := by
      unfold a
      rw [mulVec_mulVec, hi]
    rw [he, sub_self, dotProduct_zero]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← dotProduct_self_eq_norm_sq, ← dotProduct_self_eq_norm_sq]
  have hq : 0 ≤ (v - a) ⬝ᵥ (v - a) := by rw [dotProduct_self_eq_norm_sq]; positivity
  rw [dotProduct_sub] at ho
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v a] at hq
  linarith only [ho, hq]

private theorem infeasibleNewtonRowProjection_norm_le (B : Matrix m n ℝ)
    (hG : IsUnit (B * Bᵀ)) (v : n → ℝ) :
    let K := infeasibleNewtonRowProjection B
    ‖E (K *ᵥ v)‖ ≤ ‖E v‖ ∧ ‖E ((1 - K) *ᵥ v)‖ ≤ ‖E v‖ := by
  let G := B * Bᵀ
  let K := infeasibleNewtonRowProjection B
  have hG' : Gᵀ = G := by simp [G, transpose_mul]
  have hKt : Kᵀ = K := by
    unfold K infeasibleNewtonRowProjection
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, hG',
      Matrix.mul_assoc]
  have hKi : K * K = K := by
    change (Bᵀ * G⁻¹ * B) * (Bᵀ * G⁻¹ * B) = Bᵀ * G⁻¹ * B
    rw [← Matrix.mul_assoc (Bᵀ * G⁻¹ * B), ← Matrix.mul_assoc (Bᵀ * G⁻¹ * B),
      Matrix.mul_assoc (Bᵀ * G⁻¹) B Bᵀ]
    change (Bᵀ * G⁻¹ * G) * G⁻¹ * B = _
    rw [Matrix.mul_assoc Bᵀ, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hG), Matrix.mul_one]
  refine ⟨symmetric_idempotent_mulVec_norm_le K hKt hKi v, ?_⟩
  apply symmetric_idempotent_mulVec_norm_le
  · rw [transpose_sub, transpose_one, hKt]
  · rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hKi]
    abel

/-- The bounded affine reference used in (5.17). It need only solve the
affine equations. The bound on the norm of the Newton direction uses neither
optimality nor signs of the reference coordinates. -/
structure IsBoundedInfeasibleAffineReference (P : LinearProgram m n) (ρ : ℝ)
    (x : n → ℝ) (ys : (m → ℝ) × (n → ℝ)) : Prop where
  primal : P.A *ᵥ x = P.b
  dual : P.Aᵀ *ᵥ ys.1 + ys.2 = P.c
  primal_bound : ∀ j, |x j| ≤ ρ
  slack_bound : ∀ j, |ys.2 j| ≤ ρ

variable [Nonempty n]

omit [DecidableEq m] in
/-- **§5.4** of [ye1997interior]. The projected Newton formulas
bound both scaled directions by $10n\sqrt{\mu}$ under the weak radius guard. -/
theorem correctedInfeasibleNewton_scaled_bound
    {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A) {ρ : ℝ} (hρ : 0 < ρ)
    {q : InfeasibleInteriorState m n} (hq : IsCorrectedInfeasibleState P ρ q)
    (hg : q.theta * ρ * infeasibleInteriorOneNorm q ≤ 2 * q.gap)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (href : IsBoundedInfeasibleAffineReference P ρ x ys)
    {d : (n → ℝ) × ((m → ℝ) × (n → ℝ))}
    (hd : infeasibleInteriorNewtonSystem P q (1 / 2) d) :
    let N := (Fintype.card n : ℝ)
    let M := 10 * N * Real.sqrt (q.gap / N)
    ‖E (fun j ↦ d.1 j / infeasibleNewtonScale q j)‖ ≤ M ∧
      ‖E (infeasibleNewtonDiagonal q *ᵥ d.2.2)‖ ≤ M := by
  classical
  let N := (Fintype.card n : ℝ)
  let μ := q.gap / N
  let V (j : n) := Real.sqrt (q.x j * q.s j)
  let A := infeasibleNewtonScale q
  let D := infeasibleNewtonDiagonal q
  let B := P.A * D
  let K := infeasibleNewtonRowProjection B
  let r := infeasibleNewtonScaledResidual q (1 / 2)
  let rX (j : n) := (ρ - x j) / A j
  let rS := D *ᵥ (fun j ↦ ρ - ys.2 j)
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hμ : 0 < μ := div_pos hq.gap_pos hNp
  have hμN : μ * N = q.gap := div_mul_cancel₀ _ hNp.ne'
  have hroot : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hsq := Real.sq_sqrt hμ.le
  have hV (j : n) : 0 < V j := Real.sqrt_pos.mpr (mul_pos (hq.x_pos j) (hq.s_pos j))
  have hApos (j : n) : 0 < A j := Real.sqrt_pos.mpr (div_pos (hq.x_pos j) (hq.s_pos j))
  have hV₂ (j : n) : (V j) ^ 2 = q.x j * q.s j :=
    Real.sq_sqrt (mul_nonneg (hq.x_pos j).le (hq.s_pos j).le)
  have hVlow (j : n) : Real.sqrt μ / 2 ≤ V j := by
    apply le_of_sq_le_sq _ (hV j).le
    rw [hV₂]
    have he := hq.products j
    change (1 / 2 : ℝ) * μ ≤ _ at he
    nlinarith only [hsq, hμ.le, he]
  have habs (t : ℝ) (ht : |t| ≤ ρ) : |ρ - t| ≤ 2 * ρ := by
    calc
      |ρ - t| ≤ |ρ| + |t| := abs_sub _ _
      _ ≤ 2 * ρ := by rw [abs_of_pos hρ]; linarith only [ht]
  have hX : ‖E rX‖ ≤ (4 * ρ / Real.sqrt μ) * ∑ j, q.s j := by
    apply (euclidean_le_sum_abs rX).trans
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨_, hD'⟩ := infeasibleNewtonScale_mul_div q j (hq.x_pos j) (hq.s_pos j)
    have hn : |rX j| * V j = |ρ - x j| * q.s j := by
      change |(ρ - x j) / A j| * V j = _
      rw [abs_div, abs_of_pos (hApos j), div_mul_eq_mul_div, mul_div_assoc]
      exact congrArg (|ρ - x j| * ·) hD'
    have hle : |rX j| * (Real.sqrt μ / 2) ≤ 2 * ρ * q.s j := by
      calc
        _ ≤ |rX j| * V j := mul_le_mul_of_nonneg_left (hVlow j) (abs_nonneg _)
        _ = _ := hn
        _ ≤ _ := mul_le_mul_of_nonneg_right (habs _ (href.primal_bound j)) (hq.s_pos j).le
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hroot).mpr
    linarith only [hle]
  have hS : ‖E rS‖ ≤ (4 * ρ / Real.sqrt μ) * ∑ j, q.x j := by
    apply (euclidean_le_sum_abs rS).trans
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨hD', _⟩ := infeasibleNewtonScale_mul_div q j (hq.x_pos j) (hq.s_pos j)
    have hn : |rS j| * V j = |ρ - ys.2 j| * q.x j := by
      change |(diagonal A *ᵥ (fun i ↦ ρ - ys.2 i)) j| * V j = _
      rw [mulVec_diagonal, abs_mul, abs_of_pos (hApos j), mul_comm (A j), mul_assoc,
        mul_comm (A j), hD']
    have hle : |rS j| * (Real.sqrt μ / 2) ≤ 2 * ρ * q.x j := by
      calc
        _ ≤ |rS j| * V j := mul_le_mul_of_nonneg_left (hVlow j) (abs_nonneg _)
        _ = _ := hn
        _ ≤ _ := mul_le_mul_of_nonneg_right (habs _ (href.slack_bound j)) (hq.x_pos j).le
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hroot).mpr
    linarith only [hle]
  have hXS : q.theta * (‖E rX‖ + ‖E rS‖) ≤ 8 * N * Real.sqrt μ := by
    have hs : (∑ j, q.s j) + (∑ j, q.x j) = infeasibleInteriorOneNorm q := by
      rw [add_comm]
      simp [infeasibleInteriorOneNorm, abs_of_pos (hq.x_pos _), abs_of_pos (hq.s_pos _)]
    have he := mul_le_mul_of_nonneg_left (add_le_add hX hS) hq.theta_pos.le
    rw [← mul_add, hs] at he
    apply he.trans
    have he' := mul_le_mul_of_nonneg_left hg (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hroot.le)
    calc
      _ = 4 / Real.sqrt μ * (q.theta * ρ * infeasibleInteriorOneNorm q) := by ring
      _ ≤ _ := he'
      _ = _ := by
        rw [← hμN]
        field_simp [hroot.ne']
        rw [hsq]
        ring
  let w (j : n) := ((1 / 2 : ℝ) * μ) / V j
  have hw : ‖E w‖ ≤ N * Real.sqrt μ := by
    apply (euclidean_le_sum_abs w).trans
    conv_rhs => rw [show N * Real.sqrt μ = ∑ _j : n, Real.sqrt μ by
      simp [N, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hw₀ : 0 ≤ w j := div_nonneg (mul_nonneg (by norm_num) hμ.le) (hV j).le
    rw [abs_of_nonneg hw₀]
    apply (div_le_iff₀ (hV j)).mpr
    have he := mul_le_mul_of_nonneg_left (hVlow j) hroot.le
    nlinarith only [he, hsq]
  have hVV : ‖E V‖ ≤ N * Real.sqrt μ := by
    apply le_of_sq_le_sq _ (mul_nonneg hNp.le hroot.le)
    rw [← dotProduct_self_eq_norm_sq]
    have he : V ⬝ᵥ V = q.gap := by
      unfold dotProduct InfeasibleInteriorState.gap
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← pow_two, hV₂]
    rw [he, mul_pow, hsq, ← hμN, pow_two]
    nlinarith only [mul_le_mul_of_nonneg_left hN (mul_nonneg hμ.le hNp.le)]
  have hrw : r = V - w := by
    ext j
    change (q.x j * q.s j - (1 / 2 : ℝ) * μ) / V j = V j - w j
    rw [sub_div, ← hV₂, pow_two, mul_div_cancel_right₀ _ (hV j).ne']
  have hr : ‖E r‖ ≤ 2 * N * Real.sqrt μ := by
    rw [hrw, WithLp.toLp_sub]
    linarith only [norm_sub_le (E V) (E w), hVV, hw]
  have hG := infeasibleNewtonScaledGram_isUnit P hA q hq.x_pos hq.s_pos
  obtain ⟨hx, _, hs⟩ := lemma_5_16 P q (infeasibleInteriorStart ρ)
    hq.x_pos hq.s_pos href.primal href.dual hq.primal_ray hq.dual_ray hd hG
  change (fun j ↦ d.1 j / A j) =
    -(q.theta • (K *ᵥ rX)) + q.theta • ((1 - K) *ᵥ rS) - (1 - K) *ᵥ r at hx
  change D *ᵥ d.2.2 =
    q.theta • (K *ᵥ rX) - q.theta • ((1 - K) *ᵥ rS) - K *ᵥ r at hs
  have hPX := (infeasibleNewtonRowProjection_norm_le B hG rX).1
  have hPS := (infeasibleNewtonRowProjection_norm_le B hG rS).2
  obtain ⟨hPr, hCr⟩ := infeasibleNewtonRowProjection_norm_le B hG r
  have hpart : ‖E (q.theta • (K *ᵥ rX))‖ + ‖E (q.theta • ((1 - K) *ᵥ rS))‖ ≤
      8 * N * Real.sqrt μ := by
    rw [WithLp.toLp_smul, WithLp.toLp_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg hq.theta_pos.le, ← mul_add]
    exact (mul_le_mul_of_nonneg_left (add_le_add hPX hPS) hq.theta_pos.le).trans hXS
  constructor
  · rw [hx, WithLp.toLp_sub, WithLp.toLp_add, WithLp.toLp_neg]
    have h := norm_sub_le (-E (q.theta • (K *ᵥ rX)) + E (q.theta • ((1 - K) *ᵥ rS)))
      (E ((1 - K) *ᵥ r))
    have he := norm_add_le (-E (q.theta • (K *ᵥ rX))) (E (q.theta • ((1 - K) *ᵥ rS)))
    rw [norm_neg] at he
    change _ ≤ 10 * N * Real.sqrt μ
    linarith only [h, he, hpart, hCr, hr]
  · rw [hs, WithLp.toLp_sub, WithLp.toLp_sub]
    have h := norm_sub_le (E (q.theta • (K *ᵥ rX)) - E (q.theta • ((1 - K) *ᵥ rS)))
      (E (K *ᵥ r))
    have he := norm_sub_le (E (q.theta • (K *ᵥ rX))) (E (q.theta • ((1 - K) *ᵥ rS)))
    change _ ≤ 10 * N * Real.sqrt μ
    linarith only [h, he, hpart, hPr, hr]


omit [DecidableEq m] [DecidableEq n] in
/-- Quadratic terms in the gap and the neighborhood test are uniformly
bounded by $200n^2\mu$, irrespective of their signs. -/
theorem correctedInfeasibleNewton_cross_bound
    {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A) {ρ : ℝ} (hρ : 0 < ρ)
    {q : InfeasibleInteriorState m n} (hq : IsCorrectedInfeasibleState P ρ q)
    (hg : q.theta * ρ * infeasibleInteriorOneNorm q ≤ 2 * q.gap)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (href : IsBoundedInfeasibleAffineReference P ρ x ys)
    {d : (n → ℝ) × ((m → ℝ) × (n → ℝ))}
    (hd : infeasibleInteriorNewtonSystem P q (1 / 2) d) :
    let N := (Fintype.card n : ℝ)
    let C := 200 * N ^ 2 * (q.gap / N)
    (∀ j, |d.1 j * d.2.2 j - (1 / 2 : ℝ) * (d.1 ⬝ᵥ d.2.2) / N| ≤ C) ∧
      |d.1 ⬝ᵥ d.2.2| ≤ C := by
  classical
  let N := (Fintype.card n : ℝ)
  let μ := q.gap / N
  let X (j : n) := d.1 j / infeasibleNewtonScale q j
  let S := infeasibleNewtonDiagonal q *ᵥ d.2.2
  let M := 10 * N * Real.sqrt μ
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hNp := zero_lt_one.trans_le hN
  have hμ := div_pos hq.gap_pos hNp
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (by norm_num) hNp.le) (Real.sqrt_nonneg _)
  obtain ⟨hX, hS⟩ := correctedInfeasibleNewton_scaled_bound hA hρ hq hg href hd
  change ‖E X‖ ≤ M at hX
  change ‖E S‖ ≤ M at hS
  have hp (j : n) : X j * S j = d.1 j * d.2.2 j := by
    unfold S infeasibleNewtonDiagonal
    rw [mulVec_diagonal]
    change d.1 j / infeasibleNewtonScale q j * (infeasibleNewtonScale q j * d.2.2 j) = _
    have ha : 0 < infeasibleNewtonScale q j := Real.sqrt_pos.mpr (div_pos (hq.x_pos j) (hq.s_pos j))
    rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']
  have heq : X ⬝ᵥ S = d.1 ⬝ᵥ d.2.2 := Finset.sum_congr rfl fun j _ ↦ hp j
  have hM₂ : M * M = 100 * N ^ 2 * μ := by
    calc
      M * M = 100 * N ^ 2 * Real.sqrt μ ^ 2 := by dsimp [M]; ring
      _ = _ := by rw [Real.sq_sqrt hμ.le]
  have hdot : |d.1 ⬝ᵥ d.2.2| ≤ 100 * N ^ 2 * μ := by
    rw [← heq, ← hM₂]
    have h := abs_real_inner_le_norm (E X) (E S)
    simp only [EuclideanSpace.inner_toLp_toLp, star_trivial] at h
    rw [dotProduct_comm S X] at h
    exact h.trans (mul_le_mul hX hS (norm_nonneg _) hM)
  have hcoord (j : n) : |d.1 j * d.2.2 j| ≤ 100 * N ^ 2 * μ := by
    rw [← hp, abs_mul, ← hM₂]
    have hx : |X j| ≤ ‖E X‖ := PiLp.norm_apply_le (E X) j
    have hs : |S j| ≤ ‖E S‖ := PiLp.norm_apply_le (E S) j
    exact mul_le_mul (hx.trans hX) (hs.trans hS) (abs_nonneg _) hM
  have hfactor : (1 / 2 : ℝ) / N ≤ 1 := (div_le_iff₀ hNp).mpr (by linarith only [hN])
  have hscaled : |(1 / 2 : ℝ) * (d.1 ⬝ᵥ d.2.2) / N| ≤ 100 * N ^ 2 * μ := by
    rw [mul_comm (1 / 2 : ℝ), mul_div_assoc, abs_mul,
      abs_of_nonneg (div_nonneg (by norm_num) hNp.le)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hfactor).trans hdot
  refine ⟨fun j ↦ ?_, hdot.trans ?_⟩
  · have h := (abs_sub _ _).trans (add_le_add (hcoord j) hscaled)
    change _ ≤ 200 * N ^ 2 * μ
    linarith only [h]
  · change 100 * N ^ 2 * μ ≤ 200 * N ^ 2 * μ
    linarith only [mul_nonneg (sq_nonneg N) hμ.le]

omit [Fintype m] [DecidableEq m] [DecidableEq n] [Nonempty n] in
/-- The uniform half-centered step size used by the corrected run. -/
noncomputable def correctedInfeasibleStepSize (n : Type*) [Fintype n] : ℝ :=
  1 / (800 * (Fintype.card n : ℝ) ^ 2)

omit [DecidableEq n] in
/-- The fixed step is positive and strictly below one. -/
theorem correctedInfeasibleStepSize_mem_Ioo :
    correctedInfeasibleStepSize n ∈ Set.Ioo (0 : ℝ) 1 := by
  have hN : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  have hsq : (1 : ℝ) ≤ (Fintype.card n : ℝ) ^ 2 := by
    nlinarith only [hN, sq_nonneg ((Fintype.card n : ℝ) - 1)]
  have hD : 0 < 800 * (Fintype.card n : ℝ) ^ 2 := by linarith only [hsq]
  exact ⟨div_pos one_pos hD, (div_lt_iff₀ hD).mpr (by linarith only [hsq])⟩

/-- **Lemma 5.15** of [ye1997interior], a uniform step for the corrected
envelope under the radius guard and a bounded affine reference. -/
theorem correctedInfeasibleStep_admissible
    {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A) {ρ : ℝ} (hρ : 0 < ρ)
    {q : InfeasibleInteriorState m n} (hq : IsCorrectedInfeasibleState P ρ q)
    (hg : q.theta * ρ * infeasibleInteriorOneNorm q ≤ 2 * q.gap)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (href : IsBoundedInfeasibleAffineReference P ρ x ys) :
    ∀ t ∈ Set.Icc 0 (correctedInfeasibleStepSize n),
      let q' := infeasibleInteriorTrial q (infeasibleNewtonDirection P q (1 / 2)) t
      IsCorrectedInfeasibleState P ρ q' ∧
        (1 - t) * q.gap ≤ q'.gap ∧ q'.gap ≤ (1 - t / 4) * q.gap := by
  let N := (Fintype.card n : ℝ)
  let μ := q.gap / N
  let C := 200 * N ^ 2 * μ
  have hNp : 0 < N := by dsimp [N]; positivity
  have hμ := div_pos hq.gap_pos hNp
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hμ.le
  have hα := correctedInfeasibleStepSize_mem_Ioo (n := n)
  have hd := infeasibleNewtonDirection_system P hA q hq.x_pos hq.s_pos (1 / 2)
  obtain ⟨hloc, hcross⟩ := correctedInfeasibleNewton_cross_bound hA hρ hq hg href hd
  have he : correctedInfeasibleStepSize n * C = μ / 4 := by
    change 1 / (800 * N ^ 2) * (200 * N ^ 2 * μ) = μ / 4
    field_simp [hNp.ne']
    ring
  exact correctedInfeasibleTrial_admissible hq hd hC hloc hcross hα.1.le hα.2 he.le

end Ye
