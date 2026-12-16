/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.PosDef
import Numlib.Analysis.Normed.Lp.PiLp
import Numlib.Analysis.SpecialFunctions.Log.RemainderComparison
import Numlib.LinearAlgebra.Matrix.NonsingularInverse
import NumlibSurface.Texts.Ye.Chapter02.Section02

/-!
# Ye, Section 2.2: Appending inequalities through the analytic center

The local ellipsoid gives a support radius for each added normal. The
normalized original slacks sum to the number of original inequalities.
A logarithm remainder bound at their Euclidean deviation controls the
potential after adjoining any finite family of cuts. This is §2.2.3 of
[ye1997interior].

## Implementation notes

* The radius $r(\Omega)_1$ of §2.2.3 is `Ye.cutRadius`, defined by the printed inverse-Gram
  formula. It is also the maximum of the linear functional over the local unit ellipsoid.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private noncomputable def scaledTranspose [DecidableEq n]
    (A : Matrix m n ℝ) (s : n → ℝ) : Matrix n m ℝ :=
  diagonal (fun j ↦ (s j)⁻¹) * Aᵀ

private theorem scaledTranspose_mulVec [DecidableEq n]
    (A : Matrix m n ℝ) (s : n → ℝ) (x : m → ℝ) (j : n) :
    (scaledTranspose A s *ᵥ x) j = (Aᵀ *ᵥ x) j / s j := by
  simp [scaledTranspose, ← mulVec_mulVec, mulVec_diagonal, div_eq_mul_inv, mul_comm]

/-- **Section 2.2.3** of [ye1997interior]. The cut radius of normal $a$ is
$\sqrt{a^T(A\operatorname{diag}(s^{-2})A^T)^{-1}a}$. -/
noncomputable def cutRadius [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (s : n → ℝ) (a : m → ℝ) : ℝ :=
  Real.sqrt (a ⬝ᵥ ((A * diagonal (fun j ↦ (s j)⁻¹ ^ 2) * Aᵀ)⁻¹ *ᵥ a))

omit [Fintype m] in
private theorem scaledTranspose_gram [DecidableEq n] (A : Matrix m n ℝ) (s : n → ℝ) :
    (scaledTranspose A s)ᵀ * scaledTranspose A s =
      A * diagonal (fun j ↦ (s j)⁻¹ ^ 2) * Aᵀ := by
  let D := diagonal (fun j ↦ (s j)⁻¹)
  have hd : D * D = diagonal (fun j ↦ (s j)⁻¹ ^ 2) := by
    simp [D, diagonal_mul_diagonal, pow_two]
  change (D * Aᵀ)ᵀ * (D * Aᵀ) = _
  rw [transpose_mul, transpose_transpose, show Dᵀ = D by simp [D],
    ← Matrix.mul_assoc, Matrix.mul_assoc A D D, hd]

private theorem scaledTranspose_gram_posDef [DecidableEq n]
    {A : Matrix m n ℝ} (hA : Function.Injective Aᵀ.mulVec)
    {s : n → ℝ} (hs : ∀ j, s j ≠ 0) :
    ((scaledTranspose A s)ᵀ * scaledTranspose A s).PosDef := by
  have hinj : Function.Injective (scaledTranspose A s).mulVec := by
    intro x y hxy
    apply hA
    funext j
    have h := congrFun hxy j
    rw [scaledTranspose_mulVec, scaledTranspose_mulVec] at h
    exact (div_left_inj₀ (hs j)).mp h
  have h := Matrix.PosDef.conjTranspose_mul_self (scaledTranspose A s) hinj
  simpa only [conjTranspose_eq_transpose_of_trivial] using h

private theorem cutRadius_witness [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : Function.Injective Aᵀ.mulVec) {s : n → ℝ} (hs : ∀ j, s j ≠ 0)
    (a : m → ℝ) :
    ∃ u : m → ℝ, let B := scaledTranspose A s
      cutRadius A s a = ‖(WithLp.toLp 2 (B *ᵥ u) : EuclideanSpace ℝ n)‖ ∧
        ∀ d : m → ℝ, a ⬝ᵥ d = (B *ᵥ u) ⬝ᵥ (B *ᵥ d) := by
  let B := scaledTranspose A s
  let G := Bᵀ * B
  let u := G⁻¹ *ᵥ a
  have hGu : G *ᵥ u = a := mulVec_nonsing_inv_mulVec (scaledTranspose_gram_posDef hA hs).isUnit a
  have hinner (d : m → ℝ) : a ⬝ᵥ d = (B *ᵥ u) ⬝ᵥ (B *ᵥ d) := by
    rw [← hGu, dotProduct_comm (G *ᵥ u), show G = Bᵀ * B from rfl, ← mulVec_mulVec,
      dotProduct_transpose_mulVec B d (B *ᵥ u)]
  refine ⟨u, ?_, hinner⟩
  rw [cutRadius, ← scaledTranspose_gram, hinner u, dotProduct_self_eq_norm_sq,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- The cut radius bounds the absolute functional value by that radius times the
Euclidean norm of the scaled displacement. -/
theorem abs_dotProduct_le_cutRadius_mul [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : Function.Injective Aᵀ.mulVec) {s : n → ℝ} (hs : ∀ j, s j ≠ 0)
    (a d : m → ℝ) :
    |a ⬝ᵥ d| ≤ cutRadius A s a *
      ‖(WithLp.toLp 2 (fun j ↦ (Aᵀ *ᵥ d) j / s j) : EuclideanSpace ℝ n)‖ := by
  obtain ⟨u, hr, hinner⟩ := cutRadius_witness hA hs a
  dsimp only at hr hinner
  rw [hinner d, hr, show (fun j ↦ (Aᵀ *ᵥ d) j / s j) = scaledTranspose A s *ᵥ d from
    funext (fun j ↦ (scaledTranspose_mulVec A s d j).symm)]
  have h := abs_real_inner_le_norm (WithLp.toLp 2 (scaledTranspose A s *ᵥ u) : EuclideanSpace ℝ n)
    (WithLp.toLp 2 (scaledTranspose A s *ᵥ d))
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp] at h
  rw [dotProduct_comm] at h
  exact h

/-- A nonzero cut normal has strictly positive radius. -/
theorem cutRadius_pos [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : Function.Injective Aᵀ.mulVec) {s : n → ℝ} (hs : ∀ j, s j ≠ 0)
    {a : m → ℝ} (ha : a ≠ 0) : 0 < cutRadius A s a := by
  rw [cutRadius, ← scaledTranspose_gram]
  apply Real.sqrt_pos.mpr
  simpa only [star_trivial] using (scaledTranspose_gram_posDef hA hs).inv.dotProduct_mulVec_pos ha

/-- The cut radius is the maximum of the linear objective on the scaled unit
ellipsoid of displacements. An ellipsoid centered at $y$ uses displacement
$x-y$ in both the norm and the objective. -/
theorem cutRadius_isGreatest [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : Function.Injective Aᵀ.mulVec) {s : n → ℝ} (hs : ∀ j, s j ≠ 0)
    (a : m → ℝ) :
    IsGreatest ((fun d : m → ℝ ↦ a ⬝ᵥ d) ''
      {d | ‖(WithLp.toLp 2 (fun j ↦ (Aᵀ *ᵥ d) j / s j) : EuclideanSpace ℝ n)‖ ≤ 1})
      (cutRadius A s a) := by
  have hr : 0 ≤ cutRadius A s a := Real.sqrt_nonneg _
  constructor
  · by_cases ha : a = 0
    · subst a
      refine ⟨0, ?_, ?_⟩
      · change ‖(WithLp.toLp 2 (fun j ↦ (Aᵀ *ᵥ (0 : m → ℝ)) j / s j) :
          EuclideanSpace ℝ n)‖ ≤ 1
        rw [mulVec_zero]
        simp only [Pi.zero_apply, zero_div]
        change ‖(WithLp.toLp 2 (0 : n → ℝ) : EuclideanSpace ℝ n)‖ ≤ 1
        simp
      · simp [cutRadius]
    · obtain ⟨u, hrn, hinner⟩ := cutRadius_witness hA hs a
      dsimp only at hrn hinner
      let r := cutRadius A s a
      have hr₀ : 0 < r := cutRadius_pos hA hs ha
      let d := r⁻¹ • u
      refine ⟨d, ?_, ?_⟩
      · change ‖(WithLp.toLp 2 (fun j ↦ (Aᵀ *ᵥ d) j / s j) : EuclideanSpace ℝ n)‖ ≤ 1
        rw [show (fun j ↦ (Aᵀ *ᵥ d) j / s j) = scaledTranspose A s *ᵥ d from
          funext (fun j ↦ (scaledTranspose_mulVec A s d j).symm)]
        rw [show d = r⁻¹ • u from rfl, mulVec_smul, WithLp.toLp_smul, norm_smul,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₀), ← hrn, inv_mul_cancel₀ hr₀.ne']
      · change a ⬝ᵥ (r⁻¹ • u) = r
        rw [dotProduct_smul, smul_eq_mul, hinner u, dotProduct_self_eq_norm_sq, ← hrn]
        field_simp [show cutRadius A s a ≠ 0 from hr₀.ne']
        ring
  · rintro _ ⟨d, hd, rfl⟩
    have h := abs_dotProduct_le_cutRadius_mul hA hs a d
    have hd' : ‖(WithLp.toLp 2 (fun j ↦ (Aᵀ *ᵥ d) j / s j) : EuclideanSpace ℝ n)‖ ≤ 1 :=
      hd
    have hr' := mul_le_mul_of_nonneg_left hd' hr
    rw [mul_one] at hr'
    exact (le_abs_self _).trans (h.trans hr')

/-- The right-hand side obtained by adjoining cuts through $y$ with normals
given by the columns of $C$. -/
def centralCutRightHandSide {k : Type*} (c : n → ℝ) (C : Matrix m k ℝ)
    (y : m → ℝ) : n ⊕ k → ℝ :=
  Sum.elim c (Cᵀ *ᵥ y)

omit [Fintype n] in
/-- Each original inequality retains its slack when central cuts are appended. -/
@[simp] theorem polytopeSlack_centralCut_inl {k : Type*} (A : Matrix m n ℝ)
    (c : n → ℝ) (C : Matrix m k ℝ) (y z : m → ℝ) (i : n) :
    polytopeSlack (Matrix.fromCols A C) (centralCutRightHandSide c C y) z (.inl i) =
      polytopeSlack A c z i := rfl

omit [Fintype n] in
/-- Each new slack is the displacement from the cut center along its normal. -/
@[simp] theorem polytopeSlack_centralCut_inr {k : Type*} (A : Matrix m n ℝ)
    (c : n → ℝ) (C : Matrix m k ℝ) (y z : m → ℝ) (i : k) :
    polytopeSlack (Matrix.fromCols A C) (centralCutRightHandSide c C y) z (.inr i) =
      C.col i ⬝ᵥ (y - z) := by
  change (Cᵀ *ᵥ y) i - (Cᵀ *ᵥ z) i = _
  rw [← Pi.sub_apply, ← mulVec_sub]
  rfl

private theorem centralCut_log_bound (k : ℕ) {r : ℝ} (hr : 0 < r) :
    (k : ℝ) * Real.log r + Real.log (1 + r) - r ≤
      (k + 1 : ℝ) * Real.log (k + 1) - (k + k / (k + 1)) := by
  let d := (k : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hlog (x : ℝ) (hx : 0 < x) :
      Real.log x ≤ Real.log d + (x / d - 1) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx hd)
    rw [Real.log_div hx.ne' hd.ne'] at h
    linarith only [h]
  calc
    _ ≤ (k : ℝ) * (Real.log d + (r / d - 1)) +
        (Real.log d + ((1 + r) / d - 1)) - r :=
      sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_left (hlog r hr) (Nat.cast_nonneg k))
        (hlog (1 + r) (by positivity))) _
    _ = _ := by
      dsimp [d]
      field_simp
      ring

/-- The relative change in slack is the scaled transpose applied to the displacement. -/
theorem slackRatio_sub_one {A : Matrix m n ℝ} {c : n → ℝ} {y z : m → ℝ}
    (hy : IsDualAnalyticCenter A c y) (i : n) :
    polytopeSlack A c z i / polytopeSlack A c y i - 1 =
      (Aᵀ *ᵥ (y - z)) i / polytopeSlack A c y i := by
  have hden : c i - (Aᵀ *ᵥ y) i ≠ 0 := (hy.positive_slack i).ne'
  simp only [polytopeSlack, Pi.sub_apply, mulVec_sub]
  field_simp
  ring

/-- Relative slack changes from an analytic center sum to zero. -/
theorem normalizedSlacks_sum_sub_eq_zero {A : Matrix m n ℝ}
    {c : n → ℝ} {y z : m → ℝ} (hy : IsDualAnalyticCenter A c y) :
    ∑ i, (polytopeSlack A c z i / polytopeSlack A c y i - 1) = 0 := by
  let s := polytopeSlack A c y
  let x := fun i ↦ (s i)⁻¹
  have hstat : A *ᵥ x = 0 :=
    (isDualAnalyticCenter_iff_mulVec_inv_eq_zero hy.positive_slack).mp hy
  rw [Finset.sum_congr rfl (fun i _ ↦ slackRatio_sub_one (z := z) hy i)]
  simp only [div_eq_mul_inv]
  change (Aᵀ *ᵥ (y - z)) ⬝ᵥ x = _
  rw [dotProduct_comm, dotProduct_transpose_mulVec, hstat, dotProduct_zero]

/-- **Corollary 2.11** of [ye1997interior]. The sum of the log radii and the
stated constant bound the increase in the potential after adjoining several
central cuts. The estimate applies to every strictly feasible point of the
augmented system, so it applies at its analytic center when one exists. -/
theorem corollary_2_11 [DecidableEq m] [DecidableEq n] {k : Type*} [Fintype k]
    {A : Matrix m n ℝ} (hA : Function.Injective Aᵀ.mulVec) {c : n → ℝ}
    {y z : m → ℝ} (hy : IsDualAnalyticCenter A c y) (C : Matrix m k ℝ)
    (hz : z ∈ strictAnalyticPolytope (Matrix.fromCols A C) (centralCutRightHandSide c C y)) :
    dualAnalyticPotential
        (polytopeSlack (Matrix.fromCols A C) (centralCutRightHandSide c C y) z) ≤
      dualAnalyticPotential (polytopeSlack A c y) +
        (∑ i, Real.log (cutRadius A (polytopeSlack A c y) (C.col i))) +
        (Fintype.card k + 1 : ℝ) * Real.log (Fintype.card k + 1) -
        (Fintype.card k + Fintype.card k / (Fintype.card k + 1) : ℝ) := by
  let s := polytopeSlack A c y
  let t := polytopeSlack A c z
  let g : k → ℝ := fun i ↦ C.col i ⬝ᵥ (y - z)
  have hsplit :
      dualAnalyticPotential
        (polytopeSlack (Matrix.fromCols A C) (centralCutRightHandSide c C y) z) =
        (∑ i, Real.log (t i)) + ∑ i, Real.log (g i) := by
    rw [dualAnalyticPotential, Fintype.sum_sum_type]
    simp only [polytopeSlack_centralCut_inl, polytopeSlack_centralCut_inr, t, g]
  have hsp : ∀ i, 0 < s i := hy.positive_slack
  have htp (i : n) : 0 < t i := by
    simpa only [t, polytopeSlack_centralCut_inl] using
      (mem_strictAnalyticPolytope.mp hz) (.inl i)
  have hgp (i : k) : 0 < g i := by
    simpa only [g, polytopeSlack_centralCut_inr] using
      (mem_strictAnalyticPolytope.mp hz) (.inr i)
  by_cases hk : IsEmpty k
  · have : IsEmpty k := hk
    simpa [hsplit, dualAnalyticPotential, t, s] using hy.potential_le htp
  have hα (i : n) : t i / s i - 1 = (Aᵀ *ᵥ (y - z)) i / s i := slackRatio_sub_one hy i
  let r := ‖(WithLp.toLp 2 (fun i ↦ t i / s i - 1) : EuclideanSpace ℝ n)‖
  have hcut (i : k) : g i ≤ cutRadius A s (C.col i) * r := by
    have h := abs_dotProduct_le_cutRadius_mul hA (fun i ↦ (hsp i).ne') (C.col i) (y - z)
    have heq : (fun i ↦ t i / s i - 1) = fun i ↦ (Aᵀ *ᵥ (y - z)) i / s i := funext hα
    rw [← heq] at h
    exact (le_abs_self _).trans h
  have hr : 0 < r := by
    have : Nonempty k := not_isEmpty_iff.mp hk
    let i : k := Classical.choice inferInstance
    exact pos_of_mul_pos_right ((hgp i).trans_le (hcut i)) (Real.sqrt_nonneg _)
  have hlogs : (∑ i, Real.log (g i)) ≤
      (∑ i, Real.log (cutRadius A s (C.col i))) + (Fintype.card k : ℝ) * Real.log r := by
    have hc : (∑ _ : k, Real.log r) = (Fintype.card k : ℝ) * Real.log r := by
      simp [nsmul_eq_mul]
    rw [← hc, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hi := Real.log_le_log (hgp i) (hcut i)
    have hradius := pos_of_mul_pos_left ((hgp i).trans_le (hcut i)) hr.le
    rwa [Real.log_mul hradius.ne' hr.ne'] at hi
  have hold : (∑ i, Real.log (t i)) - ∑ i, Real.log (s i) ≤ Real.log (1 + r) - r := by
    have h := Real.sum_log_le_log_one_add_norm_sub_norm (fun i ↦ t i / s i)
      (fun i ↦ div_pos (htp i) (hsp i)) (normalizedSlacks_sum_sub_eq_zero (z := z) hy)
    rw [← Finset.sum_sub_distrib]
    simpa only [Real.log_div (htp _).ne' (hsp _).ne'] using h
  rw [hsplit, dualAnalyticPotential]
  linarith only [centralCut_log_bound (Fintype.card k) hr, hlogs, hold]

/-- **Theorem 2.10** of [ye1997interior]. For a single central cut, the potential
increase is bounded by the log radius plus $2\log 2 - 3/2$. -/
theorem theorem_2_10 [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : Function.Injective Aᵀ.mulVec) {c : n → ℝ}
    {y z : m → ℝ} (hy : IsDualAnalyticCenter A c y) (a : m → ℝ)
    (hz : z ∈ strictAnalyticPolytope (Matrix.fromCols A (Matrix.replicateCol Unit a))
      (centralCutRightHandSide c (Matrix.replicateCol Unit a) y)) :
    dualAnalyticPotential (polytopeSlack (Matrix.fromCols A (Matrix.replicateCol Unit a))
        (centralCutRightHandSide c (Matrix.replicateCol Unit a) y) z) ≤
      dualAnalyticPotential (polytopeSlack A c y) +
        Real.log (cutRadius A (polytopeSlack A c y) a) + 2 * Real.log 2 - 3 / 2 := by
  have h := corollary_2_11 hA hy (Matrix.replicateCol Unit a) hz
  have hcol : (Matrix.replicateCol Unit a).col default = a := rfl
  rw [Fintype.sum_unique, hcol, Fintype.card_unit] at h
  norm_num at h ⊢
  exact h

/-- A central cut with radius at most one strictly decreases the analytic
potential at every strictly feasible point of the augmented system. -/
theorem analyticPotential_lt_of_centralCut_radius_le_one [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : Function.Injective Aᵀ.mulVec) {c : n → ℝ}
    {y z : m → ℝ} (hy : IsDualAnalyticCenter A c y) (a : m → ℝ)
    (hr : cutRadius A (polytopeSlack A c y) a ≤ 1)
    (hz : z ∈ strictAnalyticPolytope (Matrix.fromCols A (Matrix.replicateCol Unit a))
      (centralCutRightHandSide c (Matrix.replicateCol Unit a) y)) :
    dualAnalyticPotential (polytopeSlack (Matrix.fromCols A (Matrix.replicateCol Unit a))
        (centralCutRightHandSide c (Matrix.replicateCol Unit a) y) z) <
      dualAnalyticPotential (polytopeSlack A c y) := by
  have h := theorem_2_10 hA hy a hz
  have hl := Real.log_nonpos (show 0 ≤ cutRadius A (polytopeSlack A c y) a from
    Real.sqrt_nonneg _) hr
  linarith only [h, hl, Real.log_two_lt_d9]

end Ye
