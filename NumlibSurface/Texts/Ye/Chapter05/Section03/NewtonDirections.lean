/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.StrictComplementarity
import NumlibSurface.Texts.Ye.Chapter05.Section03.Optimum

/-!
# Ye, Section 5.3.2: Solving the homogeneous Newton equations

The Newton system (5.14)–(5.15) of [ye1997interior] at an interior point of (HSDP) reduces to a
square system: the skew constraint matrix plus the positive diagonal ratios of complementary
coordinates. With independent rows of $A$ this matrix is nonsingular, since the skew part vanishes
in its quadratic form, so the system is solvable for every right-hand side.

## Main results

* `Ye.homogeneousSelfDualNewtonMatrix_injective`: the Newton matrix is nonsingular.
* `Ye.exists_homogeneousSelfDualDirection_of_residual`: the Newton equations are solvable.
-/

open Filter Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private abbrev Free (m : Type*) := m ⊕ Unit
private abbrev Positive (n : Type*) := n ⊕ Unit
private abbrev Full (m n : Type*) := Free m ⊕ Positive n

/-- The augmented primal variables are the original coordinates and the homogenizing scale. -/
def hsdAugmentedPrimal (q : HomogeneousSelfDualPoint m n) : Positive n → ℝ :=
  Sum.elim q.x (fun _ ↦ q.tau)

private theorem skew_affine_direction_iff (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (d : HomogeneousSelfDualPoint m n) :
    homogeneousSelfDualSkewMatrix P o *ᵥ homogeneousSelfDualSkewPrimal d =
      Sum.elim (0 : Free m → ℝ) (homogeneousSelfDualSkewSlack d) ↔
      homogeneousSelfDualAffine P o d 0 := by
  let o' : HomogeneousSelfDualOffsets m n := {o with gap := 0}
  have h := homogeneousSelfDualSkewMatrix_feasible P o' d
  have h₀ : homogeneousSelfDualSkewRhs o' = 0 := by
    funext i
    rcases i with ((i | i) | (i | i)) <;> simp [homogeneousSelfDualSkewRhs, o']
  rw [h₀, zero_add] at h
  change _ ↔ homogeneousSelfDualAffine P o d (-0) at h
  rwa [neg_zero] at h

private theorem skew_dotProduct_eq_zero (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (z : Full m n → ℝ) :
    z ⬝ᵥ (homogeneousSelfDualSkewMatrix P o *ᵥ z) = 0 := by
  let K := homogeneousSelfDualSkewMatrix P o
  have he : z ⬝ᵥ (Kᵀ *ᵥ z) = z ⬝ᵥ (K *ᵥ z) := by
    rw [dotProduct_transpose_mulVec, dotProduct_comm]
  have hK : Kᵀ = -K := homogeneousSelfDualSkewMatrix_transpose _ _
  rw [hK, neg_mulVec, dotProduct_neg] at he
  linarith

/-- Adding the positive ratios of complementary coordinates to the slack
rows of the homogeneous skew system gives the Newton matrix. -/
noncomputable def homogeneousSelfDualNewtonMatrix [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) (o : HomogeneousSelfDualOffsets m n)
    (q : HomogeneousSelfDualPoint m n) : Matrix (Full m n) (Full m n) ℝ :=
  homogeneousSelfDualSkewMatrix P o + diagonal
    (Sum.elim (0 : Free m → ℝ) (fun i ↦ homogeneousSelfDualSkewSlack q i / hsdAugmentedPrimal q i))

/-- The augmented primal variables are positive at an interior homogeneous point. -/
theorem hsdAugmentedPrimal_pos {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualInterior P o) (i : Positive n) :
    0 < hsdAugmentedPrimal q i := by
  cases i with
  | inl j => exact hq.2.1 j
  | inr _ => exact hq.2.2.1

/-- The augmented slack variables are positive at an interior homogeneous point. -/
theorem hsdAugmentedSlack_pos {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q : HomogeneousSelfDualPoint m n}
    (hq : q ∈ homogeneousSelfDualInterior P o) (i : Positive n) :
    0 < homogeneousSelfDualSkewSlack q i := by
  cases i with
  | inl j => exact hq.2.2.2.1 j
  | inr _ => exact hq.2.2.2.2

/-- For an interior homogeneous point and full row rank, the Newton matrix
is nonsingular. The skew contribution vanishes in its quadratic form. -/
theorem homogeneousSelfDualNewtonMatrix_injective [DecidableEq m] [DecidableEq n]
    {P : LinearProgram m n} {o : HomogeneousSelfDualOffsets m n}
    {q : HomogeneousSelfDualPoint m n} (hA : LinearIndependent ℝ P.A)
    (hg : o.gap ≠ 0) (hq : q ∈ homogeneousSelfDualInterior P o) :
    Function.Injective (homogeneousSelfDualNewtonMatrix P o q).mulVecLin := by
  let K := homogeneousSelfDualSkewMatrix P o
  let R : Positive n → ℝ := fun i ↦ homogeneousSelfDualSkewSlack q i / hsdAugmentedPrimal q i
  let H := diagonal (Sum.elim (0 : Free m → ℝ) R)
  have hR (i : Positive n) : 0 < R i :=
    div_pos (hsdAugmentedSlack_pos hq i) (hsdAugmentedPrimal_pos hq i)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  change (K + H) *ᵥ z = 0 at hz
  rw [add_mulVec] at hz
  have hdot := congrArg (fun w ↦ z ⬝ᵥ w) hz
  change z ⬝ᵥ (K *ᵥ z + H *ᵥ z) = z ⬝ᵥ 0 at hdot
  rw [dotProduct_add, skew_dotProduct_eq_zero, zero_add, dotProduct_zero] at hdot
  have hs : ∑ i : Positive n, R i * (z (.inr i)) ^ 2 = 0 := by
    have he : z ⬝ᵥ (H *ᵥ z) = ∑ i : Positive n, R i * (z (.inr i)) ^ 2 := by
      simp only [dotProduct, H, mulVec_diagonal]
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, mul_zero,
        Finset.sum_const_zero, zero_add]
      exact Finset.sum_congr rfl (fun i _ ↦ by ring)
    rwa [← he]
  have hright (i : Positive n) : z (.inr i) = 0 := by
    have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hR i).le
      (sq_nonneg (z (.inr i))))).mp hs i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp (by
      simpa only [pow_two] using (mul_eq_zero.mp ht).resolve_left (hR i).ne')
  have hHz : H *ᵥ z = 0 := by
    funext i
    rw [show H = diagonal (Sum.elim (0 : Free m → ℝ) R) by rfl, mulVec_diagonal]
    cases i with
    | inl i => exact zero_mul _
    | inr i => exact (mul_eq_zero.mpr (Or.inr (hright i)))
  rw [hHz, add_zero] at hz
  let d := homogeneousSelfDualOfSkewCoordinates z (0 : Positive n → ℝ)
  have hd : homogeneousSelfDualAffine P o d 0 := by
    apply (skew_affine_direction_iff P o d).mp
    change K *ᵥ homogeneousSelfDualSkewPrimal d = _
    rw [show homogeneousSelfDualSkewPrimal d = z by simp [d], hz]
    funext i
    cases i <;> simp [d]
  have hx : d.x = 0 := funext (fun i ↦ hright (.inl i))
  have hτ : d.tau = 0 := hright (.inr ())
  have hdθ : d.theta = 0 := by
    have hp := homogeneousSelfDualAffine_pairing hq.1 hd
    have hs₀ : d.s = 0 := rfl
    have hκ₀ : d.kappa = 0 := rfl
    rw [hx, hτ, hs₀, hκ₀, dotProduct_zero, zero_dotProduct, mul_zero, zero_mul,
      add_zero, zero_add] at hp
    simp only [mul_zero, add_zero, zero_add] at hp
    exact (mul_eq_zero.mp hp).resolve_right (neg_ne_zero.mpr hg)
  have hy : d.y = 0 := by
    have he := hd.2.1
    change -(P.Aᵀ *ᵥ d.y) + d.tau • P.c - d.theta • o.c = 0 at he
    rw [hτ, hdθ, zero_smul, zero_smul, add_zero, sub_zero, neg_eq_zero] at he
    have hinj : Function.Injective P.Aᵀ.mulVec := Matrix.mulVec_injective_iff.mpr (by
      change LinearIndependent ℝ P.A
      exact hA)
    exact hinj (he.trans (mulVec_zero _).symm)
  funext i
  rcases i with ((i | ⟨⟩) | (i | ⟨⟩))
  · exact congrFun hy i
  · exact hdθ
  · exact hright (.inl i)
  · exact hright (.inr ())

/-- Recover the slack direction from a solution of the square Newton system. -/
noncomputable def homogeneousSelfDualDirectionFromSolution (q : HomogeneousSelfDualPoint m n)
    (r : Positive n → ℝ) (z : Full m n → ℝ) : HomogeneousSelfDualPoint m n :=
  homogeneousSelfDualOfSkewCoordinates z (fun i ↦
    (r i - homogeneousSelfDualSkewSlack q i * z (.inr i)) / hsdAugmentedPrimal q i)

/-- Solving the square Newton system and recovering the slack variables gives
the original homogeneous affine and complementarity directions. -/
theorem homogeneousSelfDualDirectionFromSolution_spec [DecidableEq m] [DecidableEq n]
    {P : LinearProgram m n} {o : HomogeneousSelfDualOffsets m n}
    {q : HomogeneousSelfDualPoint m n} (hq : q ∈ homogeneousSelfDualInterior P o)
    (r : Positive n → ℝ) (z : Full m n → ℝ)
    (hz : homogeneousSelfDualNewtonMatrix P o q *ᵥ z =
      Sum.elim (0 : Free m → ℝ) (fun i ↦ r i / hsdAugmentedPrimal q i)) :
    let d := homogeneousSelfDualDirectionFromSolution q r z
    homogeneousSelfDualAffine P o d 0 ∧ ∀ i,
      hsdAugmentedPrimal q i * homogeneousSelfDualSkewSlack d i +
        homogeneousSelfDualSkewSlack q i * hsdAugmentedPrimal d i = r i := by
  let R : Positive n → ℝ := fun i ↦ homogeneousSelfDualSkewSlack q i / hsdAugmentedPrimal q i
  let rhs : Full m n → ℝ := Sum.elim 0 (fun i ↦ r i / hsdAugmentedPrimal q i)
  let K := homogeneousSelfDualSkewMatrix P o
  let H := diagonal (Sum.elim (0 : Free m → ℝ) R)
  let s (i : Positive n) := (r i - homogeneousSelfDualSkewSlack q i * z (.inr i)) /
    hsdAugmentedPrimal q i
  let d := homogeneousSelfDualDirectionFromSolution q r z
  have hD : homogeneousSelfDualSkewPrimal d = z := by
    simp [d, homogeneousSelfDualDirectionFromSolution]
  have hS : homogeneousSelfDualSkewSlack d = s := by
    simp [d, homogeneousSelfDualDirectionFromSolution, s]
  have hz' : K *ᵥ z = Sum.elim (0 : Free m → ℝ) s := by
    change (K + H) *ᵥ z = rhs at hz
    rw [add_mulVec] at hz
    funext i
    have h := congrFun hz i
    simp only [Pi.add_apply, H, mulVec_diagonal] at h
    cases i with
    | inl i =>
      change (K *ᵥ z) (.inl i) + 0 * z (.inl i) = 0 at h
      change (K *ᵥ z) (.inl i) = 0
      simpa only [zero_mul, add_zero] using h
    | inr i =>
      change (K *ᵥ z) (.inr i) + R i * z (.inr i) = r i / hsdAugmentedPrimal q i at h
      change (K *ᵥ z) (.inr i) = s i
      dsimp [R, s] at h ⊢
      rw [div_mul_eq_mul_div] at h
      rw [sub_div]
      linarith
  refine ⟨(skew_affine_direction_iff P o d).mp (by simpa only [hD, hS] using hz'), ?_⟩
  intro i
  have hi : hsdAugmentedPrimal d i = z (.inr i) := by
    cases i <;> rfl
  rw [hS, hi]
  change hsdAugmentedPrimal q i * s i + homogeneousSelfDualSkewSlack q i * z (.inr i) = r i
  dsimp [s]
  rw [mul_div_cancel₀ _ (hsdAugmentedPrimal_pos hq i).ne']
  ring

/-- The homogeneous Newton equations are solvable for any augmented residual. -/
theorem exists_homogeneousSelfDualDirection_of_residual
    {P : LinearProgram m n} {o : HomogeneousSelfDualOffsets m n}
    {q : HomogeneousSelfDualPoint m n} (hA : LinearIndependent ℝ P.A)
    (hg : o.gap ≠ 0) (hq : q ∈ homogeneousSelfDualInterior P o) (r : Positive n → ℝ) :
    ∃ d, homogeneousSelfDualAffine P o d 0 ∧ ∀ i,
      hsdAugmentedPrimal q i * homogeneousSelfDualSkewSlack d i +
        homogeneousSelfDualSkewSlack q i * hsdAugmentedPrimal d i = r i := by
  classical
  let rhs : Full m n → ℝ := Sum.elim 0 (fun i ↦ r i / hsdAugmentedPrimal q i)
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.mp
    (homogeneousSelfDualNewtonMatrix_injective hA hg hq) rhs
  exact ⟨homogeneousSelfDualDirectionFromSolution q r z,
    homogeneousSelfDualDirectionFromSolution_spec hq r z hz⟩

private theorem homogeneousNewtonMatrix_mulVec_of_system [DecidableEq m] [DecidableEq n]
    {P : LinearProgram m n} {o : HomogeneousSelfDualOffsets m n}
    {q d : HomogeneousSelfDualPoint m n} {γ μ : ℝ}
    (hq : q ∈ homogeneousSelfDualInterior P o)
    (hd : homogeneousSelfDualNewtonSystem P o q γ μ d) :
    homogeneousSelfDualNewtonMatrix P o q *ᵥ homogeneousSelfDualSkewPrimal d =
      Sum.elim (0 : Free m → ℝ) (fun i ↦
        (γ * μ - hsdAugmentedPrimal q i * homogeneousSelfDualSkewSlack q i) /
          hsdAugmentedPrimal q i) := by
  unfold homogeneousSelfDualNewtonMatrix
  rw [add_mulVec, (skew_affine_direction_iff P o d).mpr hd.1]
  funext i
  rcases i with (i | i)
  · simp [mulVec_diagonal]
  · have hi : hsdAugmentedPrimal q i * homogeneousSelfDualSkewSlack d i +
        homogeneousSelfDualSkewSlack q i * homogeneousSelfDualSkewPrimal d (.inr i) =
          γ * μ - hsdAugmentedPrimal q i * homogeneousSelfDualSkewSlack q i := by
      cases i with
      | inl j => exact hd.2.1 j
      | inr j => exact hd.2.2
    simp only [Pi.add_apply, mulVec_diagonal, Sum.elim_inr]
    apply (eq_div_iff (hsdAugmentedPrimal_pos hq i).ne').mpr
    rw [add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ (hsdAugmentedPrimal_pos hq i).ne']
    linarith only [hi]

/-- The two homogeneous Newton equations determine the entire direction at
every full-row-rank strictly feasible point. -/
theorem homogeneousSelfDualNewtonSystem_unique {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q a b : HomogeneousSelfDualPoint m n}
    {γ μ : ℝ} (hA : LinearIndependent ℝ P.A) (hg : o.gap ≠ 0)
    (hq : q ∈ homogeneousSelfDualInterior P o)
    (ha : homogeneousSelfDualNewtonSystem P o q γ μ a)
    (hb : homogeneousSelfDualNewtonSystem P o q γ μ b) : a = b := by
  classical
  have hP : homogeneousSelfDualSkewPrimal a = homogeneousSelfDualSkewPrimal b :=
    homogeneousSelfDualNewtonMatrix_injective hA hg hq
      ((homogeneousNewtonMatrix_mulVec_of_system hq ha).trans
        (homogeneousNewtonMatrix_mulVec_of_system hq hb).symm)
  have hs : homogeneousSelfDualSkewSlack a = homogeneousSelfDualSkewSlack b := by
    have h := congrArg (fun z ↦ homogeneousSelfDualSkewMatrix P o *ᵥ z) hP
    rw [(skew_affine_direction_iff P o a).mpr ha.1, (skew_affine_direction_iff P o b).mpr hb.1] at h
    exact funext (fun i ↦ congrFun h (.inr i))
  have he (q : HomogeneousSelfDualPoint m n) :
      homogeneousSelfDualOfSkewCoordinates (homogeneousSelfDualSkewPrimal q)
        (homogeneousSelfDualSkewSlack q) = q := by cases q; rfl
  rw [← he a, ← he b, hP, hs]

/-- The predictor and corrector Newton equations (5.14)–(5.15) admit a
direction at every strictly feasible state in the full-row-rank embedding. -/
theorem exists_homogeneousSelfDualNewtonDirection {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q : HomogeneousSelfDualPoint m n}
    (hA : LinearIndependent ℝ P.A) (hg : o.gap ≠ 0) (hq : q ∈ homogeneousSelfDualInterior P o)
    (γ μ : ℝ) : ∃ d, homogeneousSelfDualNewtonSystem P o q γ μ d := by
  let r (i : Positive n) := γ * μ - hsdAugmentedPrimal q i * homogeneousSelfDualSkewSlack q i
  obtain ⟨d, hd, hr⟩ := exists_homogeneousSelfDualDirection_of_residual hA hg hq r
  exact ⟨d, hd, fun i ↦ hr (.inl i), hr (.inr ())⟩

end Ye
