/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section04.KktStopping

/-!
# Ye, Section 9.4.2: The initial quadratic lower estimate

The reciprocal-coordinate stationarity equation yields the outer ellipsoid.
The quadratic objective on the unit ellipsoid provides a lower bound after
extrapolation by the square of the ratio of the two radii.
-/

open Matrix Set WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace Ye

variable {m n : Type*} [Fintype n]

private noncomputable def relativeDisplacement (x₀ x : n → ℝ) : n → ℝ :=
  fun j ↦ (x j - x₀ j) / x₀ j

/-- **Equation (9.31)** of [ye1997interior]. The feasible part of the
coordinate ellipsoid with center `x₀` and radius `r`. -/
def indefiniteQpCoordinateEllipsoid (A : Matrix m n ℝ) (b : m → ℝ) (x₀ : n → ℝ)
    (r : ℝ) : Set (n → ℝ) :=
  {x ∈ quadraticProgramFeasible A b |
    ‖(toLp 2 (relativeDisplacement x₀ x) : EuclideanSpace ℝ n)‖ ≤ r}

/-- **Equation (9.31)** of [ye1997interior]. A point satisfying the
analytic-center stationarity equation gives the outer radius `n`. -/
theorem quadraticProgramFeasible_subset_coordinateEllipsoid [Fintype m]
    {A : Matrix m n ℝ} {b y : m → ℝ} {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ quadraticProgramFeasible A b) (hpos : ∀ j, 0 < x₀ j)
    (hstat : Aᵀ *ᵥ y = fun j ↦ (x₀ j)⁻¹) :
    quadraticProgramFeasible A b ⊆
      indefiniteQpCoordinateEllipsoid A b x₀ (Fintype.card n) := by
  intro x hx
  refine ⟨hx, ?_⟩
  let N : ℝ := Fintype.card n
  let u : n → ℝ := fun j ↦ x j / x₀ j
  have hsum : ∑ j, u j = N := by
    calc
      _ = x ⬝ᵥ (Aᵀ *ᵥ y) := by simp [u, hstat, dotProduct, div_eq_mul_inv]
      _ = x₀ ⬝ᵥ (Aᵀ *ᵥ y) := by
        simp only [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hx.1, hx₀.1]
      _ = _ := by simp [hstat, dotProduct, mul_inv_cancel₀ (hpos _).ne', N]
  have hu (j : n) : 0 ≤ u j := div_nonneg (hx.2 j) (hpos j).le
  change ‖(toLp 2 (relativeDisplacement x₀ x) : EuclideanSpace ℝ n)‖ ≤ N
  have he : relativeDisplacement x₀ x = fun j ↦ u j - 1 := by
    funext j
    simp [relativeDisplacement, u, sub_div, div_self (hpos j).ne']
  rw [he]
  apply (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ N by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  have hsq (j : n) : (u j - 1) ^ 2 = u j ^ 2 - 2 * u j + 1 := by ring
  simp only [Real.norm_eq_abs, sq_abs, hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hsqsum : ∑ j, u j ^ 2 ≤ N ^ 2 := by
    rw [← hsum]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ ↦ hu j)
  linarith only [hsqsum, (show 0 ≤ N by positivity)]

/-- **Equation (9.31)** of [ye1997interior]. Each feasible coordinate in
the ellipsoid is at most one plus the radius times its center coordinate. -/
theorem indefiniteQpCoordinateEllipsoid_coord_le {A : Matrix m n ℝ}
    {b : m → ℝ} {x₀ x : n → ℝ} {r : ℝ} (hpos : ∀ j, 0 < x₀ j)
    (hx : x ∈ indefiniteQpCoordinateEllipsoid A b x₀ r) (j : n) :
    x j ≤ (r + 1) * x₀ j := by
  have hnorm := (PiLp.norm_apply_le (toLp 2 (relativeDisplacement x₀ x)) j).trans hx.2
  have h := (div_le_iff₀ (hpos j)).mp (abs_le.mp hnorm).2
  change x j - x₀ j ≤ r * x₀ j at h
  linarith only [h]

/-- **§9.4.2** of [ye1997interior]. The inner-ellipsoid quadratic problem
attains its minimum. -/
theorem indefiniteQp_exists_innerMinimizer {A : Matrix m n ℝ} {b : m → ℝ}
    {x₀ : n → ℝ} (hx₀ : x₀ ∈ quadraticProgramFeasible A b)
    (hbd : Bornology.IsBounded (quadraticProgramFeasible A b))
    (Q : Matrix n n ℝ) (c : n → ℝ) :
    ∃ xhat ∈ indefiniteQpCoordinateEllipsoid A b x₀ 1,
      IsMinOn (quadraticProgramObjective Q c) (indefiniteQpCoordinateEllipsoid A b x₀ 1) xhat := by
  have hA : Continuous (fun x : n → ℝ ↦ A *ᵥ x) := by
    apply continuous_pi
    intro i
    change Continuous (fun x : n → ℝ ↦ ∑ j, A i j * x j)
    fun_prop
  have hclosed : IsClosed (quadraticProgramFeasible A b) := by
    change IsClosed ({x : n → ℝ | A *ᵥ x = b} ∩ Ici 0)
    exact (isClosed_eq hA continuous_const).inter isClosed_Ici
  have hcompact := Metric.isCompact_of_isClosed_isBounded hclosed hbd
  have hrel : Continuous (relativeDisplacement x₀) := by
    apply continuous_pi
    intro j
    unfold relativeDisplacement
    fun_prop
  have hnorm : Continuous
      (fun x ↦ ‖(toLp 2 (relativeDisplacement x₀ x) : EuclideanSpace ℝ n)‖) :=
    continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp hrel)
  have hinner : IsCompact (indefiniteQpCoordinateEllipsoid A b x₀ 1) :=
    hcompact.inter_right (isClosed_le hnorm continuous_const)
  have hne : (indefiniteQpCoordinateEllipsoid A b x₀ 1).Nonempty := by
    refine ⟨x₀, hx₀, ?_⟩
    have hz : relativeDisplacement x₀ x₀ = 0 := by
      funext j
      simp [relativeDisplacement]
    rw [hz, toLp_zero, norm_zero]
    exact zero_le_one
  have hq : Continuous (quadraticProgramObjective Q c) := by
    change Continuous (fun x : n → ℝ ↦
      (1 / 2) * (∑ i, x i * ∑ j, Q i j * x j) + ∑ j, c j * x j)
    fun_prop
  exact hinner.exists_isMinOn hne hq.continuousOn

private theorem objective_add_smul (Q : Matrix n n ℝ) (hQ : Q.IsSymm)
    (c x d : n → ℝ) (t : ℝ) :
    quadraticProgramObjective Q c (x + t • d) = quadraticProgramObjective Q c x +
      t * ((Q *ᵥ x + c) ⬝ᵥ d) + (t ^ 2 / 2) * (d ⬝ᵥ (Q *ᵥ d)) := by
  classical
  let H := toEuclideanCLM (n := n) (𝕜 := ℝ) Q
  have hs : (H : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hQ)
  have he := Subproblem.quadModel_add_smul (g := toLp 2 c) hs (toLp 2 x) (toLp 2 d) t
  simp only [← toLp_smul, ← toLp_add, H, euclideanQuadModel_eq_quadraticProgramObjective,
    toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, star_trivial] at he
  rw [add_comm (Q *ᵥ x) c, dotProduct_comm (c + Q *ᵥ x) d]
  simpa only [dotProduct_comm (Q *ᵥ d) d] using he

/-- **Equation (9.42)** of [ye1997interior]. Minimization on the inner
ellipsoid gives a global lower bound with the squared radius factor. -/
theorem indefiniteQpLowerEstimate_le_minValue [Nonempty n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {A : Matrix m n ℝ} {b : m → ℝ}
    {c x₀ xhat : n → ℝ} (hx₀ : x₀ ∈ quadraticProgramFeasible A b) (hpos : ∀ j, 0 < x₀ j)
    (hbd : Bornology.IsBounded (quadraticProgramFeasible A b))
    (hout : quadraticProgramFeasible A b ⊆
      indefiniteQpCoordinateEllipsoid A b x₀ (Fintype.card n))
    (hinner : IsMinOn (quadraticProgramObjective Q c)
      (indefiniteQpCoordinateEllipsoid A b x₀ 1) xhat) :
    indefiniteQpLowerEstimate Q c x₀ xhat ≤ quadraticProgramMinValue Q A b c := by
  obtain ⟨⟨x, hx, _, hmin⟩, _⟩ := quadraticProgram_min_and_max ⟨x₀, hx₀⟩ hbd Q c
  let N : ℝ := Fintype.card n
  let a : ℝ := N⁻¹
  let v := x - x₀
  let L := (Q *ᵥ x₀ + c) ⬝ᵥ v
  let K := v ⬝ᵥ (Q *ᵥ v)
  let q := quadraticProgramObjective Q c
  let t := if L ≤ 0 then a else -a
  have hN : 0 < N := by positivity
  have hN' : 1 ≤ N := by
    change (1 : ℝ) ≤ Fintype.card n
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := n))
  have ha : 0 ≤ a := inv_nonneg.mpr hN.le
  have ha' : a ≤ 1 := (inv_le_one₀ hN).mpr hN'
  have habs : |t| = a := by
    by_cases h : L ≤ 0 <;> simp [t, h, abs_of_nonneg ha]
  have htsq : t ^ 2 = a ^ 2 := by rw [← sq_abs, habs]
  have hlin : t * L ≤ a ^ 2 * L := by
    by_cases h : L ≤ 0
    · simp only [t, ite_eq_left h]
      exact mul_le_mul_of_nonpos_right (by nlinarith only [mul_nonneg ha (sub_nonneg.mpr ha')]) h
    · simp only [t, ite_eq_right h]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [ha, sq_nonneg a]) (le_of_not_ge h)
  let w := x₀ + t • v
  have hwrel : relativeDisplacement x₀ w = t • relativeDisplacement x₀ x := by
    funext j
    simp only [relativeDisplacement, w, v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      div_eq_mul_inv]
    ring
  have hwNorm : ‖(toLp 2 (relativeDisplacement x₀ w) : EuclideanSpace ℝ n)‖ ≤ 1 := by
    rw [hwrel, toLp_smul, norm_smul, Real.norm_eq_abs, habs]
    have ho : ‖(toLp 2 (relativeDisplacement x₀ x) : EuclideanSpace ℝ n)‖ ≤ N := (hout hx).2
    simpa only [a, div_eq_inv_mul] using (div_le_one hN).mpr ho
  have hwEq : A *ᵥ w = b := by
    simp [w, v, mulVec_add, mulVec_smul, mulVec_sub, hx.1, hx₀.1]
  have hwPos (j : n) : 0 ≤ w j := by
    have hcoord : |relativeDisplacement x₀ w j| ≤ 1 :=
      (PiLp.norm_apply_le (toLp 2 (relativeDisplacement x₀ w)) j).trans hwNorm
    have h := (le_div_iff₀ (hpos j)).mp (abs_le.mp hcoord).1
    change (-1) * x₀ j ≤ w j - x₀ j at h
    linarith only [h]
  have hcmp₁ : q xhat ≤ q w := isMinOn_iff.mp hinner w ⟨⟨hwEq, hwPos⟩, hwNorm⟩
  have hxv : x₀ + (1 : ℝ) • v = x := by
    simp [v]
  have hqw : q w = q x₀ + t * L + t ^ 2 / 2 * K := objective_add_smul Q hQ c x₀ v t
  have hqx : q x = q x₀ + L + K / 2 := by
    change quadraticProgramObjective Q c x = q x₀ + L + K / 2
    rw [← hxv, objective_add_smul Q hQ, one_pow, one_mul]
    change q x₀ + L + (1 / 2) * K = q x₀ + L + K / 2
    ring
  have hcmp₂ : q w - q x₀ ≤ a ^ 2 * (q x - q x₀) := by
    rw [hqw, hqx, htsq]
    nlinarith only [hlin]
  have hinv : N ^ 2 * a ^ 2 = 1 := by
    dsimp [a]
    field_simp
  have hb := mul_le_mul_of_nonneg_left (show q xhat - q x₀ ≤ a ^ 2 * (q x - q x₀) by
    linarith only [hcmp₁, hcmp₂]) (sq_nonneg N)
  rw [← mul_assoc, hinv, one_mul] at hb
  rw [← hmin]
  change q x₀ - N ^ 2 * (q x₀ - q xhat) ≤ q x
  nlinarith only [hb]

/-- **§9.4.2** of [ye1997interior]. An inner solution attaining at least
ten elevenths of the exact improvement permits inflation by eleven tenths. -/
theorem indefiniteQpApproxLowerEstimate_le_minValue [Nonempty n]
    {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {c x₀ xhat x : n → ℝ}
    (hz : indefiniteQpLowerEstimate Q c x₀ xhat ≤ quadraticProgramMinValue Q A b c)
    (happrox : quadraticProgramObjective Q c x₀ - quadraticProgramObjective Q c xhat ≤
      (11 / 10) * (quadraticProgramObjective Q c x₀ - quadraticProgramObjective Q c x)) :
    quadraticProgramObjective Q c x₀ - (11 / 10) * (Fintype.card n : ℝ) ^ 2 *
        (quadraticProgramObjective Q c x₀ - quadraticProgramObjective Q c x) ≤
      quadraticProgramMinValue Q A b c := by
  refine le_trans ?_ hz
  unfold indefiniteQpLowerEstimate
  have h := mul_le_mul_of_nonneg_left happrox (sq_nonneg (Fintype.card n : ℝ))
  linarith only [h]

end Ye
