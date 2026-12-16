/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section04.ApproximateBall
import NumlibSurface.Texts.Ye.Chapter09.Section04.ShiftedCandidate

/-!
# Ye, Section 9.4.3: One approximate indefinite quadratic step

An accepted right shift yields a KKT candidate or a trial with the
required potential decrease. The reduced ball certificate and its
recovered equality multiplier connect both exits to the full QP.
-/

open Matrix Set Subproblem WithLp
open scoped Matrix.Norms.L2Operator

namespace Ye

variable {m n r : Type*} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]

/-- **§9.4.3**, before Theorem 9.28, of [ye1997interior]. An accepted
right shift at the prescribed tolerance gives either a relative KKT
point or a feasible positive step with potential decrease at least
$2/96$. The reference reduced multiplier is the one of the exact solve. -/
theorem indefiniteQpApproximateIteration [Fintype m] [Nonempty n] [Nonempty r]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ}
    {N : Matrix n r ℝ} (hN : indefiniteQpKernelFrame (A * diagonal x) N)
    {ε z μstar μ : ℝ} (hε : 0 < ε)
    (hx : x ∈ quadraticProgramFeasible A b) (hpos : ∀ j, 0 < x j)
    (hgap : ∀ u ∈ quadraticProgramFeasible A b, (∀ j, 0 < u j) →
      0 < quadraticProgramObjective Q c u - z)
    (hrange : quadraticProgramMinValue Q A b c < quadraticProgramMaxValue Q A b c)
    (hΔle : quadraticProgramObjective Q c x - z ≤
      (Fintype.card n : ℝ) ^ 2 *
        (quadraticProgramMaxValue Q A b c - quadraticProgramMinValue Q A b c))
    {w : r → ℝ} (hw : ‖(toLp 2 w : EuclideanSpace ℝ r)‖ = 1 / 4) :
    let ν := indefiniteQpWeight n ε
    let Δ := quadraticProgramObjective Q c x - z
    let H := indefiniteQpScaledHessian Q x
    let g := indefiniteQpScaledGradient Q c x Δ ν
    let Hr := Nᵀ * H * N
    let gr := Nᵀ *ᵥ g
    let T := toEuclideanCLM (n := r) (𝕜 := ℝ) Hr
    let η := ε * Δ / (52 * (Fintype.card n : ℝ) ^ 2 *
      ((Fintype.card n : ℝ) + Real.sqrt (Fintype.card n : ℝ)) * Real.sqrt (Fintype.card r : ℝ))
    ∀ hT : (T : EuclideanSpace ℝ r →ₗ[ℝ] EuclideanSpace ℝ r).IsSymmetric,
    IsTrustRegionMultiplier (toLp 2 gr) T (1 / 4) (toLp 2 w) μstar →
    indefiniteQpShiftAccepts (toLp 2 gr) T hT (1 / 4) μ →
    μ - μstar ≤ η →
    (let d := N *ᵥ ofLp (step (toLp 2 gr) T μ)
     ∃ y, IsApproxQuadraticKKTPoint Q A b c (indefiniteQpTrial x d) y
       (Q *ᵥ indefiniteQpTrial x d + c - Aᵀ *ᵥ y) ε) ∨
    (∃ d ∈ indefiniteQpScaledFeasible (A * diagonal x) (1 / 4),
      indefiniteQpTrial x d ∈ quadraticProgramFeasible A b ∧
      (∀ j, 0 < indefiniteQpTrial x d j) ∧
      indefiniteQpPotential Q c (indefiniteQpTrial x d) ν z -
        indefiniteQpPotential Q c x ν z ≤ -(2 / 96)) := by
  dsimp only
  set ν := indefiniteQpWeight n ε
  set Δ := quadraticProgramObjective Q c x - z
  set H := indefiniteQpScaledHessian Q x
  set g := indefiniteQpScaledGradient Q c x Δ ν
  set Hr := Nᵀ * H * N
  set gr := Nᵀ *ᵥ g
  set T := toEuclideanCLM (n := r) (𝕜 := ℝ) Hr
  set η := ε * Δ / (52 * (Fintype.card n : ℝ) ^ 2 *
    ((Fintype.card n : ℝ) + Real.sqrt (Fintype.card n : ℝ)) * Real.sqrt (Fintype.card r : ℝ))
  intro hT hmul hμ hclose
  have hHr : Hr.IsSymm :=
    isHermitian_iff_isSymm.mp (Matrix.isSymmetric_toEuclideanLin_iff.mp hT)
  have hH : H.IsSymm := by
    change (diagonal x * Q * diagonal x)ᵀ = diagonal x * Q * diagonal x
    simp [transpose_mul, hQ.eq, Matrix.mul_assoc]
  have hν : 0 < ν := by dsimp [ν, indefiniteQpWeight]; positivity
  have hΔ : 0 < Δ := hgap x hx hpos
  have hη : 0 < η := by dsimp [η]; positivity
  have hα : (0 : ℝ) < 1 / 4 := by norm_num
  have hsmall := indefiniteQpShiftTolerance_sufficient (n := n) hε hΔ.le (Fintype.card_pos (α := r))
  change η ≤ Δ / ν ∧ η ≤ Δ / (24 * ν) ∧
    η * (1 + 12 * Real.sqrt (Fintype.card r : ℝ)) ≤ Δ / (2 * ν) at hsmall
  have hμstar : μstar ≤ μ :=
    ((indefiniteQpShiftAccepts_iff (toLp 2 gr) T hT hα hw hmul).mp hμ).2
  by_cases hlo : μstar * (1 / 4) < 3 * Δ / (4 * ν)
  · left
    let u := ofLp (step (toLp 2 gr) T μ)
    have hu : ‖(toLp 2 u : EuclideanSpace ℝ r)‖ ≤ 1 / 4 := hμ.2
    have hd := (indefiniteQpBallStep_reduction hN H g (1 / 4) u).1.mpr hu
    have hraw : (T + μ • (1 : EuclideanSpace ℝ r →L[ℝ] EuclideanSpace ℝ r))
        (toLp 2 u) = -(toLp 2 gr : EuclideanSpace ℝ r) :=
      (step_spec (hH := hT) hμ.1).1
    have hmatrix : (Hr + μ • (1 : Matrix r r ℝ)) *ᵥ u = -gr := by
      rw [← toEuclideanCLM_add_smul_one, toEuclideanCLM_toLp, ← toLp_neg] at hraw
      exact (WithLp.equiv 2 (r → ℝ)).symm.injective hraw
    obtain ⟨y, hy⟩ := indefiniteQpKernelFrame_exists_shiftMultiplier hN hmatrix
    have hR : 0 < (Fintype.card n : ℝ) ^ 2 := by positivity
    have hparam : 2 * (Fintype.card n : ℝ) ^ 2 *
        ((Fintype.card n : ℝ) + Real.sqrt (Fintype.card n : ℝ)) ≤ ε * ν := by
      dsimp [ν, indefiniteQpWeight]
      apply le_of_eq
      field_simp
    have h := indefiniteQpApproxTrial_approxKKT (y := y) hx hpos hν hε hR
      hmul.nonneg hμstar hrange hparam hd hΔ hΔle hlo (hclose.trans hsmall.1) hy
    exact ⟨y, h.2⟩
  · right
    have hlarge := le_of_not_gt hlo
    rw [show 3 * Δ / (4 * ν) = (3 / 4) * (Δ / ν) by ring] at hlarge
    have hstar : 3 * (Δ / ν) ≤ μstar := by linarith only [hlarge]
    have h24 : Δ / (24 * ν) = (Δ / ν) / 24 := by ring
    have h2 : Δ / (2 * ν) = (Δ / ν) / 2 := by ring
    have hwell : η ≤ μstar / 72 := hsmall.2.1.trans (by rw [h24]; linarith only [hstar])
    have hnear : η * (1 + 12 * Real.sqrt (Fintype.card r : ℝ)) ≤ μstar / 6 :=
      hsmall.2.2.trans (by rw [h2]; linarith only [hstar])
    obtain ⟨u, hu, herr, _⟩ := indefiniteQp_exists_shiftedDescentCandidate
      (EuclideanSpace.basisFun r ℝ) (toLp 2 gr) T hT hα hw hmul hμ hclose hη hwell hnear
    let d := N *ᵥ ofLp u
    have hd := (indefiniteQpBallStep_reduction hN H g (1 / 4) (ofLp u)).1.mpr hu
    have htrial := indefiniteQpTrial_feasible hx hpos (by norm_num) hd
    have hgap' := hgap (indefiniteQpTrial x d) htrial.1 htrial.2
    obtain ⟨ystar, hfull⟩ := (indefiniteQpBallStep_lift_iff hN hH hw.le).mp
      ((indefiniteQpReduced_isTrustRegionMultiplier_iff hHr).mp hmul)
    have hmeasure : 3 / 4 ≤ (ν / Δ) * (μstar * (1 / 4)) := by
      have h := mul_le_mul_of_nonneg_left hlarge (div_nonneg hν.le hΔ.le)
      have he : (ν / Δ) * ((3 / 4) * (Δ / ν)) = 3 / 4 := by field_simp
      exact he ▸ h
    have hmod (u : EuclideanSpace ℝ r) :
        quadModel (toLp 2 gr) T u = quadraticProgramObjective H g (N *ᵥ ofLp u) := by
      rw [(indefiniteQpBallStep_reduction hN H g (1 / 4) (ofLp u)).2]
      simpa only [T, Hr, gr, toLp_ofLp] using
        (euclideanQuadModel_eq_quadraticProgramObjective (Nᵀ * H * N) (Nᵀ *ᵥ g) (ofLp u))
    rw [hmod, hmod, ofLp_toLp] at herr
    exact ⟨d, hd, htrial.1, htrial.2,
      indefiniteQpPotential_approxStep_le hQ hpos hν hΔ hgap' hfull hmeasure hd herr⟩

/-- **§9.4.3** of [ye1997interior]. An upper bound on the exact shift
initializes the search by adding one tolerance unit. The padding also
covers equality at a singular spectral endpoint. -/
theorem indefiniteQpMultiplierBisection_from_upperBound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (g : E) (H : E →L[ℝ] E) (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {α μstar upper η : ℝ} {w : E} (hα : 0 < α) (hw : ‖w‖ = α)
    (hmul : IsTrustRegionMultiplier g H α w μstar) (hupper : μstar ≤ upper) (hη : 0 < η) :
    let k := indefiniteQpMultiplierBisectionSteps 0 (upper + η) η
    let μ := (indefiniteQpMultiplierBisection g H hH α 0 (upper + η) k).2
    indefiniteQpShiftAccepts g H hH α μ ∧ μstar ≤ μ ∧ μ - μstar ≤ η := by
  have hstar : -leftmost hH ≤ μstar := (isPositive_add_smul_iff (hH := hH) μstar).mp hmul.isPositive
  have hb : μstar < upper + η := by linarith only [hupper, hη]
  have haccept := (indefiniteQpShiftAccepts_iff g H hH hα hw hmul).mpr ⟨hstar.trans_lt hb, hb.le⟩
  exact indefiniteQpMultiplierBisection_tolerance g H hH hα hw hmul hmul.nonneg haccept hη

end Ye
