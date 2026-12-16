/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section04.FullArithmeticBound
import NumlibSurface.Texts.Ye.Chapter09.Section04.DenseStepSelection
import NumlibSurface.Texts.Ye.Chapter09.Section04.InteriorGap

/-!
# Ye, Section 9.4.3: Full-space certificate for the actual dense step

The counted reduced solve and column scan produce either a direct
KKT trial with counted multiplier recovery, or the selected full-space
trial with the inexact potential decrease.
-/

open Matrix Set WithLp Subproblem
open scoped Matrix.Norms.L2Operator

namespace Ye

/-- **§9.4.3** of [ye1997interior]. A recorded step stores the actual
shifted solves and correction column. The multiplier test selects the
direct KKT output or the computed potential-decrease trial. -/
def indefiniteQpDenseRecordedStep {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c x : Fin n → ℝ) (ε z : ℝ)
    (X : Matrix (Fin (n - m)) (Fin (n - m + 1)) ℝ) (i : Fin (n - m))
    (residual next : Fin n → ℝ) (result : Option (Fin m → ℝ)) : Prop :=
    let ν := indefiniteQpWeight (Fin n) ε
    let Δ := quadraticProgramObjective Q c x - z
    let r := n - m
    let η := ε * Δ / (52 * (n : ℝ) ^ 2 * ((n : ℝ) + Real.sqrt (n : ℝ)) * Real.sqrt (r : ℝ))
    let upper := indefiniteQpBallShiftUpperFactor (Fin n) ε (1 / 4) * Δ + η
    let L := indefiniteQpMultiplierBisectionSteps 0 upper η
    let prep := (indefiniteQpDensePrepare Q A c x Δ ν).1
    let μ := (indefiniteQpDenseMultiplierBisection prep.2.1 prep.2.2 (1 / 4) 0 upper L).1.2
    (indefiniteQpDenseCorrectionSolves prep.2.1 prep.2.2 μ).1 = some X ∧
      (indefiniteQpDenseCorrectionIndex X).1 = some i ∧
      let v := fun j ↦ X j 0
      let ydir := fun j ↦ X j i.succ
      ((μ * (1 / 4) < Δ / ν) ∧
        ∃ y : Fin m → ℝ,
          result = some y ∧
          residual = (indefiniteQpScaledHessian Q x + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
              (prep.1 *ᵥ v) + indefiniteQpScaledGradient Q c x Δ ν ∧
          (indefiniteQpDenseRecoverMultiplier (A * diagonal x) residual).1 = some y ∧
          next = indefiniteQpTrial x (prep.1 *ᵥ v)) ∨
      (Δ / ν ≤ μ * (1 / 4) ∧ result = none ∧ residual = 0 ∧
        let d := prep.1 *ᵥ (indefiniteQpDenseBestBoundaryTrial prep.2.1 prep.2.2 v ydir (1 / 4)).1
        next = indefiniteQpTrial x d)

/-- **§9.4.3**, before Theorem 9.28, of [ye1997interior]. From a positive
feasible state, the actual dense preparations, search, and correction
produce certified full-space data. The scalar test uses the right-shift
multiplier and radius and is evaluated before using a boundary correction. -/
theorem indefiniteQpDenseIteration_certified {m n : ℕ} (hm : m < n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Surjective A.mulVec)
    {b : Fin m → ℝ} {c x u : Fin n → ℝ}
    (hx : x ∈ quadraticProgramFeasible A b) (hxpos : ∀ j, 0 < x j)
    (hu : A *ᵥ u = 0) (huneg : u ⬝ᵥ (Q *ᵥ u) < 0)
    (hbd : Bornology.IsBounded (quadraticProgramFeasible A b))
    {ε z : ℝ} (hε : 0 < ε) (hz : z ≤ quadraticProgramMinValue Q A b c)
    (hrange : quadraticProgramMinValue Q A b c < quadraticProgramMaxValue Q A b c)
    (hΔle : quadraticProgramObjective Q c x - z ≤
      (n : ℝ) ^ 2 * (quadraticProgramMaxValue Q A b c - quadraticProgramMinValue Q A b c)) :
    ∃ X i residual next result,
      indefiniteQpDenseRecordedStep Q A c x ε z X i residual next result ∧
      match result with
      | some y => IsApproxQuadraticKKTPoint Q A b c next y (Q *ᵥ next + c - Aᵀ *ᵥ y) ε
      | none => next ∈ quadraticProgramFeasible A b ∧ (∀ j, 0 < next j) ∧
          indefiniteQpPotential Q c next (indefiniteQpWeight (Fin n) ε) z -
            indefiniteQpPotential Q c x (indefiniteQpWeight (Fin n) ε) z ≤ -(2 / 96) := by
  dsimp only [indefiniteQpDenseRecordedStep]
  let r := n - m
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let _ : Nonempty (Fin r) := ⟨⟨0, by dsimp [r]; omega⟩⟩
  set ν := indefiniteQpWeight (Fin n) ε
  set Δ := quadraticProgramObjective Q c x - z
  set η := ε * Δ / (52 * (n : ℝ) ^ 2 * ((n : ℝ) + Real.sqrt (n : ℝ)) * Real.sqrt (r : ℝ))
  set upper := indefiniteQpBallShiftUpperFactor (Fin n) ε (1 / 4) * Δ + η
  set L := indefiniteQpMultiplierBisectionSteps 0 upper η
  set prep := (indefiniteQpDensePrepare Q A c x Δ ν).1
  change Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × (Fin r → ℝ) at prep
  let N := prep.1
  let Hr := prep.2.1
  let gr := prep.2.2
  let T := toEuclideanCLM (n := Fin r) (𝕜 := ℝ) Hr
  let H := indefiniteQpScaledHessian Q x
  let g := indefiniteQpScaledGradient Q c x Δ ν
  let B := A * diagonal x
  set μ := (indefiniteQpDenseMultiplierBisection Hr gr (1 / 4) 0 upper L).1.2
  have hα : (0 : ℝ) < 1 / 4 := by norm_num
  have hν : 0 < ν := by dsimp [ν, indefiniteQpWeight]; positivity
  have hgap v (hv : v ∈ quadraticProgramFeasible A b) (hp : ∀ j, 0 < v j) :=
    indefiniteQp_gap_pos_of_negative_curvature hQ hbd hv hp hu huneg hz
  have hΔ : 0 < Δ := hgap x hx hxpos
  have hn : 0 < n := by omega
  have hr : 0 < r := by dsimp [r]; omega
  have hη : 0 < η := by dsimp only [η]; positivity
  have hs := indefiniteQpDensePrepare_spec hm.le Q A c x Δ ν hA hxpos
  have hN : indefiniteQpKernelFrame B N := hs.1
  have hHr : Hr = Nᵀ * H * N := hs.2.1
  have hgr : gr = Nᵀ *ᵥ g := hs.2.2
  have hH : H.IsSymm := by
    change (diagonal x * Q * diagonal x)ᵀ = _
    simp [H, indefiniteQpScaledHessian, transpose_mul, hQ.eq, Matrix.mul_assoc]
  have hHrSymm : Hr.IsSymm := by
    rw [hHr]
    change (Nᵀ * H * N)ᵀ = _
    simp [transpose_mul, hH.eq, Matrix.mul_assoc]
  let hT : (T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hHrSymm)
  obtain ⟨s, hs, hmin⟩ := exists_isMinOn_closedBall (toLp 2 gr) T hα.le
  obtain ⟨μstar, hmul⟩ := (isMinOn_closedBall_iff hT hα hs).mp hmin
  let w := ofLp s
  have hwle : ‖(toLp 2 w : EuclideanSpace ℝ (Fin r))‖ ≤ 1 / 4 := by simpa only [w, toLp_ofLp]
  have hmraw := (indefiniteQpReduced_isTrustRegionMultiplier_iff hHrSymm).mp
    (show IsTrustRegionMultiplier (toLp 2 gr) T (1 / 4) (toLp 2 w) μstar by
      simpa only [w, toLp_ofLp] using hmul)
  rw [hHr, hgr] at hmraw
  obtain ⟨y0, hfull⟩ := (indefiniteQpBallStep_lift_iff hN hH hwle).mp hmraw
  let u' : Fin n → ℝ := fun j ↦ u j / x j
  have huD : diagonal x *ᵥ u' = u := by
    funext j
    simp only [mulVec_diagonal, u']
    field_simp [(hxpos j).ne']
  have huB : B *ᵥ u' = 0 := by rw [show B = A * diagonal x from rfl, ← mulVec_mulVec, huD, hu]
  have hscaled : u' ⬝ᵥ (H *ᵥ u') < 0 := by
    change u' ⬝ᵥ ((diagonal x * Q * diagonal x) *ᵥ u') < 0
    rw [← mulVec_mulVec, ← mulVec_mulVec, huD, dotProduct_mulVec, ← mulVec_transpose,
      diagonal_transpose, huD]
    exact huneg
  have hboundActive := (indefiniteQpBallStep_boundary hfull ⟨u', huB, hscaled⟩).2
  have hwa : ‖(toLp 2 w : EuclideanSpace ℝ (Fin r))‖ = 1 / 4 := by
    have he := (indefiniteQpBallStep_reduction hN H g
      ‖(toLp 2 (N *ᵥ w) : EuclideanSpace ℝ (Fin n))‖ w).1
    have h := he.mp ⟨hfull.1.1, le_rfl⟩
    have hreverse := (indefiniteQpBallStep_reduction hN H g
      ‖(toLp 2 w : EuclideanSpace ℝ (Fin r))‖ w).1.mpr le_rfl
    exact (le_antisymm h hreverse.2).trans hboundActive
  have hsa : ‖s‖ = 1 / 4 := by simpa only [w, toLp_ofLp] using hwa
  have hExactTrial := indefiniteQpTrial_feasible hx hxpos (by norm_num) hfull.1
  have hExactGap := hgap _ hExactTrial.1 hExactTrial.2
  have hμUpper := indefiniteQpBallStep_multiplier_le hQ hε hα hΔ.le
    (show z ≤ quadraticProgramObjective Q c (indefiniteQpTrial x (N *ᵥ w)) from
      (sub_pos.mp hExactGap).le) hfull
  have hμAbstract := indefiniteQpMultiplierBisection_from_upperBound (toLp 2 gr) T hT
    hα hsa hmul hμUpper hη
  have hbr := indefiniteQpDenseMultiplierBisection_bracket Hr gr hHrSymm hα.le 0 upper L
  have heμ : μ = (indefiniteQpMultiplierBisection (toLp 2 gr) T hT (1 / 4) 0 upper L).2 :=
    congrArg Prod.snd hbr
  have hμSpec : indefiniteQpShiftAccepts (toLp 2 gr) T hT (1 / 4) μ ∧ μstar ≤ μ ∧
      μ - μstar ≤ η := by rw [heμ]; exact hμAbstract
  obtain ⟨hμ, hμstar, hclose⟩ := hμSpec
  have htol := indefiniteQpShiftTolerance_sufficient (n := Fin n) hε hΔ.le
    (show 0 < r by dsimp [r]; omega)
  simp only [Fintype.card_fin] at htol
  change η ≤ Δ / ν ∧ η ≤ Δ / (24 * ν) ∧ η * (1 + 12 * Real.sqrt (r : ℝ)) ≤ Δ / (2 * ν) at htol
  by_cases hlo : μ * (1 / 4) < Δ / ν
  · have hAt : toEuclideanCLM (n := Fin r) (𝕜 := ℝ) (Hr + μ • (1 : Matrix (Fin r) (Fin r) ℝ)) =
        T + μ • (1 : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
      toEuclideanCLM_add_smul_one Hr μ
    have hGD : (Hr + μ • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
      rw [posDef_iff_isSymmetricCoercive]
      change ((toEuclideanCLM (n := Fin r) (𝕜 := ℝ) _ :
        EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) :
        EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)).IsSymmetricCoercive
      rw [hAt]
      exact (isSymmetricCoercive_add_smul_iff (hH := hT) μ).mpr hμ.1
    obtain ⟨X, hX, hrawv, _⟩ := indefiniteQpDenseCorrectionSolves_spec Hr gr μ hGD
    obtain ⟨i, hi, _⟩ := indefiniteQpDenseCorrectionIndex_spec X
    let v : Fin r → ℝ := fun j ↦ X j 0
    let d := N *ᵥ v
    have hstat : (T + μ • (1 : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)))
        (toLp 2 v) = -(toLp 2 gr : EuclideanSpace ℝ (Fin r)) := by
      rw [← hAt, toEuclideanCLM_toLp, hrawv, toLp_neg]
    have hv : ‖(toLp 2 v : EuclideanSpace ℝ (Fin r))‖ ≤ 1 / 4 :=
      ((step_spec (hH := hT) hμ.1).2 _ hstat) ▸ hμ.2
    have hd := (indefiniteQpBallStep_reduction hN H g (1 / 4) v).1.mpr hv
    rw [hHr, hgr] at hrawv
    obtain ⟨y0, hy0⟩ := indefiniteQpKernelFrame_exists_shiftMultiplier hN hrawv
    let residual := (H + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ d + g
    have hrow : ∃ y : Fin m → ℝ, Bᵀ *ᵥ y = residual := by
      refine ⟨y0, ?_⟩
      change (H + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ d - Bᵀ *ᵥ y0 = -g at hy0
      change Bᵀ *ᵥ y0 = (H + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ d + g
      rw [sub_eq_iff_eq_add.mp hy0]
      abel
    have hB : Function.Surjective B.mulVec := by
      intro c'
      obtain ⟨a, ha⟩ := hA c'
      let a' : Fin n → ℝ := fun j ↦ a j / x j
      have h := show diagonal x *ᵥ a' = a from by
        funext j
        simp only [mulVec_diagonal, a']
        field_simp [(hxpos j).ne']
      exact ⟨a', by rw [show B = A * diagonal x from rfl, ← mulVec_mulVec, h, ha]⟩
    obtain ⟨y, hyrec, hy⟩ := indefiniteQpDenseRecoverMultiplier_spec B residual hB hrow
    have hp : H *ᵥ d + g - Bᵀ *ᵥ y = -μ • d := by
      rw [hy]
      change H *ᵥ d + g - ((H + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ d + g) = -μ • d
      rw [add_mulVec, smul_mulVec, one_mulVec, neg_smul]
      abel
    have hμnonneg := hmul.nonneg.trans hμstar
    have hparam : 2 * (Fintype.card (Fin n) : ℝ) ^ 2 *
        ((Fintype.card (Fin n) : ℝ) + Real.sqrt (Fintype.card (Fin n) : ℝ)) ≤ ε * ν := by
      dsimp [ν, indefiniteQpWeight]
      apply le_of_eq
      field_simp
    have hΔrange : Δ ≤ (Fintype.card (Fin n) : ℝ) ^ 2 *
        (quadraticProgramMaxValue Q A b c - quadraticProgramMinValue Q A b c) := by
      simpa only [Fintype.card_fin] using hΔle
    have hs' := indefiniteQpTrial_approxKKT_of_residual_lt (y := y) hx hxpos hν hε (by norm_num)
      (by positivity : 0 < (Fintype.card (Fin n) : ℝ) ^ 2) hrange hparam hΔ hΔrange hd (by
        dsimp only
        change ‖(toLp 2 (H *ᵥ d + g - Bᵀ *ᵥ y) : EuclideanSpace ℝ (Fin n))‖ < Δ / ν
        rw [hp, toLp_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hμnonneg]
        exact (mul_le_mul_of_nonneg_left hd.2 hμnonneg).trans_lt hlo)
    exact ⟨X, i, residual, indefiniteQpTrial x d, some y,
      ⟨hX, hi, Or.inl ⟨hlo, y, rfl, rfl, hyrec, rfl⟩⟩, hs'.2⟩
  · have hlarge : 3 * (Δ / ν) ≤ μstar := by
      linarith only [le_of_not_gt hlo, hclose.trans htol.1]
    have hwell : η ≤ μstar / 72 := htol.2.1.trans (by
      rw [show Δ / (24 * ν) = (Δ / ν) / 24 by ring]
      linarith only [hlarge])
    have hnear : η * (1 + 12 * Real.sqrt (r : ℝ)) ≤ μstar / 6 := htol.2.2.trans (by
      rw [show Δ / (2 * ν) = (Δ / ν) / 2 by ring]
      linarith only [hlarge])
    obtain ⟨X, i, hX, hi, hdred, hredError⟩ :=
      indefiniteQpDenseCorrection_selects_sufficient Hr gr hHrSymm hα hη hwa hclose hwell hnear
        (show IsTrustRegionMultiplier (toLp 2 gr) T (1 / 4) (toLp 2 w) μstar by
          simpa only [w, toLp_ofLp] using hmul) hμ
    let zred := (indefiniteQpDenseBestBoundaryTrial Hr gr
      (fun j ↦ X j 0) (fun j ↦ X j i.succ) (1 / 4)).1
    let d := N *ᵥ zred
    have hd := (indefiniteQpBallStep_reduction hN H g (1 / 4) zred).1.mpr hdred
    have htrial := indefiniteQpTrial_feasible hx hxpos (by norm_num) hd
    have hgap' := hgap _ htrial.1 htrial.2
    have hmeasure : 3 / 4 ≤ (ν / Δ) * (μstar * (1 / 4)) := by
      have h := mul_le_mul_of_nonneg_left hlarge (div_nonneg hν.le hΔ.le)
      have he : (ν / Δ) * (3 * (Δ / ν)) = 3 := by field_simp
      rw [he] at h
      linarith only [h]
    have hmod (a : Fin r → ℝ) : quadraticProgramObjective H g (N *ᵥ a) =
        quadraticProgramObjective Hr gr a := by
      simpa only [← hHr, ← hgr] using (indefiniteQpBallStep_reduction hN H g (1 / 4) a).2
    have herr : quadraticProgramObjective H g d - quadraticProgramObjective H g (N *ᵥ w) ≤
        (1 / 4 : ℝ) ^ 2 * μstar / 6 := by
      change quadraticProgramObjective H g (N *ᵥ zred) - _ ≤ _
      rwa [hmod, hmod]
    exact ⟨X, i, 0, indefiniteQpTrial x d, none,
      ⟨hX, hi, Or.inr ⟨le_of_not_gt hlo, rfl, rfl, rfl⟩⟩,
      ⟨htrial.1, htrial.2,
        indefiniteQpPotential_approxStep_le hQ hxpos hν hΔ hgap' hfull hmeasure hd herr⟩⟩

end Ye
