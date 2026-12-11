/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.PlanarStiffness
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularBubbleEstimator
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectanglePartitionNorm
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PressureApproximation

/-!
# Elman, Silvester and Wathen, Chapter 3: Inverse estimates for cell-centered pressure

This module accompanies Chapter 3 of [elman2014finite]. The local inverse estimate bounds the
size-weighted gradient by the physical fluctuation from cell averages. The polynomial degree and
shape bound are uniform over the family.
-/

open EuclideanSpace MeasureTheory MvPolynomial Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)

private abbrev restrictH1 {U D : Opens V} (hU : U ≤ D) (u : H[D]) : H[U] :=
  restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume hU u

/-- The local inverse estimate bounds the size-weighted gradient by
the physical fluctuation from cell averages. The polynomial degree
and shape bound are uniform over the family. -/
theorem exists_stokesRectangleProjection_inverse_weighted (k : ℕ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (p : H[Ω]) {ρ : ℝ} (_hρ : 1 ≤ ρ),
      (∀ i, (M.cells i).aspect ≤ ρ) →
      (∀ i, ∃ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ k ∧
        fn (restrictH1 (M.cell_le i) p) =ᵐ[μ[(M.cells i).cell]]
          fun x => eval (fun j => x j) q) →
      (∑ i, ((M.cells i).size * gradNorm (restrictH1 (M.cell_le i) p)) ^ 2) ≤
        (C * ρ) ^ 2 * ‖weakDeriv p 0 - stokesRectanglePZeroProjection M (weakDeriv p 0)‖ ^ 2 := by
  obtain ⟨C, hC, hinv⟩ := lemma_1_27_rectangle k
  refine ⟨C + 1, by positivity, ?_⟩
  intro Ω I _ M p ρ hρ ha hpoly
  let q := weakDeriv p 0 - stokesRectanglePZeroProjection M (weakDeriv p 0)
  change _ ≤ ((C + 1) * ρ) ^ 2 * ‖q‖ ^ 2
  rw [poissonRectanglePartition_LpTwo_sq_sum M.toPoissonRectanglePartition q,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let T := M.cells i
  let u := restrictH1 (M.cell_le i) p
  let a := stokesRectanglePressureMean M i (weakDeriv p 0)
  let qi := Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) q
  obtain ⟨v, hv, hvG⟩ := exists_poissonRectangle_centered_H1 T u a
  obtain ⟨P, hP, hrep⟩ := hpoly i
  let R := P - MvPolynomial.C a
  have hdeg : R.totalDegree ≤ k :=
    (totalDegree_sub _ _).trans (max_le hP (by simp))
  have hvR : fn v =ᵐ[μ[T.cell]] (fun x => eval (fun j => x j) R) :=
    hv.trans (hrep.mono fun x hx => by
      change fn u x = eval (fun j => x j) P at hx
      simp [R, hx])
  have heq : poissonVolumeValue v = qi := by
    apply Lp.ext
    have hsub := ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl)
      (Lp.coeFn_sub (weakDeriv p 0) (stokesRectanglePZeroProjection M (weakDeriv p 0)))
    filter_upwards [hv, fn_restrictL (M.cell_le i) p, Lp.coeFn_monoMeasureL _ q,
      hsub, stokesRectanglePZeroProjection_ae_eq_cell M (weakDeriv p 0) i] with x h₁ h₂ h₃ h₄ h₅
    change fn v x = qi x
    rw [h₁, h₂]
    change _ = Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) q x
    rw [h₃]
    change _ = (weakDeriv p 0 - stokesRectanglePZeroProjection M (weakDeriv p 0)) x
    rw [h₄, Pi.sub_apply, h₅]
    rfl
  have hs : 0 < T.size := T.width_pos.trans_le (le_max_left _ _)
  have hasp : 0 ≤ T.aspect := zero_le_one.trans T.one_le_aspect
  have h := poissonGradNorm_le_of_seminorm_inverse v hvR
    (div_nonneg (mul_nonneg hC hasp) hs.le) (hinv T R hdeg)
  rw [hvG, heq] at h
  have hi : T.size * gradNorm u ≤ (C + 1) * ρ * ‖qi‖ := calc
    _ ≤ T.size * (C * T.aspect / T.size * ‖qi‖) := mul_le_mul_of_nonneg_left h hs.le
    _ = C * T.aspect * ‖qi‖ := by field_simp [hs.ne']
    _ ≤ _ := by
      have hcap : C * T.aspect ≤ (C + 1) * ρ := calc
        _ ≤ C * ρ := mul_le_mul_of_nonneg_left (ha i) hC
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (zero_le_one.trans hρ)
      exact mul_le_mul_of_nonneg_right hcap (norm_nonneg _)
  change (T.size * gradNorm u) ^ 2 ≤ ((C + 1) * ρ) ^ 2 * ‖qi‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hs.le (gradNorm_nonneg _)) hi 2

/-- **Lemma 3.16** of [elman2014finite]. The projected pressure fluctuation
controls the mesh size times the gradient of every fixed-degree continuous
piecewise-polynomial pressure on a uniform rectangular grid. -/
theorem lemma_3_16 (k : ℕ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (p : H[Ω]) {ρ h : ℝ}
      (_hρ : 1 ≤ ρ) (_hh : 0 ≤ h),
      (∀ i, (M.cells i).aspect ≤ ρ) → (∀ i, (M.cells i).size = h) →
      (∀ i, ∃ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ k ∧
        fn (restrictH1 (M.cell_le i) p) =ᵐ[μ[(M.cells i).cell]]
          fun x => eval (fun j => x j) q) →
      h * gradNorm p ≤ C * ρ * ‖weakDeriv p 0 -
      stokesRectanglePZeroProjection M (weakDeriv p 0)‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_stokesRectangleProjection_inverse_weighted k
  refine ⟨C, hC, ?_⟩
  intro Ω I _ M p ρ h hρ hh ha hs hp
  have hb := hbound M p hρ ha hp
  simp only [hs, mul_pow, ← Finset.mul_sum] at hb
  rw [poissonRectanglePartition_gradNorm_sq_sum M.toPoissonRectanglePartition p] at hb
  apply (sq_le_sq₀ (mul_nonneg hh (gradNorm_nonneg _)) (by positivity)).mp
  simpa only [mul_pow] using hb

/-- The projected-pressure inverse estimate applies to the actual
fitted, conforming bilinear pressure space. -/
theorem exists_stokesRectangleQ1Projection_inverse :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      (M : PoissonRectangleQ1Mesh Ω I) (p : M.q1Space) {ρ h : ℝ}
      (_hρ : 1 ≤ ρ) (_hh : 0 ≤ h),
      (∀ i, (M.cells i).aspect ≤ ρ) → (∀ i, (M.cells i).size = h) →
      h * gradNorm (p : H[Ω]) ≤ C * ρ *
        ‖weakDeriv (p : H[Ω]) 0 - stokesRectanglePZeroProjection M (weakDeriv (p : H[Ω]) 0)‖ := by
  obtain ⟨C, hC, h⟩ := lemma_3_16 2
  refine ⟨C, hC, ?_⟩
  intro Ω I _ M p ρ hsize hρ hh ha hs
  exact h M p hρ hh ha hs (poissonRectangleQ1_restrict_polynomial M p)

end
end ElmanSilvesterWathen.Chapter03
