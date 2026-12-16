/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Differential
import Numlib.Analysis.Variational.Inequality.Complementarity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# A stationary sequence with nonvanishing Fischer–Burmeister merit

Source: [facchinei2003finite], Volume II, Exercise 9.5.15, printed page 881.
-/

open Complementarity Filter InnerProductSpace Numlib.Optimization Topology

namespace FacchineiPang.Chapter09

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "vec" => WithLp.toLp 2

private noncomputable def q (t : ℝ) : ℝ := ((t - 1) ^ 2 + 1)⁻¹ - 1

/-- The field in the sequential regularity example. -/
noncomputable def sequentialExampleField (x : E) : E :=
  vec ![1, q (x 0 + x 1)]

/-- The nonsolution tail of the sequence in Exercise 9.5.15. -/
noncomputable def sequentialExamplePath (k : ℕ) : E := vec ![0, (k : ℝ) + 2]

private noncomputable def row (v : E) : E := vec ![0, v 0 + v 1]

private noncomputable def rowCLM : E →L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![0, EuclideanSpace.proj 0 + EuclideanSpace.proj 1])

private theorem row_eq (v : E) : rowCLM v = row v := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> rfl

private noncomputable def qD (t : ℝ) : ℝ := -(2 * (t - 1)) / ((t - 1) ^ 2 + 1) ^ 2

private theorem q_lt_zero {t : ℝ} (ht : t ≠ 1) : q t < 0 := by
  have h : 1 < (t - 1) ^ 2 + 1 := by
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht)]
  unfold q
  exact sub_neg.mpr (by simpa only [one_div] using ((div_lt_one (zero_lt_one.trans h)).mpr h))

private theorem hasFDerivAt_sequentialExampleField (x : E) :
    HasFDerivAt sequentialExampleField (qD (x 0 + x 1) • rowCLM) x := by
  have hq (t : ℝ) : HasDerivAt q (qD t) t := by
    have h := ((((hasDerivAt_id t).sub_const 1).pow 2).add_const 1).inv
      (by change (t - 1) ^ 2 + 1 ≠ 0; positivity)
    convert h.sub_const 1 using 1
    · rfl
    · simp [qD]
  let P : E →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1
  have h := (hq (x 0 + x 1)).comp_hasFDerivAt x P.hasFDerivAt
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  have hcoord (i : Fin 2) : HasFDerivAt (fun y : E ↦ ![1, q (y 0 + y 1)] i)
      (![0, qD (x 0 + x 1) • P] i) x := by
    fin_cases i
    · exact hasFDerivAt_const _ _
    · exact h
  have hd := L.hasFDerivAt.comp x (hasFDerivAt_pi.mpr hcoord)
  convert hd using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [L, P, rowCLM, PiLp.smul_apply, smul_eq_mul, mul_add]

/-- The printed field has the unique solution `(0, 1)`. -/
theorem exercise_9_5_15_unique (x : E) :
    IsNonlinearSolution sequentialExampleField x ↔ x = vec ![0, 1] := by
  rw [isNonlinearSolution_iff]
  constructor
  · intro h
    have h0 : x 0 = 0 := by
      have hh := (h 0).2.2
      change x 0 * 1 = 0 at hh
      rwa [mul_one] at hh
    have h1 : x 1 = 1 := by
      have hh : 0 ≤ q (x 0 + x 1) := (h 1).2.1
      rw [h0, zero_add] at hh
      by_contra hn
      exact (q_lt_zero hn).not_ge hh
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro rfl
    intro i
    fin_cases i <;> norm_num [sequentialExampleField, q]

private theorem path_parameter_tendsto :
    Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
  tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop

private theorem qD_path_tendsto : Tendsto (fun k : ℕ ↦ qD ((k : ℝ) + 2)) atTop (𝓝 0) := by
  have hk : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2 - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (by
      simpa only [sub_eq_add_neg] using
        (tendsto_atTop_add_const_right atTop (-1 : ℝ) path_parameter_tendsto))
  have hl : Tendsto (fun k : ℕ ↦ (-2 : ℝ) * (((k : ℝ) + 2 - 1)⁻¹) ^ 3 /
      (1 + (((k : ℝ) + 2 - 1)⁻¹) ^ 2) ^ 2) atTop (𝓝 0) := by
    have hden : Tendsto (fun k : ℕ ↦ (1 + (((k : ℝ) + 2 - 1)⁻¹) ^ 2) ^ 2)
        atTop (𝓝 (1 : ℝ)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hk.pow 2)).pow 2
    have h := ((hk.pow 3).const_mul (-2 : ℝ)).div hden one_ne_zero
    change Tendsto (fun k : ℕ ↦ (-2 : ℝ) * (((k : ℝ) + 2 - 1)⁻¹) ^ 3 /
      (1 + (((k : ℝ) + 2 - 1)⁻¹) ^ 2) ^ 2) atTop (𝓝 ((-2 : ℝ) * 0 ^ 3 / 1)) at h
    simpa only [zero_pow (by decide : 3 ≠ 0), mul_zero, zero_div] using h
  apply hl.congr
  intro k
  have h : 0 < (k : ℝ) + 2 - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold qD
  field_simp

private theorem fderiv_path (k : ℕ) :
    fderiv ℝ sequentialExampleField (sequentialExamplePath k) = qD ((k : ℝ) + 2) • rowCLM := by
  rw [(hasFDerivAt_sequentialExampleField _).fderiv]
  change qD (0 + ((k : ℝ) + 2)) • rowCLM = _
  rw [zero_add]

private theorem fderiv_path_tendsto :
    Tendsto (fun k ↦ fderiv ℝ sequentialExampleField (sequentialExamplePath k)) atTop (𝓝 0) := by
  simpa only [fderiv_path, zero_smul] using qD_path_tendsto.smul (tendsto_const_nhds (x := rowCLM))

private theorem path_second_sign (k : ℕ) :
    sequentialExampleField (sequentialExamplePath k) 1 < 0 := by
  change q (0 + ((k : ℝ) + 2)) < 0
  rw [zero_add]
  apply q_lt_zero
  intro he
  linarith only [he, Nat.cast_nonneg (α := ℝ) k]

/-- The auxiliary sequences for Exercise 9.5.15 satisfy the sequential
regularity tests on the nonsolution tail `(0, k + 2)`. The last two
limits give both the printed Jacobian expression and the adjoint
expression in the sequential regularity definition. -/
theorem exercise_9_5_15_auxiliary_sequences :
    let x := sequentialExamplePath
    ∃ z v : ℕ → E, ∃ zlim vlim : E,
      Tendsto z atTop (𝓝 zlim) ∧ Tendsto v atTop (𝓝 vlim) ∧
      (∀ k, x k 0 = 0 ∧ 0 < sequentialExampleField (x k) 0 ∧
        sequentialExampleField (x k) 1 < 0) ∧
      (∀ k, z k 0 = 0 ∧ v k 0 = 0 ∧ z k 1 < 0 ∧ v k 1 < 0) ∧
      (∀ k i, z k i * ((fderiv ℝ sequentialExampleField (x k)).adjoint (z k)) i ≤ 0) ∧
      (∀ k, 1 ≤ ‖v k‖ + ‖z k‖) ∧
      Tendsto (fun k ↦ v k + fderiv ℝ sequentialExampleField (x k) (z k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ v k + (fderiv ℝ sequentialExampleField (x k)).adjoint (z k))
        atTop (𝓝 0) := by
  intro x
  let zm : E := vec ![0, -1]
  let z : ℕ → E := fun _ ↦ zm
  let v : ℕ → E := fun k ↦ vec ![0, -((k : ℝ) + 1)⁻¹]
  have hv : Tendsto v atTop (𝓝 0) := by
    have he : v = fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • zm := by
      funext k
      apply WithLp.ofLp_injective 2
      funext i
      fin_cases i <;> simp [v, zm, PiLp.smul_apply, smul_eq_mul]
    rw [he]
    simpa only [zero_smul, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
          |>.smul (tendsto_const_nhds (x := zm)))
  refine ⟨z, v, zm, 0, tendsto_const_nhds, hv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨rfl, zero_lt_one, path_second_sign k⟩
  · intro k
    exact ⟨rfl, rfl, by norm_num [z, zm], neg_neg_of_pos (by positivity)⟩
  · intro k i
    fin_cases i
    · change (0 : ℝ) * _ ≤ 0
      rw [zero_mul]
    · let e : E := vec ![0, 1]
      have hcoord (w : E) : inner ℝ w e = w 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [e]
      have he := (fderiv ℝ sequentialExampleField (sequentialExamplePath k)).adjoint_inner_left e zm
      rw [hcoord, fderiv_path, smul_apply, row_eq] at he
      have hJ : ((fderiv ℝ sequentialExampleField (sequentialExamplePath k)).adjoint zm) 1 =
          -qD ((k : ℝ) + 2) := by
        rw [fderiv_path, he, PiLp.inner_apply, Fin.sum_univ_two]
        simp [zm, e, row, PiLp.smul_apply, smul_eq_mul]
      change (-1 : ℝ) *
        ((fderiv ℝ sequentialExampleField (sequentialExamplePath k)).adjoint zm) 1 ≤ 0
      rw [hJ]
      simp only [neg_mul, one_mul, neg_neg]
      have ht : 0 ≤ (k : ℝ) + 2 - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg zero_le_two ht)) (sq_nonneg _)
  · intro k
    have h := PiLp.norm_apply_le (z k) 1
    have he : ‖(z k) 1‖ = 1 := by norm_num [z, zm]
    rw [he] at h
    exact h.trans (le_add_of_nonneg_left (norm_nonneg _))
  · have h := (ContinuousLinearMap.apply ℝ E zm).continuous.continuousAt.tendsto.comp
      fderiv_path_tendsto
    simpa only [Function.comp_apply, ContinuousLinearMap.apply_apply,
      zero_apply, add_zero] using hv.add h
  · let Adj : (E →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] E) := ContinuousLinearMap.adjoint
    have h := Adj.continuous.continuousAt.tendsto.comp fderiv_path_tendsto
    rw [map_zero] at h
    have h' := (ContinuousLinearMap.apply ℝ E zm).continuous.continuousAt.tendsto.comp h
    simpa only [Adj, Function.comp_apply, ContinuousLinearMap.apply_apply,
      zero_apply, add_zero] using hv.add h'

private theorem q_path_tendsto :
    Tendsto (fun k : ℕ ↦ q ((k : ℝ) + 2)) atTop (𝓝 (-1)) := by
  have hsub : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2 - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) path_parameter_tendsto)
  have hsq := (tendsto_pow_atTop two_ne_zero).comp hsub
  have hden := tendsto_atTop_add_const_right atTop 1 hsq
  simpa only [q, zero_sub, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp hden).sub_const 1

/-- Along the nonsolution tail in Exercise 9.5.15, the merit tends to
one half and its gradient tends to zero. -/
theorem exercise_9_5_15_merit_limits :
    Tendsto (fun k ↦
      gradient (fischerBurmeisterMerit sequentialExampleField) (sequentialExamplePath k))
      atTop (𝓝 0) ∧
    Tendsto (fun k ↦ fischerBurmeisterMerit sequentialExampleField (sequentialExamplePath k))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  let t (k : ℕ) : ℝ := (k : ℝ) + 2
  let b (k : ℕ) : ℝ := q (t k)
  let r (k : ℕ) : ℝ := fischerBurmeisterRadius (t k, b k)
  let ψ (k : ℕ) : ℝ := fischerBurmeister (t k) (b k)
  let A (k : ℕ) : ℝ := t k / r k - 1
  let B (k : ℕ) : ℝ := b k / r k - 1
  have ht : Tendsto t atTop atTop := path_parameter_tendsto
  have hb : Tendsto b atTop (𝓝 (-1)) := q_path_tendsto
  have htp (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have hr_ge (k : ℕ) : t k ≤ r k := by
    apply Real.le_sqrt_of_sq_le
    change t k ^ 2 ≤ t k ^ 2 + b k ^ 2
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono hr_ge ht
  have hden : Tendsto (fun k ↦ r k + t k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_left ((htp k).le.trans (hr_ge k))) ht
  have hrsub : Tendsto (fun k ↦ r k - t k) atTop (𝓝 0) := by
    have h := (hb.pow 2).div_atTop hden
    apply h.congr
    intro k
    apply (div_eq_iff (add_pos ((htp k).trans_le (hr_ge k)) (htp k)).ne').mpr
    have he := fischerBurmeisterRadius_sq (t k, b k)
    change r k ^ 2 = t k ^ 2 + b k ^ 2 at he
    nlinarith only [he]
  have hψ : Tendsto ψ atTop (𝓝 1) := by
    change Tendsto (fun k ↦ r k - t k - b k) atTop (𝓝 1)
    simpa only [zero_sub, neg_neg] using hrsub.sub hb
  have hA : Tendsto A atTop (𝓝 0) := by
    have h := hrsub.neg.div_atTop hr
    apply h.congr
    intro k
    have hp := (htp k).trans_le (hr_ge k)
    change -(r k - t k) / r k = t k / r k - 1
    field_simp
    ring
  have hB : Tendsto B atTop (𝓝 (-1)) := by
    simpa only [zero_sub] using (hb.div_atTop hr).sub_const 1
  let c (k : ℕ) : ℝ := ψ k * B k * qD (t k)
  let v (k : ℕ) : ℝ := ψ k * A k
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa only [mul_zero] using (hψ.mul hB).mul qD_path_tendsto
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa only [mul_zero] using hψ.mul hA
  have hp0 : fischerBurmeister 0 1 = 0 :=
    fischerBurmeister_eq_zero_iff.mpr ⟨le_rfl, zero_le_one, zero_mul _⟩
  constructor
  · have hgrad (k : ℕ) :
        gradient (fischerBurmeisterMerit sequentialExampleField) (sequentialExamplePath k) =
          vec ![c k, v k + c k] := by
      apply (ext_iff_inner_right (𝕜 := ℝ)).mpr
      intro d
      rw [inner_gradient_left]
      rw [fischerBurmeisterMerit_fderiv_apply
        (hasFDerivAt_sequentialExampleField _).differentiableAt
        (fun _ ↦ isFischerBurmeisterWeights_weights _) d, Fin.sum_univ_two, fderiv_path]
      have hf0 : fischerBurmeister (sequentialExamplePath k 0)
          (sequentialExampleField (sequentialExamplePath k) 0) = 0 := hp0
      rw [hf0, zero_mul, zero_add, PiLp.inner_apply, Fin.sum_univ_two]
      have hpair : (sequentialExamplePath k 1, sequentialExampleField (sequentialExamplePath k) 1) =
          (t k, b k) := by
        change (t k, q (0 + t k)) = _
        rw [zero_add]
      have hψeq : fischerBurmeister (sequentialExamplePath k 1)
          (sequentialExampleField (sequentialExamplePath k) 1) = ψ k := by
        have h1 := congrArg (fun p : ℝ × ℝ ↦ fischerBurmeister p.1 p.2) hpair
        dsimp only at h1
        exact h1
      rw [hpair, hψeq]
      change ψ k * (A k * d 1 + B k * ((qD (t k) • rowCLM) d) 1) = _
      simp only [smul_apply, row_eq, PiLp.smul_apply, Real.inner_apply, smul_eq_mul]
      have hrow : row d 1 = d 0 + d 1 := rfl
      rw [hrow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
      change ψ k * (A k * d 1 + B k * (qD (t k) * (d 0 + d 1))) =
        c k * d 0 + (v k + c k) * d 1
      dsimp [c, v]
      ring
    simp only [hgrad]
    have hpi : Tendsto (fun k ↦ ![c k, v k + c k]) atTop (𝓝 (0 : Fin 2 → ℝ)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      fin_cases i
      · exact hc
      · change Tendsto (fun k ↦ v k + c k) atTop (𝓝 0)
        simpa only [zero_add] using hv.add hc
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp hpi
  · have he (k : ℕ) :
        fischerBurmeisterMerit sequentialExampleField (sequentialExamplePath k) = ψ k ^ 2 / 2 := by
      rw [fischerBurmeisterMerit_eq_sum, Fin.sum_univ_two]
      change fischerBurmeister 0 1 ^ 2 / 2 + fischerBurmeister (t k) (q (0 + t k)) ^ 2 / 2 = _
      rw [hp0, zero_pow two_ne_zero, zero_div, zero_add, zero_add]
    simpa only [he, one_pow] using (hψ.pow 2).div_const 2

end FacchineiPang.Chapter09
