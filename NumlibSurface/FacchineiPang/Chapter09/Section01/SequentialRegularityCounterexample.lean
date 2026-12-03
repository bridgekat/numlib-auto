/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.UniformNear
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.SequentialRegularity

/-!
# Ordinary sequential Fischer–Burmeister regularity can fail on a subsequence
-/

open Bornology Complementarity ContinuousLinearMap Filter InnerProductSpace Metric Set Topology
open Numlib.Optimization

namespace FacchineiPang.Chapter09

local notation "E" => EuclideanSpace ℝ (Fin 1)

private noncomputable def line : E ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)

private theorem line_apply (x : E) : line x = x 0 := rfl

private theorem line_symm_apply (t : ℝ) : line.symm t 0 = t := by
  rw [← line_apply, line.apply_symm_apply]

private noncomputable def scalarField (t : ℝ) := -(t ^ 3 + t + 2) / 2

private noncomputable def scalarSlope (t : ℝ) := -(3 * t ^ 2 + 1) / 2

private noncomputable def alternatingField (x : E) : E := line.symm (scalarField (line x))

private noncomputable def alternatingPoints (k : ℕ) : E :=
  if k % 2 = 0 then 0 else line.symm (-1)

private theorem scalarField_hasDerivAt (t : ℝ) :
    HasDerivAt scalarField (scalarSlope t) t := by
  convert ((((hasDerivAt_id t).pow 3).add (hasDerivAt_id t)).add_const 2).neg.div_const 2 using 1
  · funext t
    rfl
  · norm_num [scalarSlope]

private theorem alternatingField_contDiff : ContDiff ℝ 1 alternatingField := by
  have hp : ContDiff ℝ 1 scalarField := by
    unfold scalarField
    fun_prop
  exact line.symm.toContinuousLinearMap.contDiff.comp
    (hp.comp line.toContinuousLinearMap.contDiff)

private theorem alternatingField_fderiv (x : E) :
    fderiv ℝ alternatingField x = scalarSlope (line x) • ContinuousLinearMap.id ℝ E := by
  have hd := line.symm.toContinuousLinearMap.hasFDerivAt.comp x
    ((scalarField_hasDerivAt (line x)).hasFDerivAt.comp x line.toContinuousLinearMap.hasFDerivAt)
  refine hd.fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro w
  change line.symm (line w • scalarSlope (line x)) = scalarSlope (line x) • w
  rw [smul_eq_mul, mul_comm]
  change line.symm (scalarSlope (line x) • line w) = _
  rw [map_smul, line.symm_apply_apply]

private theorem alternatingField_apply (x : E) : alternatingField x 0 = scalarField (x 0) := by
  rw [alternatingField, line_symm_apply, line_apply]

private theorem two_stationary_merit_values
    (t : E) (ht : t = 0 ∨ t = line.symm (-1)) :
    fischerBurmeisterResidual alternatingField t 0 = 2 ∧
      gradient (fischerBurmeisterMerit alternatingField) t = 0 ∧
      fischerBurmeisterMerit alternatingField t = 2 := by
  have hres : fischerBurmeisterResidual alternatingField t 0 = 2 := by
    rcases ht with rfl | rfl <;>
      norm_num [alternatingField_apply, line_symm_apply, scalarField, fischerBurmeister]
  refine ⟨hres, ?_, ?_⟩
  · apply (ext_iff_inner_right (𝕜 := ℝ)).mpr
    intro d
    rw [inner_gradient_left, inner_zero_left,
      fischerBurmeisterMerit_fderiv_apply
        (alternatingField_contDiff.differentiable one_ne_zero t)
        (fun i => isFischerBurmeisterWeights_weights (t i, alternatingField t i)),
      Fin.sum_univ_one, alternatingField_fderiv]
    rcases ht with rfl | rfl <;>
      norm_num [fischerBurmeisterWeights, fischerBurmeisterRadius, alternatingField_apply,
        line_apply, line_symm_apply, scalarSlope, scalarField, PiLp.smul_apply,
        fischerBurmeister]
    all_goals ring
  · rw [fischerBurmeisterMerit_eq_sum, Fin.sum_univ_one,
      ← fischerBurmeisterResidual_apply, hres]
    norm_num

private theorem adjoint_alternatingField_apply (x z : E) :
    ((fderiv ℝ alternatingField x).adjoint z) 0 = scalarSlope (x 0) * z 0 := by
  rw [alternatingField_fderiv, map_smulₛₗ, adjoint_id]
  simp only [line_apply, conj_trivial, smul_apply, id_apply, PiLp.smul_apply, smul_eq_mul]

private theorem alternatingPoints_even (k : ℕ) : alternatingPoints (2 * k) = 0 := by
  unfold alternatingPoints
  split_ifs with h
  · rfl
  · omega

private theorem alternatingPoints_odd (k : ℕ) : alternatingPoints (2 * k + 1) = line.symm (-1) := by
  unfold alternatingPoints
  split_ifs with h
  · omega
  · rfl

/-- Ordinary sequential Fischer–Burmeister regularity is not inherited
by subsequences. The sequence alternates between two stationary
nonsolutions of the same polynomial field, with constant positive merit
and distinct Jacobians. Thus the gradient-to-merit step in the printed
proof of **Theorem 9.1.19** of [facchinei2003finite] needs a condition
that controls the additional subsequence extraction. -/
theorem theorem_9_1_19_sequentialRegularity_not_subsequenceStable :
    ∃ (F : E → E) (x : ℕ → E), ContDiff ℝ 1 F ∧
      UniformlyContinuousNearSet (fderiv ℝ F) (range x) ∧
      IsBounded (fderiv ℝ F '' range x) ∧
      HasFischerBurmeisterConstantSignPattern F x ∧
      (∀ k, fischerBurmeisterResidual F (x k) 0 = 2 ∧
        gradient (fischerBurmeisterMerit F) (x k) = 0 ∧ fischerBurmeisterMerit F (x k) = 2) ∧
      IsFischerBurmeisterSequentiallyRegular F x ∧
      ¬ IsFischerBurmeisterSequentiallyRegular F (fun k => x (2 * k)) := by
  let F := alternatingField
  let x := alternatingPoints
  have hx (k : ℕ) : x k = 0 ∨ x k = line.symm (-1) := by
    unfold x alternatingPoints
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hsta (k : ℕ) := two_stationary_merit_values (x k) (hx k)
  have hdf : Continuous (fderiv ℝ F) := alternatingField_contDiff.continuous_fderiv one_ne_zero
  have hU : UniformlyContinuousNearSet (fderiv ℝ F) (range x) := by
    intro ε hε
    obtain ⟨r, hr, h₁⟩ := Metric.continuousAt_iff.mp (hdf.continuousAt (x := (0 : E))) ε hε
    obtain ⟨s, hs, h₂⟩ := Metric.continuousAt_iff.mp (hdf.continuousAt (x := line.symm (-1))) ε hε
    refine ⟨min (r / 2) (s / 2), lt_min (half_pos hr) (half_pos hs), ?_⟩
    rintro _ ⟨k, rfl⟩ y hy
    rcases hx k with h | h
    · rw [h] at hy ⊢
      exact (h₁ (hy.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr)))).le
    · rw [h] at hy ⊢
      exact (h₂ (hy.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hs)))).le
  have hJ : IsBounded (fderiv ℝ F '' range x) := by
    refine ((finite_singleton (fderiv ℝ F (line.symm (-1)))).insert
      (fderiv ℝ F 0)).isBounded.subset ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rcases hx k with h | h
    · simp [h]
    · simp [h]
  have hpat : HasFischerBurmeisterConstantSignPattern F x := by
    intro k i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    rw [show fischerBurmeisterResidual F (x k) 0 = 2 from (hsta k).1,
      show fischerBurmeisterResidual F (x 0) 0 = 2 from (hsta 0).1]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  have heM : StrictMono (fun k : ℕ => 2 * k) := by intro a b h; dsimp; omega
  have hoM : StrictMono (fun k : ℕ => 2 * k + 1) := by intro a b h; dsimp; omega
  have hEven (k : ℕ) (z : E) :
      ((fderiv ℝ F (x (2 * k))).adjoint z) 0 = -(1 / 2) * z 0 := by
    dsimp only [F, x]
    rw [adjoint_alternatingField_apply, alternatingPoints_even]
    norm_num [scalarSlope]
  have hOdd (k : ℕ) (z : E) :
      ((fderiv ℝ F (x (2 * k + 1))).adjoint z) 0 = -2 * z 0 := by
    dsimp only [F, x]
    rw [adjoint_alternatingField_apply, alternatingPoints_odd, line_symm_apply]
    norm_num [scalarSlope]
  refine ⟨F, x, alternatingField_contDiff, hU, hJ, hpat, hsta, ?_, ?_⟩
  · intro z v zlim vlim hz hv _ _ hlo hsum
    let proj : E →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hz₀ := proj.continuous.continuousAt.tendsto.comp hz
    have hv₀ := proj.continuous.continuousAt.tendsto.comp hv
    have hs₀ := proj.continuous.continuousAt.tendsto.comp hsum
    have heqE : vlim 0 + (-(1 / 2)) * zlim 0 = 0 := by
      have h₁ : Tendsto (fun k => v (2 * k) 0 + (-(1 / 2)) * z (2 * k) 0)
          atTop (𝓝 (vlim 0 + (-(1 / 2)) * zlim 0)) :=
        (hv₀.comp heM.tendsto_atTop).add ((hz₀.comp heM.tendsto_atTop).const_mul _)
      have h₂ : Tendsto (fun k => v (2 * k) 0 + (-(1 / 2)) * z (2 * k) 0)
          atTop (𝓝 0) := by
        refine (hs₀.comp heM.tendsto_atTop).congr fun k => ?_
        change v (2 * k) 0 + ((fderiv ℝ F (x (2 * k))).adjoint (z (2 * k))) 0 = _
        rw [hEven]
      exact tendsto_nhds_unique h₁ h₂
    have heqO : vlim 0 + (-2) * zlim 0 = 0 := by
      have h₁ : Tendsto (fun k => v (2 * k + 1) 0 + (-2) * z (2 * k + 1) 0)
          atTop (𝓝 (vlim 0 + (-2) * zlim 0)) :=
        (hv₀.comp hoM.tendsto_atTop).add ((hz₀.comp hoM.tendsto_atTop).const_mul _)
      have h₂ : Tendsto (fun k => v (2 * k + 1) 0 + (-2) * z (2 * k + 1) 0)
          atTop (𝓝 0) := by
        refine (hs₀.comp hoM.tendsto_atTop).congr fun k => ?_
        change v (2 * k + 1) 0 + ((fderiv ℝ F (x (2 * k + 1))).adjoint (z (2 * k + 1))) 0 = _
        rw [hOdd]
      exact tendsto_nhds_unique h₁ h₂
    have hz0 : zlim = 0 := by ext i; fin_cases i; change zlim 0 = 0; linarith
    have hv0 : vlim = 0 := by ext i; fin_cases i; change vlim 0 = 0; linarith
    obtain ⟨δ, hδ, hlow⟩ := hlo
    have h0 : Tendsto (fun k => ‖v k‖ + ‖z k‖) atTop (𝓝 0) := by
      simpa only [hz0, hv0, norm_zero, zero_add] using hv.norm.add hz.norm
    exact hδ.not_ge (ge_of_tendsto h0 hlow)
  · intro h
    let z : E := line.symm (-2)
    let v : E := line.symm (-1)
    have hzs : z 0 = -2 := line_symm_apply _
    have hvs : v 0 = -1 := line_symm_apply _
    have hzn : 0 < ‖z‖ := by
      apply norm_pos_iff.mpr
      intro he
      rw [he] at hzs
      norm_num at hzs
    have hs (k : ℕ) : HasFischerBurmeisterSequentialSigns (fischerBurmeisterResidual F (x k)) z ∧
        HasFischerBurmeisterSequentialSigns (fischerBurmeisterResidual F (x k)) v := by
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> intro j
      all_goals
        have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
        subst j
        simp only [F, (hsta k).1, hzs, hvs]
        norm_num
    refine h (fun _ => z) (fun _ => v) z v tendsto_const_nhds tendsto_const_nhds
      (fun k => hs (2 * k)) ?_ ⟨‖z‖, hzn, Eventually.of_forall fun _ =>
      le_add_of_nonneg_left (norm_nonneg v)⟩ ?_
    · intro j ε hε
      have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
      subst j
      exact Eventually.of_forall fun k => by rw [hEven, hzs]; norm_num; linarith
    · refine tendsto_const_nhds.congr fun k => ?_
      ext j
      fin_cases j
      change 0 = v 0 + ((fderiv ℝ F (x (2 * k))).adjoint z) 0
      rw [hEven, hzs, hvs]
      norm_num

end FacchineiPang.Chapter09
