/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.ClarkeChain
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Smooth
import Numlib.Optimization.FischerBurmeister.Differential
import Numlib.Nonlinear.Newton.SemismoothModels

/-!
# Clarke derivative coefficients of the Fischer–Burmeister function
-/

open Filter Set Topology

namespace Numlib.Optimization

local notation "fb" => (fun p : ℝ × ℝ => fischerBurmeister (Prod.fst p) (Prod.snd p))

private theorem not_differentiableAt_fischerBurmeister_zero :
    ¬ DifferentiableAt ℝ fb 0 := by
  intro h
  obtain ⟨_, hLip⟩ := exists_lipschitzWith_fischerBurmeister
  have hb := hLip.hasBouligandDerivativeAt_zero_of_posHomogeneous fischerBurmeister_posHomogeneous
  have hdir (v : ℝ × ℝ) : fderiv ℝ fb 0 v = fb v := by
    have he := (h.hasFDerivAt.hasRightLineDerivAt v).bouligandDerivative_eq
    exact he.symm.trans (hb.2 v).bouligandDerivative_eq
  have h₁ := hdir (1, 0)
  have h₂ := hdir (-(1, 0))
  rw [map_neg, h₁] at h₂
  norm_num [fischerBurmeister] at h₂

private theorem fischerBurmeisterLinear_coefficients (L : (ℝ × ℝ) →L[ℝ] ℝ) :
    fischerBurmeisterLinear (L (1, 0), L (0, 1)) = L := by
  apply ContinuousLinearMap.ext
  intro p
  rw [fischerBurmeisterLinear_apply]
  have hp : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  conv_rhs => rw [hp, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

private theorem continuous_coefficients :
    Continuous (fun L : (ℝ × ℝ) →L[ℝ] ℝ => (L (1, 0), L (0, 1))) :=
  (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.prodMk
    (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous

private theorem convex_fischerBurmeisterLinear_image (p : ℝ × ℝ) :
    Convex ℝ {L : (ℝ × ℝ) →L[ℝ] ℝ | ∃ w, IsFischerBurmeisterWeights p w ∧
      L = fischerBurmeisterLinear w} := by
  intro L hL M hM a b ha hb hab
  obtain ⟨u, hu, rfl⟩ := hL
  obtain ⟨v, hv, rfl⟩ := hM
  refine ⟨a • u + b • v, ?_, ?_⟩
  · refine ⟨?_, fun hp => ?_⟩
    · have hsq (r s : ℝ) : (a * r + b * s)^2 ≤ a * r^2 + b * s^2 := by
        have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (r - s))
        have he : a * r^2 + b * s^2 - (a * r + b * s)^2 = a * b * (r - s)^2 := by
          rw [show b = 1 - a by linarith only [hab]]
          ring
        linarith only [h, he]
      have h₁ : (a • u + b • v).1 + 1 = a * (u.1 + 1) + b * (v.1 + 1) := by
        change a * u.1 + b * v.1 + 1 = _
        nlinarith only [hab]
      have h₂ : (a • u + b • v).2 + 1 = a * (u.2 + 1) + b * (v.2 + 1) := by
        change a * u.2 + b * v.2 + 1 = _
        nlinarith only [hab]
      rw [h₁, h₂]
      have hpu := mul_le_mul_of_nonneg_left hu.1 ha
      have hpv := mul_le_mul_of_nonneg_left hv.1 hb
      linarith only [add_le_add (hsq (u.1 + 1) (v.1 + 1)) (hsq (u.2 + 1) (v.2 + 1)),
        hpu, hpv, hab]
    · rw [hu.2 hp, hv.2 hp, ← add_smul, hab, one_smul]
  · apply ContinuousLinearMap.ext
    intro p
    change a * (u.1 * p.1 + u.2 * p.2) + b * (v.1 * p.1 + v.2 * p.2) =
      (a * u.1 + b * v.1) * p.1 + (a * u.2 + b * v.2) * p.2
    ring

/-- The scalar Fischer–Burmeister Clarke derivatives are determined by
the ordinary weights away from zero and by shifted-disk weights at zero. -/
theorem clarkeJacobianWithin_fischerBurmeister_subset {U : Set (ℝ × ℝ)} {p : ℝ × ℝ} :
    clarkeJacobianWithin fb U p ⊆
      {L | ∃ w, IsFischerBurmeisterWeights p w ∧ L = fischerBurmeisterLinear w} := by
  apply convexHull_min _ (convex_fischerBurmeisterLinear_image p)
  rintro L ⟨x, hx, hxt, hLt⟩
  let w (J : (ℝ × ℝ) →L[ℝ] ℝ) := (J (1, 0), J (0, 1))
  refine ⟨w L, ?_, (fischerBurmeisterLinear_coefficients L).symm⟩
  have hw := continuous_coefficients.continuousAt.tendsto.comp hLt
  have hx₀ (k : ℕ) : x k ≠ 0 := by
    intro h
    exact not_differentiableAt_fischerBurmeister_zero (h ▸ (hx k).2)
  have he (k : ℕ) : w (fderiv ℝ fb (x k)) = fischerBurmeisterWeights (x k) := by
    rw [(hasFDerivAt_fischerBurmeister (hx₀ k)).fderiv]
    ext <;> simp [w]
  change Tendsto (fun k => w (fderiv ℝ fb (x k))) atTop (𝓝 (w L)) at hw
  simp_rw [he] at hw
  constructor
  · let D (q : ℝ × ℝ) := (q.1 + 1)^2 + (q.2 + 1)^2
    have hc : Continuous D := by unfold D; fun_prop
    exact le_of_tendsto (hc.continuousAt.tendsto.comp hw)
      (Eventually.of_forall fun k => (isFischerBurmeisterWeights_weights (x k)).1)
  · intro hp
    exact tendsto_nhds_unique hw ((continuousAt_fischerBurmeisterWeights hp).tendsto.comp hxt)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A pair of smooth inputs gives each generalized derivative row by composing
an admissible Fischer–Burmeister linear functional with the pair derivative. -/
theorem clarkeJacobianWithin_fischerBurmeister_comp_subset
    {p : E → ℝ × ℝ} (hp : ContDiff ℝ 1 p) {U : Set E} {x : E} :
    clarkeJacobianWithin (fb ∘ p) U x ⊆
      {J | ∃ w, IsFischerBurmeisterWeights (p x) w ∧
        J = (fischerBurmeisterLinear w).comp (fderiv ℝ p x)} := by
  obtain ⟨_, hLip⟩ := exists_lipschitzWith_fischerBurmeister
  intro J hJ
  obtain ⟨L, hL, rfl⟩ := clarkeJacobianWithin_comp_subset_of_bouligandDifferentiable
    hp hLip.locallyLipschitz
    (fun y => (isStronglySemismoothAt_fischerBurmeister y).1.self_of_nhds) hJ
  obtain ⟨w, hw, rfl⟩ := clarkeJacobianWithin_fischerBurmeister_subset hL
  exact ⟨w, hw, rfl⟩


private theorem fischerBurmeisterWeights_pos_smul (q : ℝ × ℝ) {t : ℝ} (ht : 0 < t) :
    fischerBurmeisterWeights (t • q) = fischerBurmeisterWeights q := by
  have he : (t * q.1)^2 + (t * q.2)^2 = t^2 * (q.1^2 + q.2^2) := by ring
  simp only [fischerBurmeisterWeights, fischerBurmeisterRadius, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, he, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le, mul_div_mul_left _ _ ht.ne']

private theorem fischerBurmeisterLinear_weights_mem_limitingJacobian_zero
    {q : ℝ × ℝ} (hq : q ≠ 0) :
    fischerBurmeisterLinear (fischerBurmeisterWeights q) ∈ limitingJacobianWithin fb univ 0 := by
  let t (k : ℕ) := (1 / 2 : ℝ)^k
  let y (k : ℕ) := t k • q
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hp (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have hd (k : ℕ) := hasFDerivAt_fischerBurmeister (smul_ne_zero (hp k).ne' hq)
  refine ⟨y, fun k => ⟨mem_univ _, (hd k).differentiableAt⟩, ?_, ?_⟩
  · simpa only [y, zero_smul] using ht.smul_const q
  · have he (k : ℕ) : fderiv ℝ fb (y k) = fischerBurmeisterLinear (fischerBurmeisterWeights q) :=
      (hd k).fderiv.trans
        (congrArg fischerBurmeisterLinear (fischerBurmeisterWeights_pos_smul q (hp k)))
    simp_rw [he]
    exact tendsto_const_nhds

private theorem fischerBurmeisterLinear_combination (a b : ℝ) (v w : ℝ × ℝ) :
    a • fischerBurmeisterLinear v + b • fischerBurmeisterLinear w =
      fischerBurmeisterLinear (a • v + b • w) := by
  apply ContinuousLinearMap.ext
  intro z
  change a * (v.1 * z.1 + v.2 * z.2) + b * (w.1 * z.1 + w.2 * z.2) =
    (a * v.1 + b * w.1) * z.1 + (a * v.2 + b * w.2) * z.2
  ring

/-- Every admissible shifted-disk weight is a scalar Clarke Jacobian.
At zero, a point of the disk is a convex combination of opposite limiting
derivatives on the boundary circle. -/
theorem fischerBurmeisterLinear_mem_clarkeJacobianWithin {p w : ℝ × ℝ}
    (hw : IsFischerBurmeisterWeights p w) :
    fischerBurmeisterLinear w ∈ clarkeJacobianWithin fb univ p := by
  by_cases hp : p = 0
  · subst p
    let q : ℝ × ℝ := w + (1, 1)
    have hlim (z : ℝ × ℝ) (hz : z ≠ 0) :
        fischerBurmeisterLinear (fischerBurmeisterWeights z) ∈ clarkeJacobianWithin fb univ 0 :=
      limitingJacobianWithin_subset_clarkeJacobianWithin
        (fischerBurmeisterLinear_weights_mem_limitingJacobian_zero hz)
    by_cases hq : q = 0
    · have hw₀ : w = (-1, -1) := by
        apply Prod.ext
        · have he := congrArg Prod.fst hq
          change w.1 + 1 = 0 at he
          linarith only [he]
        · have he := congrArg Prod.snd hq
          change w.2 + 1 = 0 at he
          linarith only [he]
      have hc := convex_clarkeJacobianWithin (hlim (1, 0) (by norm_num))
        (hlim (-1, 0) (by norm_num)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      rw [fischerBurmeisterLinear_combination] at hc
      convert hc using 2
      rw [hw₀]
      ext <;> norm_num [fischerBurmeisterWeights, fischerBurmeisterRadius]
    · let r := fischerBurmeisterRadius q
      have hr : 0 < r := fischerBurmeisterRadius_pos hq
      have hs : r ≤ 1 := by
        have he := fischerBurmeisterRadius_sq q
        change r ^ 2 = (w.1 + 1)^2 + (w.2 + 1)^2 at he
        have hle := hw.1
        nlinarith only [he, hle, sq_nonneg (r - 1)]
      have hneg : -q ≠ 0 := neg_ne_zero.mpr hq
      have hc := convex_clarkeJacobianWithin (hlim q hq) (hlim (-q) hneg)
        (show 0 ≤ (1 + r) / 2 by positivity)
        (show 0 ≤ (1 - r) / 2 by linarith only [hs])
        (show (1 + r) / 2 + (1 - r) / 2 = 1 by ring)
      rw [fischerBurmeisterLinear_combination] at hc
      convert hc using 2
      have hrad : fischerBurmeisterRadius (-q) = r := by
        simp only [fischerBurmeisterRadius, Prod.fst_neg, Prod.snd_neg, neg_sq, r]
      apply Prod.ext
      · change w.1 = (1 + r) / 2 * (q.1 / r - 1) +
          (1 - r) / 2 * (-q.1 / fischerBurmeisterRadius (-q) - 1)
        rw [hrad]
        change w.1 = (1 + r) / 2 * ((w.1 + 1) / r - 1) +
          (1 - r) / 2 * (-(w.1 + 1) / r - 1)
        field_simp
        ring
      · change w.2 = (1 + r) / 2 * (q.2 / r - 1) +
          (1 - r) / 2 * (-q.2 / fischerBurmeisterRadius (-q) - 1)
        rw [hrad]
        change w.2 = (1 + r) / 2 * ((w.2 + 1) / r - 1) +
          (1 - r) / 2 * (-(w.2 + 1) / r - 1)
        field_simp
        ring
  · rw [hw.2 hp, ← (hasFDerivAt_fischerBurmeister hp).fderiv]
    exact limitingJacobianWithin_subset_clarkeJacobianWithin
      ⟨fun _ => p, fun _ => ⟨mem_univ _, (hasFDerivAt_fischerBurmeister hp).differentiableAt⟩,
        tendsto_const_nhds, tendsto_const_nhds⟩

/-- The scalar Fischer–Burmeister Clarke Jacobians form a linear Newton approximation. -/
theorem isLinearApproximationAt_fischerBurmeister_clarke (p : ℝ × ℝ) :
    Newton.IsLinearApproximationAt fb (clarkeJacobianWithin fb univ) p := by
  obtain ⟨_, hLip⟩ := exists_lipschitzWith_fischerBurmeister
  have h := (Newton.isLinearApproximationAt_localizedJacobian (U := univ) (W := univ)
    isOpen_univ isOpen_univ subset_rfl (mem_univ p) hLip.lipschitzOnWith
    (isStronglySemismoothAt_fischerBurmeister p).isSemismoothAt true).1
  classical
  have he : Newton.localizedJacobian fb univ univ true = clarkeJacobianWithin fb univ := by
    funext z
    simp [Newton.localizedJacobian]
  exact he ▸ h

end Numlib.Optimization
