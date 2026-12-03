/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.FischerBurmeister
import Numlib.Nonlinear.Newton.SemismoothModels
import Numlib.Analysis.Calculus.FDeriv.UniformRemainder

/-!
# Strong Fischer–Burmeister KKT models
-/

open Filter Metric Numlib.Optimization Set Topology

namespace Complementarity.KKT

private theorem quadratic_backward_remainder {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {a : E} (hf : ContDiff ℝ 1 f)
    (hLip : ∃ K : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith K (fderiv ℝ f) U) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ x in 𝓝 a,
      ‖f a - f x - fderiv ℝ f x (a - x)‖ ≤ C * ‖x - a‖ ^ 2 := by
  obtain ⟨K, U, hU, hK⟩ := hLip
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨(K : ℝ) / 2, by positivity, ?_⟩
  filter_upwards [ball_mem_nhds a hr] with x hx
  have h := (convex_ball a r).norm_image_sub_sub_le_of_norm_hasFDerivAt_sub_le
    (fun y _ => (hf.differentiable one_ne_zero y).hasFDerivAt) hx (mem_ball_self hr)
    (C := (K : ℝ)) (fun y hy => by
      simpa only [dist_eq_norm] using hK.dist_le_mul y (hball hy) x (hball hx))
  simpa only [norm_sub_rev a x] using h

private theorem quadratic_comp_fischerBurmeister {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → ℝ × ℝ} {a : E} (hp : ContDiff ℝ 1 p)
    (hLip : ∃ K : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith K (fderiv ℝ p) U) :
    ∃ C > (0 : ℝ), ∀ᶠ x in 𝓝 a, ∀ w, IsFischerBurmeisterWeights (p x) w →
      ‖fischerBurmeister (p x).1 (p x).2 +
        fischerBurmeisterLinear w (fderiv ℝ p x (a - x)) -
          fischerBurmeister (p a).1 (p a).2‖ ≤ C * ‖x - a‖ ^ 2 := by
  let fb (z : ℝ × ℝ) := fischerBurmeister z.1 z.2
  let T := clarkeJacobianWithin fb univ
  obtain ⟨K, U, hU, hKU⟩ := hp.locallyLipschitz a
  obtain ⟨L, hL, hbound⟩ :=
    (isLinearApproximationAt_fischerBurmeister_clarke (p a)).eventually_norm_le_models
  obtain ⟨C, hC, hrem⟩ := quadratic_backward_remainder hp hLip (a := a)
  obtain ⟨_, hFB⟩ := exists_lipschitzWith_fischerBurmeister
  have hS := isStronglySemismoothAt_fischerBurmeister (p a)
  have hstrong := (Newton.isLinearApproximationAt_localizedJacobian (U := univ) (W := univ)
    isOpen_univ isOpen_univ subset_rfl (mem_univ (p a)) hFB.lipschitzOnWith
    hS.isSemismoothAt true).2 hS
  have he : Newton.localizedJacobian fb univ univ true = T := by
    classical
    funext x
    simp [Newton.localizedJacobian, T]
  have hstrong' : Newton.StrongApproximationAt fb
      (fun x => (fun A : (ℝ × ℝ) →L[ℝ] ℝ => (A : (ℝ × ℝ) → ℝ)) '' T x) (p a) := he ▸ hstrong
  obtain ⟨D, hD, hDrem⟩ := hstrong'
  refine ⟨D * (K : ℝ)^2 + L * C + 1, by positivity, ?_⟩
  filter_upwards [hU, hp.continuous.continuousAt.eventually hbound,
    hp.continuous.continuousAt.eventually hDrem, hrem] with x hx hBx hDx hCx
  intro w hw
  let A := fischerBurmeisterLinear w
  have hA : A ∈ T (p x) := fischerBurmeisterLinear_mem_clarkeJacobianWithin hw
  have hD' := (hDx.2 A (mem_image_of_mem _ hA)).2
  have hKx := hKU.norm_sub_le hx (mem_of_mem_nhds hU)
  have hex : fb (p x) + A (fderiv ℝ p x (a - x)) - fb (p a) =
      (fb (p x) + A (p a - p x) - fb (p a)) - A (p a - p x - fderiv ℝ p x (a - x)) := by
    simp only [map_sub]
    ring
  change ‖fb (p x) + A (fderiv ℝ p x (a - x)) - fb (p a)‖ ≤ _
  rw [hex]
  calc
    _ ≤ ‖fb (p x) + A (p a - p x) - fb (p a)‖ + ‖A (p a - p x - fderiv ℝ p x (a - x))‖ :=
      norm_sub_le _ _
    _ ≤ D * ((K : ℝ) * ‖x - a‖)^2 + L * (C * ‖x - a‖^2) := by
      apply add_le_add (hD'.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hKx 2) hD.le))
      exact (A.le_opNorm _).trans (mul_le_mul (hBx _ hA) hCx (norm_nonneg _) hL.le)
    _ ≤ _ := by nlinarith only [sq_nonneg ‖x - a‖]

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

local notation "X" => EuclideanSpace ℝ (κ ⊕ ι)
local notation "U" => EuclideanSpace ℝ κ
local notation "V" => EuclideanSpace ℝ ι

/-- Locally Lipschitz derivatives of the smooth KKT fields give a quadratic
bound uniformly over all admissible Fischer–Burmeister row choices. -/
theorem strongApproximationAt_fischerBurmeisterModels {G : X → U} {H : X → V}
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H) (a : X)
    (hG' : ∃ K : NNReal, ∃ S ∈ 𝓝 a, LipschitzOnWith K (fderiv ℝ G) S)
    (hH' : ∃ K : NNReal, ∃ S ∈ 𝓝 a, LipschitzOnWith K (fderiv ℝ H) S) :
    Newton.StrongApproximationAt (mixedFischerBurmeisterResidual G H)
      (fun x => (fun A : X →L[ℝ] X => (A : X → X)) '' fischerBurmeisterModels G H x) a := by
  classical
  obtain ⟨B, hB, hGrem⟩ := quadratic_backward_remainder hG hG' (a := a)
  have hpair (i : ι) : ContDiff ℝ 1 (mixedResidualCoordinate H i) :=
    (EuclideanSpace.proj (Sum.inr i)).contDiff.prodMk ((EuclideanSpace.proj i).contDiff.comp hH)
  have hDpair (i : ι) : ∃ K : NNReal, ∃ S ∈ 𝓝 a,
      LipschitzOnWith K (fderiv ℝ (mixedResidualCoordinate H i)) S := by
    let P : X →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr i)
    let L := (ContinuousLinearMap.compL ℝ X V ℝ) (EuclideanSpace.proj i)
    let M : ((X →L[ℝ] ℝ) × (X →L[ℝ] ℝ)) ≃ₗᵢ[ℝ] (X →L[ℝ] (ℝ × ℝ)) :=
      ContinuousLinearMap.prodₗᵢ ℝ
    have he : fderiv ℝ (mixedResidualCoordinate H i) =
        fun x => M (P, L (fderiv ℝ H x)) := by
      funext x
      exact (hasFDerivAt_mixedResidualCoordinate (hH.differentiable one_ne_zero x) i).fderiv
    rw [he]
    obtain ⟨K, S, hS, hD⟩ := hH'
    have he := M.isometry.lipschitzWith.comp_lipschitzOnWith
      ((LipschitzWith.prodMk_left P).comp_lipschitzOnWith (L.lipschitzWith.comp_lipschitzOnWith hD))
    exact ⟨_, S, hS, he⟩
  choose C hC hrem using fun i => quadratic_comp_fischerBurmeister (hpair i) (hDpair i) (a := a)
  let D := B + ∑ i, C i
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ⊕ ι => ℝ)).symm.toContinuousLinearMap
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨‖L‖ * D + 1, by unfold D; positivity, ?_⟩
  filter_upwards [hGrem, Filter.eventually_all.mpr hrem] with x hxG hxH
  refine ⟨((isLinearApproximationAt_fischerBurmeisterModels hG hH a).nonempty x).image _,
    fun A hA => ?_⟩
  obtain ⟨T, ⟨w, hw, hF, hK⟩, rfl⟩ := hA
  refine ⟨T.map_zero, ?_⟩
  let err := mixedFischerBurmeisterResidual G H x + T (a - x) - mixedFischerBurmeisterResidual G H a
  have he (i : κ ⊕ ι) : ‖err i‖ ≤ D * ‖x - a‖^2 := by
    cases i with
    | inl j =>
      have hh := PiLp.norm_apply_le (G a - G x - fderiv ℝ G x (a - x)) j
      have hh₁ : ‖err (Sum.inl j)‖ ≤ B * ‖x - a‖^2 := by
        refine le_trans ?_ hxG
        have hEq : err (Sum.inl j) = -((G a - G x - fderiv ℝ G x (a - x)) j) := by
          change G x j + T (a - x) (Sum.inl j) - G a j = _
          rw [hF]
          change _ = -(G a j - G x j - fderiv ℝ G x (a - x) j)
          ring
        rw [hEq, norm_neg]
        exact hh
      exact hh₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsum) (sq_nonneg _))
    | inr j =>
      change ‖fischerBurmeister (x (Sum.inr j)) (H x j) + T (a - x) (Sum.inr j) -
        fischerBurmeister (a (Sum.inr j)) (H a j)‖ ≤ _
      rw [hK]
      have h := hxH j (w j) (hw j)
      rw [(hasFDerivAt_mixedResidualCoordinate (hH.differentiable one_ne_zero x) j).fderiv] at h
      have hle : C j ≤ D := (Finset.single_le_sum (fun i _ => (hC i).le)
        (Finset.mem_univ j)).trans (le_add_of_nonneg_left hB)
      exact h.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
  have hn : ‖WithLp.ofLp err‖ ≤ D * ‖x - a‖^2 :=
    (pi_norm_le_iff_of_nonneg (by unfold D; positivity)).mpr he
  calc
    ‖err‖ ≤ ‖L‖ * (D * ‖x - a‖^2) :=
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
    _ ≤ _ := by nlinarith only [sq_nonneg ‖x - a‖]

end Complementarity.KKT
