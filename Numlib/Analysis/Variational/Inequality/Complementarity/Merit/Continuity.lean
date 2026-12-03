/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.UniformNear
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Differential

/-!
# Uniform continuity of Fischer–Burmeister merit derivatives
-/

open Bornology Filter Metric Numlib.Optimization Set Topology
open scoped NNReal

namespace Complementarity

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {S : Set (EuclideanSpace ℝ ι)}

private theorem coord_abs_le_norm (v : E) (i : ι) : |v i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le v i

private theorem euclidean_norm_le_mul_of_forall {r : ℝ} (hr : 0 ≤ r)
    (v : E) (hv : ∀ i, |v i| ≤ r) :
    ‖v‖ ≤ ‖((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap)‖ * r := by
  let L := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap)
  have hnorm : ‖WithLp.ofLp v‖ ≤ r := (pi_norm_le_iff_of_nonneg hr).mpr fun i ↦ by
    simpa only [Real.norm_eq_abs] using hv i
  exact (L.le_opNorm (WithLp.ofLp v)).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))

private theorem uniformlyContinuousNearSet_of_coord_bound {G : E → E}
    (hG : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ S, ∀ y,
      dist y x ≤ δ → ∀ i, |G y i - G x i| ≤ ε) :
    UniformlyContinuousNearSet G S := by
  intro ε hε
  let K := ‖((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap)‖
  let e := ε / (K + 1)
  have hK : 0 ≤ K := norm_nonneg _
  have he : 0 < e := div_pos hε (by positivity)
  obtain ⟨δ, hδ, h⟩ := hG e he
  refine ⟨δ, hδ, fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm]
  calc
    _ ≤ K * e := euclidean_norm_le_mul_of_forall he.le _ (h x hx y hy)
    _ ≤ (K + 1) * e :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le
    _ = ε := by dsimp only [e]; field_simp

private theorem pair_dist_le_add (F : E → E) (i : ι) (x y : E) :
    dist (y i, F y i) (x i, F x i) ≤ dist y x + dist (F y) (F x) := by
  simp only [dist_eq_norm]
  exact max_le ((coord_abs_le_norm (y - x) i).trans
    (le_add_of_nonneg_right (norm_nonneg _))) ((coord_abs_le_norm (F y - F x) i).trans
      (le_add_of_nonneg_left (norm_nonneg _)))

private theorem uniformlyContinuousNearSet_of_componentwise {g : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (hF : UniformlyContinuousNearSet F S) (hg : LipschitzWith K g) :
    UniformlyContinuousNearSet (fun x ↦ WithLp.toLp 2 (fun i ↦ g (x i, F x i))) S := by
  apply uniformlyContinuousNearSet_of_coord_bound
  intro ε hε
  let r := ε / (2 * ((K : ℝ) + 1))
  have hr : 0 < r := div_pos hε (by positivity)
  obtain ⟨δ, hδ, h⟩ := hF r hr
  refine ⟨min δ r, lt_min hδ hr, fun x hx y hy i ↦ ?_⟩
  have hD := (pair_dist_le_add F i x y).trans
    (add_le_add (hy.trans (min_le_right _ _)) (h x hx y (hy.trans (min_le_left _ _))))
  have hf := hg.dist_le_mul (y i, F y i) (x i, F x i)
  rw [Real.dist_eq] at hf
  change |g (y i, F y i) - g (x i, F x i)| ≤ ε
  have hEqu : 2 * ((K : ℝ) + 1) * r = ε := by dsimp [r]; field_simp
  have hBound : (K : ℝ) * (r + r) ≤ ε := by nlinarith only [hEqu, hr.le]
  exact hf.trans ((mul_le_mul_of_nonneg_left hD K.2).trans hBound)

/-- Uniform continuity of the field near a set of centers gives uniform
continuity of the Fischer–Burmeister residual near those centers. -/
theorem uniformlyContinuousNearSet_fischerBurmeisterResidual
    (hF : UniformlyContinuousNearSet F S) :
    UniformlyContinuousNearSet (fischerBurmeisterResidual F) S := by
  obtain ⟨_, hL⟩ := exists_lipschitzWith_fischerBurmeister
  change UniformlyContinuousNearSet
    (fun x ↦ WithLp.toLp 2 (fun i ↦ fischerBurmeister (x i) (F x i))) S
  exact uniformlyContinuousNearSet_of_componentwise
    (g := fun p : ℝ × ℝ ↦ fischerBurmeister p.1 p.2) (F := F) hF hL

/-- Weighted changes of either coefficient selection are uniformly small
near the centers, without needing boundedness of the residual values. -/
theorem fischerBurmeisterUniform_weight_difference
    (hF : UniformlyContinuousNearSet F S) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ S, ∀ y, dist y x ≤ δ →
      ∀ c e : ι → ℝ × ℝ,
      (∀ i, IsFischerBurmeisterWeights (y i, F y i) (c i)) →
      (∀ i, IsFischerBurmeisterWeights (x i, F x i) (e i)) →
      ‖WithLp.toLp 2 (fun i ↦ ((c i).1 - (e i).1) * fischerBurmeisterResidual F y i)‖ ≤ ε ∧
      ‖WithLp.toLp 2 (fun i ↦ ((c i).2 - (e i).2) * fischerBurmeisterResidual F y i)‖ ≤ ε := by
  intro ε hε
  let K := ‖((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap)‖
  let r := ε / (18 * (K + 1))
  have hK : 0 ≤ K := norm_nonneg _
  have hr : 0 < r := div_pos hε (by positivity)
  obtain ⟨δ, hδ, h⟩ := hF r hr
  refine ⟨min δ r, lt_min hδ hr, fun x hx y hy c e hc he ↦ ?_⟩
  have hi (i : ι) :
      ‖c i - e i‖ * |fischerBurmeisterResidual F y i| ≤ 18 * r := by
    rw [fischerBurmeisterResidual_apply]
    have hh := (pair_dist_le_add F i x y).trans
      (add_le_add (hy.trans (min_le_right _ _)) (h x hx y (hy.trans (min_le_left _ _))))
    calc
      _ ≤ 9 * ‖(y i, F y i) - (x i, F x i)‖ := (hc i).abs_weightDifference_mul_le (he i)
      _ ≤ 9 * (r + r) :=
        mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hh) (by norm_num)
      _ = 18 * r := by ring
  have hbound : K * (18 * r) ≤ ε := by
    have heq : 18 * (K + 1) * r = ε := by dsimp [r]; field_simp
    nlinarith only [heq, hr.le]
  constructor
  · refine (euclidean_norm_le_mul_of_forall (show 0 ≤ 18 * r by positivity) _ ?_).trans hbound
    intro i
    rw [PiLp.toLp_apply, abs_mul]
    have hcoord : |(c i).1 - (e i).1| ≤ ‖c i - e i‖ := by
      change |(c i - e i).1| ≤ _
      simpa only [Real.norm_eq_abs] using norm_fst_le (c i - e i)
    exact (mul_le_mul_of_nonneg_right hcoord (abs_nonneg _)).trans (hi i)
  · refine (euclidean_norm_le_mul_of_forall (show 0 ≤ 18 * r by positivity) _ ?_).trans hbound
    intro i
    rw [PiLp.toLp_apply, abs_mul]
    have hcoord : |(c i).2 - (e i).2| ≤ ‖c i - e i‖ := by
      change |(c i - e i).2| ≤ _
      simpa only [Real.norm_eq_abs] using norm_snd_le (c i - e i)
    exact (mul_le_mul_of_nonneg_right hcoord (abs_nonneg _)).trans (hi i)

private noncomputable def weightedFischerBurmeister (p : ℝ × ℝ) : ℝ × ℝ :=
  fischerBurmeister p.1 p.2 • fischerBurmeisterWeights p

private theorem exists_lipschitzWith_weightedFischerBurmeister :
    ∃ K : ℝ≥0, LipschitzWith K weightedFischerBurmeister := by
  obtain ⟨K, hL⟩ := exists_lipschitzWith_fischerBurmeister
  refine ⟨9 + 2 * K, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  let u := fischerBurmeisterWeights p
  let v := fischerBurmeisterWeights q
  let b := fischerBurmeister p.1 p.2
  let c := fischerBurmeister q.1 q.2
  have hv : ‖v‖ ≤ 2 := by
    simpa only [Prod.norm_def, Real.norm_eq_abs] using
      (isFischerBurmeisterWeights_weights q).bounds.2.2.1
  have hDiff := (isFischerBurmeisterWeights_weights p).abs_weightDifference_mul_le
    (isFischerBurmeisterWeights_weights q)
  have hLip : |b - c| ≤ (K : ℝ) * ‖p - q‖ := by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hL.dist_le_mul p q
  rw [dist_eq_norm, dist_eq_norm]
  change ‖b • u - c • v‖ ≤ _
  have hsplit : b • u - c • v = b • (u - v) + (b - c) • v := by
    simp only [smul_sub, sub_smul]
    abel
  rw [hsplit]
  calc
    _ ≤ ‖b • (u - v)‖ + ‖(b - c) • v‖ := norm_add_le _ _
    _ ≤ 9 * ‖p - q‖ + ((K : ℝ) * ‖p - q‖) * 2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm |b|]
      exact add_le_add hDiff (mul_le_mul hLip hv (norm_nonneg _) (by positivity))
    _ = _ := by push_cast; ring

private noncomputable def weightedFst (F : E → E) (x : E) : E :=
  WithLp.toLp 2 fun i ↦ (weightedFischerBurmeister (x i, F x i)).1

private noncomputable def weightedSnd (F : E → E) (x : E) : E :=
  WithLp.toLp 2 fun i ↦ (weightedFischerBurmeister (x i, F x i)).2

private theorem weightedSnd_isBounded (hb : IsBounded (fischerBurmeisterMerit F '' S)) :
    IsBounded (weightedSnd F '' S) := by
  obtain ⟨M, hM, hMB⟩ := hb.exists_pos_norm_le
  let K := ‖((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap)‖
  refine isBounded_iff_forall_norm_le.mpr ⟨K * (2 * (M + 1)), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hMx := hMB (fischerBurmeisterMerit F x) (mem_image_of_mem _ hx)
  have hR : ‖fischerBurmeisterResidual F x‖ ≤ M + 1 := by
    have hM' : fischerBurmeisterMerit F x ≤ M := (le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using hMx)
    unfold fischerBurmeisterMerit at hM'
    nlinarith only [hM', sq_nonneg (‖fischerBurmeisterResidual F x‖ - 1)]
  refine euclidean_norm_le_mul_of_forall (r := 2 * (M + 1)) (by positivity) _ ?_
  intro i
  change |fischerBurmeisterResidual F x i * (fischerBurmeisterWeights (x i, F x i)).2| ≤ _
  rw [abs_mul, mul_comm]
  have hcoeff := (le_max_right _ _).trans
    ((isFischerBurmeisterWeights_weights (x i, F x i)).bounds.2.2.1)
  exact mul_le_mul hcoeff ((coord_abs_le_norm _ _).trans hR) (abs_nonneg _) (by positivity)

private theorem fischerBurmeisterMerit_fderiv_eq_weighted {x : EuclideanSpace ℝ ι}
    (hF : DifferentiableAt ℝ F x) :
    fderiv ℝ (fischerBurmeisterMerit F) x =
      innerSL ℝ (weightedFst F x) + (innerSL ℝ (weightedSnd F x)).comp (fderiv ℝ F x) := by
  ext v
  rw [fischerBurmeisterMerit_fderiv_apply hF (fun i ↦ isFischerBurmeisterWeights_weights _)]
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change fischerBurmeister (x i) (F x i) *
      ((fischerBurmeisterWeights (x i, F x i)).1 * v i +
        (fischerBurmeisterWeights (x i, F x i)).2 * fderiv ℝ F x v i) = _
  simp only [weightedFst, weightedSnd, weightedFischerBurmeister,
    PiLp.toLp_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- If the merit and derivative are bounded at the centers and the derivative
is uniformly continuous near them, so is the derivative of the merit. -/
theorem uniformlyContinuousNearSet_fderiv_fischerBurmeisterMerit
    (hF : ContDiff ℝ 1 F) (hM : IsBounded (fischerBurmeisterMerit F '' S))
    (hD : IsBounded (fderiv ℝ F '' S))
    (hU : UniformlyContinuousNearSet (fderiv ℝ F) S) :
    UniformlyContinuousNearSet (fderiv ℝ (fischerBurmeisterMerit F)) S := by
  let L : E →L[ℝ] (E →L[ℝ] ℝ) := innerSL ℝ
  have hNear := hU.of_fderiv (hF.differentiable one_ne_zero) hD
  obtain ⟨K, hK⟩ := exists_lipschitzWith_weightedFischerBurmeister
  have ha := uniformlyContinuousNearSet_of_componentwise hNear (LipschitzWith.prod_fst.comp hK)
  have hb := uniformlyContinuousNearSet_of_componentwise hNear (LipschitzWith.prod_snd.comp hK)
  have hbs : IsBounded ((L ∘ weightedSnd F) '' S) := by
    rw [image_comp]
    exact L.lipschitzWith.isBounded_image (weightedSnd_isBounded hM)
  have hEq : fderiv ℝ (fischerBurmeisterMerit F) =
      fun x ↦ L (weightedFst F x) + (L (weightedSnd F x)).comp (fderiv ℝ F x) :=
    funext fun x ↦ fischerBurmeisterMerit_fderiv_eq_weighted (hF.differentiable one_ne_zero x)
  rw [hEq]
  exact (ha.comp_lipschitzWith L.lipschitzWith).add
    (hU.clm_comp (hb.comp_lipschitzWith L.lipschitzWith) hD hbs)

end Complementarity
