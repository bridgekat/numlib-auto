/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Asymptotics.Prod
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Numlib.Analysis.Calculus.FDeriv.AnchoredRemainder
import Numlib.Analysis.Calculus.FDeriv.LocalRemainder
import Numlib.Analysis.InnerProductSpace.Projection.NewtonApproximation

/-!
# Strong Newton estimates for the constrained Euclidean projector
-/

open Asymptotics ContinuousLinearMap Filter InnerProductSpace Metric Optimization Set
open scoped Topology

namespace Constrained

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {g : κ → E → ℝ} {x : E}

omit [FiniteDimensional ℝ E] in
private theorem projectionKKTSystem_contDiff (hg : ∀ j, ContDiff ℝ 2 (g j)) (J : Finset κ) :
    ContDiff ℝ 1 (projectionKKTSystem g J) := by
  apply ContDiff.prodMk
  · exact contDiff_fst.add (((contDiff_one_supportedGradientMap hg J).comp contDiff_fst).clm_apply
      contDiff_snd)
  · exact ContDiff.neg (contDiff_piLp' 2 fun j : J => ((hg j).of_le (by decide)).comp contDiff_fst)

omit [FiniteDimensional ℝ E] in
private theorem projectionKKTSystem_eq_of_supported {J : Finset κ} {l : EuclideanSpace ℝ J}
    (h : IsSupportedProjectionMultiplier g J x l) :
    projectionKKTSystem g J (bestApprox (inequalityFeasible g) x, l) = (x, 0) := by
  apply Prod.ext
  · change bestApprox (inequalityFeasible g) x + _ = x
    rw [h.2.2, add_sub_cancel]
  · change -(WithLp.toLp 2 (fun j : J => g j (bestApprox (inequalityFeasible g) x))) = 0
    rw [neg_eq_zero]
    ext j
    exact mem_activeSet.mp (h.1 j.2)

private theorem projectionKKTSystem_fderiv_sub_isBigO
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (J : Finset κ) (w₀ : E × EuclideanSpace ℝ J)
    (hh : ∀ j, (fun p => hessianOperator (g j) p - hessianOperator (g j) w₀.1) =O[𝓝 w₀.1]
      (fun p => p - w₀.1)) :
    (fun w => fderiv ℝ (projectionKKTSystem g J) w - fderiv ℝ (projectionKKTSystem g J) w₀)
      =O[𝓝 w₀] (fun w => w - w₀) := by
  let Q := EuclideanSpace ℝ J
  let X := E × Q
  let B (w : X) : E →L[ℝ] E := ∑ j : J, w.2 j • hessianOperator (g j) w.1
  let T := supportedGradientMap g J
  have hfst : (fun w : X => w.1 - w₀.1) =O[𝓝 w₀] (fun w => w - w₀) :=
    (fst ℝ E Q).isBigO_comp (fun w => w - w₀) (𝓝 w₀)
  have hTd : DifferentiableAt ℝ T w₀.1 :=
    (contDiff_one_supportedGradientMap hg J).differentiable one_ne_zero w₀.1
  have hT : (fun w : X => T w.1 - T w₀.1) =O[𝓝 w₀] (fun w => w - w₀) :=
    (hTd.isBigO_sub.comp_tendsto continuous_fst.continuousAt).trans hfst
  have hterm (j : J) :
      (fun w : X => w.2 j • hessianOperator (g j) w.1 - w₀.2 j • hessianOperator (g j) w₀.1)
        =O[𝓝 w₀] (fun w => w - w₀) := by
    let coord : X →L[ℝ] ℝ := (PiLp.proj 2 (fun _ : J => ℝ) j).comp (snd ℝ E Q)
    let H := hessianOperator (g j)
    obtain ⟨C, hC, hC'⟩ := (((hh j).comp_tendsto continuous_fst.continuousAt).trans hfst).exists_pos
    have hcoord : (fun w => coord w - coord w₀) =O[𝓝 w₀] (fun w => w - w₀) :=
      coord.differentiableAt.isBigO_sub
    obtain ⟨L, hL, hL'⟩ := hcoord.exists_pos
    let M := ‖coord w₀‖ + 1
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hcoordBound : ∀ᶠ w in 𝓝 w₀, ‖coord w‖ ≤ M :=
      (coord.continuous.continuousAt.norm.tendsto.eventually_lt_const
        (by dsimp [M]; linarith)).mono fun _ h => h.le
    refine isBigO_iff.mpr ⟨M * C + L * ‖H w₀.1‖, ?_⟩
    filter_upwards [hC'.bound, hL'.bound, hcoordBound] with w hwC hwL hwcoord
    change ‖coord w • H w.1 - coord w₀ • H w₀.1‖ ≤ _
    rw [show coord w • H w.1 - coord w₀ • H w₀.1 =
      coord w • (H w.1 - H w₀.1) + (coord w - coord w₀) • H w₀.1 by rw [smul_sub, sub_smul]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    exact (add_le_add (mul_le_mul hwcoord hwC (norm_nonneg _) hM)
      (mul_le_mul_of_nonneg_right hwL (norm_nonneg _))).trans_eq (by ring)
  have hB : (fun w : X => B w - B w₀) =O[𝓝 w₀] (fun w => w - w₀) :=
    (Asymptotics.IsBigO.sum (s := Finset.univ) fun j _ => hterm j).congr_left
      (fun w => by simp only [B, Finset.sum_apply, Finset.sum_sub_distrib])
  obtain ⟨C, hC, hC'⟩ := hB.exists_pos
  obtain ⟨L, hL, hL'⟩ := hT.exists_pos
  refine isBigO_iff.mpr ⟨C + L, ?_⟩
  filter_upwards [hC'.bound, hL'.bound] with w hwB hwT
  let D := fderiv ℝ (projectionKKTSystem g J)
  apply (D w - D w₀).opNorm_le_bound (by positivity)
  intro v
  have h₁ : ((D w - D w₀) v).1 =
      (B w - B w₀) v.1 + (T w.1 - T w₀.1) v.2 := by
    dsimp only [D]
    rw [sub_apply, (projectionKKTSystem_hasFDerivAt_of_contDiffAt J w
      (fun i => (hg i).contDiffAt)).fderiv,
      (projectionKKTSystem_hasFDerivAt_of_contDiffAt J w₀ (fun i => (hg i).contDiffAt)).fderiv]
    change (projectionNewtonMetric g J w.1 w.2 v.1 + T w.1 v.2) -
      (projectionNewtonMetric g J w₀.1 w₀.2 v.1 + T w₀.1 v.2) = _
    simp only [projectionNewtonMetric, LinearMap.add_apply, LinearMap.id_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, sub_apply, B, sum_apply, smul_apply]
    abel
  have h₂ : ((D w - D w₀) v).2 = -((T w.1 - T w₀.1).adjoint v.1) := by
    dsimp only [D]
    rw [sub_apply, (projectionKKTSystem_hasFDerivAt_of_contDiffAt J w
      (fun i => (hg i).contDiffAt)).fderiv,
      (projectionKKTSystem_hasFDerivAt_of_contDiffAt J w₀ (fun i => (hg i).contDiffAt)).fderiv]
    change -(LinearMap.adjoint (T w.1).toLinearMap v.1) -
      -(LinearMap.adjoint (T w₀.1).toLinearMap v.1) = _
    simp only [map_sub, sub_apply]
    abel
  rw [Prod.norm_def, max_le_iff, h₁, h₂, norm_neg]
  have hv₁ : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have hv₂ : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  have hb := ((B w - B w₀).le_opNorm v.1).trans
    (mul_le_mul hwB hv₁ (norm_nonneg _) (by positivity))
  have ht := ((T w.1 - T w₀.1).le_opNorm v.2).trans
    (mul_le_mul hwT hv₂ (norm_nonneg _) (by positivity))
  constructor
  · exact (norm_add_le _ _).trans ((add_le_add hb ht).trans_eq (by ring))
  · have ht' := ((T w.1 - T w₀.1).adjoint.le_opNorm v.1).trans
        (mul_le_mul (by simpa only [LinearIsometryEquiv.norm_map] using hwT)
          hv₁ (norm_nonneg _) (by positivity))
    exact ht'.trans (by gcongr; linarith)

private theorem eventually_reversed_newton_error_le_sq {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Φ : V → V} {v₀ : V} (hΦ : ContDiff ℝ 1 Φ)
    (hI : Function.Injective (fderiv ℝ Φ v₀))
    (hD : (fun v => fderiv ℝ Φ v - fderiv ℝ Φ v₀) =O[𝓝 v₀] (fun v => v - v₀)) :
    ∃ C > (0 : ℝ), ∀ᶠ v in 𝓝 v₀, ∀ d, fderiv ℝ Φ v d = Φ v - Φ v₀ →
      ‖v - v₀ - d‖ ≤ C * ‖v - v₀‖ ^ 2 := by
  let A := (LinearEquiv.ofBijective (fderiv ℝ Φ v₀).toLinearMap
    ⟨hI, LinearMap.injective_iff_surjective.mp hI⟩).toContinuousLinearEquiv
  obtain ⟨c, hc, hc'⟩ := hΦ.contDiffAt.exists_pos_fderiv_lowerBound A rfl
  obtain ⟨K, hK, hK'⟩ :=
    (hΦ.differentiable one_ne_zero).exists_eventually_norm_reversed_taylor_le_sq hD
  refine ⟨K / c, div_pos hK hc, ?_⟩
  filter_upwards [hc', hK'] with v hlow hrem d hd
  have he : fderiv ℝ Φ v (v - v₀ - d) = -(Φ v + fderiv ℝ Φ v (v₀ - v) - Φ v₀) := by
    rw [map_sub, map_sub, map_sub, hd]
    abel
  have h := hlow (v - v₀ - d)
  rw [he, norm_neg] at h
  calc
    ‖v - v₀ - d‖ ≤ (K * ‖v - v₀‖ ^ 2) / c := (le_div_iff₀ hc).mpr (by
      simpa only [mul_comm c] using h.trans hrem)
    _ = (K / c) * ‖v - v₀‖ ^ 2 := by ring

variable [Finite κ]

/-- Anchored Lipschitz estimates for the constraint Hessians give a common
quadratic residual bound for all supported projection Newton models. -/
theorem projectionNewtonOperators_eventually_second_order
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    (hh : ∀ j,
      let p := bestApprox (inequalityFeasible g) x
      (fun y => hessianOperator (g j) y - hessianOperator (g j) p) =O[𝓝 p] (fun y => y - p)) :
    let P := bestApprox (inequalityFeasible g)
    ∃ C > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ A ∈ projectionNewtonOperators hg hcv y,
      ‖P y + A (x - y) - P x‖ ≤ C * ‖y - x‖ ^ 2 := by
  classical
  let := Fintype.ofFinite κ
  let K := inequalityFeasible g
  let P := bestApprox K
  have hK : K = ⋂ j, {p | g j p ≤ 0} := by ext p; simp [K, inequalityFeasible]
  have hKne : K.Nonempty := ⟨P x, hc.1⟩
  have hKcl : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun j => isClosed_le (hg j).continuous continuous_const
  have hKcv : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun j => by simpa using (hcv j).convex_le 0
  have hP (y : E) : ‖P y - P x‖ ≤ ‖y - x‖ :=
    norm_bestApprox_sub_bestApprox_le hKne hKcl hKcv y x
  obtain ⟨η, _, hN⟩ := exists_eventually_supportedProjectionBlocks_subset_lipschitz hg hcv hc
  let B := max 1 η
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let G (J : Finset κ) (u : E) (l : (EuclideanSpace ℝ J)) := projectionNewtonMetric g J (P u) l
  let T (J : Finset κ) (u : E) : (EuclideanSpace ℝ J) →ₗ[ℝ] E := supportedGradientMap g J (P u)
  have hstep (J : Finset κ) : ∃ C > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ (l : EuclideanSpace ℝ J)
      (hI : LinearIndependent ℝ (fun j : J => gradient (g j) (P y)))
      (hl : IsSupportedProjectionMultiplier g J y l),
      let A := schurProjectionOperator (G J y l)
        ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one hg hcv J (P y) l hl.2.1⟩
        (T J y) ((supportedGradientMap_injective_iff g J (P y)).mpr hI)
      ‖P y + A (x - y) - P x‖ ≤ C * ‖y - x‖ ^ 2 := by
    by_cases hJ : J ∈ supportedProjectionBlocks g x
    · obtain ⟨hI₀, l₀, hl₀⟩ := hJ
      let v₀ : E × EuclideanSpace ℝ J := (P x, l₀)
      let Φ := projectionKKTSystem g J
      have hD₀ := (projectionKKTSystem_hasFDerivAt_of_contDiffAt J v₀
        (fun i => (hg i).contDiffAt)).fderiv
      have hc₀ : (G J x l₀).IsCoercive := ⟨1, one_pos,
        projectionNewtonMetric_isCoerciveWith_one hg hcv J (P x) l₀ hl₀.2.1⟩
      have hi₀ : Function.Injective (fderiv ℝ Φ v₀) := by
        rw [hD₀]
        exact projectionSaddleOperator_injective hc₀
          ((supportedGradientMap_injective_iff g J (P x)).mpr hI₀)
      obtain ⟨C, hC, hE⟩ := eventually_reversed_newton_error_le_sq
        (projectionKKTSystem_contDiff hg J) hi₀ (projectionKKTSystem_fderiv_sub_isBigO hg J v₀ hh)
      obtain ⟨r, hr, hE⟩ := Metric.eventually_nhds_iff.mp hE
      have hdist : ∀ᶠ y in 𝓝 x, B * ‖y - x‖ < r := by
        have hcont : ContinuousAt (fun y => B * ‖y - x‖) x := by fun_prop
        exact hcont.tendsto.eventually_lt_const (by simpa using hr)
      refine ⟨C * B ^ 2, by positivity, ?_⟩
      filter_upwards [hN, hdist] with y hy hy' l hI hl
      obtain ⟨l', hl', hb'⟩ := hy.2 J ⟨hI, l, hl⟩ l hl
      rw [hl'.eq hI₀ hl₀] at hb'
      let v : E × (EuclideanSpace ℝ J) := (P y, l)
      have hv : ‖v - v₀‖ ≤ B * ‖y - x‖ := by
        apply max_le
        · exact (hP y).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
        · exact hb'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      have hv' : v ∈ ball v₀ r := by rw [mem_ball, dist_eq_norm]; exact hv.trans_lt hy'
      let hG : (G J y l).IsCoercive := ⟨1, one_pos,
        projectionNewtonMetric_isCoerciveWith_one hg hcv J (P y) l hl.2.1⟩
      let hT : Function.Injective (T J y) :=
        (supportedGradientMap_injective_iff g J (P y)).mpr hI
      let A := schurProjectionOperator (G J y l) hG (T J y) hT
      obtain ⟨w, hw₁, hw₂⟩ := schurProjectionOperator_exists_multiplier (G J y l) hG
        (T J y) hT (y - x)
      let d : E × (EuclideanSpace ℝ J) := (A (y - x), w)
      have hd : fderiv ℝ Φ v d = Φ v - Φ v₀ := by
        change fderiv ℝ (projectionKKTSystem g J) v d =
          projectionKKTSystem g J (bestApprox (inequalityFeasible g) y, l) -
            projectionKKTSystem g J (bestApprox (inequalityFeasible g) x, l₀)
        rw [(projectionKKTSystem_hasFDerivAt_of_contDiffAt J v (fun i => (hg i).contDiffAt)).fderiv,
          projectionKKTSystem_eq_of_supported hl, projectionKKTSystem_eq_of_supported hl₀]
        apply Prod.ext
        · exact hw₁
        · change -((T J y).adjoint (A (y - x))) = 0 - 0
          rw [hw₂, neg_zero, sub_zero]
      have ho : ‖(v - v₀ - d).1‖ ≤ ‖v - v₀ - d‖ := norm_fst_le _
      have hE' := (hE hv' d hd).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hv 2) hC.le)
      change ‖P y + A (x - y) - P x‖ ≤ C * B ^ 2 * ‖y - x‖ ^ 2
      have he : P y + A (x - y) - P x = (v - v₀ - d).1 := by
        change P y + A (x - y) - P x = P y - P x - A (y - x)
        rw [map_sub, map_sub]
        abel
      rw [he]
      exact ho.trans (hE'.trans_eq (by ring))
    · exact ⟨1, one_pos, hN.mono fun y hy l hI hl => (hJ (hy.1 ⟨hI, l, hl⟩)).elim⟩
  choose C hC hsteps using hstep
  let L := 1 + ∑ J : Finset κ, C J
  have hL : 0 < L := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun J _ => (hC J).le)
  refine ⟨L, hL, ?_⟩
  filter_upwards [eventually_all.mpr hsteps] with y hy A hA
  obtain ⟨J, l, hI, hl, rfl⟩ := hA
  refine (hy J l hI hl).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact (Finset.single_le_sum (fun K _ => (hC K).le) (Finset.mem_univ J)).trans
    (le_add_of_nonneg_left zero_le_one)

/-- Nearby projection multipliers give nonempty model values and turn the
quadratic residual estimate into a strong Newton approximation. -/
theorem projectionNewtonOperators_strongApproximationAt_of_eventually_hasProjectionMultiplier
    [Fintype κ] (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    (hh : ∀ j,
      let p := bestApprox (inequalityFeasible g) x
      (fun y => hessianOperator (g j) y - hessianOperator (g j) p) =O[𝓝 p] (fun y => y - p))
    (hM : ∀ᶠ y in 𝓝 x, HasProjectionMultiplier g y) :
    Newton.StrongApproximationAt (bestApprox (inequalityFeasible g))
      (fun y => (fun A : E →L[ℝ] E => (A : E → E)) '' projectionNewtonOperators hg hcv y) x := by
  obtain ⟨C, hC, hQ⟩ := projectionNewtonOperators_eventually_second_order hg hcv hc hh
  refine ⟨C, hC, ?_⟩
  filter_upwards [hM, hQ] with y hy hQy
  refine ⟨(projectionNewtonOperators_nonempty_of_hasProjectionMultiplier hg hcv hy).image _, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨A.map_zero, hQy A hA⟩

end Constrained
