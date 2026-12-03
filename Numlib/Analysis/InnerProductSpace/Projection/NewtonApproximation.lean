/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Numlib.Analysis.Calculus.FiniteSelection
import Numlib.Analysis.Convex.Set.Caratheodory
import Numlib.Analysis.InnerProductSpace.Projection.SchurModel
import Numlib.Nonlinear.Newton.Model

/-!
# First-order Newton model estimate for a convex projector
-/

open Asymptotics ContinuousLinearMap Filter InnerProductSpace Metric Set Topology
open scoped BigOperators

namespace Constrained

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {g : κ → E → ℝ} {x : E}

/-- The linearized primal–multiplier equations for an independent projection block. -/
noncomputable def projectionSaddleOperator {J : Finset κ} (G : E →ₗ[ℝ] E)
    (T : (EuclideanSpace ℝ J) →ₗ[ℝ] E) : E × (EuclideanSpace ℝ J) →L[ℝ] E × (EuclideanSpace ℝ J) :=
  ((G.toContinuousLinearMap.comp (fst ℝ E (EuclideanSpace ℝ J))) +
    T.toContinuousLinearMap.comp (snd ℝ E (EuclideanSpace ℝ J))).prod
    (-(T.adjoint.toContinuousLinearMap.comp (fst ℝ E (EuclideanSpace ℝ J))))

omit [CompleteSpace E] in
/-- Coercivity and independent multiplier directions give an injective saddle operator. -/
theorem projectionSaddleOperator_injective {J : Finset κ} {G : E →ₗ[ℝ] E}
    {T : (EuclideanSpace ℝ J) →ₗ[ℝ] E} (hG : G.IsCoercive) (hT : Function.Injective T) :
    Function.Injective (projectionSaddleOperator G T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have ht : G z.1 + T z.2 = 0 := congrArg Prod.fst hz
  have hb : -(T.adjoint z.1) = 0 := congrArg Prod.snd hz
  have horth : T.adjoint z.1 = 0 := neg_eq_zero.mp hb
  have hquad := congrArg (fun w : E => inner ℝ w z.1) ht
  rw [inner_add_left, ← T.adjoint_inner_right, horth, inner_zero_right, add_zero,
    inner_zero_left] at hquad
  have hz₁ : z.1 = 0 := by
    by_contra hf
    exact (hG.inner_self_pos hf).ne' hquad
  have hz₂ : z.2 = 0 := by
    apply hT
    simpa [hz₁] using ht
  exact Prod.ext hz₁ hz₂

/-- The smooth equalities of a fixed projection support block. -/
noncomputable def projectionKKTSystem (g : κ → E → ℝ) (J : Finset κ)
    (w : E × (EuclideanSpace ℝ J)) : E × (EuclideanSpace ℝ J) :=
  (w.1 + supportedGradientMap g J w.1 w.2, -WithLp.toLp 2 fun j : J => g j w.1)

omit [FiniteDimensional ℝ E] in
private theorem projectionKKTSystem_contDiff_one (hg : ∀ j, ContDiff ℝ 2 (g j))
    (J : Finset κ) : ContDiff ℝ 1 (projectionKKTSystem g J) := by
  apply ContDiff.prodMk
  · exact contDiff_fst.add (((contDiff_one_supportedGradientMap hg J).comp contDiff_fst).clm_apply
      contDiff_snd)
  · apply ContDiff.neg
    exact (contDiff_piLp' 2 fun j : J => ((hg j).of_le (m := 1) (by decide)).comp
      contDiff_fst)

private theorem supportedGradientMap_adjoint_apply (g : κ → E → ℝ) {J : Finset κ}
    (p v : E) (j : J) :
    (LinearMap.adjoint (supportedGradientMap g J p : (EuclideanSpace ℝ J) →ₗ[ℝ] E) v) j =
      fderiv ℝ (g j) p v := by
  classical
  let T : (EuclideanSpace ℝ J) →ₗ[ℝ] E := supportedGradientMap g J p
  have hb : T (EuclideanSpace.single j 1) = gradient (g j) p := by
    change supportedGradientMap g J p (EuclideanSpace.single j 1) = _
    rw [supportedGradientMap_apply, Finset.sum_eq_single j]
    · rw [PiLp.single_eq_same, one_smul]
    · intro k _ hk
      rw [PiLp.single_eq_of_ne 2 hk, zero_smul]
    · simp
  have he := T.adjoint_inner_left (EuclideanSpace.single j 1) v
  change inner ℝ (T.adjoint v) (EuclideanSpace.single j 1) =
    inner ℝ v (T (EuclideanSpace.single j 1)) at he
  rw [EuclideanSpace.inner_single_right, hb,
    real_inner_comm (gradient (g j) p) v, inner_gradient_left] at he
  simpa using he

/-- The derivative of the equalities on a fixed projection support block. -/
theorem projectionKKTSystem_hasFDerivAt_of_contDiffAt
    (J : Finset κ) (w : E × EuclideanSpace ℝ J) (hg : ∀ j, ContDiffAt ℝ 2 (g j) w.1) :
    HasFDerivAt (projectionKKTSystem g J)
      (projectionSaddleOperator (projectionNewtonMetric g J w.1 w.2)
        (supportedGradientMap g J w.1)) w := by
  let T : (EuclideanSpace ℝ J) →ₗ[ℝ] E := supportedGradientMap g J w.1
  let G := projectionNewtonMetric g J w.1 w.2
  let D₁ := G.toContinuousLinearMap.comp (fst ℝ E (EuclideanSpace ℝ J)) +
      T.toContinuousLinearMap.comp (snd ℝ E (EuclideanSpace ℝ J))
  let D₂ := T.adjoint.toContinuousLinearMap.comp (fst ℝ E (EuclideanSpace ℝ J))
  have h₁ : HasFDerivAt (fun w : E × (EuclideanSpace ℝ J) => w.1 +
      ∑ j : J, w.2 j • gradient (g j) w.1) D₁ w := by
    have hs (j : J) := (((PiLp.proj 2 (fun _ : J => ℝ) j).hasFDerivAt).comp w
      (snd ℝ E (EuclideanSpace ℝ J)).hasFDerivAt).smul
        ((Optimization.hasFDerivAt_gradient_hessianOperator (hg j)).comp w
          (fst ℝ E (EuclideanSpace ℝ J)).hasFDerivAt)
    have hsum := (fst ℝ E (EuclideanSpace ℝ J)).hasFDerivAt.add
      (HasFDerivAt.sum (u := Finset.univ) fun j _ => hs j)
    convert hsum using 1
    · funext z
      rw [Pi.add_apply, Finset.sum_apply]
      rfl
    · apply ContinuousLinearMap.ext
      intro z
      simp only [D₁, G, T, add_apply, sum_apply, smul_apply, comp_apply, smulRight_apply,
        PiLp.proj_apply, LinearMap.coe_toContinuousLinearMap', projectionNewtonMetric,
        LinearMap.add_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        Function.comp_apply, Finset.sum_add_distrib]
      change (z.1 + (∑ j : J, w.2 j • Optimization.hessianOperator (g j) w.1 z.1)) +
        supportedGradientMap g J w.1 z.2 =
        z.1 + ((∑ j : J, w.2 j • Optimization.hessianOperator (g j) w.1 z.1) +
          ∑ j : J, z.2 j • gradient (g j) w.1)
      rw [supportedGradientMap_apply, add_assoc]
  have h₂ : HasFDerivAt (fun w : E × EuclideanSpace ℝ J =>
      WithLp.toLp 2 (fun j : J => g j w.1)) D₂ w := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro j
    have he : (PiLp.proj 2 (fun _ : J => ℝ) j).comp D₂ =
        (fderiv ℝ (g j) w.1).comp (fst ℝ E (EuclideanSpace ℝ J)) := by
      apply ContinuousLinearMap.ext
      intro z
      exact supportedGradientMap_adjoint_apply g w.1 z.1 j
    rw [he, hasFDerivWithinAt_univ]
    exact (((hg j).differentiableAt (by decide)).hasFDerivAt.comp w
      (fst ℝ E (EuclideanSpace ℝ J)).hasFDerivAt)
  convert h₁.prodMk h₂.neg using 1
  · funext q
    exact Prod.ext (by simp only [projectionKKTSystem, supportedGradientMap_apply]) rfl
  · rfl

private theorem projectionKKTSystem_hasFDerivAt (hg : ∀ j, ContDiff ℝ 2 (g j))
    (J : Finset κ) (w : E × (EuclideanSpace ℝ J)) :
    HasFDerivAt (projectionKKTSystem g J)
      (projectionSaddleOperator (projectionNewtonMetric g J w.1 w.2)
        (supportedGradientMap g J w.1)) w :=
  projectionKKTSystem_hasFDerivAt_of_contDiffAt J w (fun j => (hg j).contDiffAt)

omit [FiniteDimensional ℝ E] in
private theorem projectionKKTSystem_eq {J : Finset κ} {l : (EuclideanSpace ℝ J)}
    (h : IsSupportedProjectionMultiplier g J x l) :
    projectionKKTSystem g J (bestApprox (inequalityFeasible g) x, l) = (x, 0) := by
  apply Prod.ext
  · change bestApprox (inequalityFeasible g) x + _ = x
    rw [h.2.2, add_sub_cancel]
  · change -(WithLp.toLp 2 (fun j : J => g j (bestApprox (inequalityFeasible g) x))) = 0
    rw [neg_eq_zero]
    ext j
    exact mem_activeSet.mp (h.1 j.2)

private theorem eventually_reversed_newton_error {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Φ : V → V} {v₀ : V} (hΦ : ContDiff ℝ 1 Φ)
    (hI : Function.Injective (fderiv ℝ Φ v₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 v₀, ∀ d, fderiv ℝ Φ v d = Φ v - Φ v₀ →
      ‖v - v₀ - d‖ ≤ ε * ‖v - v₀‖ := by
  let D := fderiv ℝ Φ
  obtain ⟨C, hC, hA⟩ := (D v₀).toLinearMap.injective_iff_antilipschitz.mp hI
  have hC' : 0 < (C : ℝ) := hC
  let δ := ε / (4 * (C : ℝ))
  let R := min δ (1 / (2 * (C : ℝ)))
  have hδ : 0 < δ := by positivity
  have hR : 0 < R := lt_min hδ (by positivity)
  have hD : ∀ᶠ v in 𝓝 v₀, ‖D v - D v₀‖ < R := by
    have hc : ContinuousAt (fun v => D v - D v₀) v₀ :=
      (hΦ.continuous_fderiv one_ne_zero).continuousAt.sub continuousAt_const
    exact hc.norm.tendsto.eventually_lt_const (by simpa using hR)
  have hrem : ∀ᶠ v in 𝓝 v₀, ‖Φ v - Φ v₀ - D v₀ (v - v₀)‖ ≤ δ * ‖v - v₀‖ :=
    isLittleO_iff.mp ((hΦ.differentiable one_ne_zero v₀).hasFDerivAt.isLittleO) hδ
  filter_upwards [hD, hrem] with v hvD hvR d hd
  let w := v - v₀ - d
  have hvδ : ‖D v - D v₀‖ ≤ δ := hvD.le.trans (min_le_left _ _)
  have hvC : (C : ℝ) * ‖D v - D v₀‖ ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (hvD.le.trans (min_le_right _ _)) hC'.le
    have he : (C : ℝ) * (1 / (2 * (C : ℝ))) = 1 / 2 := by field_simp
    rwa [he] at h
  have h₁ : ‖D v w‖ ≤ (2 * δ) * ‖v - v₀‖ := by
    have he : D v w = (D v - D v₀) (v - v₀) -
        (Φ v - Φ v₀ - D v₀ (v - v₀)) := by
      have hd' : D v d = Φ v - Φ v₀ := hd
      simp only [w, map_sub, hd', sub_apply]
      abel
    rw [he, two_mul, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (((D v - D v₀).le_opNorm _).trans (mul_le_mul_of_nonneg_right hvδ (norm_nonneg _))) hvR)
  have h₂ : ‖D v₀ w‖ ≤ (2 * δ) * ‖v - v₀‖ + ‖D v - D v₀‖ * ‖w‖ := by
    have he : D v₀ w = D v w - (D v - D v₀) w := by rw [sub_apply, sub_sub_cancel]
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add h₁ ((D v - D v₀).le_opNorm w))
  have hnorm := (D v₀).bound_of_antilipschitz hA w
  have h₂' := mul_le_mul_of_nonneg_left h₂ hC'.le
  have hc' := mul_le_mul_of_nonneg_right hvC (norm_nonneg w)
  have hcδ : (C : ℝ) * (2 * δ) = ε / 2 := by dsimp only [δ]; field_simp; norm_num
  have he : (C : ℝ) * (2 * δ * ‖v - v₀‖ + ‖D v - D v₀‖ * ‖w‖) =
      ε / 2 * ‖v - v₀‖ + ((C : ℝ) * ‖D v - D v₀‖) * ‖w‖ := by
    rw [← hcδ]
    ring
  rw [he] at h₂'
  change ‖w‖ ≤ ε * ‖v - v₀‖
  linarith only [hnorm, h₂', hc']

section Estimate

variable [Finite κ]

/-- The projection Newton models satisfy the uniform first-order estimate at
an input whose projection satisfies the inequality CRCQ. -/
theorem projectionNewtonOperators_eventually_first_order
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    {ε : ℝ} (hε : 0 < ε) :
    let P := bestApprox (inequalityFeasible g)
    ∀ᶠ y in 𝓝 x, ∀ A ∈ projectionNewtonOperators hg hcv y,
      ‖P y + A (x - y) - P x‖ ≤ ε * ‖y - x‖ := by
  classical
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
  obtain ⟨η, hη, hN⟩ := exists_eventually_supportedProjectionBlocks_subset_lipschitz hg hcv hc
  let B := max 1 η
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let G (J : Finset κ) (u : E) (l : (EuclideanSpace ℝ J)) := projectionNewtonMetric g J (P u) l
  let T (J : Finset κ) (u : E) : (EuclideanSpace ℝ J) →ₗ[ℝ] E := supportedGradientMap g J (P u)
  have hstep (J : Finset κ) : ∀ᶠ y in 𝓝 x, ∀ (l : (EuclideanSpace ℝ J))
      (hI : LinearIndependent ℝ (fun j : J => gradient (g j) (P y)))
      (hl : IsSupportedProjectionMultiplier g J y l),
      let A := schurProjectionOperator (G J y l)
        ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one hg hcv J (P y) l hl.2.1⟩
        (T J y) ((supportedGradientMap_injective_iff g J (P y)).mpr hI)
      ‖P y + A (x - y) - P x‖ ≤ ε * ‖y - x‖ := by
    by_cases hJ : J ∈ supportedProjectionBlocks g x
    · obtain ⟨hI₀, l₀, hl₀⟩ := hJ
      let v₀ : E × (EuclideanSpace ℝ J) := (P x, l₀)
      let Φ := projectionKKTSystem g J
      have hD₀ := (projectionKKTSystem_hasFDerivAt hg J v₀).fderiv
      have hc₀ : (G J x l₀).IsCoercive := ⟨1, one_pos,
        projectionNewtonMetric_isCoerciveWith_one hg hcv J (P x) l₀ hl₀.2.1⟩
      have hi₀ : Function.Injective (fderiv ℝ Φ v₀) := by
        rw [hD₀]
        exact projectionSaddleOperator_injective hc₀
          ((supportedGradientMap_injective_iff g J (P x)).mpr hI₀)
      obtain ⟨r, hr, hE⟩ := Metric.eventually_nhds_iff.mp
        (eventually_reversed_newton_error (projectionKKTSystem_contDiff_one hg J) hi₀
          (div_pos hε hB))
      have hdist : ∀ᶠ y in 𝓝 x, B * ‖y - x‖ < r := by
        have hcont : ContinuousAt (fun y => B * ‖y - x‖) x := by fun_prop
        exact hcont.tendsto.eventually_lt_const (by simpa using hr)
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
        rw [(projectionKKTSystem_hasFDerivAt hg J v).fderiv,
          projectionKKTSystem_eq hl, projectionKKTSystem_eq hl₀]
        apply Prod.ext
        · exact hw₁
        · change -((T J y).adjoint (A (y - x))) = 0 - 0
          rw [hw₂, neg_zero, sub_zero]
      have ho : ‖(v - v₀ - d).1‖ ≤ ‖v - v₀ - d‖ := norm_fst_le _
      have hE' := (hE hv' d hd).trans (mul_le_mul_of_nonneg_left hv (div_nonneg hε.le hB.le))
      change ‖P y + A (x - y) - P x‖ ≤ ε * ‖y - x‖
      have he : P y + A (x - y) - P x = (v - v₀ - d).1 := by
        change P y + A (x - y) - P x = P y - P x - A (y - x)
        rw [map_sub, map_sub]
        abel
      rw [he]
      exact ho.trans (hE'.trans_eq (by rw [← mul_assoc, div_mul_cancel₀ _ hB.ne']))
    · exact hN.mono fun y hy l hI hl => (hJ (hy.1 ⟨hI, l, hl⟩)).elim
  filter_upwards [eventually_all.mpr hstep] with y hy A hA
  obtain ⟨J, l, hI, hl, rfl⟩ := hA
  exact hy J l hI hl

end Estimate

section Multipliers

variable [Fintype κ]

/-- The normal residual of the projection is a nonnegative combination of
the active constraint gradients. -/
def HasProjectionMultiplier (g : κ → E → ℝ) (x : E) : Prop :=
  let p := bestApprox (inequalityFeasible g) x
  ∃ l : κ → ℝ, (∀ j, 0 ≤ l j) ∧ (∀ j ∉ activeSet g p, l j = 0) ∧
    ∑ j, l j • gradient (g j) p = x - p

/-- A projection multiplier gives a Newton model by eliminating dependent
gradients from its positive support. -/
theorem projectionNewtonOperators_nonempty_of_hasProjectionMultiplier
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hx : HasProjectionMultiplier g x) : (projectionNewtonOperators hg hcv x).Nonempty := by
  classical
  let p := bestApprox (inequalityFeasible g) x
  obtain ⟨w, hw, hzero, hsum⟩ := hx
  let I := Finset.univ.filter (fun j => 0 < w j)
  have hI (j : κ) (hj : j ∈ I) : 0 < w j := (Finset.mem_filter.mp hj).2
  obtain ⟨J, l, hJ, hl, hi, he⟩ := ConvexAnalysis.exists_subset_linearIndepOn_of_sum
    (fun j => gradient (g j) p) I w hI
  let lJ : EuclideanSpace ℝ J := WithLp.toLp 2 fun j : J => l j
  have hlJ : IsSupportedProjectionMultiplier g J x lJ := by
    refine ⟨?_, fun j => (hl j j.2).le, ?_⟩
    · intro j hj
      by_contra hn
      exact (hI j (hJ hj)).ne' (hzero j hn)
    · rw [supportedGradientMap_apply]
      change (∑ j : J, l j • gradient (g j) p) = x - p
      have hc := Finset.sum_coe_sort J (fun j => l j • gradient (g j) p)
      refine Eq.trans hc (Eq.trans he ?_)
      refine Eq.trans ?_ hsum
      dsimp only [I]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rfl
      · rw [le_antisymm (le_of_not_gt h) (hw j), zero_smul]
  exact ⟨_, J, lJ, hi, hlJ, rfl⟩

/-- Local existence of projection multipliers turns the uniform first-order
estimate into a Newton approximation with nonempty model values. -/
theorem projectionNewtonOperators_approximationAt_of_eventually_hasProjectionMultiplier
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    (hM : ∀ᶠ y in 𝓝 x, HasProjectionMultiplier g y) :
    Newton.ApproximationAt (bestApprox (inequalityFeasible g))
      (fun y => (fun A : E →L[ℝ] E => (A : E → E)) '' projectionNewtonOperators hg hcv y) x := by
  let P := bestApprox (inequalityFeasible g)
  let fam := projectionNewtonOperators hg hcv
  obtain ⟨r, hr, hR⟩ := Metric.eventually_nhds_iff.mp
    (projectionNewtonOperators_eventually_first_order hg hcv hc zero_lt_one)
  let S (t : ℝ) : Set ℝ := insert 0
    {v | ∃ y : E, ∃ A ∈ fam y, dist y x < r ∧ 0 < ‖y - x‖ ∧ ‖y - x‖ ≤ |t| ∧
      v = ‖P y + A (x - y) - P x‖ / ‖y - x‖}
  have hSne (t : ℝ) : (S t).Nonempty := ⟨0, by simp [S]⟩
  have hSb (t : ℝ) : BddAbove (S t) := by
    refine ⟨1, ?_⟩
    rintro v (rfl | ⟨y, A, hA, hy, hy0, -, rfl⟩)
    · exact zero_le_one
    · exact (div_le_iff₀ hy0).mpr (by simpa using hR hy A hA)
  let Δ (t : ℝ) := sSup (S t)
  have hΔ (t : ℝ) : 0 ≤ Δ t := le_csSup (hSb t) (mem_insert _ _)
  have hΔ0 : Δ 0 = 0 := by
    have he : S 0 = {0} := by
      ext v
      constructor
      · rintro (rfl | ⟨y, A, _, _, hy0, hy, _⟩)
        · exact mem_singleton 0
        · exact ((not_le_of_gt hy0) (by simpa using hy)).elim
      · exact fun hv => Or.inl hv
    simp [Δ, he]
  have hΔcont : ContinuousAt Δ 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨s, hs, hf⟩ := Metric.eventually_nhds_iff.mp
      (projectionNewtonOperators_eventually_first_order hg hcv hc (half_pos hε))
    refine ⟨s, hs, fun t ht => ?_⟩
    have hb : Δ t ≤ ε / 2 := by
      refine csSup_le (hSne t) ?_
      rintro v (rfl | ⟨y, A, hA, _, hy0, hy, rfl⟩)
      · exact (half_pos hε).le
      · apply (div_le_iff₀ hy0).mpr
        apply hf _ A hA
        rw [dist_eq_norm]
        exact hy.trans_lt (by simpa [Real.dist_eq] using ht)
    rw [Real.dist_eq, hΔ0, sub_zero, abs_of_nonneg (hΔ t)]
    exact hb.trans_lt (half_lt_self hε)
  refine ⟨Δ, hΔcont, hΔ0, hΔ, ?_⟩
  have hn : ∀ᶠ y in 𝓝 x, dist y x < r := isOpen_ball.mem_nhds (mem_ball_self hr)
  filter_upwards [hM, hn] with y hy hyR
  refine ⟨(projectionNewtonOperators_nonempty_of_hasProjectionMultiplier hg hcv hy).image _, ?_⟩
  rintro M ⟨A, hA, rfl⟩
  refine ⟨map_zero A, ?_⟩
  change ‖P y + A (x - y) - P x‖ ≤ Δ ‖y - x‖ * ‖y - x‖
  rcases eq_or_ne y x with rfl | hyx
  · rw [sub_self, map_zero, add_zero, sub_self, norm_zero, mul_zero]
  · have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    apply (div_le_iff₀ hpos).mp
    apply le_csSup (hSb ‖y - x‖)
    exact Or.inr ⟨y, A, hA, hyR, hpos, le_abs_self _, rfl⟩

end Multipliers

section ProjectionCharts

variable [Fintype κ]

omit [Fintype κ] in
private theorem exists_projection_chart [Finite κ] (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j)) (hKcl : IsClosed (inequalityFeasible g))
    (hKcv : Convex ℝ (inequalityFeasible g)) (hKne : (inequalityFeasible g).Nonempty)
    {J : Finset κ} (hJ : J ∈ supportedProjectionBlocks g x)
    {l₀ : EuclideanSpace ℝ J} (hl₀ : IsSupportedProjectionMultiplier g J x l₀)
    {η : ℝ} :
    ∃ f : E → E, ContDiffAt ℝ 1 f x ∧ f x = bestApprox (inequalityFeasible g) x ∧
      HasFDerivAt f (schurProjectionOperator (projectionNewtonMetric g J
        (bestApprox (inequalityFeasible g) x) l₀)
        (by
          let := Fintype.ofFinite κ
          exact ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one hg hcv J
            (bestApprox (inequalityFeasible g) x) l₀ hl₀.2.1⟩)
        (supportedGradientMap g J (bestApprox (inequalityFeasible g) x)).toLinearMap
        ((supportedGradientMap_injective_iff g J _).mpr hJ.1)) x ∧
      ∀ᶠ y in 𝓝 x, ∀ l : EuclideanSpace ℝ J, IsSupportedProjectionMultiplier g J y l →
        ‖l - l₀‖ ≤ η * ‖y - x‖ → bestApprox (inequalityFeasible g) y = f y := by
  let := Fintype.ofFinite κ
  let V := E × EuclideanSpace ℝ J
  let P := bestApprox (inequalityFeasible g)
  let z₀ : V := (P x, l₀)
  let Φ := projectionKKTSystem g J
  let T : EuclideanSpace ℝ J →ₗ[ℝ] E := supportedGradientMap g J z₀.1
  let D : V →L[ℝ] V := projectionSaddleOperator (projectionNewtonMetric g J z₀.1 z₀.2) T
  have hD : HasFDerivAt Φ D z₀ := projectionKKTSystem_hasFDerivAt hg J z₀
  have hi : Function.Injective D := projectionSaddleOperator_injective
    ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one hg hcv J (P x) l₀ hl₀.2.1⟩
    ((supportedGradientMap_injective_iff g J (P x)).mpr hJ.1)
  let d : V ≃L[ℝ] V := (LinearEquiv.ofInjectiveEndo D.toLinearMap hi).toContinuousLinearEquiv
  have hD' : HasFDerivAt Φ (d : V →L[ℝ] V) z₀ := hD
  have hΦ : ContDiffAt ℝ 1 Φ z₀ := (projectionKKTSystem_contDiff_one hg J).contDiffAt
  let e := hΦ.toOpenPartialHomeomorph Φ hD' one_ne_zero
  have hz₀ : z₀ ∈ e.source := hΦ.mem_toOpenPartialHomeomorph_source hD' one_ne_zero
  have he : (e : V → V) = Φ := rfl
  let f (y : E) := (e.symm (y, 0)).1
  have hΦ₀ : Φ z₀ = (x, 0) := projectionKKTSystem_eq hl₀
  have heInv : ContDiffAt ℝ 1 e.symm (x, 0) := by
    rw [← hΦ₀]
    exact hΦ.to_localInverse hD' one_ne_zero
  have hparam : ContDiffAt ℝ 1 (fun y : E ↦ (y, (0 : EuclideanSpace ℝ J))) x :=
    contDiffAt_id.prodMk contDiffAt_const
  have hf : ContDiffAt ℝ 1 f x := (heInv.comp x hparam).fst
  have hfbase : f x = P x := by
    have h := e.left_inv hz₀
    rw [he, hΦ₀] at h
    exact congrArg Prod.fst h
  have heInvDeriv : HasFDerivAt e.symm (d.symm : V →L[ℝ] V) (x, 0) := by
    rw [← hΦ₀]
    exact (hΦ.hasStrictFDerivAt' hD' one_ne_zero).to_localInverse.hasFDerivAt
  have hder := (heInvDeriv.comp x
    ((inl ℝ E (EuclideanSpace ℝ J)).hasFDerivAt (x := x))).fst
  let G := projectionNewtonMetric g J z₀.1 z₀.2
  let hG : G.IsCoercive := ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one
    hg hcv J (P x) l₀ hl₀.2.1⟩
  let hT := (supportedGradientMap_injective_iff g J (P x)).mpr hJ.1
  let R := schurProjectionOperator G hG T hT
  have hRe : (fst ℝ E (EuclideanSpace ℝ J)).comp
      ((d.symm : V →L[ℝ] V).comp (inl ℝ E (EuclideanSpace ℝ J))) = R := by
    ext v
    obtain ⟨l, hl₁, hl₂⟩ := schurProjectionOperator_exists_multiplier G hG T hT v
    have he : d (R v, l) = (v, 0) := by
      change (G (R v) + T l, -(T.adjoint (R v))) = (v, 0)
      exact Prod.ext hl₁ (by rw [hl₂, neg_zero])
    change (d.symm (v, 0)).1 = R v
    rw [← he, d.symm_apply_apply]
  rw [hRe] at hder
  obtain ⟨r, hr, hsource⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hz₀)
  let B := max 1 η
  have hsmall : ∀ᶠ y in 𝓝 x, B * ‖y - x‖ < r := by
    have hcont : ContinuousAt (fun y : E ↦ B * ‖y - x‖) x := by fun_prop
    exact hcont.tendsto.eventually_lt_const (by simpa using hr)
  refine ⟨f, hf, hfbase, hder, ?_⟩
  filter_upwards [hsmall] with y hy l hl hlclose
  let z : V := (P y, l)
  have hz : z ∈ e.source := by
    apply hsource
    rw [mem_ball, dist_eq_norm]
    change max ‖P y - P x‖ ‖l - l₀‖ < r
    refine max_lt ?_ ?_
    · exact (norm_bestApprox_sub_bestApprox_le hKne hKcl hKcv y x).trans_lt
        ((le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)).trans_lt hy)
    · exact hlclose.trans_lt
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans_lt hy)
  have hloc := e.left_inv hz
  rw [he, show Φ z = (y, 0) from projectionKKTSystem_eq hl] at hloc
  exact (congrArg Prod.fst hloc).symm

/-- Near a feasible-relative CRCQ projector with multipliers, every selected
smooth chart comes from a base active block. Its Jacobian is the primal
Schur operator of the block's saddle system. -/
theorem exists_supportedProjectionSelection_with_derivative
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    (hm : ∀ᶠ y in 𝓝 x, HasProjectionMultiplier g y) :
    let I := supportedProjectionBlocks g x
    let p := bestApprox (inequalityFeasible g) x
    ∃ (l₀ : ∀ j : I, EuclideanSpace ℝ j.1) (f : I → E → E),
      (∃ hl₀ : ∀ j : I, IsSupportedProjectionMultiplier g j.1 x (l₀ j),
        ∀ j : I, ContDiffAt ℝ 1 (f j) x ∧ f j x = p ∧
          HasFDerivAt (f j) (schurProjectionOperator
            (projectionNewtonMetric g j.1 p (l₀ j))
            ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one hg hcv j.1 p (l₀ j)
              (hl₀ j).2.1⟩
            (supportedGradientMap g j.1 p).toLinearMap
            ((supportedGradientMap_injective_iff g j.1 p).mpr j.2.1)) x) ∧
      ∀ᶠ y in 𝓝 x, ∃ j : I, bestApprox (inequalityFeasible g) y = f j y := by
  classical
  let K := inequalityFeasible g
  let P := bestApprox K
  have hK : K = ⋂ j, {p | g j p ≤ 0} := by ext p; simp [K, inequalityFeasible]
  have hKne : K.Nonempty := ⟨P x, hc.1⟩
  have hKcl : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun j ↦ isClosed_le (hg j).continuous continuous_const
  have hKcv : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun j ↦ by simpa using (hcv j).convex_le 0
  obtain ⟨η, -, hblocks⟩ := exists_eventually_supportedProjectionBlocks_subset_lipschitz hg hcv hc
  let I := supportedProjectionBlocks g x
  have hI : ∀ j : I, ∃ l₀, IsSupportedProjectionMultiplier g j x l₀ :=
    fun j ↦ j.2.2
  choose l₀ hl₀ using hI
  have hcharts (j : I) := exists_projection_chart hg hcv hKcl hKcv hKne j.2 (hl₀ j) (η := η)
  choose f hf hbase hder hchart using hcharts
  have hsel : ∀ᶠ y in 𝓝 x, ∃ j : I, P y = f j y := by
    filter_upwards [hm, hblocks, eventually_all.mpr hchart] with y hmy ⟨hsub, hdist⟩ hy
    obtain ⟨_, J, l, hi, hl, _⟩ :=
      projectionNewtonOperators_nonempty_of_hasProjectionMultiplier hg hcv hmy
    have hJ : J ∈ supportedProjectionBlocks g y := ⟨hi, l, hl⟩
    let j : I := ⟨J, hsub hJ⟩
    obtain ⟨l', hl', hd⟩ := hdist J hJ l hl
    rw [hl'.eq j.2.1 (hl₀ j)] at hd
    exact ⟨j, hy j l hl hd⟩
  exact ⟨l₀, f, ⟨hl₀, fun j => ⟨hf j, hbase j, hder j⟩⟩, hsel⟩

/-- Near a feasible-relative CRCQ projection with locally existing
projection multipliers, the projector is a finite selection of smooth
inverse KKT charts. -/
theorem exists_piecewiseC1WithOn_bestApprox_of_eventually_hasProjectionMultiplier
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    (hm : ∀ᶠ y in 𝓝 x, HasProjectionMultiplier g y) :
    Continuous (bestApprox (inequalityFeasible g)) ∧
      ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
        ∃ k > 0, ∃ f : Fin k → E → E,
          IsPiecewiseC1WithOn (bestApprox (inequalityFeasible g)) f U := by
  classical
  let K := inequalityFeasible g
  let P := bestApprox K
  have hK : K = ⋂ j, {p | g j p ≤ 0} := by ext p; simp [K, inequalityFeasible]
  have hKne : K.Nonempty := ⟨P x, hc.1⟩
  have hKcl : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun j ↦ isClosed_le (hg j).continuous continuous_const
  have hKcv : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun j ↦ by simpa using (hcv j).convex_le 0
  have hPc := (lipschitzWith_bestApprox hKne hKcl hKcv).continuous
  obtain ⟨_, f, ⟨_, hf⟩, hsel⟩ :=
    exists_supportedProjectionSelection_with_derivative hg hcv hc hm
  let I := supportedProjectionBlocks g x
  have hcall : ∀ᶠ y in 𝓝 x, ∀ j : I, ContDiffAt ℝ 1 (f j) y :=
    eventually_all.mpr fun j ↦ (hf j).1.eventually (by simp)
  obtain ⟨r, hr, hU⟩ := Metric.mem_nhds_iff.mp (hcall.and hsel)
  let : Nonempty I := by
    have hx : ∃ j : I, P x = f j x := mem_of_mem_nhds hsel
    exact ⟨hx.choose⟩
  let := Fintype.ofFinite I
  let e := Fintype.equivFin I
  refine ⟨hPc, ball x r, isOpen_ball, mem_ball_self hr, Fintype.card I, Fintype.card_pos,
    fun j ↦ f (e.symm j), ⟨⟨hPc.continuousOn, ?_⟩, ?_⟩⟩
  · intro y hy
    obtain ⟨j, hj⟩ := (hU hy).2
    exact ⟨e j, by simpa only [activePieces, mem_ofPred_eq, e.symm_apply_apply] using hj⟩
  · exact fun j y hy ↦ ((hU hy).1 (e.symm j)).contDiffWithinAt

end ProjectionCharts

end Constrained
