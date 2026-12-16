/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.Basic
import Numlib.Analysis.InnerProductSpace.Dual
import Numlib.Analysis.InnerProductSpace.Projection.Convex
import Numlib.Optimization.Constrained

/-!
# Local stability of supported projection multipliers

An independent support block gives an injective map from its multiplier coefficients
to the normal residual of the projector. The constant-rank constraint qualification
ensures that a nearby independent active block is still independent at the base point.
-/

open ContinuousLinearMap Filter InnerProductSpace Metric Set Topology

namespace Constrained

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {g : κ → E → ℝ} {x : E}

/-- The feasible set of a family of inequalities with no equality constraints. -/
def inequalityFeasible (g : κ → E → ℝ) : Set E :=
  {p | ∀ j, g j p ≤ 0}

/-- The inequality-only constant-rank constraint qualification at a feasible point.
Every subset of the active gradients has constant rank on a feasible neighborhood. -/
def IsInequalityCRCQPoint (g : κ → E → ℝ) (p : E) : Prop :=
  p ∈ inequalityFeasible g ∧
    ∀ᶠ q in 𝓝[inequalityFeasible g] p, ∀ J : Finset κ, (J : Set κ) ⊆ activeSet g p →
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : J => gradient (g j) q)) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : J => gradient (g j) p))

/-- The linear combination of gradients with coefficients on the specified block. -/
noncomputable def supportedGradientMap (g : κ → E → ℝ) (J : Finset κ) (p : E) :
    EuclideanSpace ℝ J →L[ℝ] E :=
  ∑ j : J, (PiLp.proj 2 (fun _ : J => ℝ) j).smulRight (gradient (g j) p)

/-- The supported gradient map is the corresponding weighted sum. -/
theorem supportedGradientMap_apply (g : κ → E → ℝ) (J : Finset κ) (p : E)
    (l : EuclideanSpace ℝ J) :
    supportedGradientMap g J p l = ∑ j : J, l j • gradient (g j) p := by
  simp only [supportedGradientMap, sum_apply, smulRight_apply, PiLp.proj_apply]

/-- The range of the supported gradient synthesis map is the span of its gradient rows. -/
theorem range_supportedGradientMap (g : κ → E → ℝ) (J : Finset κ) (p : E) :
    (supportedGradientMap g J p).toLinearMap.range =
      Submodule.span ℝ (Set.range fun j : J ↦ gradient (g j) p) := by
  rw [← Fintype.range_linearCombination]
  ext v
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    supportedGradientMap_apply, Fintype.linearCombination_apply]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨WithLp.ofLp l, rfl⟩
  · rintro ⟨l, rfl⟩
    exact ⟨WithLp.toLp 2 l, rfl⟩

/-- Twice differentiable constraints give a continuously differentiable synthesis map. -/
theorem contDiff_one_supportedGradientMap (hg : ∀ j, ContDiff ℝ 2 (g j)) (J : Finset κ) :
    ContDiff ℝ 1 (supportedGradientMap g J) := by
  unfold supportedGradientMap
  apply ContDiff.sum
  intro j _
  change ContDiff ℝ 1
    ((smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ J) E (PiLp.proj 2 (fun _ : J => ℝ) j)) ∘
      gradient (g j))
  apply ContDiff.continuousLinearMap_comp
  change ContDiff ℝ 1 ((toDualReal E).symm ∘ fderiv ℝ (g j))
  exact (hg j).fderiv_right (by decide) |>.continuousLinearMap_comp
    (toDualReal E).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Injectivity of the coefficient map is precisely linear independence of the block. -/
theorem supportedGradientMap_injective_iff (g : κ → E → ℝ) (J : Finset κ) (p : E) :
    Function.Injective (supportedGradientMap g J p) ↔
      LinearIndependent ℝ (fun j : J => gradient (g j) p) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  have he : (supportedGradientMap g J p : EuclideanSpace ℝ J → E) =
      (Fintype.linearCombination ℝ (fun j : J => gradient (g j) p)) ∘ WithLp.ofLp := by
    funext l
    simp [supportedGradientMap_apply, Fintype.linearCombination_apply]
  rw [he]
  exact ⟨fun h a b hab => congrArg WithLp.ofLp (h (by exact hab :
    (Fintype.linearCombination ℝ (fun j : J => gradient (g j) p) ∘ WithLp.ofLp)
      (WithLp.toLp 2 a) = _)), fun h => h.comp (WithLp.ofLp_injective 2)⟩

/-- A projection multiplier supported on the given block, specified by its block coordinates.
Extending by zero gives the usual inequality multiplier. -/
def IsSupportedProjectionMultiplier (g : κ → E → ℝ) (J : Finset κ) (u : E)
    (l : EuclideanSpace ℝ J) : Prop :=
  (J : Set κ) ⊆ activeSet g (bestApprox (inequalityFeasible g) u) ∧
    (∀ j, 0 ≤ l j) ∧
    supportedGradientMap g J (bestApprox (inequalityFeasible g) u) l =
      u - bestApprox (inequalityFeasible g) u

/-- The source's family of independent active blocks that support a projection multiplier. -/
def supportedProjectionBlocks (g : κ → E → ℝ) (u : E) : Set (Finset κ) :=
  {J | LinearIndependent ℝ (fun j : J => gradient (g j) (bestApprox (inequalityFeasible g) u)) ∧
    ∃ l, IsSupportedProjectionMultiplier g J u l}

/-- Two multipliers on the same independent support block are equal. -/
theorem IsSupportedProjectionMultiplier.eq {J : Finset κ} {l l' : EuclideanSpace ℝ J}
    (hi : LinearIndependent ℝ (fun j : J => gradient (g j) (bestApprox (inequalityFeasible g) x)))
    (hl : IsSupportedProjectionMultiplier g J x l)
    (hl' : IsSupportedProjectionMultiplier g J x l') : l = l' :=
  (supportedGradientMap_injective_iff _ _ _).mpr hi (hl.2.2.trans hl'.2.2.symm)

omit [CompleteSpace E] in
private theorem exists_eventually_bounded_supportedProjectionMultiplier
    {J : Finset κ} {u : E → E} {T : E → (EuclideanSpace ℝ J →L[ℝ] E)}
    (hu : Continuous u) (hT : Continuous T) (hi : Function.Injective (T x)) :
    ∃ R > 0, ∀ᶠ y in 𝓝 x, ∀ l, T y l = u y → ‖l‖ ≤ R := by
  obtain ⟨C, hC, hAnti⟩ := (T x).toLinearMap.injective_iff_antilipschitz.mp hi
  have he : ∀ᶠ y in 𝓝 x, ‖T y - T x‖ < (2 * (C : ℝ))⁻¹ :=
    ((hT.continuousAt.sub continuousAt_const).norm.tendsto).eventually_lt_const (by
      change ‖T x - T x‖ < _
      rw [sub_self, norm_zero]
      positivity)
  have huNear : ∀ᶠ y in 𝓝 x, ‖u y‖ < ‖u x‖ + 1 :=
    hu.continuousAt.norm.tendsto.eventually_lt_const (by linarith)
  refine ⟨2 * (C : ℝ) * (‖u x‖ + 1), by positivity, ?_⟩
  filter_upwards [he, huNear] with y hy hu' l hl
  have h0 : ‖l‖ ≤ (C : ℝ) * ‖T x l‖ := (T x).bound_of_antilipschitz hAnti l
  have h1 := (T y - T x).le_opNorm l
  rw [sub_apply, hl] at h1
  have h2 : ‖T x l‖ ≤ ‖u y‖ + ‖u y - T x l‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (u y) (u y - T x l)
  have hC' : 0 < (C : ℝ) := hC
  have hd : (C : ℝ) * ‖T y - T x‖ ≤ 1 / 2 := by
    have heq : (C : ℝ) * (2 * (C : ℝ))⁻¹ = 1 / 2 := by field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hy.le hC'.le
  have hb := mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl h1)) hC'.le
  have hm := mul_le_mul_of_nonneg_right hd (norm_nonneg l)
  have hp := mul_le_mul_of_nonneg_left hu'.le hC'.le
  nlinarith only [h0, hb, hm, hp]

private theorem isClosed_exists_supportedProjectionMultiplier_bounded (J : Finset κ)
    {P : E → E} (hP : Continuous P) (hg : ∀ j, Continuous (g j))
    (hT : Continuous (supportedGradientMap g J)) (R : ℝ) :
    IsClosed {u : E | ∃ l : EuclideanSpace ℝ J, ‖l‖ ≤ R ∧
      (∀ j : J, g j (P u) = 0) ∧ (∀ j, 0 ≤ l j) ∧
      supportedGradientMap g J (P u) l = u - P u} := by
  let B := closedBall (0 : EuclideanSpace ℝ J) R
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let C : Set (E × B) :=
    {p | (∀ j : J, g j (P p.1) = 0) ∧ (∀ j, 0 ≤ (p.2 : EuclideanSpace ℝ J) j) ∧
      supportedGradientMap g J (P p.1) p.2 = p.1 - P p.1}
  have hC : IsClosed C := by
    have h1 (j : J) : Continuous (fun p : E × B => g j (P p.1)) :=
      (hg j).comp (hP.comp continuous_fst)
    have h2 (j : J) : Continuous (fun p : E × B => (p.2 : EuclideanSpace ℝ J) j) :=
      (PiLp.continuous_apply 2 _ j).comp (continuous_subtypeVal.comp continuous_snd)
    have h3 : Continuous (fun p : E × B => supportedGradientMap g J (P p.1) p.2) :=
      (hT.comp (hP.comp continuous_fst)).clm_apply (continuous_subtypeVal.comp continuous_snd)
    have he : C = (⋂ j : J, {p : E × B | g j (P p.1) = 0}) ∩
        ((⋂ j : J, {p : E × B | 0 ≤ (p.2 : EuclideanSpace ℝ J) j}) ∩
          {p : E × B | supportedGradientMap g J (P p.1) p.2 = p.1 - P p.1}) := by
      ext p
      simp [C]
    rw [he]
    exact (isClosed_iInter fun j => isClosed_eq (h1 j) continuous_const).inter
      ((isClosed_iInter fun j => isClosed_le continuous_const (h2 j)).inter
        (isClosed_eq h3 (continuous_fst.sub (hP.comp continuous_fst))))
  convert isClosedMap_fst_of_compactSpace C hC using 1
  ext u
  constructor
  · rintro ⟨l, hl, h⟩
    exact ⟨(u, ⟨l, mem_closedBall_zero_iff.mpr hl⟩), h, rfl⟩
  · rintro ⟨⟨u, l⟩, h, rfl⟩
    exact ⟨l, mem_closedBall_zero_iff.mp l.2, h⟩

variable [Finite κ]

/-- All nearby independent multiplier support blocks already occur at the base input.
On each common support the multiplier obeys a uniform Lipschitz estimate. -/
theorem exists_eventually_supportedProjectionBlocks_subset_lipschitz
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x)) :
    ∃ η > 0, ∀ᶠ y in 𝓝 x, supportedProjectionBlocks g y ⊆ supportedProjectionBlocks g x ∧
      ∀ J ∈ supportedProjectionBlocks g y, ∀ l : EuclideanSpace ℝ J,
        IsSupportedProjectionMultiplier g J y l →
        ∃ l₀, IsSupportedProjectionMultiplier g J x l₀ ∧ ‖l - l₀‖ ≤ η * ‖y - x‖ := by
  classical
  let := Fintype.ofFinite κ
  let K := inequalityFeasible g
  let P := bestApprox K
  have hgC (j : κ) : Continuous (g j) := (hg j).continuous
  have hK : K = ⋂ j, {p | g j p ≤ 0} := by ext p; simp [K, inequalityFeasible]
  have hKne : K.Nonempty := ⟨P x, hc.1⟩
  have hKcl : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun j => isClosed_le (hgC j) continuous_const
  have hKcv : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun j => by simpa using (hcv j).convex_le 0
  have hP := lipschitzWith_bestApprox hKne hKcl hKcv
  have hPcont : Continuous P := hP.continuous
  have hPfeas (y : E) : P y ∈ K := bestApprox_mem hKne hKcl hKcv y
  have hPrank : Tendsto P (𝓝 x) (𝓝[K] P x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hPcont.continuousAt, Eventually.of_forall hPfeas⟩
  have hactive : ∀ᶠ y in 𝓝 x, activeSet g (P y) ⊆ activeSet g (P x) := by
    have hs : ∀ᶠ y in 𝓝 x, ∀ j, j ∉ activeSet g (P x) → g j (P y) < 0 := by
      refine eventually_all.mpr fun j => eventually_imp_distrib_left.mpr ?_
      intro hj
      exact ((hgC j).comp hPcont).continuousAt.eventually_lt continuousAt_const
        (lt_of_le_of_ne (hc.1 j) hj)
    exact hs.mono fun y hy j hj => by
      by_contra hn
      exact (hy j hn).ne (mem_activeSet.mp hj)
  have hLI : ∀ᶠ y in 𝓝 x, ∀ J ∈ supportedProjectionBlocks g y,
      LinearIndependent ℝ (fun j : J => gradient (g j) (P x)) := by
    filter_upwards [hactive, hPrank.eventually hc.2] with y hact hrank J hJ
    obtain ⟨hJli, l, hl⟩ := hJ
    rw [linearIndependent_iff_card_eq_finrank_span] at hJli ⊢
    exact hJli.trans (hrank J (hl.1.trans hact))
  have hlocal (J : Finset κ) : ∃ η > (0 : ℝ), ∀ᶠ y in 𝓝 x,
      J ∈ supportedProjectionBlocks g y → J ∈ supportedProjectionBlocks g x ∧
        ∀ l : EuclideanSpace ℝ J, IsSupportedProjectionMultiplier g J y l →
          ∃ l₀, IsSupportedProjectionMultiplier g J x l₀ ∧ ‖l - l₀‖ ≤ η * ‖y - x‖ := by
    by_cases hI : LinearIndependent ℝ (fun j : J => gradient (g j) (P x))
    · let T : E → (EuclideanSpace ℝ J →L[ℝ] E) := supportedGradientMap g J
      let u (y : E) := y - P y
      have hT := contDiff_one_supportedGradientMap hg J
      have hu : Continuous u := continuous_id.sub hPcont
      have hTi : Function.Injective (T (P x)) := (supportedGradientMap_injective_iff _ _ _).mpr hI
      obtain ⟨R, hR, hb⟩ := exists_eventually_bounded_supportedProjectionMultiplier
        hu (hT.continuous.comp hPcont) hTi
      let S : Set E := {y | ∃ l : EuclideanSpace ℝ J,
        ‖l‖ ≤ R ∧ IsSupportedProjectionMultiplier g J y l}
      have hS : IsClosed S := by
        convert isClosed_exists_supportedProjectionMultiplier_bounded J hPcont hgC hT.continuous R
          using 1
        ext y
        simp only [S, mem_ofPred_eq, IsSupportedProjectionMultiplier]
        have he : ((J : Set κ) ⊆ activeSet g (P y)) ↔ ∀ j : J, g j (P y) = 0 := by
          constructor
          · intro h j
            exact mem_activeSet.mp (h j.2)
          · intro h j hj
            exact mem_activeSet.mpr (h ⟨j, hj⟩)
        simp only [P, K] at he
        simp only [he, P, K]
      by_cases hxS : x ∈ S
      · obtain ⟨l₀, _, hl₀⟩ := hxS
        obtain ⟨L, U, hU, hLip⟩ := hT.contDiffAt.exists_lipschitzOnWith (x := P x)
        have hPLip (y : E) : ‖P y - P x‖ ≤ ‖y - x‖ :=
          norm_bestApprox_sub_bestApprox_le hKne hKcl hKcv y x
        obtain ⟨C, hC, hAnti⟩ := (T (P x)).toLinearMap.injective_iff_antilipschitz.mp hTi
        have hC' : 0 < (C : ℝ) := hC
        have hRL : 0 ≤ (L : ℝ) * R := mul_nonneg L.coe_nonneg hR.le
        refine ⟨(C : ℝ) * ((L : ℝ) * R + 2), mul_pos hC' (by linarith), ?_⟩
        filter_upwards [hb, hPcont.continuousAt.eventually hU] with y hy hPy _
        refine ⟨⟨hI, l₀, hl₀⟩, fun l hl => ⟨l₀, hl₀, ?_⟩⟩
        have hln := hy l hl.2.2
        have hTle : ‖T (P x) - T (P y)‖ ≤ (L : ℝ) * ‖y - x‖ := by
          have hp := hLip.dist_le_mul (P x) (mem_of_mem_nhds hU) (P y) hPy
          rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (P x)] at hp
          exact hp.trans (mul_le_mul_of_nonneg_left (hPLip y) L.coe_nonneg)
        have hre : T (P x) (l - l₀) = (T (P x) - T (P y)) l + (u y - u x) := by
          rw [map_sub, sub_apply, show T (P x) l₀ = u x from hl₀.2.2,
            show T (P y) l = u y from hl.2.2]
          abel
        have huLe : ‖u y - u x‖ ≤ 2 * ‖y - x‖ := by
          rw [show u y - u x = (y - x) - (P y - P x) by dsimp only [u]; abel, two_mul]
          exact (norm_sub_le _ _).trans (add_le_add le_rfl (hPLip y))
        have hTe : ‖(T (P x) - T (P y)) l‖ ≤ (L : ℝ) * ‖y - x‖ * R :=
          ((T (P x) - T (P y)).le_opNorm l).trans
            (mul_le_mul hTle hln (norm_nonneg _) (mul_nonneg L.coe_nonneg (norm_nonneg _)))
        have hle := (T (P x)).bound_of_antilipschitz hAnti (l - l₀)
        rw [hre] at hle
        have he := (norm_add_le _ _).trans (add_le_add hTe huLe)
        exact hle.trans ((mul_le_mul_of_nonneg_left he hC'.le).trans_eq (by ring))
      · refine ⟨1, zero_lt_one, ?_⟩
        filter_upwards [hb, hS.isOpen_compl.mem_nhds (show x ∈ Sᶜ from hxS)] with y hy hny hJ
        obtain ⟨_, l, hl⟩ := hJ
        exact (hny ⟨l, hy l hl.2.2, hl⟩).elim
    · refine ⟨1, zero_lt_one, ?_⟩
      exact hLI.mono fun y hy hJ => (hI (hy J hJ)).elim
  choose η hη hnear using hlocal
  let M : ℝ := 1 + ∑ J : Finset κ, η J
  have hM (J : Finset κ) : η J ≤ M :=
    (Finset.single_le_sum (f := η) (fun I _ => (hη I).le) (Finset.mem_univ J)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨M, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun J _ => (hη J).le), ?_⟩
  filter_upwards [eventually_all.mpr hnear] with y hy
  refine ⟨fun J hJ => (hy J hJ).1, fun J hJ l hl => ?_⟩
  obtain ⟨l₀, hl₀, hle⟩ := (hy J hJ).2 l hl
  exact ⟨l₀, hl₀, hle.trans (mul_le_mul_of_nonneg_right (hM J) (norm_nonneg _))⟩

end Constrained
