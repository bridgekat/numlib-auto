/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Combination
import Numlib.Analysis.InnerProductSpace.Projection.RelaxedMultipliers
import Numlib.Analysis.Normed.Module.ConstantRankKernel

/-!
# Lower semicontinuity of the relaxed projection multiplier set
-/

open Filter Metric Set Topology

namespace Constrained

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [Fintype κ] {g : κ → E → ℝ} {x : E}

private noncomputable def extendMultiplier (J : Finset κ)
    (l : EuclideanSpace ℝ J) : κ → ℝ := by
  classical
  exact fun j ↦ if hj : j ∈ J then l ⟨j, hj⟩ else 0

omit [CompleteSpace E] [Fintype κ] in
private theorem extendMultiplier_apply_mem {J : Finset κ} (l : EuclideanSpace ℝ J)
    {j : κ} (hj : j ∈ J) : extendMultiplier J l j = l ⟨j, hj⟩ := by
  classical
  exact dite_eq_left hj

omit [CompleteSpace E] [Fintype κ] in
private theorem extendMultiplier_apply_notMem {J : Finset κ} (l : EuclideanSpace ℝ J)
    {j : κ} (hj : j ∉ J) : extendMultiplier J l j = 0 := by
  classical
  exact dite_eq_right hj

private theorem sum_extendMultiplier_gradient (g : κ → E → ℝ) (J : Finset κ) (p : E)
    (l : EuclideanSpace ℝ J) :
    ∑ j, extendMultiplier J l j • gradient (g j) p = supportedGradientMap g J p l := by
  classical
  rw [supportedGradientMap_apply]
  calc
    _ = ∑ j ∈ J, extendMultiplier J l j • gradient (g j) p := by
      symm
      exact Finset.sum_subset J.subset_univ fun j _ hj ↦ by
        rw [extendMultiplier_apply_notMem l hj, zero_smul]
    _ = _ := by
      rw [← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [extendMultiplier_apply_mem l j.2]

private theorem extendMultiplier_mem_projectionMultiplierSet {J : Finset κ}
    {l : EuclideanSpace ℝ J} (hl : IsSupportedProjectionMultiplier g J x l) :
    extendMultiplier J l ∈ projectionMultiplierSet g x := by
  classical
  refine ⟨fun j ↦ ?_,
    fun j hj ↦ extendMultiplier_apply_notMem l (fun h ↦ hj (hl.1 h)), ?_⟩
  · by_cases hj : j ∈ J
    · rw [extendMultiplier_apply_mem l hj]
      exact hl.2.1 ⟨j, hj⟩
    · rw [extendMultiplier_apply_notMem l hj]
  · rw [sum_extendMultiplier_gradient]
    exact hl.2.2

omit [CompleteSpace E] in
private theorem norm_extendMultiplier_sub_le (J : Finset κ) (l w : EuclideanSpace ℝ J) :
    ‖extendMultiplier J l - extendMultiplier J w‖ ≤ ‖l - w‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
  change ‖extendMultiplier J l j - extendMultiplier J w j‖ ≤ ‖l - w‖
  by_cases hj : j ∈ J
  · rw [extendMultiplier_apply_mem l hj, extendMultiplier_apply_mem w hj]
    exact PiLp.norm_apply_le (l - w) ⟨j, hj⟩
  · rw [extendMultiplier_apply_notMem l hj, extendMultiplier_apply_notMem w hj, sub_self,
      norm_zero]
    exact norm_nonneg _

omit [Fintype κ] in
private theorem range_supportedGradientMap (g : κ → E → ℝ) (J : Finset κ) (p : E) :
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

private theorem projectionMultiplierSet_zero_of_notMem_strong {l : κ → ℝ}
    (hl : l ∈ projectionMultiplierSet g x) {j : κ}
    (hj : j ∉ stronglyActiveProjectionConstraints g x) : l j = 0 :=
  le_antisymm (le_of_not_gt fun hp ↦ hj ⟨l, hl, hp⟩) (hl.1 j)

private theorem convex_projectionMultiplierSet (g : κ → E → ℝ) (x : E) :
    Convex ℝ (projectionMultiplierSet g x) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hu.1 j)) (mul_nonneg hb (hv.1 j)),
    fun j hj ↦ ?_, ?_⟩
  · change a * u j + b * v j = 0
    rw [hu.2.1 j hj, hv.2.1 j hj, mul_zero, mul_zero, add_zero]
  · change (∑ j, (a * u j + b * v j) • _) = _
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [hu.2.2, hv.2.2, ← add_smul, hab, one_smul]

private theorem exists_projectionMultiplier_pos_strong
    (h : (projectionMultiplierSet g x).Nonempty) :
    ∃ l ∈ projectionMultiplierSet g x,
      ∀ j ∈ stronglyActiveProjectionConstraints g x, 0 < l j := by
  classical
  obtain ⟨l₀, hl₀⟩ := h
  have hw (j : κ) : ∃ w ∈ projectionMultiplierSet g x,
      j ∈ stronglyActiveProjectionConstraints g x → 0 < w j := by
    by_cases hj : j ∈ stronglyActiveProjectionConstraints g x
    · obtain ⟨w, hwm, hwp⟩ := hj
      exact ⟨w, hwm, fun _ ↦ hwp⟩
    · exact ⟨l₀, hl₀, fun hz ↦ (hj hz).elim⟩
  choose w hw hpos using hw
  let W : Option κ → κ → ℝ := fun i ↦ i.elim l₀ w
  have hW (i : Option κ) : W i ∈ projectionMultiplierSet g x := by
    cases i with
    | none => exact hl₀
    | some j => exact hw j
  let t : Finset (Option κ) := Finset.univ
  have ht : 0 < (∑ i ∈ t, (1 : ℝ)) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_pos, Finset.card_pos]
    exact ⟨none, Finset.mem_univ _⟩
  let l := t.centerMass (fun _ ↦ (1 : ℝ)) W
  refine ⟨l, (convex_projectionMultiplierSet g x).centerMass_mem
    (fun _ _ ↦ zero_le_one) ht (fun i _ ↦ hW i), ?_⟩
  intro j hj
  have hs : 0 < ∑ i ∈ t, W i j := by
    exact (hpos j hj).trans_le (Finset.single_le_sum
      (fun i _ ↦ (hW i).1 j) (show some j ∈ t from Finset.mem_univ _))
  change 0 < l j
  simpa only [l, Finset.centerMass, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, one_mul]
    using mul_pos (inv_pos.mpr ht) hs

variable [FiniteDimensional ℝ E]

private theorem eventually_exists_relaxedProjectionMultiplier_close_of_pos_strong
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    (hm : ∀ᶠ y in 𝓝 x, HasProjectionMultiplier g y)
    {l : κ → ℝ} (hl : l ∈ projectionMultiplierSet g x)
    (hpos : ∀ j ∈ stronglyActiveProjectionConstraints g x, 0 < l j)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∃ w ∈ relaxedProjectionMultiplierSet g x y, ‖w - l‖ < ε := by
  classical
  let K := inequalityFeasible g
  let P := bestApprox K
  let S := (stronglyActiveProjectionConstraints g x).toFinset
  have hS (j : κ) : j ∈ S ↔ j ∈ stronglyActiveProjectionConstraints g x := by simp [S]
  have hSa : (S : Set κ) ⊆ activeSet g (P x) := by
    intro j hj
    obtain ⟨w, hw, hp⟩ := (hS j).mp hj
    by_contra h
    exact hp.ne' (hw.2.1 j h)
  have hK : K = ⋂ j, {q | g j q ≤ 0} := by ext q; simp [K, inequalityFeasible]
  have hKne : K.Nonempty := ⟨P x, hc.1⟩
  have hKcl : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun j ↦ isClosed_le (hg j).continuous continuous_const
  have hKcv : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun j ↦ by simpa using (hcv j).convex_le 0
  have hP := (lipschitzWith_bestApprox hKne hKcl hKcv).continuous
  have hPrank : Tendsto P (𝓝 x) (𝓝[K] P x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hP.continuousAt,
      Eventually.of_forall (bestApprox_mem hKne hKcl hKcv)⟩
  let T := supportedGradientMap g S ∘ P
  have hT : ContinuousAt T x :=
    ((contDiff_one_supportedGradientMap hg S).continuous.comp hP).continuousAt
  have hr : ∀ᶠ y in 𝓝 x, Module.finrank ℝ (T y).toLinearMap.range =
      Module.finrank ℝ (T x).toLinearMap.range := by
    filter_upwards [hPrank.eventually hc.2] with y hy
    change Module.finrank ℝ (supportedGradientMap g S (P y)).toLinearMap.range =
      Module.finrank ℝ (supportedGradientMap g S (P x)).toLinearMap.range
    rw [range_supportedGradientMap, range_supportedGradientMap]
    exact hy S hSa
  have hδn : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < ε ∧ ∀ j : S, δ < l j := by
    have he : ∀ᶠ δ : ℝ in 𝓝 0, δ < ε ∧ ∀ j : S, δ < l j :=
      (eventually_lt_nhds hε).and
        (eventually_all.mpr fun j ↦ eventually_lt_nhds (hpos j ((hS j).mp j.2)))
    exact he.filter_mono nhdsWithin_le_nhds
  have hδpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδε, hδl⟩ := (hδpos.and hδn).exists
  have hδ' : 0 < δ := hδ
  obtain ⟨η, -, hstab⟩ :=
    exists_eventually_supportedProjectionBlocks_subset_lipschitz hg hcv hc
  have hnear : ∀ᶠ y in 𝓝 x, η * ‖y - x‖ < δ / 2 := by
    have h : ContinuousAt (fun y : E ↦ η * ‖y - x‖) x := by fun_prop
    exact h.tendsto.eventually_lt_const (by simpa using half_pos hδ')
  have hfixed (J : Finset κ) : ∀ᶠ y in 𝓝 x,
      ∀ m : EuclideanSpace ℝ J, J ∈ supportedProjectionBlocks g y →
        IsSupportedProjectionMultiplier g J y m →
          ∃ w ∈ relaxedProjectionMultiplierSet g x y, ‖w - l‖ < ε := by
    by_cases hJ : J ∈ supportedProjectionBlocks g x
    · obtain ⟨hi, m₀, hm₀⟩ := hJ
      let w₀ := extendMultiplier J m₀
      have hw₀ : w₀ ∈ projectionMultiplierSet g x :=
        extendMultiplier_mem_projectionMultiplierSet hm₀
      let z : EuclideanSpace ℝ S := WithLp.toLp 2 fun j ↦ l j - w₀ j
      have hz : extendMultiplier S z = l - w₀ := by
        ext j
        by_cases hj : j ∈ S
        · exact extendMultiplier_apply_mem z hj
        · rw [extendMultiplier_apply_notMem z hj]
          change 0 = l j - w₀ j
          rw [projectionMultiplierSet_zero_of_notMem_strong hl (mt (hS j).mpr hj),
            projectionMultiplierSet_zero_of_notMem_strong hw₀ (mt (hS j).mpr hj), sub_self]
      have hzker : T x z = 0 := by
        change supportedGradientMap g S (P x) z = 0
        rw [← sum_extendMultiplier_gradient, hz]
        change (∑ j, (l j - w₀ j) • _) = _
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [show (∑ j, l j • gradient (g j) (P x)) = x - P x from hl.2.2,
          show (∑ j, w₀ j • gradient (g j) (P x)) = x - P x from hw₀.2.2, sub_self]
      have hker := ContinuousLinearMap.eventually_exists_ker_mem_norm_sub_lt_of_finrank_range
        hT hr hzker (half_pos hδ')
      filter_upwards [hstab, hnear, hker] with y hy hyn ⟨q, hqker, hq⟩ m hJy hmy
      obtain ⟨m', hm', hmd⟩ := hy.2 J hJy m hmy
      rw [hm'.eq hi hm₀] at hmd
      let w := extendMultiplier J m + extendMultiplier S q
      have hworig : extendMultiplier J m ∈ projectionMultiplierSet g y :=
        extendMultiplier_mem_projectionMultiplierSet hmy
      have hw : ‖w - l‖ < δ := by
        have hf : w - l =
            (extendMultiplier J m - extendMultiplier J m₀) +
              (extendMultiplier S q - extendMultiplier S z) := by
          dsimp only [w]
          rw [hz]
          change extendMultiplier J m + extendMultiplier S q - l =
            extendMultiplier J m - w₀ + (extendMultiplier S q - (l - w₀))
          abel
        rw [hf]
        exact (norm_add_le _ _).trans_lt
          (((add_le_add (norm_extendMultiplier_sub_le J m m₀)
            (norm_extendMultiplier_sub_le S q z)).trans_lt
              (add_lt_add (hmd.trans_lt hyn) hq)).trans_eq (add_halves δ))
      refine ⟨w, ⟨fun j ↦ ?_, fun j hj ↦ ?_, ?_⟩, hw.trans hδε⟩
      · by_cases hj : j ∈ S
        · have hn := (norm_le_pi_norm (w - l) j).trans_lt (hw.trans (hδl ⟨j, hj⟩))
          change ‖w j - l j‖ < l j at hn
          rw [Real.norm_eq_abs] at hn
          linarith only [(abs_lt.mp hn).1]
        · change 0 ≤ extendMultiplier J m j + extendMultiplier S q j
          rw [extendMultiplier_apply_notMem q hj, add_zero]
          exact hworig.1 j
      · change extendMultiplier J m j + extendMultiplier S q j = 0
        rw [hworig.2.1 j (fun h ↦ hj (Or.inl h)),
          extendMultiplier_apply_notMem q (fun h ↦ hj (Or.inr ((hS j).mp h))), add_zero]
      · change (∑ j, (extendMultiplier J m j + extendMultiplier S q j) • _) = _
        simp only [add_smul, Finset.sum_add_distrib]
        rw [hworig.2.2, sum_extendMultiplier_gradient, show supportedGradientMap g S (P y) q =
          0 from hqker, add_zero]
    · exact hstab.mono fun y hy m hj _ ↦ (hJ (hy.1 hj)).elim
  filter_upwards [hm, eventually_all.mpr hfixed] with y hmy hfy
  obtain ⟨_, J, m, hi, hl, _⟩ := projectionNewtonOperators_nonempty_of_hasProjectionMultiplier
    hg hcv hmy
  exact hfy J m ⟨hi, m, hl⟩ hl

/-- With projection multipliers available locally, feasible-relative CRCQ
makes the distance from each base multiplier to the relaxed set tend to zero. -/
theorem tendsto_infDist_relaxedProjectionMultiplierSet
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hc : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    (hm : ∀ᶠ y in 𝓝 x, HasProjectionMultiplier g y)
    {l : κ → ℝ} (hl : l ∈ projectionMultiplierSet g x) :
    Tendsto (fun y ↦ infDist l (relaxedProjectionMultiplierSet g x y)) (𝓝 x) (𝓝 0) := by
  obtain ⟨l₀, hl₀, hp⟩ := exists_projectionMultiplier_pos_strong ⟨l, hl⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := min (1 / 2 : ℝ) ((ε / 4) / (‖l₀ - l‖ + 1))
  have ht : 0 < t := lt_min (by norm_num) (div_pos (by positivity) (by positivity))
  have ht₁ : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let u := (1 - t) • l + t • l₀
  have hu : u ∈ projectionMultiplierSet g x :=
    convex_projectionMultiplierSet g x hl hl₀ (sub_nonneg.mpr ht₁) ht.le (by ring)
  have hup (j : κ) (hj : j ∈ stronglyActiveProjectionConstraints g x) : 0 < u j :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht₁) (hl.1 j)) (mul_pos ht (hp j hj))
  have hun : ‖u - l‖ ≤ ε / 4 := by
    have he : u - l = t • (l₀ - l) := by dsimp only [u]; module
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    calc
      _ ≤ t * (‖l₀ - l‖ + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le
      _ ≤ _ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [eventually_exists_relaxedProjectionMultiplier_close_of_pos_strong
    hg hcv hc hm hu hup (half_pos hε)] with y ⟨w, hw, hd⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
  apply (infDist_le_dist_of_mem hw).trans_lt
  rw [dist_comm, dist_eq_norm, ← sub_add_sub_cancel w u l]
  exact (norm_add_le _ _).trans_lt (by linarith only [hd, hun, hε])

end Constrained
