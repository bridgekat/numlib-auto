/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand
import Numlib.Analysis.Calculus.FiniteSelection
import Numlib.Analysis.Calculus.PiecewiseAffine

/-!
# Bouligand derivatives of finite smooth selections

Along a ray, every small right difference quotient selects a piece
whose quotient has a limit. A continuous quotient cannot oscillate
between separated neighborhoods of the finitely many possible limits.
-/

open Set Filter Metric Topology
open scoped NNReal

private theorem exists_tendsto_of_finiteSelection_on_right {F ι : Type*} [MetricSpace F]
    [Finite ι] {q : ℝ → F} {P : ι → ℝ → F} {v : ι → F} {R : ℝ} (hR : 0 < R)
    (hcont : ContinuousOn q (Ioo 0 R)) (hlim : ∀ i, Tendsto (P i) (𝓝[>] 0) (𝓝 (v i)))
    (hsel : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ i, q t = P i t) :
    ∃ i, Tendsto q (𝓝[>] 0) (𝓝 (v i)) := by
  classical
  obtain ⟨i₀, hi₀⟩ := Filter.frequently_exists.mp hsel.frequently
  refine ⟨i₀, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  let c := v i₀
  let S := range v \ {c}
  have hSc : IsClosed S := (show S.Finite from (finite_range v).sdiff).isClosed
  have hc : c ∈ Sᶜ := by simp [S]
  obtain ⟨r₀, hr₀, hrball⟩ := Metric.mem_nhds_iff.mp (hSc.isOpen_compl.mem_nhds hc)
  have hsep (i : ι) (hi : v i ≠ c) : r₀ ≤ dist (v i) c := by
    apply le_of_not_gt
    intro hd
    exact (hrball (mem_ball.mpr hd)) ⟨mem_range_self i, hi⟩
  let κ := min (ε / 3) (r₀ / 4)
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκε : 2 * κ < ε := by
    have hκ₁ : κ ≤ ε / 3 := min_le_left _ _
    linarith
  have hκ₀ : 4 * κ ≤ r₀ := by
    have hκ₂ : κ ≤ r₀ / 4 := min_le_right _ _
    linarith
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, dist (P i t) (v i) < κ :=
    Filter.eventually_all.mpr fun i ↦ (Metric.tendsto_nhds.mp (hlim i)) κ hκ
  have hclose : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ i, dist (q t) (v i) < κ := by
    filter_upwards [hsel, hnear] with t ht hPt
    obtain ⟨i, he⟩ := ht
    exact ⟨i, he ▸ hPt i⟩
  obtain ⟨r, hr, hrclose⟩ := Metric.mem_nhdsWithin_iff.mp hclose
  let ρ := min R r
  have hρ : 0 < ρ := lt_min hR hr
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 ρ := Ioo_mem_nhdsGT hρ
  have hsep' (t : ℝ) (ht : t ∈ Ioo 0 ρ) : dist (q t) c ≠ 2 * κ := by
    have htr : t < r := ht.2.trans_le (min_le_right _ _)
    obtain ⟨i, hi⟩ := hrclose ⟨mem_ball.mpr (by rwa [Real.dist_0_eq_abs, abs_of_pos ht.1]), ht.1⟩
    by_cases hci : v i = c
    · rw [hci] at hi
      exact ne_of_lt (hi.trans (by linarith))
    · have h := (hsep i hci).trans (dist_triangle (v i) (q t) c)
      rw [dist_comm (v i) (q t)] at h
      intro he
      rw [he] at h
      linarith
  obtain ⟨t₀, ht₀, hmem, hPt₀⟩ := (hi₀.and_eventually (hsmall.and hnear)).exists
  have hq₀ : dist (q t₀) c < 2 * κ := by
    rw [ht₀]
    exact (hPt₀ i₀).trans (by linarith)
  have hqcont : ContinuousOn (fun t ↦ dist (q t) c) (Ioo 0 ρ) := by
    have hsub : Ioo (0 : ℝ) ρ ⊆ Ioo 0 R := Ioo_subset_Ioo_right (min_le_left _ _)
    intro t ht
    exact ((hcont.mono hsub t ht).tendsto).dist tendsto_const_nhds
  filter_upwards [hsmall] with t ht
  have htclose : dist (q t) c < 2 * κ := by
    by_contra! hlarge
    obtain ⟨u, hu, hqu⟩ := isPreconnected_Ioo.intermediate_value hmem ht hqcont
      ⟨hq₀.le, hlarge⟩
    exact hsep' u hu hqu
  exact htclose.trans hκε

section Normed

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Finite ι]
  {f : E → F} {P : ι → E → F} {D : Set E} {a : E}
  {J : ι → E → E →L[ℝ] F}

/-- The right derivative of a smooth piece is the classical derivative applied to the direction. -/
theorem HasFDerivAt.hasRightLineDerivAt {g : E → F} {A : E →L[ℝ] F}
    (hg : HasFDerivAt g A a) (d : E) : HasRightLineDerivAt g (A d) a d := by
  exact (hg.hasLineDerivAt d).hasDerivWithinAt

/-- Along a direction, a continuous finite selection of right-differentiable pieces
has the right derivative of one of the pieces active at the base point. -/
theorem IsFiniteSelectionOn.exists_hasRightLineDerivAt_of_hasRightLineDerivAt
    (hf : IsFiniteSelectionOn f P D)
    (hD : IsOpen D) (ha : a ∈ D) (hp : ∀ i, ContinuousOn (P i) D)
    {d : E} {v : ι → F} (hJ : ∀ i, HasRightLineDerivAt (P i) (v i) a d) :
    ∃ i ∈ activePieces f P a, HasRightLineDerivAt f (v i) a d := by
  let ray (t : ℝ) := a + t • d
  have hray : Continuous ray := by dsimp [ray]; fun_prop
  have hray0 : ray 0 = a := by simp [ray]
  have hraylim : Tendsto ray (𝓝 (0 : ℝ)) (𝓝 a) := hray0 ▸ hray.continuousAt.tendsto
  have hDnear : ∀ᶠ t in 𝓝 (0 : ℝ), ray t ∈ D := hraylim.eventually (hD.mem_nhds ha)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp hDnear
  have hm : MapsTo ray (Ioo (0 : ℝ) R) D := fun t ht ↦
    hball (mem_ball.mpr (by rw [Real.dist_0_eq_abs, abs_of_pos ht.1]; exact ht.2))
  have hcont : ContinuousOn (fun t ↦ rightLineSlope f a t d) (Ioo 0 R) := by
    have hc := hf.1.comp hray.continuousOn hm
    have hi : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Ioo 0 R) :=
      continuousOn_inv₀.mono fun t ht ↦ ne_of_gt ht.1
    exact hi.smul (hc.sub continuousOn_const)
  have hact := hf.eventually_activePieces_subset hp ha
  rw [nhdsWithin_eq_nhds.mpr (hD.mem_nhds ha)] at hact
  have hsel : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ i : activePieces f P a,
      rightLineSlope f a t d = rightLineSlope (P i) a t d := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hDnear, hraylim.eventually hact] with t htD htact
    obtain ⟨i, hi⟩ := hf.2 (ray t) htD
    have hi' := htact hi
    change f (a + t • d) = P i (a + t • d) at hi
    have he : f a = P i a := hi'
    exact ⟨⟨i, hi'⟩, by simp only [rightLineSlope, hi, he]⟩
  have hlim (i : activePieces f P a) :
      Tendsto (fun t ↦ rightLineSlope (P i) a t d) (𝓝[>] 0) (𝓝 (v i)) :=
    hasRightLineDerivAt_iff_tendsto.mp (hJ i)
  obtain ⟨i, hi⟩ := exists_tendsto_of_finiteSelection_on_right hR hcont hlim hsel
  exact ⟨i, i.2, hasRightLineDerivAt_iff_tendsto.mpr hi⟩

/-- Along any direction, the right derivative of a continuous finite smooth selection
is one of the derivatives of the pieces active at the base point. -/
theorem IsFiniteSelectionOn.exists_hasRightLineDerivAt (hf : IsFiniteSelectionOn f P D)
    (hD : IsOpen D) (ha : a ∈ D) (hp : ∀ i, ContinuousOn (P i) D)
    (hJ : ∀ i, HasFDerivAt (P i) (J i a) a) (d : E) :
    ∃ i ∈ activePieces f P a, HasRightLineDerivAt f (J i a d) a d :=
  hf.exists_hasRightLineDerivAt_of_hasRightLineDerivAt hD ha hp
    (fun i ↦ (hJ i).hasRightLineDerivAt d)

/-- A piecewise continuously differentiable function has a Bouligand derivative, and
every direction uses the Jacobian of an active piece at the base point. -/
theorem IsPiecewiseC1WithOn.hasBouligandDerivativeAt (hf : IsPiecewiseC1WithOn f P D)
    (hD : IsOpen D) (ha : a ∈ D) (hJ : ∀ i, HasFDerivAt (P i) (J i a) a) :
    HasBouligandDerivativeAt f (bouligandDerivative f a) a ∧
      ∀ d, ∃ i ∈ activePieces f P a, bouligandDerivative f a d = J i a d := by
  obtain ⟨r, hr, _, K, hL⟩ := hf.exists_lipschitzOnWith hD ha
  have hderiv :
      ∀ d, ∃ i ∈ activePieces f P a, HasRightLineDerivAt f (J i a d) a d :=
    hf.1.exists_hasRightLineDerivAt hD ha (fun i ↦ (hf.2 i).continuousOn) hJ
  constructor
  · refine ⟨⟨K, ball a r, ball_mem_nhds _ hr, hL⟩, fun d ↦ ?_⟩
    obtain ⟨i, _, hi⟩ := hderiv d
    have he : bouligandDerivative f a d = J i a d :=
      HasDerivWithinAt.derivWithin hi (uniqueDiffWithinAt_Ici 0)
    exact he ▸ hi
  · intro d
    obtain ⟨i, hi, h⟩ := hderiv d
    exact ⟨i, hi, HasDerivWithinAt.derivWithin h (uniqueDiffWithinAt_Ici 0)⟩

/-- The Bouligand derivative of a piecewise smooth map is piecewise linear. -/
theorem IsPiecewiseC1WithOn.isPiecewiseLinear_bouligandDerivative
    (hf : IsPiecewiseC1WithOn f P D) (hD : IsOpen D) (ha : a ∈ D)
    (hJ : ∀ i, HasFDerivAt (P i) (J i a) a) :
    IsPiecewiseLinear (bouligandDerivative f a) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨hB, hchoose⟩ := hf.hasBouligandDerivativeAt hD ha hJ
  obtain ⟨K, U, hU, hK⟩ := hB.1
  refine ⟨(hB.lipschitzWith hU hK).continuous,
    Finset.univ.image (fun i : ι ↦ J i a), fun d ↦ ?_⟩
  obtain ⟨i, _, hi⟩ := hchoose d
  exact ⟨J i a, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩

end Normed
