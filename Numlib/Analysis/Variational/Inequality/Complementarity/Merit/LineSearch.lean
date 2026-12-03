/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Continuity
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.ModelBound
import Numlib.Nonlinear.Newton.LinearApproximation
import Numlib.Optimization.LineSearch.Backtracking
import Numlib.Optimization.LineSearch.SmoothArmijo

/-!
# Fischer–Burmeister merit line search
-/

open Bornology Filter InnerProductSpace LineSearch Optimization Set Topology

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

local notation "R" => fischerBurmeisterResidual
local notation "θ" => fischerBurmeisterMerit

/-- An exact Newton direction satisfying the forcing test. -/
def IsFischerBurmeisterNewtonDirection (F : E → E) (ρ p : ℝ)
    (H : E →L[ℝ] E) (x d : E) : Prop :=
  R F x + H d = 0 ∧ fderiv ℝ (θ F) x d ≤ -ρ * ‖d‖ ^ p

/-- The accepted direction is a retained Newton step or negative gradient
following an unsolvable Newton equation or rejection of a computed solution. -/
def IsFischerBurmeisterSearchDirection (F : E → E) (ρ p : ℝ)
    (H : E →L[ℝ] E) (x d : E) : Prop :=
  IsFischerBurmeisterNewtonDirection F ρ p H x d ∨
    (d = -gradient (θ F) x ∧
      ((¬ ∃ w, R F x + H w = 0) ∨
        ∃ w, R F x + H w = 0 ∧ -ρ * ‖w‖ ^ p < fderiv ℝ (θ F) x w))

/-- The Newton or negative-gradient choice is always available. -/
theorem exists_fischerBurmeisterSearchDirection (F : E → E) (ρ p : ℝ)
    (H : E →L[ℝ] E) (x : E) :
    ∃ d, IsFischerBurmeisterSearchDirection F ρ p H x d := by
  by_cases hn : ∃ d, IsFischerBurmeisterNewtonDirection F ρ p H x d
  · exact hn.imp fun _ hd ↦ Or.inl hd
  refine ⟨-gradient (θ F) x, Or.inr ⟨rfl, ?_⟩⟩
  by_cases hs : ∃ w, R F x + H w = 0
  · obtain ⟨w, hw⟩ := hs
    exact Or.inr ⟨w, hw, lt_of_not_ge fun h ↦ hn ⟨w, hw, h⟩⟩
  · exact Or.inl hs

/-- An infinite run records a nonstationary iterate, a model selection,
the direction choice, and the least accepted dyadic trial at every step. -/
structure FischerBurmeisterLineSearchRun (F : E → E) (T : E → Set (E →L[ℝ] E))
    (ρ p γ : ℝ) (x d : ℕ → E) (H : ℕ → E →L[ℝ] E) (i : ℕ → ℕ) : Prop where
  nonstationary : ∀ k, gradient (θ F) (x k) ≠ 0
  model : ∀ k, H k ∈ T (x k)
  direction : ∀ k, IsFischerBurmeisterSearchDirection F ρ p (H k) (x k) (d k)
  leastIndex : ∀ k,
    IsDiniArmijoIndex (θ F) γ (-fderiv ℝ (θ F) (x k) (d k)) (x k) (d k) (i k)
  next : ∀ k, x (k + 1) = x k + dyadicStep (i k) • d k

variable {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {T : EuclideanSpace ℝ ι → Set (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
  {ρ p γ : ℝ} {x d : ℕ → EuclideanSpace ℝ ι}
  {H : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {i κ : ℕ → ℕ}

private theorem fischerBurmeister_fderiv_negGradient (F : E → E) (y : E) :
    fderiv ℝ (θ F) y (-gradient (θ F) y) = -‖gradient (θ F) y‖ ^ 2 := by
  rw [fderiv_apply_eq_inner_gradient, inner_neg_right]
  simp only [real_inner_self_eq_norm_sq]

/-- At a nonstationary iterate, either branch of the method yields a
strictly negative directional derivative. -/
theorem IsFischerBurmeisterSearchDirection.descent {A : E →L[ℝ] E} {y v : E}
    (hd : IsFischerBurmeisterSearchDirection F ρ p A y v)
    (hF : DifferentiableAt ℝ F y) (hρ : 0 < ρ) (hy : gradient (θ F) y ≠ 0) :
    fderiv ℝ (θ F) y v < 0 := by
  rcases hd with h | ⟨rfl, _⟩
  · have hv : v ≠ 0 := fun hv ↦ hy
      (gradient_fischerBurmeisterMerit_eq_zero_of_residual_eq_zero hF (by
        simpa [hv] using h.1))
    exact h.2.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hρ)
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hv) _))
  · rw [fischerBurmeister_fderiv_negGradient]
    exact neg_neg_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy))

/-- At a nonstationary point, the line-search step exists and the least
Armijo index is unique for the selected direction. -/
theorem exists_fischerBurmeisterLineSearchStep {y : E} {A : E →L[ℝ] E}
    (hF : ContDiffAt ℝ 1 F y) (hρ : 0 < ρ) (hγ : γ < 1)
    (hy : gradient (θ F) y ≠ 0) :
    ∃ v, IsFischerBurmeisterSearchDirection F ρ p A y v ∧
      ∃! j, IsDiniArmijoIndex (θ F) γ (-fderiv ℝ (θ F) y v) y v j := by
  obtain ⟨v, hv⟩ := exists_fischerBurmeisterSearchDirection F ρ p A y
  have hF' := hF.differentiableAt one_ne_zero
  have hθ := (contDiffAt_fischerBurmeisterMerit hF).differentiableAt one_ne_zero
  have hdesc := hv.descent hF' hρ hy
  refine ⟨v, hv, existsUnique_diniArmijoIndex hγ (neg_pos.mpr hdesc) ?_⟩
  rw [upperDiniDerivative_eq_of_hasRightLineDerivAt (hθ.hasFDerivAt.hasRightLineDerivAt v),
    neg_neg]

/-- The Armijo decrease makes the nonnegative merit values antitone. -/
theorem FischerBurmeisterLineSearchRun.antitone_merit
    (h : FischerBurmeisterLineSearchRun F T ρ p γ x d H i)
    (hF : ContDiff ℝ 1 F) (hρ : 0 < ρ) (hγ : 0 ≤ γ) :
    Antitone (θ F ∘ x) := by
  apply antitone_nat_of_succ_le
  intro k
  have hdesc := (h.direction k).descent (hF.differentiable one_ne_zero _) hρ (h.nonstationary k)
  change θ F (x (k + 1)) ≤ θ F (x k)
  rw [h.next]
  exact (h.leastIndex k).1.trans (sub_le_self _
    (mul_nonneg (mul_nonneg hγ (dyadicStep_pos _).le) (neg_nonneg.mpr hdesc.le)))

/-- The forcing test bounds accepted Newton directions in terms of the
gradient, and the fallback direction has gradient norm. -/
theorem IsFischerBurmeisterSearchDirection.norm_le {A : E →L[ℝ] E} {y v : E}
    (hd : IsFischerBurmeisterSearchDirection F ρ p A y v)
    (hρ : 0 < ρ) (hp : 1 < p) :
    ‖v‖ ≤ max ‖gradient (θ F) y‖ ((‖gradient (θ F) y‖ / ρ) ^ (p - 1)⁻¹) := by
  rcases hd with h | ⟨rfl, _⟩
  · obtain rfl | hv := eq_or_ne v 0
    · rw [norm_zero]
      exact (norm_nonneg _).trans (le_max_left _ _)
    have hnorm := norm_pos_iff.mpr hv
    have hinner : -fderiv ℝ (θ F) y v ≤ ‖gradient (θ F) y‖ * ‖v‖ := by
      rw [fderiv_apply_eq_inner_gradient]
      exact (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using
        (norm_inner_le_norm (𝕜 := ℝ) (gradient (θ F) y) v))
    have hle : ρ * ‖v‖ ^ p ≤ ‖gradient (θ F) y‖ * ‖v‖ := by
      linarith only [h.2, hinner]
    have hpow : ‖v‖ ^ (p - 1) ≤ ‖gradient (θ F) y‖ / ρ := by
      rw [Real.rpow_sub_one hnorm.ne']
      apply (div_le_iff₀ hnorm).mpr
      calc
        _ ≤ (‖gradient (θ F) y‖ * ‖v‖) / ρ :=
          (le_div_iff₀ hρ).mpr (by simpa only [mul_comm ρ] using hle)
        _ = _ := by ring
    have hpow' := (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity)
      (sub_pos.mpr hp)).mpr hpow
    exact hpow'.trans (le_max_right _ _)
  · rw [norm_neg]
    exact le_max_left _ _

private theorem norm_residual_le_merit_add_one (F : E → E) (y : E) :
    ‖R F y‖ ≤ θ F y + 1 := by
  unfold fischerBurmeisterMerit
  nlinarith only [sq_nonneg (‖R F y‖ - 1)]

private theorem merit_nonneg (F : E → E) (y : E) : 0 ≤ θ F y := by
  unfold fischerBurmeisterMerit
  positivity

/-- Under a bounded and uniformly continuous field derivative near the
subsequence, bounded selected models suffice for convergence of the gradients. -/
theorem FischerBurmeisterLineSearchRun.tendsto_gradient_of_bounded_models
    (h : FischerBurmeisterLineSearchRun F T ρ p γ x d H i)
    (hF : ContDiff ℝ 1 F) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hκ : StrictMono κ)
    (hU : UniformlyContinuousNearSet (fderiv ℝ F) (range (x ∘ κ)))
    (hJ : IsBounded (fderiv ℝ F '' range (x ∘ κ)))
    (hH : ∃ B > 0, ∀ᶠ k in atTop, ‖H (κ k)‖ ≤ B) :
    Tendsto (fun k ↦ gradient (θ F) (x (κ k))) atTop (𝓝 0) := by
  let g (k : ℕ) := gradient (θ F) (x (κ k))
  obtain ⟨J, hJpos, hJB⟩ := hJ.exists_pos_norm_le
  obtain ⟨B, hBpos, hHB⟩ := hH
  have hJB' (k : ℕ) : ‖fderiv ℝ F (x (κ k))‖ ≤ J :=
    hJB _ (mem_image_of_mem _ (mem_range_self k))
  have hanti := h.antitone_merit hF hρ hγ.1.le
  have hM (k : ℕ) : θ F (x (κ k)) ≤ θ F (x 0) := hanti (Nat.zero_le _)
  have hMerit : IsBounded (θ F '' range (x ∘ κ)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨θ F (x 0), ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [Real.norm_of_nonneg (merit_nonneg F _)]
    exact hM k
  let M := 2 * (1 + J) * (θ F (x 0) + 1)
  have hM₀ : 0 ≤ M := by
    have h := merit_nonneg F (x 0)
    dsimp [M]
    positivity
  have hpre (k : ℕ) : ‖g k‖ ≤ 2 * (1 + J) * ‖R F (x (κ k))‖ :=
    (norm_gradient_fischerBurmeisterMerit_le (hF.differentiable one_ne_zero _)).trans
      (mul_le_mul_of_nonneg_right (by linarith [hJB' k]) (norm_nonneg _))
  have hg (k : ℕ) : ‖g k‖ ≤ M :=
    (hpre k).trans (mul_le_mul_of_nonneg_left
      ((norm_residual_le_merit_add_one F _).trans (add_le_add (hM k) le_rfl)) (by positivity))
  have hD : IsBounded (range (d ∘ κ)) := by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨max M ((M / ρ) ^ (p - 1)⁻¹), ?_⟩
    rintro _ ⟨k, rfl⟩
    exact ((h.direction (κ k)).norm_le hρ hp).trans (max_le_max (hg k)
      (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (hg k) hρ.le)
        (inv_nonneg.mpr (sub_nonneg.mpr hp.le))))
  have hforce := tendsto_forcing_of_smoothArmijo
    (fun y ↦ (contDiffAt_fischerBurmeisterMerit
      (hF.contDiffAt (x := y))).differentiableAt one_ne_zero) hγ hκ
    (fun k ↦ (h.direction k).descent (hF.differentiable one_ne_zero _) hρ (h.nonstationary k))
    h.leastIndex h.next ⟨0, by rintro _ ⟨k, rfl⟩; exact merit_nonneg F _⟩
    (uniformlyContinuousNearSet_fderiv_fischerBurmeisterMerit hF hMerit hJ hU) hD
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let C := 2 * (1 + J) * B + 1
  let η := ε / C
  have hC : 0 < C := by dsimp [C]; positivity
  have hη : 0 < η := div_pos hε hC
  have hδ : 0 < min (ε ^ 2) (ρ * η ^ p) :=
    lt_min (sq_pos_of_pos hε) (mul_pos hρ (Real.rpow_pos_of_pos hη p))
  filter_upwards [hforce.eventually (gt_mem_nhds hδ), hHB] with k hk hBk
  rw [dist_eq_norm, sub_zero]
  change ‖g k‖ < ε
  change -fderiv ℝ (θ F) (x (κ k)) (d (κ k)) < min (ε ^ 2) (ρ * η ^ p) at hk
  rcases h.direction (κ k) with hN | ⟨hd, _⟩
  · have hR : R F (x (κ k)) = -H (κ k) (d (κ k)) := eq_neg_of_add_eq_zero_left hN.1
    have hnorm : ‖R F (x (κ k))‖ ≤ B * ‖d (κ k)‖ := by
      rw [hR, norm_neg]
      exact ((H (κ k)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hBk (norm_nonneg _))
    have hdη : ‖d (κ k)‖ < η := by
      by_contra! hn
      have hmul := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hη.le hn (by linarith : 0 ≤ p)) hρ.le
      linarith only [hk.trans_le (min_le_right _ _), hN.2, hmul]
    calc
      ‖g k‖ ≤ 2 * (1 + J) * (B * ‖d (κ k)‖) :=
        (hpre k).trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
      _ ≤ 2 * (1 + J) * (B * η) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdη.le hBpos.le) (by positivity)
      _ < C * η := by dsimp only [C]; nlinarith only [hη]
      _ = ε := by dsimp [η]; field_simp
  · rw [hd, fischerBurmeister_fderiv_negGradient, neg_neg] at hk
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hk.trans_le (min_le_left _ _))

/-- The diagonal model assumption in the printed subsequence theorem
gives the required model bound from the bound on the field derivative. -/
theorem FischerBurmeisterLineSearchRun.tendsto_gradient_of_uniformlyContinuous_fderiv
    (h : FischerBurmeisterLineSearchRun F T ρ p γ x d H i)
    (hF : ContDiff ℝ 1 F) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hκ : StrictMono κ)
    (hU : UniformlyContinuousNearSet (fderiv ℝ F) (range (x ∘ κ)))
    (hJ : IsBounded (fderiv ℝ F '' range (x ∘ κ)))
    (hH : ∀ k, IsFischerBurmeisterDiagonalModel F (x (κ k)) (H (κ k))) :
    Tendsto (fun k ↦ gradient (θ F) (x (κ k))) atTop (𝓝 0) := by
  obtain ⟨J, hJpos, hB⟩ := hJ.exists_pos_norm_le
  refine h.tendsto_gradient_of_bounded_models hF hρ hp hγ hκ hU hJ
    ⟨2 * (1 + J), by positivity, Eventually.of_forall fun k ↦ ?_⟩
  have hk := hB _ (mem_image_of_mem _ (show x (κ k) ∈ range (x ∘ κ) from mem_range_self k))
  exact (hH k).norm_le.trans (by linarith)

/-- Every convergent subsequence ends at a stationary point. Compactness
and upper hemicontinuity of the scheme are only needed at the limit point. -/
theorem FischerBurmeisterLineSearchRun.gradient_eq_zero_of_tendsto_subsequence
    (h : FischerBurmeisterLineSearchRun F T ρ p γ x d H i)
    (hF : ContDiff ℝ 1 F) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    {a : E} (hT : Newton.IsLinearApproximationAt (R F) T a)
    (hκ : StrictMono κ) (hx : Tendsto (x ∘ κ) atTop (𝓝 a)) :
    gradient (θ F) a = 0 := by
  have hF' := hF.continuous_fderiv one_ne_zero
  have hU := hF'.uniformlyContinuousNearSet_of_isBounded (Metric.isBounded_range_of_tendsto _ hx)
  have hJ : IsBounded (fderiv ℝ F '' range (x ∘ κ)) := by
    rw [← range_comp]
    exact Metric.isBounded_range_of_tendsto _ (hF'.continuousAt.tendsto.comp hx)
  obtain ⟨B, hB, hbound⟩ := hT.eventually_norm_le_models
  have hH : ∃ B > 0, ∀ᶠ k in atTop, ‖H (κ k)‖ ≤ B :=
    ⟨B, hB, (hx.eventually hbound).mono fun k hk ↦ hk _ (h.model (κ k))⟩
  have hlim := h.tendsto_gradient_of_bounded_models hF hρ hp hγ hκ hU hJ hH
  have hθ : ContDiff ℝ 1 (θ F) := contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_fischerBurmeisterMerit hF.contDiffAt
  have hg : Continuous (gradient (θ F)) :=
    (toDual ℝ E).symm.continuous.comp (hθ.continuous_fderiv one_ne_zero)
  exact tendsto_nhds_unique (hg.continuousAt.tendsto.comp hx) hlim

end Complementarity
