/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.MultiplierStability
import Numlib.Optimization.Constrained.DirectionalActiveEqualities

/-!
# Bounded choices of multipliers under feasible-relative CRCQ
-/

open Bornology ContinuousLinearMap Filter InnerProductSpace Metric Set Topology

namespace Constrained

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "E" => EuclideanSpace ℝ κ
local notation "M" => EuclideanSpace ℝ ι

private theorem eventually_norm_le_of_injective {X U : Type*}
    [TopologicalSpace X] [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {A : X → U →L[ℝ] E} {x : X}
    (hA : ContinuousAt A x) (hi : Function.Injective (A x)) :
    ∃ c > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ w, ‖w‖ ≤ c * ‖A y w‖ := by
  obtain ⟨L, hL, hAnti⟩ := (A x).injective_iff_antilipschitz.mp hi
  have hL' : 0 < (L : ℝ) := hL
  have hsmall : ∀ᶠ y in 𝓝 x, ‖A y - A x‖ < (2 * (L : ℝ))⁻¹ :=
    (hA.sub continuousAt_const).norm.tendsto.eventually_lt_const (by
      change ‖A x - A x‖ < _
      rw [sub_self, norm_zero]
      positivity)
  refine ⟨2 * L, by positivity, ?_⟩
  filter_upwards [hsmall] with y hy w
  have hnorm := (A y - A x).le_opNorm w
  have hbound := (A x).bound_of_antilipschitz hAnti w
  have hAx : ‖A x w‖ ≤ ‖A y w‖ + ‖(A y - A x) w‖ := by
    simpa only [sub_apply, sub_sub_cancel] using norm_sub_le (A y w) (A y w - A x w)
  have hLhalf : (L : ℝ) * ‖A y - A x‖ ≤ 1 / 2 := by
    calc
      _ ≤ (L : ℝ) * (2 * (L : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hy.le hL'.le
      _ = 1 / 2 := by field_simp
  have h₁ := mul_le_mul_of_nonneg_left (hAx.trans (add_le_add le_rfl hnorm)) hL'.le
  have h₂ := mul_le_mul_of_nonneg_right hLhalf (norm_nonneg w)
  nlinarith only [hbound, h₁, h₂]

/-- If the feasible-relative CRCQ holds, any nearby stationarity system
that has a multiplier admits a choice bounded linearly by the field value.
The support of the selected multiplier has independent gradients. -/
theorem exists_eventually_bounded_inequality_multiplier_of_crcq
    {g : ι → E → ℝ} {x : E} (hg : ∀ i, ContDiff ℝ 2 (g i)) (hC : IsInequalityCRCQPoint g x) :
    ∃ c > (0 : ℝ), ∀ᶠ y in 𝓝[inequalityFeasible g] x, ∀ a : E,
      (inequalityMultiplierSet (activeSet g y) (fun i => gradient (g i) y) a).Nonempty →
      ∃ ell ∈ (inequalityMultiplierSet (activeSet g y)
        (fun i => gradient (g i) y) a).extremePoints ℝ, ‖ell.ofLp‖ ≤ c * ‖a‖ := by
  classical
  have hB (J : Finset ι) : ∃ c > (0 : ℝ), ∀ᶠ y in 𝓝 x,
      LinearIndependent ℝ (fun j : J => gradient (g j) x) →
        ∀ l : EuclideanSpace ℝ J, ‖l‖ ≤ c * ‖supportedGradientMap g J y l‖ := by
    by_cases hj : LinearIndependent ℝ (fun j : J => gradient (g j) x)
    · obtain ⟨c, hc, h⟩ := eventually_norm_le_of_injective
        (contDiff_one_supportedGradientMap hg J).continuous.continuousAt
        ((supportedGradientMap_injective_iff g J x).mpr hj)
      exact ⟨c, hc, h.mono fun y hy _ => hy⟩
    · exact ⟨1, one_pos, Eventually.of_forall fun _ hn => (hj hn).elim⟩
  choose c hc hb using hB
  let C := 1 + ∑ J : Finset ι, c J
  have hCpos : 0 < C :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => (hc j).le)
  refine ⟨C, hCpos, ?_⟩
  have hB' : ∀ᶠ y in 𝓝[inequalityFeasible g] x, ∀ J : Finset ι,
      LinearIndependent ℝ (fun j : J => gradient (g j) x) →
        ∀ l : EuclideanSpace ℝ J, ‖l‖ ≤ c J * ‖supportedGradientMap g J y l‖ :=
    (eventually_all.mpr hb).filter_mono nhdsWithin_le_nhds
  have hAct : ∀ᶠ y in 𝓝 x, activeSet g y ⊆ activeSet g x := by
    rw [show (fun y : E => activeSet g y ⊆ activeSet g x) =
        (fun y => ∀ i, g i y = 0 → g i x = 0) from rfl, eventually_all]
    intro i
    by_cases hi : g i x = 0
    · exact Eventually.of_forall fun _ _ => hi
    · exact ((hg i).continuous.continuousAt.eventually_ne hi).mono
        fun y hy hy' => (hy hy').elim
  filter_upwards [hC.2, hB', hAct.filter_mono nhdsWithin_le_nhds] with y hrank hbound hyAct
  intro a hne
  obtain ⟨ell, hell⟩ := exists_extreme_inequalityMultiplier (activeSet g y)
    (fun i => gradient (g i) y) a hne
  refine ⟨ell, hell, ?_⟩
  obtain ⟨he, hind⟩ :=
    (mem_extremePoints_inequalityMultiplierSet_iff (activeSet g y)
      (fun i => gradient (g i) y) a ell).mp hell
  let J := multiplierSupport ell
  have hJs : (J : Set ι) ⊆ activeSet g y := by
    intro i hi
    by_contra hn
    exact (mem_multiplierSupport.mp hi) (he.2.1 i hn)
  have hind₀ : LinearIndependent ℝ (fun i : J => gradient (g i) x) := by
    have h := hrank J (hJs.trans hyAct)
    rw [linearIndependent_iff_card_eq_finrank_span] at hind ⊢
    exact hind.trans h
  let l : EuclideanSpace ℝ J := WithLp.toLp 2 fun i : J => ell i
  have hf : supportedGradientMap g J y l = -a := by
    rw [supportedGradientMap_apply]
    change ∑ i : J, ell i • gradient (g i) y = -a
    rw [Finset.sum_coe_sort J (fun i => ell i • gradient (g i) y)]
    have hsum := Finset.sum_subset (Finset.subset_univ J) (f := fun i => ell i • gradient (g i) y)
      (fun i _ hi => by rw [not_not.mp fun h => hi (mem_multiplierSupport.mpr h), zero_smul])
    rw [hsum]
    exact eq_neg_of_add_eq_zero_right he.2.2
  have hnorm : ‖ell.ofLp‖ ≤ ‖l‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    by_cases hi : i ∈ J
    · exact PiLp.norm_apply_le l ⟨i, hi⟩
    · change ‖ell i‖ ≤ ‖l‖
      rw [not_not.mp fun hn => hi (mem_multiplierSupport.mpr hn), norm_zero]
      exact norm_nonneg _
  have hC' : c J ≤ C :=
    (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => (hc j).le) (Finset.mem_univ J)).trans
      (by dsimp only [C]; linarith)
  calc
    ‖ell.ofLp‖ ≤ ‖l‖ := hnorm
    _ ≤ c J * ‖a‖ := by simpa only [hf, norm_neg] using hbound J hind₀ l
    _ ≤ C * ‖a‖ := mul_le_mul_of_nonneg_right hC' (norm_nonneg _)

/-- A convergent feasible sequence with bounded loads and eventually solvable
stationarity systems has bounded choices of multipliers under CRCQ. -/
theorem exists_bounded_inequality_multipliers_of_tendsto_of_crcq
    {g : ι → E → ℝ} {x : E} (hg : ∀ i, ContDiff ℝ 2 (g i)) (hC : IsInequalityCRCQPoint g x)
    {u a : ℕ → E} (hu : Tendsto u atTop (𝓝[inequalityFeasible g] x))
    (ha : ∃ B ≥ (0 : ℝ), ∀ᶠ k in atTop, ‖a k‖ ≤ B)
    (hm : ∀ᶠ k in atTop, (inequalityMultiplierSet (activeSet g (u k))
      (fun i => gradient (g i) (u k)) (a k)).Nonempty) :
    ∃ l : ℕ → (ι → ℝ), IsBounded (range l) ∧ ∀ᶠ k in atTop,
      WithLp.toLp 2 (l k) ∈ inequalityMultiplierSet (activeSet g (u k))
        (fun i => gradient (g i) (u k)) (a k) := by
  classical
  obtain ⟨B, hB, ha⟩ := ha
  obtain ⟨c, hc, h⟩ := exists_eventually_bounded_inequality_multiplier_of_crcq hg hC
  let S (k : ℕ) := inequalityMultiplierSet (activeSet g (u k))
    (fun i => gradient (g i) (u k)) (a k)
  let Good (k : ℕ) (ell : ι → ℝ) := WithLp.toLp 2 ell ∈ S k ∧ ‖ell‖ ≤ c * B
  have hgood : ∀ᶠ k in atTop, ∃ ell, Good k ell := by
    filter_upwards [hu.eventually h, ha, hm] with k hk ha hm
    obtain ⟨ell, hell, hnorm⟩ := hk (a k) hm
    exact ⟨ell.ofLp, hell.1, hnorm.trans (mul_le_mul_of_nonneg_left ha hc.le)⟩
  let l (k : ℕ) : ι → ℝ := if hk : ∃ ell, Good k ell then hk.choose else 0
  have hl (k : ℕ) : ‖l k‖ ≤ c * B := by
    dsimp only [l]
    split_ifs with hk
    · exact hk.choose_spec.2
    · simpa only [norm_zero] using mul_nonneg hc.le hB
  have hball : IsBounded (closedBall (0 : ι → ℝ) (c * B)) := isBounded_closedBall
  refine ⟨l, hball.subset ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    simpa only [mem_closedBall, dist_zero_right] using hl k
  · exact hgood.mono fun k hk => by
      rw [show l k = hk.choose from dite_eq_left hk]
      exact hk.choose_spec.1

end Constrained
