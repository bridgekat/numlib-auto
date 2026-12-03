/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.MultivariateTaylor.Peano
import Numlib.Analysis.InnerProductSpace.Projection.SchurModel
import Numlib.Optimization.ModelBased.QuadraticModel

/-!
# Second-order cancellation of paired normals for nearby projections
-/

open Asymptotics Filter Metric Optimization Set Topology

namespace Constrained

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Finite κ]
  {g : κ → E → ℝ} {f : E → ℝ} {x : E}

omit [FiniteDimensional ℝ E] [Finite κ] in
private theorem eventually_gradient_pairings_of_level (hf : ContDiff ℝ 2 f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, f y = f x →
      |inner ℝ (gradient f y + gradient f x) (y - x)| ≤ ε * ‖y - x‖ ^ 2 ∧
      |inner ℝ (gradient f y) (y - x)| ≤ ε * ‖y - x‖ := by
  let G := gradient f
  let H := hessianOperator f x
  have hG := hasFDerivAt_gradient_hessianOperator (x := x) hf.contDiffAt
  have hfirst := isLittleO_iff.mp hG.isLittleO (show 0 < ε / 2 by positivity)
  obtain ⟨r, hr, hquad⟩ :=
    exists_norm_sub_taylorPolynomial_le (x := x) (n := 2) hf.contDiffAt
      (show 0 < ε / 4 by positivity)
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ ball x r := ball_mem_nhds _ hr
  have hscalar := isLittleO_iff.mp
    ((hf.differentiable (by decide) x).hasFDerivAt.isLittleO) (half_pos hε)
  have hcont : ContinuousAt (fun y => G y - G x) x :=
    hG.differentiableAt.continuousAt.sub continuousAt_const
  have hgrad : ∀ᶠ y in 𝓝 x, ‖G y - G x‖ < ε / 2 :=
    hcont.norm.tendsto.eventually_lt_const (by simpa using half_pos hε)
  filter_upwards [hfirst, hnear, hgrad, hscalar] with y hy hynear hygrad hys hlevel
  let s := y - x
  have hs : x + s = y := add_sub_cancel x y
  have hb := hquad s (by simpa only [mem_ball, dist_eq_norm] using hynear)
  rw [hs, taylorPolynomial_two_eq_quadModel hf.contDiffAt, Subproblem.quadModel_def] at hb
  change ‖G y - G x - H s‖ ≤ ε / 2 * ‖s‖ at hy
  have hp := (abs_real_inner_le_norm (G y - G x - H s) s).trans
    (mul_le_mul_of_nonneg_right hy (norm_nonneg s))
  simp only [inner_sub_left] at hp
  have hb' : |inner ℝ (G x) s + (1 / 2 : ℝ) * inner ℝ s (H s)| ≤ ε / 4 * ‖s‖ ^ 2 := by
    rw [hlevel, show f x - (f x + (inner ℝ (G x) s + (1 / 2 : ℝ) * inner ℝ s (H s))) =
      -(inner ℝ (G x) s + (1 / 2 : ℝ) * inner ℝ s (H s)) by ring,
      norm_neg, Real.norm_eq_abs] at hb
    exact hb
  constructor
  · rw [inner_add_left]
    apply abs_le.mpr
    have hb'' := abs_le.mp hb'
    have hp' := abs_le.mp hp
    constructor <;> nlinarith only [hb''.1, hb''.2, hp'.1, hp'.2, real_inner_comm s (H s)]
  · have hyb := (abs_real_inner_le_norm (G y - G x) s).trans
      (mul_le_mul_of_nonneg_right hygrad.le (norm_nonneg _))
    rw [inner_sub_left] at hyb
    have hGx : |inner ℝ (G x) s| ≤ ε / 2 * ‖s‖ := by
      rw [inner_gradient_left]
      change ‖f y - f x - fderiv ℝ f x s‖ ≤ _ at hys
      simpa only [hlevel, sub_self, zero_sub, norm_neg, Real.norm_eq_abs] using hys
    have he : inner ℝ (G y) s = (inner ℝ (G y) s - inner ℝ (G x) s) + inner ℝ (G x) s := by ring
    exact (he ▸ abs_add_le _ _).trans ((add_le_add hyb hGx).trans_eq (by ring))

omit [FiniteDimensional ℝ E] in
/-- For nearby projections sharing an independent support, the sum of the
projection normals pairs with the displacement between the projections to
second-order little-o. -/
theorem eventually_abs_paired_normal_sum_le (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hx : IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x))
    {ε : ℝ} (hε : 0 < ε) :
    let P := bestApprox (inequalityFeasible g)
    ∀ᶠ y in 𝓝 x, ∀ J ∈ supportedProjectionBlocks g y,
      |inner ℝ ((y - P y) + (x - P x)) (P y - P x)| ≤ ε * ‖y - x‖ ^ 2 := by
  classical
  let K := inequalityFeasible g
  let P := bestApprox K
  have hK : K = ⋂ j, {q | g j q ≤ 0} := by ext q; simp [K, inequalityFeasible]
  have hne : K.Nonempty := ⟨P x, hx.1⟩
  have hcl : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun j => isClosed_le (hg j).continuous continuous_const
  have hconv : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun j => by simpa using (hcv j).convex_le 0
  have hLip := lipschitzWith_bestApprox hne hcl hconv
  obtain ⟨η, hη, hstab⟩ := exists_eventually_supportedProjectionBlocks_subset_lipschitz hg hcv hx
  have hJ (J : Finset κ) : ∀ᶠ y in 𝓝 x, J ∈ supportedProjectionBlocks g y →
      |inner ℝ ((y - P y) + (x - P x)) (P y - P x)| ≤ ε * ‖y - x‖ ^ 2 := by
    by_cases hj : J ∈ supportedProjectionBlocks g x
    · obtain ⟨hI, l₀, hl₀⟩ := hj
      let B := (∑ j : J, |l₀ j|) + (Fintype.card J : ℝ) * η + 1
      have hB : 0 < B := by dsimp only [B]; positivity
      let δ := ε / B
      have hδ : 0 < δ := div_pos hε hB
      have he := hLip.continuous.continuousAt.eventually
        (eventually_all.mpr fun j : J => eventually_gradient_pairings_of_level (hg j) (x := P x) hδ)
      filter_upwards [hstab, he] with y hy hgrad hJy
      obtain ⟨hi, l, hl⟩ := hJy
      obtain ⟨l', hl', hll⟩ := hy.2 J ⟨hi, l, hl⟩ l hl
      rw [hl'.eq hI hl₀] at hll
      let s := P y - P x
      have hs : ‖s‖ ≤ ‖y - x‖ := norm_bestApprox_sub_bestApprox_le hne hcl hconv y x
      have hgrad' (j : J) := hgrad j ((mem_activeSet.mp (hl.1 j.2)).trans
        (mem_activeSet.mp (hl₀.1 j.2)).symm)
      have hnorm (j : J) : |l j - l₀ j| ≤ η * ‖y - x‖ := by
        have hn : |l j - l₀ j| ≤ ‖l - l₀‖ := by
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
            (PiLp.norm_apply_le (p := 2) (x := l - l₀) (i := j))
        exact hn.trans hll
      have heq : inner ℝ ((y - P y) + (x - P x)) s =
          ∑ j : J, (l₀ j * inner ℝ (gradient (g j) (P y) + gradient (g j) (P x)) s +
            (l j - l₀ j) * inner ℝ (gradient (g j) (P y)) s) := by
        rw [← hl.2.2, ← hl₀.2.2, supportedGradientMap_apply, supportedGradientMap_apply]
        simp only [inner_add_left, sum_inner, real_inner_smul_left, ← Finset.sum_add_distrib]
        congr 1 with j
        ring
      rw [heq]
      have hs₁ (j : J) :
          |l₀ j * inner ℝ (gradient (g j) (P y) + gradient (g j) (P x)) s| ≤
            |l₀ j| * (δ * ‖y - x‖ ^ 2) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((hgrad' j).1.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2) hδ.le)) (abs_nonneg _)
      have hs₂ (j : J) : |(l j - l₀ j) * inner ℝ (gradient (g j) (P y)) s| ≤
          (η * ‖y - x‖) * (δ * ‖y - x‖) := by
        rw [abs_mul]
        exact mul_le_mul (hnorm j) ((hgrad' j).2.trans (mul_le_mul_of_nonneg_left hs hδ.le))
          (abs_nonneg _) (mul_nonneg hη.le (norm_nonneg _))
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
        (abs_add_le _ _).trans (add_le_add (hs₁ j) (hs₂ j))).trans ?_)
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      have he : δ * B = ε := div_mul_cancel₀ _ hB.ne'
      have hq := mul_le_mul_of_nonneg_right he.le (sq_nonneg ‖y - x‖)
      dsimp only [B] at hq
      nlinarith only [hq, mul_nonneg hδ.le (sq_nonneg ‖y - x‖)]
    · exact hstab.mono fun y hy hjy => (hj (hy.1 hjy)).elim
  filter_upwards [eventually_all.mpr hJ] with y hy J hJy
  exact hy J hJy

end Constrained
