/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.NormalPairing
import Numlib.Analysis.Variational.Inequality.Gap.GradientNewton

/-!
# Second-order value estimate for the D-gap at a CRCQ VI solution
-/

open Asymptotics Constrained ContinuousLinearMap Filter Set Topology

namespace DGap

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Finite κ]
  {g : κ → E → ℝ} {F : E → E} {a b c : ℝ} {x : E}
  (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))

local notation "K" => inequalityFeasible g
local notation "P" => bestApprox (inequalityFeasible g)
local notation "S" => projectedInput F c
local notation "V" => RegularizedGap.value (inequalityFeasible g) (c • LinearMap.id) F

omit [Finite κ] [CompleteSpace E] in
private theorem projection_input_at_solution (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hc : 0 < c) (hx : IsVariationalInequalitySolution F 0 0 K x) :
    P (S x) = x := by
  have hne : (K).Nonempty := ⟨x, hx.1⟩
  have hI := isSymmetricCoercive_id (E := E)
  have hA := RegularizedGap.isCoercive_smul hI.isCoercive hc
  have he := (RegularizedGap.maximizer_eq_self_iff hne hcl hconv hA F x).mpr hx
  change point hne hcl hconv hI.isCoercive hc F x = x at he
  rwa [point_eq_bestApprox hne hcl hconv hc] at he

omit [Finite κ] in
/-- The norm of the projected displacement at a solution grows at most
linearly in the trial displacement. -/
theorem exists_eventually_norm_residual_le (hF : ContDiff ℝ 1 F)
    (hcl : IsClosed K) (hconv : Convex ℝ K) (hc : 0 < c)
    (hx : IsVariationalInequalitySolution F 0 0 K x) :
    ∃ L > 0, ∀ᶠ y in 𝓝 x, ‖y - P (S y)‖ ≤ L * ‖y - x‖ := by
  have hne : (K).Nonempty := ⟨x, hx.1⟩
  have hP := projection_input_at_solution (g := g) hcl hconv hc hx
  have hS : ContDiff ℝ 1 S := contDiff_id.sub (hF.const_smul c⁻¹)
  obtain ⟨L, U, hU, hLip⟩ := hS.contDiffAt.exists_lipschitzOnWith (x := x)
  refine ⟨1 + (L : ℝ), by positivity, ?_⟩
  filter_upwards [hU] with y hy
  have h := hLip.dist_le_mul y hy x (mem_of_mem_nhds hU)
  rw [dist_eq_norm, dist_eq_norm] at h
  have hp := (norm_bestApprox_sub_bestApprox_le hne hcl hconv (S y) (S x)).trans h
  rw [hP] at hp
  rw [show y - P (S y) = (y - x) - (P (S y) - x) by abel]
  calc
    _ ≤ ‖y - x‖ + ‖P (S y) - x‖ := norm_sub_le _ _
    _ ≤ ‖y - x‖ + (L : ℝ) * ‖y - x‖ := add_le_add le_rfl hp
    _ = (1 + (L : ℝ)) * ‖y - x‖ := by ring

omit [Finite κ] [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem eventually_norm_reverse_error_le (hF : ContDiff ℝ 1 F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ‖F y - F x - fderiv ℝ F y (y - x)‖ ≤ ε * ‖y - x‖ := by
  let D := fderiv ℝ F
  have h₁ := isLittleO_iff.mp (hF.differentiable one_ne_zero x).hasFDerivAt.isLittleO (half_pos hε)
  have hc : ContinuousAt (fun y => D y - D x) x :=
    (hF.continuous_fderiv one_ne_zero).continuousAt.sub continuousAt_const
  have h₂ : ∀ᶠ y in 𝓝 x, ‖D y - D x‖ < ε / 2 :=
    hc.norm.tendsto.eventually_lt_const (by simpa using half_pos hε)
  filter_upwards [h₁, h₂] with y hy hd
  have he : F y - F x - D y (y - x) =
      (F y - F x - D x (y - x)) - (D y - D x) (y - x) := by simp only [sub_apply]; abel
  change ‖F y - F x - D y (y - x)‖ ≤ _
  rw [he]
  have hb := ((D y - D x).le_opNorm (y - x)).trans
    (mul_le_mul_of_nonneg_right hd.le (norm_nonneg _))
  exact (norm_sub_le _ _).trans ((add_le_add hy hb).trans_eq (by ring))

private theorem regularized_value_trapezoid_eventually (hF : ContDiff ℝ 1 F)
    (hcl : IsClosed K) (hconv : Convex ℝ K) (hc : 0 < c)
    (hx : IsVariationalInequalitySolution F 0 0 K x) (hCRCQ : IsInequalityCRCQPoint g x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ A ∈ projectionNewtonOperators hg hcv (S y),
      |2 * V y - inner ℝ (gradient V y + F x) (y - x)| ≤ ε * ‖y - x‖ ^ 2 := by
  let D := fderiv ℝ F
  have hne : (K).Nonempty := ⟨x, hx.1⟩
  have hI := isSymmetricCoercive_id (E := E)
  have hPx := projection_input_at_solution (g := g) hcl hconv hc hx
  have hCRCQ' : IsInequalityCRCQPoint g (P (S x)) := hPx.symm ▸ hCRCQ
  have hS : ContDiff ℝ 1 S := contDiff_id.sub (hF.const_smul c⁻¹)
  obtain ⟨L, U, hU, hLip⟩ := hS.contDiffAt.exists_lipschitzOnWith (x := x)
  obtain ⟨R, hR, hres⟩ := exists_eventually_norm_residual_le (g := g) hF hcl hconv hc hx
  let C := (L : ℝ) + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  let ε₁ := ε / (2 * R)
  let ε₂ := ε / (2 * c * C ^ 2)
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  have hε₂ : 0 < ε₂ := div_pos hε (by positivity)
  have hnormal := hS.continuous.continuousAt.eventually
    (eventually_abs_paired_normal_sum_le hg hcv hCRCQ' hε₂)
  filter_upwards [hU, hres, eventually_norm_reverse_error_le hF hε₁, hnormal]
    with y hyU hyR hye hyn
  intro A hA
  obtain ⟨J, l, hlin, hl, _⟩ := hA
  let w := y - x
  let p := P (S y)
  let r := y - p
  let v := p - x
  have hnormS : ‖S y - S x‖ ≤ C * ‖w‖ := by
    have h := hLip.dist_le_mul y hyU x (mem_of_mem_nhds hU)
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _))
  have ht := hyn J ⟨hlin, l, hl⟩
  rw [hPx] at ht
  change |inner ℝ ((S y - p) + (S x - x)) v| ≤ ε₂ * ‖S y - S x‖ ^ 2 at ht
  have hval : V y = inner ℝ (F y) r - c / 2 * ‖r‖ ^ 2 := by
    rw [RegularizedGap.value_eq_objective_maximizer hne hcl hconv
      (RegularizedGap.isCoercive_smul hI.isCoercive hc)
      (RegularizedGap.isSymmetric_smul hI.isSymmetric c)]
    change RegularizedGap.objective (c • LinearMap.id) F y
      (point hne hcl hconv hI.isCoercive hc F y) = _
    rw [point_eq_bestApprox hne hcl hconv hc]
    change inner ℝ (F y) r - (1 / 2 : ℝ) * inner ℝ (c • r) r = _
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hgrad : gradient V y = F y + (D y).adjoint r - c • r := by
    have hG := (hasGradientAt_regularizedValue_id hne hcl hconv hc
      (hF.differentiable one_ne_zero y).hasFDerivAt).gradient
    change gradient V y = F y + ((D y).adjoint - c • ContinuousLinearMap.id ℝ E) r at hG
    rw [hG, sub_apply, smul_apply, id_apply]
    abel
  have heq : 2 * V y - inner ℝ (gradient V y + F x) w =
      inner ℝ (F y - F x - D y w) r + c * inner ℝ ((S y - p) + (S x - x)) v := by
    have hw : w = r + v := by dsimp only [w, r, v]; abel
    have hSy : S y - p = r - c⁻¹ • F y := by
      dsimp only [projectedInput, r]; abel
    have hSx : S x - x = -(c⁻¹ • F x) := by simp [projectedInput]
    rw [hval, hgrad, hSy, hSx, hw, map_add, inner_add_right]
    simp only [inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left]
    rw [real_inner_comm r (D y r), real_inner_comm r (D y v)]
    field_simp
    ring
  change |2 * V y - inner ℝ (gradient V y + F x) w| ≤ _
  rw [heq]
  have hFpart : |inner ℝ (F y - F x - D y w) r| ≤ ε₁ * R * ‖w‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hmul := mul_le_mul hye hyR (norm_nonneg _) (mul_nonneg hε₁.le (norm_nonneg _))
    exact hmul.trans_eq (by ring)
  have hNpart : |c * inner ℝ ((S y - p) + (S x - x)) v| ≤ c * ε₂ * C ^ 2 * ‖w‖ ^ 2 := by
    rw [abs_mul, abs_of_pos hc]
    refine (mul_le_mul_of_nonneg_left ht hc.le).trans ?_
    have hs := pow_le_pow_left₀ (norm_nonneg _) hnormS 2
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hε₂.le) hc.le).trans_eq (by ring)
  refine (abs_add_le _ _).trans ((add_le_add hFpart hNpart).trans_eq ?_)
  change _ = ε * ‖w‖ ^ 2
  dsimp only [ε₁, ε₂]
  field_simp
  ring

/-- At points with a difference model, twice the D-gap and its gradient
pairing agree to second-order little-o at a solution satisfying CRCQ. -/
theorem value_trapezoid_eventually (hF : ContDiff ℝ 1 F)
    (hcl : IsClosed K) (hconv : Convex ℝ K) (ha : 0 < a) (hab : a < b)
    (hx : IsVariationalInequalitySolution F 0 0 K x) (hCRCQ : IsInequalityCRCQPoint g x)
    {ε : ℝ} (hε : 0 < ε) :
    let θ := value (inequalityFeasible g) LinearMap.id F a b
    ∀ᶠ y in 𝓝 x, ∀ M ∈ gradientNewtonModels hg hcv F a b y,
      |2 * θ y - inner ℝ (gradient θ y) (y - x)| ≤ ε * ‖y - x‖ ^ 2 := by
  let Va := RegularizedGap.value K (a • LinearMap.id) F
  let Vb := RegularizedGap.value K (b • LinearMap.id) F
  let W := value K LinearMap.id F a b
  have hne : (K).Nonempty := ⟨x, hx.1⟩
  have hba := ha.trans hab
  have hG (y : E) : gradient W y = gradient Va y - gradient Vb y := by
    let hD := (hF.differentiable one_ne_zero y).hasFDerivAt
    have h₁ := hasGradientAt_regularizedValue_id hne hcl hconv ha hD
    have h₂ := hasGradientAt_regularizedValue_id hne hcl hconv hba hD
    have he : HasGradientAt W (gradient Va y - gradient Vb y) y := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sub]
      have h₁' := hasGradientAt_iff_hasFDerivAt.mp h₁
      have h₂' := hasGradientAt_iff_hasFDerivAt.mp h₂
      rw [h₁.gradient, h₂.gradient]
      exact h₁'.sub h₂'
    exact he.gradient
  filter_upwards [regularized_value_trapezoid_eventually hg hcv hF hcl hconv ha hx hCRCQ
      (half_pos hε), regularized_value_trapezoid_eventually hg hcv hF hcl hconv hba hx hCRCQ
      (half_pos hε)] with y hay hby
  rintro M ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
  have he : 2 * W y - inner ℝ (gradient W y) (y - x) =
      (2 * Va y - inner ℝ (gradient Va y + F x) (y - x)) -
      (2 * Vb y - inner ℝ (gradient Vb y + F x) (y - x)) := by
    rw [hG, inner_sub_left, inner_add_left, inner_add_left]
    change 2 * (Va y - Vb y) - _ = _
    ring
  change |2 * W y - inner ℝ (gradient W y) (y - x)| ≤ _
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (hay A hA) (hby B hB)).trans_eq (by ring))

end DGap
