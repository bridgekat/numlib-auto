/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Assembly
import Numlib.Multigrid.ResidualCycle
import Numlib.Nonlinear.Newton
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section01

/-!
# Elman, Silvester and Wathen, Section 9.4: Inexact iterations and relaxation

A Vanka patch groups velocity and pressure degrees of freedom in the original
saddle system. A multiplicative sweep applies each local correction to the
iterate produced by the preceding patch. For nonlinear iterations, the linear
solve can use a tolerance proportional to the current nonlinear residual.

## Deviations from the source

* **Equation (9.73)** (reading). The guaranteed local order under residual-power
  forcing is the minimum of two and one plus the forcing exponent.

## Not formalized

* The discrete correction system and its GMRES stopping criterion remain pending.
* The small-commutator estimate for distributive relaxation, the augmented
  formulation, and mesh-uniform Vanka smoothing remain pending.
-/

namespace ElmanSilvesterWathen.Chapter09

open Matrix Filter
open scoped Topology

/-! ### Local patch relaxation -/

section Vanka

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Chapter 9 discussion of [elman2014finite]. A Vanka patch groups velocity and pressure
unknowns selected by $j$. For a nonsingular principal submatrix, the update solves the
local residual equation and scatters the damped correction into the global iterate. -/
noncomputable def stokesVankaStep (K : Matrix ι ι ℝ) (j : κ → ι) (ω : ℝ)
    (b x : ι → ℝ) : ι → ℝ :=
  x + ω • ((connectivity j : Matrix ι κ ℝ) *ᵥ
    ((K.submatrix j j)⁻¹ *ᵥ ((b - K *ᵥ x) ∘ j)))

/-- The total inverse formula yields a zero correction on a singular patch. -/
theorem stokesVankaStep_eq_of_not_isUnit (K : Matrix ι ι ℝ) (j : κ → ι) (ω : ℝ)
    (b x : ι → ℝ) (h : ¬ IsUnit (K.submatrix j j)) : stokesVankaStep K j ω b x = x := by
  rw [stokesVankaStep, nonsing_inv_apply_not_isUnit _ (fun hu =>
    h ((isUnit_iff_isUnit_det _).mpr hu)), zero_mulVec, mulVec_zero, smul_zero, add_zero]

/-- A Vanka correction only changes coordinates on its patch. -/
theorem stokesVankaStep_eq_of_notMem_range (K : Matrix ι ι ℝ) (j : κ → ι) (ω : ℝ)
    (b x : ι → ℝ) {i : ι} (hi : i ∉ Set.range j) :
    stokesVankaStep K j ω b x i = x i := by
  have hj : ∀ p, i ≠ j p := fun p he => hi ⟨p, he.symm⟩
  have hzero (y : κ → ℝ) : ((connectivity j : Matrix ι κ ℝ) *ᵥ y) i = 0 := by
    simp [Matrix.mulVec, dotProduct, hj]
  change x i + ω * ((connectivity j : Matrix ι κ ℝ) *ᵥ _) i = x i
  rw [hzero, mul_zero, add_zero]

omit [DecidableEq κ] in
private theorem gather_mulVec_scatter (K : Matrix ι ι ℝ) (j : κ → ι) (y : κ → ℝ) :
    (K *ᵥ ((connectivity j : Matrix ι κ ℝ) *ᵥ y)) ∘ j =
      K.submatrix j j *ᵥ y := by
  rw [mulVec_mulVec]
  have hm : K * (connectivity j : Matrix ι κ ℝ) = K.submatrix id j := by
    ext i p
    simp [Matrix.mul_apply, Matrix.connectivity_apply, mul_ite]
  rw [hm]
  rfl

/-- On an invertible patch the new restricted residual equals $(1-\omega)$ times the old
one. With unit damping it vanishes on that patch immediately after the local solve. -/
theorem stokesVankaStep_localResidual (K : Matrix ι ι ℝ) (j : κ → ι)
    (hK : IsUnit (K.submatrix j j)) (ω : ℝ) (b x : ι → ℝ) :
    (b - K *ᵥ stokesVankaStep K j ω b x) ∘ j = (1 - ω) • ((b - K *ᵥ x) ∘ j) := by
  let r := (b - K *ᵥ x) ∘ j
  have h := gather_mulVec_scatter K j ((K.submatrix j j)⁻¹ *ᵥ r)
  have hinv : K.submatrix j j *ᵥ ((K.submatrix j j)⁻¹ *ᵥ r) = r := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hK), one_mulVec]
  rw [hinv] at h
  unfold stokesVankaStep
  rw [mulVec_add, mulVec_smul, ← sub_sub]
  change r - ω • ((K *ᵥ ((connectivity j : Matrix ι κ ℝ) *ᵥ
    ((K.submatrix j j)⁻¹ *ᵥ r))) ∘ j) = _
  rw [h, sub_smul, one_smul]

/-- The linear response of a damped Vanka patch is
$\omega P(K_{jj})^{-1}P^T$ for its scatter matrix $P$. -/
noncomputable def stokesVankaResponse (K : Matrix ι ι ℝ) (j : κ → ι) (ω : ℝ) :
    Module.End ℝ (ι → ℝ) :=
  ω • ((connectivity j : Matrix ι κ ℝ) * (K.submatrix j j)⁻¹ * (connectivity j)ᵀ).mulVecLin

/-- A Vanka update is a residual correction with the Vanka response. -/
theorem stokesVankaStep_eq_residualCorrection (K : Matrix ι ι ℝ) (j : κ → ι) (ω : ℝ)
    (b x : ι → ℝ) :
    stokesVankaStep K j ω b x =
      Multigrid.residualCorrection K.mulVecLin (stokesVankaResponse K j ω) b x := by
  simp only [stokesVankaStep, Multigrid.residualCorrection, stokesVankaResponse,
    LinearMap.smul_apply, mulVecLin_apply, ← mulVec_mulVec, transpose_connectivity_mulVec]
  rfl

/-- Relative to a solution, each patch propagates the error by $I-MK$, with $M$ the
damped Vanka response. -/
theorem stokesVankaStep_error (K : Matrix ι ι ℝ) (j : κ → ι) (ω : ℝ)
    {b xStar : ι → ℝ} (hxStar : K *ᵥ xStar = b) (x : ι → ℝ) :
    xStar - stokesVankaStep K j ω b x =
      Multigrid.residualError K.mulVecLin (stokesVankaResponse K j ω) (xStar - x) := by
  rw [stokesVankaStep_eq_residualCorrection]
  exact Multigrid.residualCorrection_error _ _ hxStar x

variable {ρ : Type*} {κs : ρ → Type*} [∀ q, Fintype (κs q)] [∀ q, DecidableEq (κs q)]

/-- A multiplicative Vanka sweep applies patches in list order to the current iterate.
Different patches may overlap and have different numbers of unknowns. -/
noncomputable def stokesVankaSweep (K : Matrix ι ι ℝ) (j : ∀ q, κs q → ι)
    (ω : ρ → ℝ) (b : ι → ℝ) (order : List ρ) (x : ι → ℝ) : ι → ℝ :=
  order.foldl (fun z q => stokesVankaStep K (j q) (ω q) b z) x

/-- An empty Vanka sweep leaves the iterate unchanged. -/
@[simp] theorem stokesVankaSweep_nil (K : Matrix ι ι ℝ) (j : ∀ q, κs q → ι)
    (ω : ρ → ℝ) (b x : ι → ℝ) : stokesVankaSweep K j ω b [] x = x := rfl

/-- The first patch of a Vanka sweep corrects the original iterate before the rest of the sweep. -/
@[simp] theorem stokesVankaSweep_cons (K : Matrix ι ι ℝ) (j : ∀ q, κs q → ι)
    (ω : ρ → ℝ) (b x : ι → ℝ) (q : ρ) (order : List ρ) :
    stokesVankaSweep K j ω b (q :: order) x =
      stokesVankaSweep K j ω b order (stokesVankaStep K (j q) (ω q) b x) := rfl

/-- The sweep propagates solution error by the ordered composition of the local
errors $I-M_qK$. This identity also permits overlapping patches. -/
theorem stokesVankaSweep_error (K : Matrix ι ι ℝ) (j : ∀ q, κs q → ι)
    (ω : ρ → ℝ) {b xStar : ι → ℝ} (hxStar : K *ᵥ xStar = b)
    (order : List ρ) (x : ι → ℝ) :
    xStar - stokesVankaSweep K j ω b order x =
      order.foldl (fun e q =>
        Multigrid.residualError K.mulVecLin (stokesVankaResponse K (j q) (ω q)) e) (xStar - x) := by
  induction order generalizing x with
  | nil => rfl
  | cons q order ih =>
    rw [stokesVankaSweep_cons, ih, stokesVankaStep_error K (j q) (ω q) hxStar]
    rfl

end Vanka

section Distributive

variable {n m : Type*}

/-- The velocity–pressure change of variables used for distributive
relaxation in (9.79) of [elman2014finite]. -/
def distributiveRelaxationTransform [DecidableEq n] (B : Matrix m n ℝ) (Fp : Matrix m m ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks 1 Bᵀ 0 (-Fp)

variable [Fintype n] [Fintype m] [DecidableEq n]

/-- Multiplication by the distributive transform gives the commutator in
the (1,2) block and the scaled Laplacian in the (2,2) block. -/
theorem distributiveRelaxationTransform_mul (F : Matrix n n ℝ) (B : Matrix m n ℝ)
    (Fp : Matrix m m ℝ) :
    navierStokesSystemMatrix F B 0 * distributiveRelaxationTransform B Fp =
      fromBlocks F (F * Bᵀ - Bᵀ * Fp) B (B * Bᵀ) := by
  simp [navierStokesSystemMatrix, distributiveRelaxationTransform, fromBlocks_multiply,
    sub_eq_add_neg]

end Distributive


section InexactNewton

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Equation (9.71)** of [elman2014finite]. The residual of the linear
Newton solve must be bounded by the forcing parameter times the nonlinear
residual. The linear solve is for the increment `next - x`. -/
abbrev IsInexactNewtonStep (G : X → Y) (DG : X → X →L[ℝ] Y)
    (x next : X) (η : ℝ) : Prop :=
  Newton.IsInexactResidualStep G DG x next η

/-- **Theorem 9.11** of [elman2014finite]. The error of a step based in a
sufficiently small neighborhood of the regular solution has a quadratic
term and a term proportional to the prescribed forcing. -/
theorem theorem_9_11 [CompleteSpace X] {G : X → Y} {DG : X → X →L[ℝ] Y} {xstar : X}
    (hstar : G xstar = 0) (e : X ≃L[ℝ] Y) (he : (e : X →L[ℝ] Y) = DG xstar)
    {r L : ℝ} (hr : 0 < r) (hL₀ : 0 ≤ L)
    (hG : ∀ x ∈ Metric.ball xstar r, HasFDerivAt G (DG x) x)
    (hL : ∀ x ∈ Metric.ball xstar r, ∀ y ∈ Metric.ball xstar r, ‖DG x - DG y‖ ≤ L * ‖x - y‖) :
    ∃ δ > 0, ∃ c₁ ≥ 0, ∃ c₂ ≥ 0,
      ∀ x ∈ Metric.ball xstar δ, ∀ next η, IsInexactNewtonStep G DG x next η →
        ‖xstar - next‖ ≤ c₁ * ‖xstar - x‖ ^ 2 + c₂ * η * ‖xstar - x‖ := by
  obtain ⟨δ, hδ, C, hC, c₁, hc₁, c₂, hc₂, h⟩ :=
    Newton.exists_ball_inexactResidual_bounds hstar e he hr hL₀ hG hL
  refine ⟨δ, hδ, c₁, hc₁, c₂, hc₂, fun x hx next η hs => ?_⟩
  simpa only [norm_sub_rev xstar x, norm_sub_rev xstar next] using (h x hx).2 next η hs

/-- **Equation (9.73)** of [elman2014finite]. Residual-power forcing gives the
local order estimate $\min(2,1+\alpha)$. The exact Newton term can be quadratic
when $\alpha>1$. -/
theorem inexactNewton_residual_forcing_rate [CompleteSpace X]
    {G : X → Y} {DG : X → X →L[ℝ] Y} {xstar : X}
    (hstar : G xstar = 0) (e : X ≃L[ℝ] Y) (he : (e : X →L[ℝ] Y) = DG xstar)
    {r L : ℝ} (hr : 0 < r) (hL₀ : 0 ≤ L)
    (hG : ∀ x ∈ Metric.ball xstar r, HasFDerivAt G (DG x) x)
    (hL : ∀ x ∈ Metric.ball xstar r, ∀ y ∈ Metric.ball xstar r, ‖DG x - DG y‖ ≤ L * ‖x - y‖)
    {τ α : ℝ} (hτ : 0 ≤ τ) (hα : 0 < α) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ x ∈ Metric.ball xstar δ, ∀ next,
      IsInexactNewtonStep G DG x next (τ * ‖G x‖ ^ α) →
        ‖next - xstar‖ ≤ M * ‖x - xstar‖ ^ min (2 : ℝ) (1 + α) := by
  obtain ⟨δ, hδ, C, hC, c₁, hc₁, c₂, hc₂, h⟩ :=
    Newton.exists_ball_inexactResidual_bounds hstar e he hr hL₀ hG hL
  refine ⟨min δ 1, lt_min hδ zero_lt_one, c₁ + c₂ * τ * C ^ α, by positivity,
    fun x hx next hstep => ?_⟩
  let d := ‖x - xstar‖
  let q := min (2 : ℝ) (1 + α)
  have hd : 0 ≤ d := norm_nonneg _
  have hq : 0 ≤ q := le_min (by norm_num) (by positivity)
  have hd₁ : d ≤ 1 := by
    have hdist := (Metric.mem_ball.mp hx).le.trans (min_le_right δ 1)
    simpa only [dist_eq_norm, d] using hdist
  have hxδ := Metric.ball_subset_ball (min_le_left δ 1) hx
  have hu : ‖G x‖ ≤ C * d := (h x hxδ).1.2
  have hfirst : d ^ (2 : ℕ) ≤ d ^ q := by
    have heq : d ^ (2 : ℝ) = d ^ (2 : ℕ) := by
      exact_mod_cast Real.rpow_natCast d 2
    rw [← heq]
    exact Real.rpow_le_rpow_of_exponent_ge' hd hd₁ hq (min_le_left _ _)
  have hsecond : (‖G x‖ ^ α) * d ≤ C ^ α * d ^ q := by
    calc
      _ ≤ (C * d) ^ α * d :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hu hα.le) hd
      _ = C ^ α * d ^ (1 + α) := by
        rw [Real.mul_rpow hC.le hd, Real.rpow_add_of_nonneg hd zero_le_one hα.le, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' hd hd₁ hq (min_le_right _ _)) (by positivity)
  calc
    ‖next - xstar‖ ≤ c₁ * d ^ (2 : ℕ) + c₂ * (τ * ‖G x‖ ^ α) * d := (h x hxδ).2 _ _ hstep
    _ = c₁ * d ^ (2 : ℕ) + (c₂ * τ) * (‖G x‖ ^ α * d) := by ring
    _ ≤ c₁ * d ^ q + (c₂ * τ) * (C ^ α * d ^ q) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hfirst hc₁)
        (mul_le_mul_of_nonneg_left hsecond (mul_nonneg hc₂ hτ))
    _ = (c₁ + c₂ * τ * C ^ α) * d ^ q := by ring

/-- **Equation (9.78)** of [elman2014finite]. A contraction estimate for the
exact Picard update persists with an additive error proportional to the
forcing tolerance and the norm of the frozen-system inverse. -/
theorem equation_9_78 (G : X → Y) (P : X → X) (B : X ≃L[ℝ] Y)
    (xstar x next : X) {c K L η : ℝ} (hη : 0 ≤ η)
    (hP : ‖P x - xstar‖ ≤ c * ‖x - xstar‖)
    (hB : ‖(B.symm : Y →L[ℝ] X)‖ ≤ K)
    (hG : ‖G x‖ ≤ L * ‖x - xstar‖)
    (hsharp : ‖B (next - P x)‖ ≤ η * ‖G x‖) :
    ‖next - xstar‖ ≤ (c + K * L * η) * ‖x - xstar‖ := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hB
  have hstep : ‖next - P x‖ ≤ K * (η * (L * ‖x - xstar‖)) := by
    calc
      ‖next - P x‖ = ‖B.symm (B (next - P x))‖ := by rw [B.symm_apply_apply]
      _ ≤ ‖(B.symm : Y →L[ℝ] X)‖ * ‖B (next - P x)‖ :=
        (B.symm : Y →L[ℝ] X).le_opNorm _
      _ ≤ _ := (mul_le_mul_of_nonneg_right hB (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hsharp.trans (mul_le_mul_of_nonneg_left hG hη)) hK)
  calc
    ‖next - xstar‖ = ‖(next - P x) + (P x - xstar)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖next - P x‖ + ‖P x - xstar‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add hstep hP).trans_eq (by ring)


/-- Sufficiently close initial data keep residual-power inexact Newton
iterates in a common neighborhood. They converge with the local order
bound from (9.73). -/
theorem inexactNewton_forcing_converges [CompleteSpace X]
    {G : X → Y} {DG : X → X →L[ℝ] Y} {xstar : X}
    (hstar : G xstar = 0) (e : X ≃L[ℝ] Y) (he : (e : X →L[ℝ] Y) = DG xstar)
    {r L : ℝ} (hr : 0 < r) (hL₀ : 0 ≤ L)
    (hG : ∀ x ∈ Metric.ball xstar r, HasFDerivAt G (DG x) x)
    (hL : ∀ x ∈ Metric.ball xstar r, ∀ y ∈ Metric.ball xstar r, ‖DG x - DG y‖ ≤ L * ‖x - y‖)
    {τ α : ℝ} (hτ : 0 ≤ τ) (hα : 0 < α) :
    ∃ ρ > 0, ∃ M ≥ 0, ∀ x : ℕ → X, x 0 ∈ Metric.ball xstar ρ →
      (∀ k, IsInexactNewtonStep G DG (x k) (x (k + 1)) (τ * ‖G (x k)‖ ^ α)) →
      (∀ k, x k ∈ Metric.ball xstar ρ) ∧
      (∀ k, ‖x (k + 1) - xstar‖ ≤ M * ‖x k - xstar‖ ^ min (2 : ℝ) (1 + α)) ∧
      Filter.Tendsto x Filter.atTop (𝓝 xstar) := by
  obtain ⟨δ, hδ, M, hM, hrate⟩ := inexactNewton_residual_forcing_rate hstar e he hr hL₀ hG hL hτ hα
  let q := min (2 : ℝ) (1 + α)
  have hq : 0 < q - 1 := by
    dsimp [q]
    rw [sub_pos, lt_min_iff]
    constructor <;> linarith
  let s := 1 / (2 * (M + 1))
  have hs : 0 < s := by dsimp [s]; positivity
  let ρ := min δ (s ^ (q - 1)⁻¹)
  have hρ : 0 < ρ := lt_min hδ (Real.rpow_pos_of_pos hs _)
  refine ⟨ρ, hρ, M, hM, fun x hx₀ hstep => ?_⟩
  have hlocal {k : ℕ} (hx : x k ∈ Metric.ball xstar ρ) :
      ‖x (k + 1) - xstar‖ ≤ M * ‖x k - xstar‖ ^ q :=
    hrate _ (Metric.ball_subset_ball (min_le_left _ _) hx) _ (hstep k)
  have hhalf {k : ℕ} (hx : x k ∈ Metric.ball xstar ρ) :
      ‖x (k + 1) - xstar‖ ≤ (1 / 2) * ‖x k - xstar‖ := by
    let d := ‖x k - xstar‖
    have hd : 0 ≤ d := norm_nonneg _
    have hdr : d ≤ s ^ (q - 1)⁻¹ := by
      simpa only [d, dist_eq_norm] using (Metric.mem_ball.mp hx).le.trans (min_le_right _ _)
    have hdq : d ^ (q - 1) ≤ s := by
      refine (Real.rpow_le_rpow hd hdr hq.le).trans_eq ?_
      rw [← Real.rpow_mul hs.le, inv_mul_cancel₀ hq.ne', Real.rpow_one]
    have hMs : M * s ≤ 1 / 2 := by
      dsimp [s]
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    calc
      ‖x (k + 1) - xstar‖ ≤ M * d ^ q := hlocal hx
      _ = (M * d ^ (q - 1)) * d := by
        conv_lhs => rw [show q = (q - 1) + 1 by ring]
        rw [Real.rpow_add_of_nonneg hd hq.le zero_le_one, Real.rpow_one, mul_assoc]
      _ ≤ (M * s) * d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdq hM) hd
      _ ≤ (1 / 2) * d := mul_le_mul_of_nonneg_right hMs hd
  have hin (k : ℕ) : x k ∈ Metric.ball xstar ρ := by
    induction k with
    | zero => exact hx₀
    | succ k hk =>
      have h := hhalf hk
      have hk' := Metric.mem_ball.mp hk
      rw [dist_eq_norm] at hk'
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [norm_nonneg (x k - xstar)]
  refine ⟨hin, fun k => hlocal (hin k), ?_⟩
  have hgeometric (k : ℕ) : ‖x k - xstar‖ ≤ (1 / 2 : ℝ) ^ k * ‖x 0 - xstar‖ := by
    induction k with
    | zero => simp
    | succ k hk =>
      have h := (hhalf (hin k)).trans (mul_le_mul_of_nonneg_left hk (by norm_num))
      simpa only [pow_succ', mul_assoc] using h
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => norm_nonneg _) hgeometric ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).mul_const ‖x 0 - xstar‖

/-- The residual-proportional forcing parameter in (9.77) uses $10^{-2}$
times the current nonlinear residual norm. -/
noncomputable def navierStokesInexactNewtonForcing (residual : Y) : ℝ :=
  (1 / 100 : ℝ) * ‖residual‖

end InexactNewton

end ElmanSilvesterWathen.Chapter09
