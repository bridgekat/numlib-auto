/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Subproblem.Model
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Ye, Section 9.4.3: Model errors for shifted ball solves

The error in the reduced quadratic model follows from the shifted
stationarity equations and from the norms of the reference and trial steps.
-/

open Subproblem Set
open scoped RealInnerProductSpace

namespace Ye

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem quadModel_sub_of_shifted (g : E) (H : E →L[ℝ] E)
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (v w e : E) (μ μstar : ℝ)
    (hv : (H + μ • (1 : E →L[ℝ] E)) v = -g + e)
    (hw : (H + μstar • (1 : E →L[ℝ] E)) w = -g) :
    quadModel g H v - quadModel g H w =
      -(μ - μstar) / 2 * ⟪v, v - w⟫ + μstar / 2 * (‖w‖ ^ 2 - ‖v‖ ^ 2) +
      (1 / 2) * ⟪e, v - w⟫ := by
  have hv' : H v + g = e - μ • v := by
    change H v + μ • v = -g + e at hv
    rw [show H v + g = (H v + μ • v) + g - μ • v by abel, hv]
    abel
  have hw' : H w + g = -μstar • w := by
    have hh := add_apply_eq_of_shifted (H := H) hw
    simpa only [add_comm, neg_smul] using hh
  have htrapezoid : quadModel g H v - quadModel g H w =
      (⟪H v + g, v - w⟫ + ⟪H w + g, v - w⟫) / 2 := by
    simp only [quadModel_def, inner_add_left, inner_sub_right]
    rw [real_inner_comm (H v) v, real_inner_comm (H w) w,
      inner_apply_comm_of_isSymmetric hH w v, real_inner_comm w (H v)]
    ring
  rw [htrapezoid, hv', hw']
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
    neg_mul]
  rw [real_inner_comm w v]
  ring

private theorem quadModel_error_le (g : E) (H : E →L[ℝ] E)
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {v w e : E} {μ μstar α η : ℝ}
    (hμ : 0 ≤ μ - μstar) (hη : μ - μstar ≤ η) (hα : 0 ≤ α)
    (hv : ‖v‖ ≤ α) (hw : ‖w‖ = α)
    (hsv : (H + μ • (1 : E →L[ℝ] E)) v = -g + e)
    (hsw : (H + μstar • (1 : E →L[ℝ] E)) w = -g) :
    quadModel g H v - quadModel g H w ≤
      η * α ^ 2 + μstar / 2 * (α ^ 2 - ‖v‖ ^ 2) + ‖e‖ * α := by
  have hdist : ‖v - w‖ ≤ 2 * α := by
    have h := norm_sub_le v w
    linarith only [h, hv, hw]
  have hterm : -⟪v, v - w⟫ ≤ 2 * α ^ 2 := by
    calc
      _ ≤ |⟪v, v - w⟫| := neg_le_abs _
      _ ≤ ‖v‖ * ‖v - w‖ := abs_real_inner_le_norm _ _
      _ ≤ α * (2 * α) := mul_le_mul hv hdist (norm_nonneg _) hα
      _ = _ := by ring
  have herr : ⟪e, v - w⟫ ≤ ‖e‖ * (2 * α) :=
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
  have hterm' := mul_le_mul_of_nonneg_left hterm (show 0 ≤ (μ - μstar) / 2 by positivity)
  have hmu := mul_le_mul_of_nonneg_right hη (sq_nonneg α)
  rw [quadModel_sub_of_shifted g H hH v w e μ μstar hsv hsw, hw]
  nlinarith only [hterm', herr, hmu]

/-- **§9.4.3**, case (B.1), of [ye1997interior]. If the exact shift lies
at least five tolerances above the semidefinite threshold, the right
shift retains at least five sixths of the active radius and has the
stated model error. The hypothesis on shifted curvature is the
corresponding coercivity bound. -/
theorem indefiniteQpShiftedSolve_modelError
    (g : E) (H : E →L[ℝ] E) (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {v w : E} {μ μstar α η : ℝ} (hμstar : 0 ≤ μstar)
    (hμ : 0 ≤ μ - μstar) (hη : μ - μstar ≤ η) (hηpos : 0 < η) (hα : 0 ≤ α)
    (hv : ‖v‖ ≤ α) (hw : ‖w‖ = α)
    (hsv : (H + μ • (1 : E →L[ℝ] E)) v = -g)
    (hsw : (H + μstar • (1 : E →L[ℝ] E)) w = -g)
    (hcoer : ∀ u, (μ - μstar + 5 * η) * ‖u‖ ^ 2 ≤
      ⟪u, (H + μ • (1 : E →L[ℝ] E)) u⟫) :
    (5 / 6) * α ≤ ‖v‖ ∧
      quadModel g H v - quadModel g H w ≤ η * α ^ 2 + 11 * α ^ 2 * μstar / 72 := by
  let T := H + μ • (1 : E →L[ℝ] E)
  let δ := μ - μstar
  let u := v - w
  have hTw : T w = -g + δ • w := by
    change H w + μstar • w = -g at hsw
    change H w + μ • w = _
    rw [← hsw, sub_smul]
    abel
  have hTu : T u = -δ • w := by
    rw [show u = v - w from rfl, map_sub, show T v = -g from hsv, hTw, neg_smul]
    abel
  have hco := hcoer u
  change (δ + 5 * η) * ‖u‖ ^ 2 ≤ ⟪u, T u⟫ at hco
  rw [hTu] at hco
  have hinner : ⟪u, -δ • w⟫ ≤ ‖u‖ * (δ * α) := by
    have h := (le_abs_self _).trans (abs_real_inner_le_norm u (-δ • w))
    rwa [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hμ, hw] at h
  have hunorm : ‖u‖ ≤ α / 6 := by
    by_cases hu : u = 0
    · rw [hu, norm_zero]
      positivity
    · have hp : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hc : (δ + 5 * η) * ‖u‖ ≤ δ * α := by
        apply le_of_mul_le_mul_left _ hp
        nlinarith only [hco, hinner]
      have hbound : δ * α ≤ (δ + 5 * η) * (α / 6) := by
        nlinarith only [mul_nonneg hα (sub_nonneg.mpr hη)]
      exact le_of_mul_le_mul_left (hc.trans hbound)
        (show 0 < δ + 5 * η by exact add_pos_of_nonneg_of_pos hμ (by positivity))
  have hvlow : (5 / 6) * α ≤ ‖v‖ := by
    have h := norm_sub_norm_le w v
    rw [norm_sub_rev, hw] at h
    change α - ‖v‖ ≤ ‖u‖ at h
    linarith only [h, hunorm]
  have hsq : α ^ 2 - ‖v‖ ^ 2 ≤ (11 / 36) * α ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hvlow)
      (add_nonneg (norm_nonneg v) (show 0 ≤ (5 / 6) * α by positivity))
    nlinarith only [h]
  have h := quadModel_error_le g H hH hμ hη hα hv hw
    (show T v = -g + (0 : E) by rw [add_zero]; exact hsv) hsw
  rw [norm_zero, zero_mul, add_zero] at h
  have hs := mul_le_mul_of_nonneg_left hsq (show 0 ≤ μstar / 2 by positivity)
  exact ⟨hvlow, by nlinarith only [h, hs]⟩

private theorem exists_norm_add_smul_eq {v y : E} (hy : y ≠ 0) {α : ℝ} (hv : ‖v‖ ≤ α) :
    ∃ δ : ℝ, ‖v + δ • y‖ = α := by
  let t := (2 * α + 1) / ‖y‖
  have hα : 0 ≤ α := (norm_nonneg _).trans hv
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have ht : 0 ≤ t := by positivity
  have hlarge : α ≤ ‖v + t • y‖ := by
    have hh := norm_sub_le (v + t • y) v
    rw [show v + t • y - v = t • y by abel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht, div_mul_cancel₀ _ hyn.ne'] at hh
    linarith only [hh, hv]
  have hcont : Continuous (fun u : ℝ ↦ ‖v + u • y‖) := by fun_prop
  have hh : α ∈ Icc (‖v + (0 : ℝ) • y‖) (‖v + t • y‖) := ⟨by simpa using hv, hlarge⟩
  obtain ⟨δ, _, hδ⟩ := intermediate_value_Icc ht hcont.continuousOn hh
  exact ⟨δ, hδ⟩

/-- **§9.4.3**, case (B.2), of [ye1997interior]. Some orthonormal
coordinate of a unit vector has absolute value at least the reciprocal
square root of the dimension. -/
theorem indefiniteQp_exists_basisComponent {r : Type*} [Fintype r] [Nonempty r]
    (B : OrthonormalBasis r ℝ E) {q : E} (hq : ‖q‖ = 1) :
    ∃ i, 1 / Real.sqrt (Fintype.card r : ℝ) ≤ |⟪q, B i⟫| := by
  let N : ℝ := Fintype.card r
  have hN : 0 < N := by positivity
  have hS : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  by_contra! hh
  have hs (i : r) : ⟪q, B i⟫ ^ 2 < (1 / Real.sqrt N) ^ 2 := by
    rw [← sq_abs]
    exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mpr (hh i)
  have h := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ hs i)
  rw [B.sum_sq_inner_left, hq, one_pow] at h
  have he : (∑ _ : r, (1 / Real.sqrt N) ^ 2) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change N * (1 / Real.sqrt N) ^ 2 = 1
    rw [div_pow, Real.sq_sqrt hN.le, one_pow, mul_one_div_cancel hN.ne']
  rw [he] at h
  exact (lt_irrefl _) h

/-- **§9.4.3**, case (B.2), of [ye1997interior]. The shifted solve
in a unit direction with a sufficiently large eigenvector component
has the norm required for a boundary correction. -/
theorem indefiniteQpShiftedSolve_norm_lower
    (H : E →L[ℝ] E) (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {y q e : E} {μ pole S : ℝ} (hδ : 0 ≤ μ - pole) (hS : 0 < S)
    (hq : ‖q‖ = 1) (heig : H q = -pole • q)
    (hsy : (H + μ • (1 : E →L[ℝ] E)) y = e)
    (hcomp : 1 / S ≤ |⟪q, e⟫|) : 1 ≤ S * (μ - pole) * ‖y‖ := by
  have hsum : ⟪q, e⟫ = (μ - pole) * ⟪q, y⟫ := by
    rw [← hsy]
    change ⟪q, H y + μ • y⟫ = _
    rw [inner_add_right, real_inner_smul_right,
      ← inner_apply_comm_of_isSymmetric hH q y, heig, real_inner_smul_left]
    ring
  have hs := abs_real_inner_le_norm q y
  rw [hq, one_mul] at hs
  rw [hsum, abs_mul, abs_of_nonneg hδ] at hcomp
  have hh := hcomp.trans (mul_le_mul_of_nonneg_left hs hδ)
  have hmul := mul_le_mul_of_nonneg_left hh hS.le
  rw [mul_one_div_cancel hS.ne'] at hmul
  linarith only [hmul]

/-- **§9.4.3**, case (B.2), of [ye1997interior]. A unit
right-hand side whose shifted solution has the required norm gives a
boundary correction with the stated model error. -/
theorem indefiniteQpCorrectedShiftedSolve_modelError_of_norm
    (g : E) (H : E →L[ℝ] E) (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {v w y e : E} {μ μstar pole α η S : ℝ}
    (hμ : 0 ≤ μ - μstar) (hη : μ - μstar ≤ η) (hα : 0 ≤ α)
    (hv : ‖v‖ ≤ α) (hw : ‖w‖ = α)
    (hsv : (H + μ • (1 : E →L[ℝ] E)) v = -g)
    (hsw : (H + μstar • (1 : E →L[ℝ] E)) w = -g)
    (hsy : (H + μ • (1 : E →L[ℝ] E)) y = e)
    (hδ : 0 ≤ μ - pole) (hδ' : μ - pole ≤ 6 * η) (hS : 0 < S)
    (he : ‖e‖ = 1) (hybound : 1 ≤ S * (μ - pole) * ‖y‖) :
    ∃ τ : ℝ, ‖v + τ • y‖ = α ∧ |τ| ≤ 12 * η * α * S ∧
      quadModel g H (v + τ • y) - quadModel g H w ≤
        η * α ^ 2 + 12 * η * α ^ 2 * S := by
  let T := H + μ • (1 : E →L[ℝ] E)
  have hy : y ≠ 0 := by
    intro hh
    have hh' : e = 0 := by rw [← hsy, hh, map_zero]
    rw [hh', norm_zero] at he
    norm_num at he
  obtain ⟨τ, hτ⟩ := exists_norm_add_smul_eq hy hv
  have hτnorm : |τ| * ‖y‖ ≤ 2 * α := by
    have hn := norm_sub_le (v + τ • y) v
    rw [show v + τ • y - v = τ • y by abel, norm_smul, Real.norm_eq_abs, hτ] at hn
    linarith only [hn, hv]
  have hτbound : |τ| ≤ 12 * η * α * S := by
    have h₁ := mul_le_mul_of_nonneg_left hybound (abs_nonneg τ)
    have h₂ := mul_le_mul_of_nonneg_left hτnorm (mul_nonneg hS.le hδ)
    have h₃ := mul_le_mul_of_nonneg_left hδ' (mul_nonneg hS.le (show 0 ≤ 2 * α by positivity))
    nlinarith only [h₁, h₂, h₃]
  have hstat : T (v + τ • y) = -g + τ • e := by
    rw [map_add, map_smul, show T v = -g from hsv, show T y = e from hsy]
  have hh := quadModel_error_le g H hH hμ hη hα hτ.le hw hstat hsw
  rw [hτ, sub_self, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, he, mul_one] at hh
  have hfinal := mul_le_mul_of_nonneg_right hτbound hα
  exact ⟨τ, hτ, hτbound, by nlinarith only [hh, hfinal]⟩

/-- **§9.4.3**, case (B.2), of [ye1997interior]. Near the least
eigenvalue, the shifted solve in a unit direction with a sufficiently
large eigenvector component gives a boundary correction with the
stated model error. Here `S` is the square root of the reduced dimension. -/
theorem indefiniteQpCorrectedShiftedSolve_modelError
    (g : E) (H : E →L[ℝ] E) (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {v w y q e : E} {μ μstar pole α η S : ℝ}
    (hμ : 0 ≤ μ - μstar) (hη : μ - μstar ≤ η) (hα : 0 ≤ α)
    (hv : ‖v‖ ≤ α) (hw : ‖w‖ = α)
    (hsv : (H + μ • (1 : E →L[ℝ] E)) v = -g)
    (hsw : (H + μstar • (1 : E →L[ℝ] E)) w = -g)
    (hsy : (H + μ • (1 : E →L[ℝ] E)) y = e)
    (hδ : 0 ≤ μ - pole) (hδ' : μ - pole ≤ 6 * η) (hS : 0 < S)
    (hq : ‖q‖ = 1) (he : ‖e‖ = 1) (heig : H q = -pole • q)
    (hcomp : 1 / S ≤ |⟪q, e⟫|) :
    ∃ τ : ℝ, ‖v + τ • y‖ = α ∧ |τ| ≤ 12 * η * α * S ∧
      quadModel g H (v + τ • y) - quadModel g H w ≤
        η * α ^ 2 + 12 * η * α ^ 2 * S := by
  exact indefiniteQpCorrectedShiftedSolve_modelError_of_norm g H hH hμ hη hα hv hw hsv hsw hsy
    hδ hδ' hS he (indefiniteQpShiftedSolve_norm_lower H hH hδ hS hq heig hsy hcomp)

end Ye
