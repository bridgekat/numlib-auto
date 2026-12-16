/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.ForwardBackward
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.Strong
import Numlib.Analysis.InnerProductSpace.Projection.Convex

/-!
# One-step estimates for modified forward–backward splitting
-/

open Metric Set
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : SetRel E E} {B : E → E}

/-- The projected forward correction satisfies the modified forward–backward
squared-distance identity. The last term pairs the step with a graph value
of the sum and is nonnegative by monotonicity. -/
theorem modifiedForwardBackward_decrease [FiniteDimensional ℝ E]
    {D X : Set E} {c : ℝ} {x a : E} (hA : IsMaximalMonotoneRel (innerₗ E) A)
    (hB : IsMonotoneOperatorOn B D) (hAD : Prod.fst '' (A : Set (E × E)) ⊆ D)
    (hcl : IsClosed X) (hX : Convex ℝ X) (hc : 0 < c)
    (haX : a ∈ X) (ha : (a, 0) ∈ addOperatorRel A B) :
    let p := hA.resolvent hc (x - c • B x)
    let z := p - c • (B p - B x)
    ∃ η ≥ (0 : ℝ),
      ‖bestApprox X z - a‖ ^ 2 ≤ ‖z - a‖ ^ 2 ∧
      ‖z - a‖ ^ 2 = ‖x - a‖ ^ 2 + c ^ 2 * ‖B p - B x‖ ^ 2 -
        ‖p - x‖ ^ 2 - 2 * c * η ∧
      (∀ μ > 0, IsStronglyMonotoneRelWith (addOperatorRel A B) μ →
        μ * ‖p - a‖ ^ 2 ≤ η) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  dsimp only
  let p := hA.resolvent hc (x - c • B x)
  let z := p - c • (B p - B x)
  have hpr : (x - c • B x, p) ∈ resolventRel A c :=
    (hA.mem_resolventRel_iff hc _ _).mpr rfl
  obtain ⟨v, hv, hes⟩ := hpr
  change (p, v) ∈ A at hv
  change x - c • B x = p + c • v at hes
  have haA := mem_addOperatorRel_zero_iff.mp ha
  have hpD : p ∈ D := hAD ⟨(p, v), hv, rfl⟩
  have haD : a ∈ D := hAD ⟨(a, -B a), haA, rfl⟩
  let η := ⟪p - a, v + B p⟫_ℝ
  have hη : 0 ≤ η := by
    have ha' := hA.1 (p, v) hv (a, -B a) haA
    change 0 ≤ ⟪p - a, v - -B a⟫_ℝ at ha'
    have hb := isMonotoneOperatorOn_iff.mp hB hpD haD
    rw [real_inner_comm (p - a) (B p - B a), inner_sub_right] at hb
    rw [sub_neg_eq_add, inner_add_right] at ha'
    dsimp only [η]
    rw [inner_add_right]
    linarith only [ha', hb]
  refine ⟨η, hη, ?_, ?_, ?_⟩
  · have hl := (lipschitzWith_bestApprox ⟨a, haX⟩ hcl hX).dist_le_mul z a
    rw [NNReal.coe_one, one_mul, bestApprox_eq_self_of_mem hX haX,
      dist_eq_norm, dist_eq_norm] at hl
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hl
  · have hp : x - p = c • (v + B x) := by
      calc
        _ = (x - c • B x) - p + c • B x := by abel
        _ = _ := by rw [hes, add_sub_cancel_left, smul_add]
    have hpair : ⟪x - p, p - a⟫_ℝ =
        c * (⟪p - a, v⟫_ℝ + ⟪p - a, B x⟫_ℝ) := by
      rw [hp, real_inner_smul_left, real_inner_comm (p - a) (v + B x), inner_add_right]
    have h1 := norm_add_sq_real (x - p) (p - a)
    rw [show x - p + (p - a) = x - a by abel, hpair] at h1
    have h2 : ‖z - a‖ ^ 2 = ‖p - a‖ ^ 2 -
        2 * (c * (⟪p - a, B p⟫_ℝ - ⟪p - a, B x⟫_ℝ)) + c ^ 2 * ‖B p - B x‖ ^ 2 := by
      rw [show z - a = (p - a) - c • (B p - B x) by dsimp only [z]; abel,
        norm_sub_sq_real, real_inner_smul_right, inner_sub_right, norm_smul,
        Real.norm_of_nonneg hc.le, mul_pow]
    change ‖z - a‖ ^ 2 = ‖x - a‖ ^ 2 + c ^ 2 * ‖B p - B x‖ ^ 2 - ‖p - x‖ ^ 2 - 2 * c * η
    rw [norm_sub_rev p x]
    dsimp only [η]
    rw [inner_add_right]
    linarith only [h1, h2]
  · intro μ _ hs
    have hsum : (p, v + B p) ∈ addOperatorRel A B := by
      simpa only [addOperatorRel, mem_ofPred_eq, Prod.fst, Prod.snd, add_sub_cancel_right] using hv
    simpa only [Prod.fst, Prod.snd, sub_zero] using hs (p, v + B p) hsum (a, 0) ha

/-- The forward–backward residual at a point is at most the step size times
the norm of any sum graph value at that point. -/
theorem norm_forwardBackward_step_le_of_mem [FiniteDimensional ℝ E]
    {c : ℝ} {x v : E} (hA : IsMaximalMonotoneRel (innerₗ E) A) (hc : 0 < c)
    (hmem : (x, v) ∈ addOperatorRel A B) :
    c⁻¹ * ‖hA.resolvent hc (x - c • B x) - x‖ ≤ ‖v‖ := by
  let y := x - c • B x
  let p := hA.resolvent hc y
  have hp : (y, p) ∈ resolventRel A c := (hA.mem_resolventRel_iff hc _ _).mpr rfl
  have hother : (y + c • v, x) ∈ resolventRel A c := by
    refine ⟨v - B x, hmem, ?_⟩
    change y + c • v = x + c • (v - B x)
    rw [smul_sub]
    dsimp only [y]
    abel
  have hf := (isMonotoneRel_iff_isFirmlyNonexpansiveRel_resolventRel hc).mp hA.1
  have hn := hf.isNonexpansiveRel _ hp _ hother
  change ‖p - x‖ ≤ ‖y - (y + c • v)‖ at hn
  rw [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, norm_smul,
    Real.norm_of_nonneg hc.le] at hn
  change c⁻¹ * ‖p - x‖ ≤ ‖v‖
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ hc).mpr (by linarith only [hn])

end ConvexAnalysis
