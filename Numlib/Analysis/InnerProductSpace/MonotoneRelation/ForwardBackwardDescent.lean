/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.ForwardBackwardModified

/-!
# Descent after the modified forward–backward line search
-/

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SetRel E E} {B : E → E} {D X : Set E} {x a : E} {c γ : ℝ}

/-- An accepted modified step decreases squared distance by the predictor
displacement term and the monotonicity pairing of the sum. -/
theorem modifiedForwardBackward_decrease_of_accepts
    (hA : IsMaximalMonotoneRel (innerₗ E) A)
    (hB : IsMonotoneOperatorOn B D) (hAD : Prod.fst '' (A : Set (E × E)) ⊆ D)
    (hcl : IsClosed X) (hX : Convex ℝ X) (hc : 0 < c) (hγ : 0 ≤ γ)
    (haX : a ∈ X) (ha : (a, 0) ∈ addOperatorRel A B)
    (haccept : let p := hA.resolvent hc (x - c • B x)
      c * ‖B p - B x‖ ≤ γ * ‖p - x‖) :
    let p := hA.resolvent hc (x - c • B x)
    let z := bestApprox X (p - c • (B p - B x))
    ∃ η ≥ (0 : ℝ),
      ‖z - a‖ ^ 2 ≤ ‖x - a‖ ^ 2 - (1 - γ ^ 2) * ‖p - x‖ ^ 2 - 2 * c * η ∧
      (∀ μ > 0, IsStronglyMonotoneRelWith (addOperatorRel A B) μ →
        μ * ‖p - a‖ ^ 2 ≤ η) := by
  let p := hA.resolvent hc (x - c • B x)
  obtain ⟨η, hη, hproj, hsplit, hstrong⟩ :=
    modifiedForwardBackward_decrease hA hB hAD hcl hX hc haX ha
  have hs := (sq_le_sq₀ (mul_nonneg hc.le (norm_nonneg (B p - B x)))
    (mul_nonneg hγ (norm_nonneg (p - x)))).mpr haccept
  rw [mul_pow, mul_pow] at hs
  refine ⟨η, hη, hproj.trans ?_, hstrong⟩
  change ‖p - c • (B p - B x) - a‖ ^ 2 ≤
    ‖x - a‖ ^ 2 - (1 - γ ^ 2) * ‖p - x‖ ^ 2 - 2 * c * η
  have he : ‖p - c • (B p - B x) - a‖ ^ 2 =
      ‖x - a‖ ^ 2 + c ^ 2 * ‖B p - B x‖ ^ 2 - ‖p - x‖ ^ 2 - 2 * c * η := hsplit
  rw [he]
  nlinarith only [hs]

/-- Strong monotonicity of the sum gives a contraction. The factor one half
in the decrease coefficient accounts for the two displacements. -/
theorem modifiedForwardBackward_contraction_of_accepts
    (hA : IsMaximalMonotoneRel (innerₗ E) A)
    (hB : IsMonotoneOperatorOn B D) (hAD : Prod.fst '' (A : Set (E × E)) ⊆ D)
    (hcl : IsClosed X) (hX : Convex ℝ X) (hc : 0 < c) (hγ : γ ∈ Ico (0 : ℝ) 1)
    (haX : a ∈ X) (ha : (a, 0) ∈ addOperatorRel A B)
    (haccept : let p := hA.resolvent hc (x - c • B x)
      c * ‖B p - B x‖ ≤ γ * ‖p - x‖)
    {μ : ℝ} (hμ : 0 < μ) (hstrong : IsStronglyMonotoneRelWith (addOperatorRel A B) μ) :
    let p := hA.resolvent hc (x - c • B x)
    let z := bestApprox X (p - c • (B p - B x))
    ‖z - a‖ ^ 2 ≤ (1 - min (1 - γ ^ 2) (2 * c * μ) / 2) * ‖x - a‖ ^ 2 := by
  let p := hA.resolvent hc (x - c • B x)
  let z := bestApprox X (p - c • (B p - B x))
  let α := min (1 - γ ^ 2) (2 * c * μ)
  have hγ' : 0 < 1 - γ ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hγ.2) (by linarith only [hγ.1] : 0 < 1 + γ)]
  have hα : 0 < α := lt_min hγ' (mul_pos (mul_pos zero_lt_two hc) hμ)
  obtain ⟨η, -, hdesc, hη⟩ :=
    modifiedForwardBackward_decrease_of_accepts hA hB hAD hcl hX hc hγ.1 haX ha haccept
  change ‖z - a‖ ^ 2 ≤ ‖x - a‖ ^ 2 - (1 - γ ^ 2) * ‖p - x‖ ^ 2 - 2 * c * η at hdesc
  have hη' := mul_le_mul_of_nonneg_left (hη μ hμ hstrong)
    (mul_nonneg zero_le_two hc.le)
  have h₁ : α * ‖p - x‖ ^ 2 ≤ (1 - γ ^ 2) * ‖p - x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h₂ : α * ‖p - a‖ ^ 2 ≤ (2 * c * μ) * ‖p - a‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have ht := norm_sub_le_norm_sub_add_norm_sub x p a
  rw [norm_sub_rev x p] at ht
  have hsq := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ht
  have htri : ‖x - a‖ ^ 2 ≤ 2 * (‖p - x‖ ^ 2 + ‖p - a‖ ^ 2) := by
    nlinarith only [hsq, sq_nonneg (‖p - x‖ - ‖p - a‖)]
  change ‖z - a‖ ^ 2 ≤ (1 - α / 2) * ‖x - a‖ ^ 2
  nlinarith only [hdesc, hη', h₁, h₂, mul_le_mul_of_nonneg_left htri (half_pos hα).le]

end ConvexAnalysis
