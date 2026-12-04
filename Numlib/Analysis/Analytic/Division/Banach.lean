/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Perturbative division with a split quotient projection
-/

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A strict contraction added to the identity gives a uniquely solvable equation
on a Banach space. -/
theorem existsUnique_add_apply_eq_of_norm_lt_one [CompleteSpace E]
    (T : E →L[𝕜] E) (hT : ‖T‖ < 1) (y : E) :
    ∃! x : E, x + T x = y := by
  let u : (E →L[𝕜] E)ˣ := Units.oneSub (-T) (by simpa using hT)
  have hu : (u : E →L[𝕜] E) = 1 + T := by
    change 1 - (-T) = 1 + T
    simp
  have hleft (x : E) : (↑u⁻¹ : E →L[𝕜] E) ((u : E →L[𝕜] E) x) = x :=
    congrArg (fun L : E →L[𝕜] E ↦ L x) u.inv_mul
  have hright (x : E) : (u : E →L[𝕜] E) ((↑u⁻¹ : E →L[𝕜] E) x) = x :=
    congrArg (fun L : E →L[𝕜] E ↦ L x) u.mul_inv
  refine ⟨(↑u⁻¹ : E →L[𝕜] E) y, ?_, ?_⟩
  · simpa only [hu, add_apply, one_def, id_apply] using hright y
  · intro x hx
    apply Eq.trans (hleft x).symm
    rw [hu, add_apply, one_def, id_apply, hx]

/-- The inverse of the identity plus a strict contraction has the usual reciprocal
norm estimate. -/
theorem norm_le_div_one_sub_of_add_apply_eq (T : E →L[𝕜] E)
    (hT : ‖T‖ < 1) {x y : E} (hxy : x + T x = y) :
    ‖x‖ ≤ ‖y‖ / (1 - ‖T‖) := by
  have hx : x = y - T x := eq_sub_of_add_eq hxy
  have hle : ‖x‖ ≤ ‖y‖ + ‖T‖ * ‖x‖ :=
    calc
      ‖x‖ = ‖y - T x‖ := congrArg norm hx
      _ ≤ ‖y‖ + ‖T x‖ := norm_sub_le _ _
      _ ≤ ‖y‖ + ‖T‖ * ‖x‖ := add_le_add_right (T.le_opNorm x) _
  apply (le_div_iff₀ (sub_pos.mpr hT)).2
  linarith

/-- A bounded right inverse remains a valid quotient model under a perturbation whose
composition with the projection has norm less than one. The remainder belongs to the
kernel of the original quotient projection. -/
theorem existsUnique_quotient_remainder_of_norm_comp_lt_one [CompleteSpace F]
    (P : E →L[𝕜] F) (S B : F →L[𝕜] E) (hPS : P.comp S = ContinuousLinearMap.id 𝕜 F)
    (hPB : ‖P.comp B‖ < 1) (f : E) :
    ∃! qr : F × E, f = S qr.1 + B qr.1 + qr.2 ∧ P qr.2 = 0 := by
  have hS (q : F) : P (S q) = q :=
    congrArg (fun L : F →L[𝕜] F ↦ L q) hPS
  obtain ⟨q, hq, hqu⟩ := (P.comp B).existsUnique_add_apply_eq_of_norm_lt_one hPB (P f)
  let r := f - (S q + B q)
  refine ⟨(q, r), ⟨(add_sub_cancel _ _).symm, ?_⟩, ?_⟩
  · change P (f - (S q + B q)) = 0
    rw [map_sub, map_add, hS, ← comp_apply, hq, sub_self]
  · rintro ⟨q', r'⟩ ⟨he, hr⟩
    change f = S q' + B q' + r' at he
    change P r' = 0 at hr
    have h' := congrArg P he
    rw [map_add, map_add, hS, hr, add_zero] at h'
    have heq : q' = q := hqu _ h'.symm
    subst q'
    exact Prod.ext rfl (eq_sub_of_add_eq' he.symm)

end ContinuousLinearMap
