/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Subdifferential.Defs
import NumlibSurface.Texts.Ye.Chapter08.Section02.CuttingPlaneAlgorithm

/-!
# Ye, Section 8.2: Separating cuts from subgradients of convex inequalities

Section 8.2 of [ye1997interior] constructs a separating inequality from a
subgradient of an active or violated constraint. A strictly feasible point
for the selected constraint guarantees that the subgradient is nonzero.
-/

open Matrix Set
open scoped Matrix InnerProductSpace

namespace Ye

variable {m : Type*} [Fintype m]

/-- A subgradient at a point with nonnegative constraint value separates
that point from the nonpositive sublevel set. -/
theorem subgradient_inner_le_zero_of_sublevel {f : EuclideanSpace ℝ m → ℝ}
    {q y g : EuclideanSpace ℝ m}
    (hg : g ∈ ConvexAnalysis.subdifferential (innerₗ (EuclideanSpace ℝ m))
      (fun z ↦ (f z : EReal)) q)
    (hq : 0 ≤ f q) (hy : f y ≤ 0) :
    ⟪y - q, g⟫_ℝ ≤ 0 := by
  have hs := (ConvexAnalysis.mem_subdifferential.mp hg) y
  change (f q : EReal) + (⟪y - q, g⟫_ℝ : EReal) ≤ (f y : EReal) at hs
  have h : f q + ⟪y - q, g⟫_ℝ ≤ f y := by exact_mod_cast hs
  linarith only [h, hq, hy]

/-- A strictly feasible point rules out a zero subgradient for an active or
violated constraint, allowing normalization of the cut direction. -/
theorem subgradient_ne_zero_of_strict_sublevel {f : EuclideanSpace ℝ m → ℝ}
    {q y g : EuclideanSpace ℝ m}
    (hg : g ∈ ConvexAnalysis.subdifferential (innerₗ (EuclideanSpace ℝ m))
      (fun z ↦ (f z : EReal)) q)
    (hq : 0 ≤ f q) (hy : f y < 0) :
    g ≠ 0 := by
  rintro rfl
  have hs := (ConvexAnalysis.mem_subdifferential.mp hg) y
  change (f q : EReal) + (⟪y - q, (0 : EuclideanSpace ℝ m)⟫_ℝ : EReal) ≤
    (f y : EReal) at hs
  simp only [inner_zero_right, EReal.coe_zero, add_zero] at hs
  have h : f q ≤ f y := by exact_mod_cast hs
  linarith only [h, hq, hy]

/-- **Section 8.2** of [ye1997interior]. The normalized subgradient of a single
active or violated constraint is a valid separation-oracle reply for the
common feasible set, provided that the query is outside the target interior. -/
theorem isSeparatingUnitCut_of_subgradient {ι : Type*}
    (f : ι → EuclideanSpace ℝ m → ℝ) (i : ι) {q g : EuclideanSpace ℝ m}
    (hg : g ∈ ConvexAnalysis.subdifferential (innerₗ (EuclideanSpace ℝ m))
      (fun z ↦ (f i z : EReal)) q)
    (hg₀ : g ≠ 0) (hq : 0 ≤ f i q)
    (hno : q.ofLp ∉ interior {y : m → ℝ | ∀ j, f j (WithLp.toLp 2 y) ≤ 0}) :
    IsSeparatingUnitCut {y : m → ℝ | ∀ j, f j (WithLp.toLp 2 y) ≤ 0}
      q.ofLp (‖g‖⁻¹ • g.ofLp) := by
  have hnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg₀
  refine ⟨hno, ?_, ?_⟩
  · change ‖(WithLp.toLp 2 (‖g‖⁻¹ • g.ofLp) : EuclideanSpace ℝ m)‖ = 1
    rw [WithLp.toLp_smul, WithLp.toLp_ofLp, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
  · intro y hy
    have hyi : f i (WithLp.toLp 2 y) ≤ 0 := hy i
    have h := subgradient_inner_le_zero_of_sublevel hg hq hyi
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_sub, WithLp.ofLp_toLp,
      dotProduct_sub, sub_nonpos] at h
    rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hnorm.le)

end Ye
