/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Function
import Numlib.Analysis.Variational.Inequality.Complementarity
import Numlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The LTKYF unconstrained merit
-/

open InnerProductSpace Set

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι
local notation "Pair" => ℝ × ℝ

/-- The LTKYF merit penalizes the total primal-dual pairing and each
negative coordinate pair. -/
noncomputable def ltkyfMerit (φ₀ : ℝ → ℝ) (φ : ι → Pair → ℝ) (F : E → E) (x : E) : ℝ :=
  φ₀ (inner ℝ (F x) x) + ∑ i, φ i (-(x i), -(F x i))

/-- The LTKYF merit is nonnegative. -/
theorem ltkyfMerit_nonneg {φ₀ : ℝ → ℝ} {φ : ι → Pair → ℝ}
    (h₀ : IsNonpositivePenalty φ₀) (hφ : ∀ i, IsNonpositivePenalty (φ i)) (F : E → E) (x : E) :
    0 ≤ ltkyfMerit φ₀ φ F x :=
  add_nonneg (h₀.nonneg _) (Finset.sum_nonneg fun i _ ↦ (hφ i).nonneg _)

/-- The vanishing of the LTKYF merit characterizes nonlinear
complementarity solutions. -/
theorem ltkyfMerit_eq_zero_iff {φ₀ : ℝ → ℝ} {φ : ι → Pair → ℝ}
    (h₀ : IsNonpositivePenalty φ₀) (hφ : ∀ i, IsNonpositivePenalty (φ i)) (F : E → E) (x : E) :
    ltkyfMerit φ₀ φ F x = 0 ↔ IsNonlinearSolution F x := by
  rw [ltkyfMerit, add_eq_zero_iff_of_nonneg (h₀.nonneg _)
    (Finset.sum_nonneg fun i _ ↦ (hφ i).nonneg _), h₀.eq_zero_iff_le_zero,
    Fintype.sum_eq_zero_iff_of_nonneg (fun i ↦ (hφ i).nonneg _), isNonlinearSolution_iff]
  simp only [funext_iff, Pi.zero_apply, IsNonpositivePenalty.eq_zero_iff_le_zero (hφ _),
    Prod.le_def, Prod.fst_zero, Prod.snd_zero, neg_nonpos]
  constructor
  · rintro ⟨hInner, hpos⟩
    have hx (i : ι) : 0 ≤ x i := (hpos i).1
    have hFx (i : ι) : 0 ≤ F x i := (hpos i).2
    have hin : 0 ≤ inner ℝ (F x) x := by
      rw [PiLp.inner_apply]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (hFx i)
    have hz := (inner_eq_zero_iff_forall_mul_eq_zero_of_nonneg hx hFx).mp
      ((real_inner_comm x (F x)).symm.trans (le_antisymm hInner hin))
    exact fun i ↦ ⟨hx i, hFx i, hz i⟩
  · intro h
    have hz := (inner_eq_zero_iff_forall_mul_eq_zero_of_nonneg
      (fun i ↦ (h i).1) (fun i ↦ (h i).2.1)).mpr fun i ↦ (h i).2.2
    refine ⟨?_, fun i ↦ ⟨(h i).1, (h i).2.1⟩⟩
    rw [real_inner_comm, hz]

/-- The LTKYF merit of a continuous field is continuous. -/
theorem continuous_ltkyfMerit {φ₀ : ℝ → ℝ} {φ : ι → Pair → ℝ} {F : E → E}
    (h₀ : IsNonpositivePenalty φ₀) (hφ : ∀ i, IsNonpositivePenalty (φ i)) (hF : Continuous F) :
    Continuous (ltkyfMerit φ₀ φ F) := by
  apply (h₀.continuous.comp (hF.inner continuous_id)).add
  apply continuous_finsetSum
  intro i _
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
  exact (hφ i).continuous.comp (L.continuous.neg.prodMk (L.continuous.comp hF).neg)

private theorem monotone_nonpositivePenalty_of_convex {φ : ℝ → ℝ} (h : IsNonpositivePenalty φ)
    (hc : ConvexOn ℝ univ φ) : Monotone φ := by
  intro x y hxy
  by_cases hx : x ≤ 0
  · rw [(h.eq_zero_iff_le_zero x).mpr hx]
    exact h.nonneg y
  · have hxp : 0 < x := lt_of_not_ge hx
    have hy := hxp.trans_le hxy
    let t := x / y
    have ht : 0 ≤ t := div_nonneg hxp.le hy.le
    have htl : t ≤ 1 := (div_le_one hy).mpr hxy
    have hb := hc.2 (mem_univ (0 : ℝ)) (mem_univ y) (sub_nonneg.mpr htl) ht (sub_add_cancel 1 t)
    have he : t * y = x := div_mul_cancel₀ x hy.ne'
    simpa only [smul_eq_mul, mul_zero, zero_add, he,
      (h.eq_zero_iff_le_zero 0).mpr le_rfl] using
      hb.trans (by simp only [smul_eq_mul, (h.eq_zero_iff_le_zero 0).mpr le_rfl, mul_zero, zero_add]
                   exact mul_le_of_le_one_left (h.nonneg y) htl)

private theorem convexOn_affine_pairing (A : E →ₗ[ℝ] E) (q : E)
    (hA : ∀ x, 0 ≤ inner ℝ (A x) x) :
    ConvexOn ℝ univ (fun x ↦ inner ℝ (A x + q) x) := by
  refine ⟨convex_univ, fun x _ y _ c d hc hd hcd ↦ ?_⟩
  have hp := mul_nonneg (mul_nonneg hc hd) (hA (x - y))
  have he :
      c * inner ℝ (A x + q) x + d * inner ℝ (A y + q) y -
        inner ℝ (A (c • x + d • y) + q) (c • x + d • y) =
        (c * d) * inner ℝ (A (x - y)) (x - y) := by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    linear_combination -(c * inner ℝ (A x) x + d * inner ℝ (A y) y) * hcd
  simp only [smul_eq_mul]
  linarith only [he, hp]

/-- For convex penalties, the LTKYF merit of an affine field with nonnegative
quadratic form is convex. -/
theorem convexOn_ltkyfMerit_affine {φ₀ : ℝ → ℝ} {φ : ι → Pair → ℝ} (A : E →ₗ[ℝ] E) (q : E)
    (hA : ∀ x, 0 ≤ inner ℝ (A x) x) (h₀ : IsNonpositivePenalty φ₀)
    (hc : ConvexOn ℝ univ φ₀) (hφ : ∀ i, ConvexOn ℝ univ (φ i)) :
    ConvexOn ℝ univ (ltkyfMerit φ₀ φ (fun x ↦ A x + q)) := by
  let g (x : E) := inner ℝ (A x + q) x
  have hg : ConvexOn ℝ univ g := convexOn_affine_pairing A q hA
  have hmon := monotone_nonpositivePenalty_of_convex h₀ hc
  have hcomp : ConvexOn ℝ univ (φ₀ ∘ g) := by
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    exact (hmon (hg.2 hx hy ha hb hab)).trans (hc.2 (mem_univ _) (mem_univ _) ha hb hab)
  have hi (i : ι) : ConvexOn ℝ univ (fun x : E ↦ φ i (-(x i), -((A x + q) i))) := by
    let P := EuclideanSpace.projₗ (𝕜 := ℝ) i
    let L : E →ᵃ[ℝ] Pair := ((-P).prod (-(P.comp A))).toAffineMap +
      AffineMap.const ℝ E (0, -(q i))
    have h := (hφ i).comp_affineMap L
    have he : (φ i ∘ L) = fun x : E ↦ φ i (-(x i), -((A x + q) i)) := by
      funext x
      simp [L, P, Function.comp_apply, add_comm]
    simpa only [preimage_univ, he] using h
  exact hcomp.add (ConvexOn.sum convex_univ fun i _ ↦ hi i)

end Complementarity
