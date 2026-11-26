/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBubbleEfficiency

/-!
# Volume norms of physical rectangular bubbles

The physical center and midpoint shapes have magnitude at most one on the
cell. Their volume norms are bounded by the longest edge. The norm of the
local correction is bounded by the same length times the norm of its nodal
coefficients and the number of bubbles.
-/

namespace ElmanSilvesterWathen.Chapter01

open EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "μ[" T "]" => volume.restrict (T : Set V)

/-- The center and side-midpoint bubbles are bounded by one in magnitude
at every point of the physical rectangle. -/
theorem poissonRectangleBubble_abs_le_one (T : PoissonRectangle) (b : Option (Fin 4))
    {x : V} (hx : x ∈ (T.cell : Set V)) :
    |poissonRectangleBubble T b x| ≤ 1 := by
  have hmem : x ∈ (fun y : V => T.linearPart y + T.center) ''
      (poissonReferenceSquare : Set V) := T.image_ref.symm ▸ hx
  obtain ⟨y, hy, rfl⟩ := hmem
  change y ∈ (EuclideanSpace.rect (-1) 1 (-1) 1 : Set V) at hy
  rw [EuclideanSpace.mem_rect] at hy
  have h0 : |y 0| ≤ 1 := abs_le.mpr ⟨hy.1.le, hy.2.1.le⟩
  have h1 : |y 1| ≤ 1 := abs_le.mpr ⟨hy.2.2.1.le, hy.2.2.2.le⟩
  have hmid {t : ℝ} (ht : |t| ≤ 1) : |1 - t ^ 2| ≤ 1 := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hs
    rw [abs_of_nonneg (sub_nonneg.mpr (by simpa only [one_pow] using hs))]
    exact sub_le_self _ (sq_nonneg _)
  have hend (a : Fin 4) {t : ℝ} (ht : |t| ≤ 1) :
      |sideBubbleEndpointFactor (poissonRectangleSideNormalSign a) t| ≤ 1 := by
    have hsign : |poissonRectangleSideNormalSign a| = 1 := by
      fin_cases a <;> norm_num [poissonRectangleSideNormalSign]
    have hadd : |t + poissonRectangleSideNormalSign a| ≤ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [hsign]
      linarith
    rw [sideBubbleEndpointFactor, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_iff₀ (by norm_num)).2 (by
      simpa only [one_mul, one_mul] using mul_le_mul ht hadd (abs_nonneg _) (by norm_num))
  have hyx : T.linearPart.symm (T.linearPart y + T.center - T.center) = y := by simp
  cases b with
  | none =>
      rw [poissonRectangleBubble_center_apply, hyx, abs_mul]
      exact (mul_le_mul (hmid h0) (hmid h1) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  | some a =>
      have h := poissonRectangleReferenceAffineEdgeBubble_factor T a 1 0
        (T.linearPart y + T.center)
      simp only [poissonRectangleReferenceAffineEdgeBubble, zero_mul, add_zero, one_mul,
        hyx, affineSideBubbleFactor, mul_one] at h
      rw [h]
      split
      · rw [abs_mul]
        exact (mul_le_mul (hmid h0) (hend a h1) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · rw [abs_mul]
        exact (mul_le_mul (hend a h0) (hmid h1) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem weakDeriv_zero_norm_le_size_of_ae (T : PoissonRectangle) (v : H[T.cell])
    {A : ℝ} (hA : 0 ≤ A) (hv : ∀ᵐ x ∂μ[T.cell], |fn v x| ≤ A) :
    ‖weakDeriv v 0‖ ≤ T.size * A := by
  let μ := μ[T.cell]
  have hbounded : Bornology.IsBounded (T.cell : Set V) :=
    Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hbounded.measure_lt_top.ne
  let c := Lp.const 2 μ A
  have hn : ‖weakDeriv v 0‖ ≤ ‖c‖ := Lp.norm_le_norm_of_ae_le (by
    filter_upwards [hv, Lp.coeFn_const 2 μ A] with x hx hcx
    change c x = A at hcx
    change |fn v x| ≤ |c x|
    rwa [hcx, abs_of_nonneg hA])
  have hc : ‖c‖ = Real.sqrt (T.width * T.height) * A := by
    unfold c
    rw [Lp.norm_const' _ _ _ (by norm_num) (by norm_num), poissonRectangle_measureReal_cell,
      Real.norm_eq_abs, abs_of_nonneg hA, mul_comm]
    norm_num [Real.sqrt_eq_rpow]
  exact hn.trans (hc.symm ▸
    mul_le_mul_of_nonneg_right (poissonRectangle_sqrt_area_le_size T) hA)

/-- The actual volume norm of a physical bubble is bounded by the longest
edge of its cell. -/
theorem poissonRectangleBubble_weakDeriv_zero_norm_le (T : PoissonRectangle) (b : Option (Fin 4))
    (v : H[T.cell]) (hv : fn v =ᵐ[μ[T.cell]] poissonRectangleBubble T b) :
    ‖weakDeriv v 0‖ ≤ T.size := by
  rw [← mul_one T.size]
  apply weakDeriv_zero_norm_le_size_of_ae T v zero_le_one
  filter_upwards [hv, ae_restrict_mem T.cell.isOpen.measurableSet] with x he hx
  exact he.symm ▸ poissonRectangleBubble_abs_le_one T b hx

/-- The volume norm of a local correction is bounded by its largest nodal
coefficient times five times the longest edge. -/
theorem poissonRectangleBubbleSpace_weakDeriv_zero_norm_le (T : PoissonRectangle)
    (A : Finset (Fin 4)) (v : poissonRectangleBubbleSpace T A) :
    ‖weakDeriv (v : H[T.cell]) 0‖ ≤
      T.size * (5 * ‖(poissonRectangleBubbleCoordinates T A).symm v‖) := by
  classical
  let c := (poissonRectangleBubbleCoordinates T A).symm v
  apply weakDeriv_zero_norm_le_size_of_ae T (v : H[T.cell]) (by positivity)
  filter_upwards [fn_poissonRectangleBubbleRep T A v, ae_restrict_mem T.cell.isOpen.measurableSet]
    with x he hx
  rw [he]
  change |∑ j : Option ↥A, c j * poissonRectangleBubble T (j.map Subtype.val) x| ≤ 5 * ‖c‖
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcard : Fintype.card (Option ↥A) ≤ 5 := by
    simpa [Fintype.card_option, Fintype.card_coe] using Nat.succ_le_succ A.card_le_univ
  calc
    _ ≤ ∑ _ : Option ↥A, ‖c‖ := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      have hc : |c j| ≤ ‖c‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c j
      exact (mul_le_mul hc (poissonRectangleBubble_abs_le_one T _ hx)
        (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (norm_nonneg _)

end
end ElmanSilvesterWathen.Chapter01
