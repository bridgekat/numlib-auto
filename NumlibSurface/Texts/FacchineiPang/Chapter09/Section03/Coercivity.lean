/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Coercivity
import Numlib.Analysis.Variational.Inequality.Complementarity.Connectedness
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Differentiable
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section04.StrictFeasibility

/-!
# The coercivity criterion for the Chen–Chen–Kanzow merit function

Source: [facchinei2003finite], Volume II, §9.3.
-/

open Bornology Complementarity Filter Numlib.Optimization Set

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem bddAbove_chenChenKanzow_merit_range_iff {q : ℝ} (F : E → E) (x : ℕ → E) :
    BddAbove (range fun k ↦ euclideanResidualMerit
      (fun p : ℝ × ℝ ↦ chenChenKanzow q p.1 p.2) F (x k)) ↔
    BddAbove (range fun k ↦ ‖euclideanResidual
      (fun p : ℝ × ℝ ↦ chenChenKanzow q p.1 p.2) F (x k)‖) := by
  let ψ (p : ℝ × ℝ) := chenChenKanzow q p.1 p.2
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨Real.sqrt (2 * C), ?_⟩
    rintro _ ⟨k, rfl⟩
    have h := hC (mem_range_self k)
    change ‖euclideanResidual ψ F (x k)‖ ^ 2 / 2 ≤ C at h
    exact Real.le_sqrt_of_sq_le (by linarith)
  · rintro ⟨C, hC⟩
    refine ⟨(max 0 C) ^ 2 / 2, ?_⟩
    rintro _ ⟨k, rfl⟩
    change ‖euclideanResidual ψ F (x k)‖ ^ 2 / 2 ≤ _
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ((hC (mem_range_self k)).trans (le_max_right _ _)) 2)
      (by positivity)

/-- The equivalence of Theorem 9.3.6. For the nonnegative sequences here,
bounded range means finite upper limit, and unbounded range means infinite upper limit. -/
theorem theorem_9_3_6_iff {q : ℝ} (hq : 0 < q) (F : E → E) :
    (∀ r : ℝ, IsBounded {z | euclideanResidualMerit
      (fun p : ℝ × ℝ ↦ chenChenKanzow q p.1 p.2) F z ≤ r}) ↔
    ∀ x : ℕ → E, Tendsto (fun k ↦ ‖x k‖) atTop atTop →
      BddAbove (range fun k ↦ ‖WithLp.toLp 2 (fun i : Fin n ↦ max 0 (-(x k i)))‖) →
      BddAbove (range fun k ↦ ‖WithLp.toLp 2 (fun i : Fin n ↦ max 0 (-(F (x k) i)))‖) →
      ∃ i, ¬ BddAbove (range fun k ↦ max 0 (x k i) * max 0 (F (x k) i)) := by
  let ψ (p : ℝ × ℝ) := chenChenKanzow q p.1 p.2
  constructor
  · intro h x hx hxNeg hFNeg
    by_contra! hProd
    have hm := (bddAbove_chenChenKanzow_merit_range_iff F x).mpr
      ((bddAbove_norm_euclideanResidual_chenChenKanzow_iff hq F x).mpr ⟨hxNeg, hFNeg, hProd⟩)
    obtain ⟨r, hr⟩ := hm
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (h r)
    obtain ⟨k, hk⟩ := (hx.eventually_ge_atTop (C + 1)).exists
    exact (not_le_of_gt (lt_of_lt_of_le (lt_add_one C) hk))
      (hC (x k) (hr (mem_range_self k)))
  · intro h r
    by_contra hb
    rw [isBounded_iff_forall_norm_le] at hb
    push Not at hb
    choose x hx hxNorm using fun k : ℕ ↦ hb k
    have ht : Tendsto (fun k ↦ ‖x k‖) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hxNorm k).le) tendsto_natCast_atTop_atTop
    have hm : BddAbove (range fun k ↦ euclideanResidualMerit ψ F (x k)) :=
      ⟨r, by rintro _ ⟨k, rfl⟩; exact hx k⟩
    have hdata := (bddAbove_norm_euclideanResidual_chenChenKanzow_iff hq F x).mp
      ((bddAbove_chenChenKanzow_merit_range_iff F x).mp hm)
    obtain ⟨i, hi⟩ := h x ht hdata.1 hdata.2.1
    exact hi (hdata.2.2 i)

/-- The sufficient condition in Theorem 9.3.6(a). -/
theorem theorem_9_3_6_uniformlyP {q : ℝ} (hq : 0 < q) {F : E → E}
    (hP : ProductVI.IsUniformlyPOn F univ) :
    ∀ r : ℝ, IsBounded {z | euclideanResidualMerit
      (fun p : ℝ × ℝ ↦ chenChenKanzow q p.1 p.2) F z ≤ r} := by
  apply (theorem_9_3_6_iff hq F).mpr
  intro x hx hU hV
  by_contra! hW
  have h := bddAbove_norm_of_chenChenKanzow_of_uniformlyP hq hP x
    ((bddAbove_norm_euclideanResidual_chenChenKanzow_iff hq F x).mpr ⟨hU, hV, hW⟩)
  obtain ⟨C, hC⟩ := h
  obtain ⟨k, hk⟩ := (hx.eventually_ge_atTop (C + 1)).exists
  exact (not_le_of_gt (lt_of_lt_of_le (lt_add_one C) hk)) (hC (mem_range_self k))

/-- The sufficient condition in Theorem 9.3.6(b). -/
theorem theorem_9_3_6_monotone {q : ℝ} (hq : 0 < q) {F : E → E} (hF : Continuous F)
    (hm : IsMonotoneOperatorOn F univ)
    (hne : ({x | IsNonlinearSolution F x} : Set E).Nonempty)
    (hb : IsBounded {x | IsNonlinearSolution F x}) :
    ∀ r : ℝ, IsBounded {z | euclideanResidualMerit
      (fun p : ℝ × ℝ ↦ chenChenKanzow q p.1 p.2) F z ≤ r} := by
  let K := nonnegOrthantCone (Fin n)
  have hcl : IsClosed (K : Set E) := Complementarity.InteriorPoint.isClosed_nonnegOrthant
  have hcp : ({x | IsNonlinearSolution F x} : Set E) =
      {x | FacchineiPang.Chapter01.definition_1_1_2 K F x} := rfl
  have hc : IsClosed {x | IsNonlinearSolution F x} := by
    simp only [Set.ofPred_and, isNonlinearSolution_iff, Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ ?_
    have hi : Continuous (fun x : E ↦ x i) := PiLp.continuous_apply 2 _ i
    have hFi := hi.comp hF
    exact (isClosed_le continuous_const hi).inter
      ((isClosed_le continuous_const hFi).inter (isClosed_eq (hi.mul hFi) continuous_const))
  have hD : (interior (PointedCone.dual (innerₗ E) (K : Set E) : Set E)).Nonempty := by
    change (interior (PointedCone.dual (innerₗ E) (nonnegOrthant (Fin n)) : Set E)).Nonempty
    rw [dual_nonnegOrthant]
    exact ⟨WithLp.toLp 2 (fun _ ↦ 1),
      Complementarity.InteriorPoint.mem_interior_nonnegOrthant_iff.mpr (fun _ ↦ zero_lt_one)⟩
  have hp : IsPseudoMonotoneOn F (K : Set E) := fun x _ y _ ↦
    hm.isPseudoMonotoneOn (x := x) (mem_univ x) (y := y) (mem_univ y)
  have hInput : (interior (PointedCone.dual (innerₗ E) (K : Set E) : Set E)).Nonempty ∧
      ({x | FacchineiPang.Chapter01.definition_1_1_2 K F x} : Set E).Nonempty ∧
      IsCompact {x | FacchineiPang.Chapter01.definition_1_1_2 K F x} := by
    rw [← hcp]
    exact ⟨hD, hne, Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc, hb⟩⟩
  obtain ⟨u, hu, hFu⟩ := ((FacchineiPang.Chapter02.theorem_2_4_4 K hcl F
    hF.continuousOn hp).out 2 1).mp hInput
  change F u ∈ interior
    (PointedCone.dual (innerₗ E) (nonnegOrthant (Fin n)) : Set E) at hFu
  rw [dual_nonnegOrthant] at hFu
  apply (theorem_9_3_6_iff hq F).mpr
  intro x hx hU hV
  by_contra! hW
  have h := bddAbove_norm_of_chenChenKanzow_of_monotone hq hm hu
    (Complementarity.InteriorPoint.mem_interior_nonnegOrthant_iff.mp hFu) x
    ((bddAbove_norm_euclideanResidual_chenChenKanzow_iff hq F x).mpr ⟨hU, hV, hW⟩)
  obtain ⟨C, hC⟩ := h
  obtain ⟨k, hk⟩ := (hx.eventually_ge_atTop (C + 1)).exists
  exact (not_le_of_gt (lt_of_lt_of_le (lt_add_one C) hk)) (hC (mem_range_self k))

/-- Theorem 9.3.6 of [facchinei2003finite], including both sufficient conditions. -/
theorem theorem_9_3_6 {q : ℝ} (hq : 0 < q) {F : E → E} (hF : Continuous F) :
    let ψ (p : ℝ × ℝ) := chenChenKanzow q p.1 p.2
    let coercive := ∀ r : ℝ, IsBounded {z | euclideanResidualMerit ψ F z ≤ r}
    (coercive ↔ ∀ x : ℕ → E, Tendsto (fun k ↦ ‖x k‖) atTop atTop →
      BddAbove (range fun k ↦ ‖WithLp.toLp 2 (fun i : Fin n ↦ max 0 (-(x k i)))‖) →
      BddAbove (range fun k ↦ ‖WithLp.toLp 2 (fun i : Fin n ↦ max 0 (-(F (x k) i)))‖) →
      ∃ i, ¬ BddAbove (range fun k ↦ max 0 (x k i) * max 0 (F (x k) i))) ∧
    (ProductVI.IsUniformlyPOn F univ → coercive) ∧
    (IsMonotoneOperatorOn F univ → ({x | IsNonlinearSolution F x} : Set E).Nonempty →
      IsBounded {x | IsNonlinearSolution F x} → coercive) :=
  ⟨theorem_9_3_6_iff hq F, theorem_9_3_6_uniformlyP hq, theorem_9_3_6_monotone hq hF⟩

end FacchineiPang.Chapter09
