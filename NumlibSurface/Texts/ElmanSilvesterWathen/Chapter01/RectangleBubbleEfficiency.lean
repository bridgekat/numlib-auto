/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleEdgeResidual

/-!
# Elman, Silvester and Wathen, Chapter 1: Local efficiency of the rectangular Poisson correction

The local load is bounded by a constant volume residual and the active midpoint edge moments. The
conforming tests control these terms on the cell and its whole-side neighbors. This gives the
efficiency estimate with volume oscillation and its resolved-data case. This material accompanies
Chapter 1 of [elman2014finite].
-/

open Approximation EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2

/-- The cell measure of a physical rectangle equals its width times its height. -/
theorem poissonRectangle_measureReal_cell (T : PoissonRectangle) :
    (volume.restrict (T.cell : Set V)).real univ = T.width * T.height := by
  have h := poissonRectangle_integral_separable T (fun _ : ℝ => (1 : ℝ)) (fun _ => 1)
  have hr : ((volume : Measure ℝ).restrict (Ioo (-1) 1)).real univ = 2 := by
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num
  simp only [mul_one, integral_const, smul_eq_mul, hr] at h
  linarith only [h]

/-- The square root of the area is no greater than the longest edge. -/
theorem poissonRectangle_sqrt_area_le_size (T : PoissonRectangle) :
    Real.sqrt (T.width * T.height) ≤ T.size := by
  have hsize : 0 ≤ T.size := T.width_pos.le.trans (le_max_left _ _)
  have hsq : T.width * T.height ≤ T.size ^ 2 := by
    rw [T.size_sq_eq_area_mul_aspect]
    exact le_mul_of_one_le_right (mul_nonneg T.width_pos.le T.height_pos.le) T.one_le_aspect
  simpa only [Real.sqrt_sq hsize] using Real.sqrt_le_sqrt hsq

local notation "H[" T "]" => (SobolevEuclidean 2 1 2 T)
local notation "L²[" T "]" => (Lp ℝ 2 (volume.restrict (T : Set V)))

variable {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))

local notation "ΓD" => M.essentialSides D
local notation "ΓN" => (frontier (Ω : Set V) \ ΓD)
local notation "λ[" e "]" => poissonRectangleSideMeasure M e

section Load

local notation "A[" i "]" => poissonRectangleActiveBubbleSides D i
local notation "Q[" i "]" => poissonRectangleBubbleSpace (M.cells i) A[i]

open Classical in
/-- The local correction load depends on one constant volume residual and
one midpoint moment per active side. Each test coefficient multiplies
only its own moment on the boundary. -/
theorem poissonRectangleBubbleLoad_bound_by_moments (f : L²[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (uh : M.q1Space) (i : I) (v : Q[i]) :
    |poissonRectangleBubbleLoad M D R f gN uh i v| ≤
      ‖(poissonRectangleBubbleCoordinates (M.cells i) A[i]).symm v‖ *
        (5 * ((M.cells i).width * (M.cells i).height) * |poissonRectangleResidualMean M f i| +
          ∑ a : Fin 4, if (i, a) ∈
          D then 0 else |poissonRectangleEdgeMoment M R D gN uh (i, a)|) := by
  classical
  let T := M.cells i
  let c := (poissonRectangleBubbleCoordinates T A[i]).symm v
  let p := poissonRectangleBubbleRep T A[i] v
  let r := poissonRectangleResidualMean M f i
  let E (a : Fin 4) := ∫ x, poissonRectangleEdgeResidual M R ΓD gN uh (i, a) x * p x ∂λ[(i, a)]
  rw [poissonRectangleBubbleLoad_apply]
  change |(∫ x in (T.cell : Set V), r * p x) - ∑ a : Fin 4, E a| ≤ _
  have hE (a : Fin 4) : |E a| ≤
      ‖c‖ * (if (i, a) ∈ D then 0 else |poissonRectangleEdgeMoment M R D gN uh (i, a)|) := by
    by_cases h : (i, a) ∈ D
    · have hrep : p =ᵐ[λ[(i, a)]] 0 :=
        (ae_mem_segment _ _).mono (fun x hx =>
          poissonRectangleBubbleRep_zero_on_essential M D i v h hx)
      have he : E a = 0 := by
        rw [← integral_zero (μ := λ[(i, a)]) (G := ℝ)]
        exact integral_congr_ae (hrep.mono fun x hx => by
          change p x = 0 at hx
          change _ * p x = 0
          rw [hx, mul_zero])
      rw [he, abs_zero, ite_eq_left h, mul_zero]
    · have ha : a ∈ A[i] := by simp [poissonRectangleActiveBubbleSides, h]
      let j : Option ↥A[i] := some ⟨a, ha⟩
      have hrep : p =ᵐ[λ[(i, a)]] fun x => c j * poissonRectangleBubble T (some a) x :=
        (ae_mem_segment _ _).mono
          (fun x hx => poissonRectangleBubbleRep_on_active_side T A[i] v ha hx)
      have he : E a = c j * poissonRectangleEdgeMoment M R D gN uh (i, a) := by
        unfold poissonRectangleEdgeMoment
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hrep] with x hx
        rw [hx]
        ring
      rw [he, abs_mul, ite_eq_right h]
      exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c j)
        (abs_nonneg _)
  calc
    _ ≤ |∫ x in (T.cell : Set V), r * p x| + |∑ a : Fin 4, E a| := abs_sub _ _
    _ ≤ (5 * (T.width * T.height) * |r| * ‖c‖) + ∑ a : Fin 4, |E a| :=
      add_le_add (poissonRectangleBubbleRep_volume_bound T A[i] v r) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (5 * (T.width * T.height) * |r| * ‖c‖) + ∑ a : Fin 4,
        ‖c‖ * (if (i, a) ∈ D then 0 else |poissonRectangleEdgeMoment M R D gN uh (i, a)|) :=
      add_le_add_right (Finset.sum_le_sum fun a _ => hE a) _
    _ = _ := by
      change 5 * (T.width * T.height) * |r| * ‖c‖ + (∑ a : Fin 4, ‖c‖ *
        (if (i, a) ∈ D then 0 else |poissonRectangleEdgeMoment M R D gN uh (i, a)|)) =
          ‖c‖ * (5 * (T.width * T.height) * |r| + ∑ a : Fin 4,
            if (i, a) ∈ D then 0 else |poissonRectangleEdgeMoment M R D gN uh (i, a)|)
      rw [← Finset.mul_sum]
      ring

end Load

omit [Fintype I] in
private theorem sum_le_three_sqrt_sum_sq (S : Finset I) (hS : S.card ≤ 9)
    (g : I → ℝ) : (∑ i ∈ S, g i) ≤ 3 * Real.sqrt (∑ i ∈ S, g i ^ 2) := by
  have hsq : (∑ i ∈ S, g i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, g i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) g
  have hsq' : (∑ i ∈ S, g i) ^ 2 ≤ 9 * ∑ i ∈ S, g i ^ 2 :=
    hsq.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hS)
      (Finset.sum_nonneg fun i _ => sq_nonneg (g i)))
  have h := Real.sqrt_le_sqrt hsq'
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num),
    show Real.sqrt (9 : ℝ) = 3 by
      rw [← show (3 : ℝ) ^ 2 = 9 by norm_num, Real.sqrt_sq (by norm_num)]] at h
  exact (le_abs_self _).trans h

set_option maxHeartbeats 800000 in
-- Local restrictions, the finite correction space, and its nodal norm require extra elaboration.
/-- **Proposition 1.29** of [elman2014finite] with the volume oscillation
required by the cell averaging in (1.94). The constant is uniform in the
mesh and data, with explicit dependence on a bound for the patch aspect
ratios. The natural datum can be any square-integrable trace datum. -/
theorem proposition_1_29_with_oscillation :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
      (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))
      (hI : M.triangulation.InteriorEdgesSubset), PoissonRectangleEssentialBoundary M R D →
      ∀ (f : L²[Ω])
        {gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (M.essentialSides D))}
        (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict
          (frontier (Ω : Set V) \ M.essentialSides D)))
        {u : H[Ω]},
        isWeakPoissonSolution Ω
          (poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides D))
          (poissonBoundaryTrace (M.triangulation.traceFamily hI)
            (frontier (Ω : Set V) \ M.essentialSides D)) gD gN f u →
        ∀ (uh : M.q1Space) (i : I) (β : ℝ),
          (∀ j ∈ poissonRectangleEdgePatch M i, (M.cells j).aspect ≤ β) →
          poissonBubbleEstimator M D R f gN uh i ≤ C * β ^ 2 *
            (Real.sqrt (∑ j ∈ poissonRectangleEdgePatch M i,
              gradNorm (poissonRectangleRestrictH1 M j (u - (uh : H[Ω]))) ^ 2) +
            Real.sqrt (∑ j ∈ poissonRectangleEdgePatch M i,
              ((M.cells j).size * poissonRectangleResidualOscillation M f j) ^ 2)) := by
  classical
  obtain ⟨K, hK, hcoeff⟩ := exists_poissonRectangleBubble_coordinates_le
  obtain ⟨L, hL, hdefect⟩ := poissonRectangleResidualDefect_load_bound
  let B : ℝ := (9 / 4) * Real.sqrt (256 / 45)
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨3 * K * (5 * B + 12) * (1 + L), by positivity, ?_⟩
  intro Ω I _ M R D hI hD f gD gN u hu uh i β hβ
  let P := poissonRectangleEdgePatch M i
  let e (j : I) := gradNorm (poissonRectangleRestrictH1 M j (u - (uh : H[Ω])))
  let o (j : I) := (M.cells j).size * poissonRectangleResidualOscillation M f j
  let d (j : I) := e j + L * o j
  let S := ∑ j ∈ P, d j
  let T := M.cells i
  have hi : i ∈ P := by
    change i ∈ insert i _
    exact Finset.mem_insert_self _ _
  have hβ₁ : 1 ≤ β := T.one_le_aspect.trans (hβ i hi)
  have hβ₀ : 0 ≤ β := zero_le_one.trans hβ₁
  have hd (j : I) : 0 ≤ d j := by
    have hs : 0 ≤ (M.cells j).size := (M.cells j).width_pos.le.trans (le_max_left _ _)
    have ho : 0 ≤ o j := by
      change 0 ≤ (M.cells j).size * ‖poissonRectangleResidualDefect M f j‖
      positivity
    exact add_nonneg (gradNorm_nonneg _) (mul_nonneg hL.le ho)
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => hd j
  have hsqrt (j : I) (hj : j ∈ P) : Real.sqrt (M.cells j).aspect ≤ β :=
    (Real.sqrt_le_sqrt (hβ j hj)).trans (Real.sqrt_le_self_iff.mpr (Or.inr hβ₁))
  have hcenter := poissonRectangle_center_residual_efficiency_of_defect_bound M R hI
    (M.measurableSet_essentialSides D) (poissonRectangleEssentialSides_subset_frontier M R D hD)
    f L hL.le (hdefect M f) gN hu uh i
  let area := T.width * T.height
  let r := poissonRectangleResidualMean M f i
  have harea : 0 ≤ area := mul_nonneg T.width_pos.le T.height_pos.le
  have hscale : Real.sqrt area ≤ T.size := poissonRectangle_sqrt_area_le_size T
  have hvol : area * |r| ≤ B * β * S := by
    calc
      _ = Real.sqrt area * Real.sqrt area * |r| := by rw [Real.mul_self_sqrt harea]
      _ ≤ T.size * Real.sqrt area * |r| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hscale (Real.sqrt_nonneg _)) (abs_nonneg _)
      _ ≤ B * T.aspect * d i := by
        simpa only [d, o, e, B, mul_assoc] using hcenter
      _ ≤ B * β * S := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hβ i hi) hB.le)
          (Finset.single_le_sum (fun j _ => hd j) hi) (hd i) (mul_nonneg hB.le hβ₀)
  have hedge := poissonRectangle_edge_residual_efficiency M R D hI hD f L hL.le
    (hdefect M f) gN hu uh
  have hside (a : Fin 4) :
      (if (i, a) ∈ D then 0 else |poissonRectangleEdgeMoment M R D gN uh (i, a)|) ≤ 3 * β * S := by
    by_cases ha : (i, a) ∈ D
    · rw [ite_eq_left ha]
      positivity
    · rw [ite_eq_right ha]
      let J := poissonRectangleIncidentCells M (i, a)
      have hJP : J ⊆ P := poissonRectangleIncidentCells_subset_edgePatch M i a
      calc
        _ ≤ ∑ j ∈ J, 3 * Real.sqrt (M.cells j).aspect * d j := by
          simpa only [d, o, e, mul_assoc] using hedge (i, a) ha
        _ ≤ ∑ j ∈ J, 3 * β * d j := Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsqrt j (hJP hj)) (by norm_num))
            (hd j)
        _ ≤ 3 * β * S := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hJP (fun j _ _ => hd j)) (by positivity)
  let W := 5 * area * |r| +
    ∑ a : Fin 4, if (i, a) ∈ D then 0 else |poissonRectangleEdgeMoment M R D gN uh (i, a)|
  have hW : 0 ≤ W := by
    dsimp only [W]
    refine add_nonneg (by positivity) (Finset.sum_nonneg fun a _ => ?_)
    split <;> positivity
  have hW' : W ≤ (5 * B + 12) * β * S := by
    calc
      _ ≤ 5 * (B * β * S) + ∑ _ : Fin 4, 3 * β * S := by
        exact add_le_add (by simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hvol (by norm_num : (0 : ℝ) ≤ 5))
          (Finset.sum_le_sum fun a _ => hside a)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]; ring
  let v := poissonRectangleBubbleCorrection M D R f gN uh i
  let η := poissonBubbleEstimator M D R f gN uh i
  let q := (poissonRectangleBubbleCoordinates T (poissonRectangleActiveBubbleSides D i)).symm v
  have hη : 0 ≤ η := gradNorm_nonneg _
  have hq : ‖q‖ ≤ K * β * η := by
    have hb := hcoeff T (poissonRectangleActiveBubbleSides D i) v
    change ‖q‖ ≤ K * Real.sqrt T.aspect * η at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hsqrt i hi) hK.le) hη)
  have hload := poissonRectangleBubbleLoad_bound_by_moments M R D f gN uh i v
  have henergy := poissonBubbleEstimator_sq M R D f uh i gN
  change η ^ 2 = poissonRectangleBubbleLoad M D R f gN uh i v at henergy
  rw [← henergy, abs_of_nonneg (sq_nonneg η)] at hload
  change η ^ 2 ≤ ‖q‖ * W at hload
  have hη' : η ≤ K * (5 * B + 12) * β ^ 2 * S := by
    rcases eq_or_lt_of_le hη with hz | hp
    · rw [← hz]
      positivity
    · apply (mul_le_mul_iff_right₀ hp).mp
      calc
        η * η = η ^ 2 := by ring
        _ ≤ ‖q‖ * W := hload
        _ ≤ (K * β * η) * ((5 * B + 12) * β * S) :=
          mul_le_mul hq hW' hW (by positivity)
        _ = _ := by ring
  let E := Real.sqrt (∑ j ∈ P, e j ^ 2)
  let O := Real.sqrt (∑ j ∈ P, o j ^ 2)
  have hcard : P.card ≤ 9 := (poissonRectangleEdgePatch_card_le M R i).trans (by decide)
  have hsum : S ≤ 3 * (1 + L) * (E + O) := by
    have he : (∑ j ∈ P, e j) ≤ 3 * E := sum_le_three_sqrt_sum_sq P hcard e
    have ho : (∑ j ∈ P, o j) ≤ 3 * O := sum_le_three_sqrt_sum_sq P hcard o
    change (∑ j ∈ P, (e j + L * o j)) ≤ _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := add_le_add he (mul_le_mul_of_nonneg_left ho hL.le)
    have h2 : 0 ≤ E := Real.sqrt_nonneg _
    have h3 : 0 ≤ O := Real.sqrt_nonneg _
    nlinarith only [h1, mul_nonneg hL.le h2, h3]
  change η ≤ 3 * K * (5 * B + 12) * (1 + L) * β ^ 2 * (E + O)
  exact hη'.trans (calc
    _ ≤ K * (5 * B + 12) * β ^ 2 * (3 * (1 + L) * (E + O)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring)

/-- **Proposition 1.29** of [elman2014finite] for a cellwise constant
source on the efficiency patch. In this case the data oscillation
vanishes and the estimator is controlled by the patch energy error. -/
theorem proposition_1_29 :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
      (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))
      (hI : M.triangulation.InteriorEdgesSubset), PoissonRectangleEssentialBoundary M R D →
      ∀ (f : L²[Ω])
        {gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (M.essentialSides D))}
        (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict
          (frontier (Ω : Set V) \ M.essentialSides D)))
        {u : H[Ω]},
        isWeakPoissonSolution Ω
          (poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides D))
          (poissonBoundaryTrace (M.triangulation.traceFamily hI)
            (frontier (Ω : Set V) \ M.essentialSides D)) gD gN f u →
        ∀ (uh : M.q1Space) (i : I) (β : ℝ),
          (∀ j ∈ poissonRectangleEdgePatch M i, (M.cells j).aspect ≤ β) →
          (∀ j ∈ poissonRectangleEdgePatch M i, ∃ c : ℝ,
            (f : V → ℝ) =ᵐ[volume.restrict ((M.cells j).cell : Set V)] fun _ => c) →
          poissonBubbleEstimator M D R f gN uh i ≤ C * β ^ 2 *
            Real.sqrt (∑ j ∈ poissonRectangleEdgePatch M i,
              gradNorm (poissonRectangleRestrictH1 M j (u - (uh : H[Ω]))) ^ 2) := by
  obtain ⟨C, hC, h⟩ := proposition_1_29_with_oscillation
  refine ⟨C, hC, ?_⟩
  intro Ω I _ M R D hI hD f gD gN u hu uh i β hβ hf
  have hzero : (∑ j ∈ poissonRectangleEdgePatch M i,
      ((M.cells j).size * poissonRectangleResidualOscillation M f j) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    obtain ⟨c, hc⟩ := hf j hj
    rw [remark_1_25 M f j hc, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  simpa only [hzero, Real.sqrt_zero, add_zero] using h M R D hI hD f gN hu uh i β hβ

end
end ElmanSilvesterWathen.Chapter01
