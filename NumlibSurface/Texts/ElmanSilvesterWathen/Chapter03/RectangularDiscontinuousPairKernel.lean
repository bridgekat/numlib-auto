/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousSideRows

/-!
# Elman, Silvester and Wathen, Chapter 3: Pressure kernel on two rectangles with a whole shared side

The center tests remove both reference-coordinate slopes in each cell. The normal midpoint test then
identifies the two constant coefficients. This material accompanies Chapter 3 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

variable {Ω : Opens V} {I : Type*}

/-- The physical discontinuous affine pressure with specified coefficients on
two distinct cells, extended by zero to the rest of the mesh. -/
def stokesRectPressurePairExpansion (M : PoissonRectangleQ1Mesh Ω I) (i j : I)
    (p q : Fin 3 → ℝ) : StokesPressure Ω :=
  (∑ b, p b • stokesRectPhysicalPressureBasis M i b) +
    ∑ b, q b • stokesRectPhysicalPressureBasis M j b

/-- The two-cell pressure expansion belongs to the fitted discontinuous affine space. -/
theorem stokesRectPressurePairExpansion_mem (M : PoissonRectangleQ1Mesh Ω I) (i j : I)
    (p q : Fin 3 → ℝ) :
    stokesRectPressurePairExpansion M i j p q ∈ stokesRectPhysicalPMinusOne M := by
  apply Submodule.add_mem
  all_goals
    apply Submodule.sum_mem
    intro b _
    apply Submodule.smul_mem
    exact stokesRectPhysicalPressureBasis_mem M _ b

/-- A zero-extended reference slope has zero mean on every mesh cell. -/
theorem stokesRectPhysicalSlope_mean_zero (M : PoissonRectangleQ1Mesh Ω I)
    (i j : I) (a : Fin 2) :
    stokesRectanglePressureMean M i (stokesRectPhysicalPressureBasis M j a.succ) = 0 := by
  rw [stokesRectanglePressureMean_apply]
  have h := ae_restrict_of_ae_restrict_of_subset (M.cell_le i)
    (stokesRectPhysicalPressureBasis_ae M j a.succ)
  rw [integral_congr_ae h]
  classical
  by_cases hij : i = j
  · subst j
    rw [integral_congr_ae ((ae_restrict_mem (M.cells i).cell.isOpen.measurableSet).mono
          (fun _ hx => indicator_of_mem hx _)),
      stokesRectPhysicalSlope_integral_zero, zero_div]
  · have hz :
        ((M.cells j).cell : Set V).indicator (stokesRectPMinusOneShape
          ((M.cells j).coordLower 0, (M.cells j).coordLower 1) (M.cells j).width
          (M.cells j).height a.succ) =ᵐ[volume.restrict ((M.cells i).cell : Set V)] 0 :=
      (ae_restrict_mem (M.cells i).cell.isOpen.measurableSet).mono fun _ hx =>
        indicator_of_notMem (Set.disjoint_left.mp (M.pairwise_disjoint hij) hx) _
    rw [integral_congr_ae hz]
    simp only [Pi.zero_apply, integral_zero, zero_div]

/-- The two constant coefficients are the actual cell averages of the
physical pair pressure. -/
theorem stokesRectPressurePairExpansion_means (M : PoissonRectangleQ1Mesh Ω I)
    (i j : I) (hij : i ≠ j) (p q : Fin 3 → ℝ) :
    stokesRectanglePressureMean M i (stokesRectPressurePairExpansion M i j p q) = p 0 ∧
      stokesRectanglePressureMean M j (stokesRectPressurePairExpansion M i j p q) = q 0 := by
  classical
  have h₁ (l m : I) :
      stokesRectanglePressureMean M l (stokesRectPhysicalPressureBasis M m 0) =
        if l = m then 1 else 0 := by
    rw [stokesRectPhysicalPressureBasis_zero, stokesRectanglePressureMean_basis]
  have h₂ (l m : I) : stokesRectanglePressureMean M l (stokesRectPhysicalPressureBasis M m 1) = 0 :=
    stokesRectPhysicalSlope_mean_zero M l m 0
  have h₃ (l m : I) : stokesRectanglePressureMean M l (stokesRectPhysicalPressureBasis M m 2) = 0 :=
    stokesRectPhysicalSlope_mean_zero M l m 1
  constructor <;> simp [stokesRectPressurePairExpansion, Fin.sum_univ_three, h₁, h₂, h₃,
    hij, hij.symm]

private theorem pressureForm_pairExpansion (M : PoissonRectangleQ1Mesh Ω I) (i j : I)
    (p q : Fin 3 → ℝ) (u : StokesVelocity Ω) :
    stokesPressureForm Ω (stokesRectPressurePairExpansion M i j p q) u =
      (∑ b, p b * stokesPressureForm Ω (stokesRectPhysicalPressureBasis M i b) u) +
        ∑ b, q b * stokesPressureForm Ω (stokesRectPhysicalPressureBasis M j b) u := by
  simp only [stokesRectPressurePairExpansion, map_add, map_sum, map_smul,
    add_apply, sum_apply, smul_apply, smul_eq_mul]

private theorem sum_sideRow (T : PoissonRectangle) (a : Fin 4) (p : Fin 3 → ℝ) :
    (∑ b, p b * stokesRectSideMidpointRow T a b) =
      (2 / 3) * poissonRectangleSideNormalSign a * poissonRectangleSideLength T a * p 0 +
        (4 / 9) * poissonRectangleSideLength T a * p (stokesRectSideNormalCoord a).succ := by
  fin_cases a <;> norm_num [stokesRectSideMidpointRow, stokesRectSideNormalCoord,
    poissonRectangleSideNormalSign, poissonRectangleSideLength, Fin.sum_univ_three,
    Fin.succ] <;> ring

open Classical in
/-- The positive divergence pairing of the unit normal midpoint test is
the oriented mean jump times two thirds of the side length, plus four
ninths of the side length times the sum of the two scaled normal slopes.
All tangential-slope contributions vanish. -/
theorem stokesRectSharedSidePairPressureForm (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M) (e : I × Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide M R e)
    (u : StokesVelocity Ω)
    (hrow : ∀ i b, stokesPressureForm Ω (stokesRectPhysicalPressureBasis M i b) u =
      if i = e.1 then stokesRectSideMidpointRow (M.cells e.1) e.2 b
      else if i = (poissonRectanglePartner M R e he).1 then
        stokesRectSideMidpointRow (M.cells (poissonRectanglePartner M R e he).1)
          (poissonRectanglePartner M R e he).2 b else 0)
    (p q : Fin 3 → ℝ) :
    let f := poissonRectanglePartner M R e he
    let L := poissonRectangleSideLength (M.cells e.1) e.2
    let n := (stokesRectSideNormalCoord e.2).succ
    stokesPressureForm Ω (stokesRectPressurePairExpansion M e.1 f.1 p q) u =
      (2 / 3) * poissonRectangleSideNormalSign e.2 * L * (p 0 - q 0) +
        (4 / 9) * L * (p n + q n) := by
  let f := poissonRectanglePartner M R e he
  have hne : f.1 ≠ e.1 := (poissonRectanglePartner_endpoints M R e he).2
  have hl : poissonRectangleSideLength (M.cells f.1) f.2 =
      poissonRectangleSideLength (M.cells e.1) e.2 := stokesRectSideLength_partner M R e he
  have hOpp : f.2 = e.2 + 2 := poissonRectangle_partner_side_eq_opposite M R e he
  have hsign (a : Fin 4) : poissonRectangleSideNormalSign (a + 2) =
      -poissonRectangleSideNormalSign a := by
    fin_cases a <;> norm_num [poissonRectangleSideNormalSign]
  have hnormal (a : Fin 4) : stokesRectSideNormalCoord (a + 2) = stokesRectSideNormalCoord a := by
    revert a
    decide
  have hs : poissonRectangleSideNormalSign f.2 = -poissonRectangleSideNormalSign e.2 := by
    rw [hOpp, hsign]
  have hn : stokesRectSideNormalCoord f.2 = stokesRectSideNormalCoord e.2 := by
    rw [hOpp, hnormal]
  change stokesPressureForm Ω (stokesRectPressurePairExpansion M e.1 f.1 p q) u = _
  rw [pressureForm_pairExpansion]
  have hleft (b : Fin 3) : stokesPressureForm Ω (stokesRectPhysicalPressureBasis M e.1 b) u =
      stokesRectSideMidpointRow (M.cells e.1) e.2 b :=
    (hrow e.1 b).trans (ite_eq_left rfl)
  have hright (b : Fin 3) : stokesPressureForm Ω (stokesRectPhysicalPressureBasis M f.1 b) u =
      stokesRectSideMidpointRow (M.cells f.1) f.2 b := by
    have h := hrow f.1 b
    rw [ite_eq_right hne] at h
    exact h.trans (ite_eq_left rfl)
  simp only [hleft, hright, sum_sideRow, hl, hs, hn]
  ring

private theorem centerRow_sum (T : PoissonRectangle) (a : Fin 2) (p : Fin 3 → ℝ) :
    (∑ b, p b * stokesRectPMinusOneDivergenceTranspose T.width T.height a b) =
      (8 / 9) * (![T.height, T.width] : Fin 2 → ℝ) a * p a.succ := by
  rw [stokesRectPMinusOneDivergenceTranspose_eq T.width_pos T.height_pos]
  fin_cases a <;> norm_num [Fin.sum_univ_three, Fin.succ] <;> ring

open Classical in
private theorem centerPair_rows (M : PoissonRectangleQ1Mesh Ω I) (i j : I) (hij : j ≠ i)
    (a : Fin 2) (u : StokesVelocity Ω)
    (hrow : ∀ t b, -stokesPressureForm Ω (stokesRectPhysicalPressureBasis M t b) u =
      if t = i then stokesRectPMinusOneDivergenceTranspose (M.cells i).width (M.cells i).height a b
      else 0) (p q : Fin 3 → ℝ) :
    -stokesPressureForm Ω (stokesRectPressurePairExpansion M i j p q) u =
      (8 / 9) * (![(M.cells i).height, (M.cells i).width] : Fin 2 → ℝ) a * p a.succ := by
  have hi (b : Fin 3) :
      stokesPressureForm Ω (stokesRectPhysicalPressureBasis M i b) u =
        -stokesRectPMinusOneDivergenceTranspose (M.cells i).width (M.cells i).height a b := by
    have h := hrow i b
    rw [ite_eq_left rfl] at h
    exact (neg_neg _).symm.trans (congrArg Neg.neg h)
  have hj (b : Fin 3) : stokesPressureForm Ω (stokesRectPhysicalPressureBasis M j b) u = 0 :=
    neg_eq_zero.mp ((hrow j b).trans (ite_eq_right hij))
  rw [pressureForm_pairExpansion]
  simp only [hi, hj, mul_zero, Finset.sum_const_zero, add_zero, mul_neg,
    Finset.sum_neg_distrib, neg_neg]
  exact centerRow_sum (M.cells i) a p

private theorem pressurePair_swap (M : PoissonRectangleQ1Mesh Ω I) (i j : I) (p q : Fin 3 → ℝ) :
    stokesRectPressurePairExpansion M i j p q = stokesRectPressurePairExpansion M j i q p := by
  unfold stokesRectPressurePairExpansion
  rw [add_comm]

open Classical in
private theorem centerRows_for_pair (M : PoissonRectangleQ1Mesh Ω I) (i j : I) (hij : j ≠ i) :
    ∃ u : Fin 2 → stokesZeroBoundaryVelocity Ω,
      (∀ {B : BoundaryData Ω} (tr : B.TraceFamily) (sides : Finset (I × Fin 4)) a c,
        ((u a : stokesZeroBoundaryVelocity Ω) : StokesVelocity Ω) c ∈
          M.tensorTestSpace G₂ tr sides) ∧
      ∀ p q a, -stokesPressureForm Ω (stokesRectPressurePairExpansion M i j p q) (u a) =
        (8 / 9) * (![(M.cells i).height, (M.cells i).width] : Fin 2 → ℝ) a * p a.succ := by
  choose u _ _ hs hr using stokesRectDiscontinuousAssembledCellRows M i
  exact ⟨u, fun _ _ _ _ => hs _ _ _ _, fun p q a => centerPair_rows M i j hij a (u a) (hr a) p q⟩

private theorem normal_center_width (T : PoissonRectangle) (a : Fin 4) :
    (![T.height, T.width] : Fin 2 → ℝ) (stokesRectSideNormalCoord a) =
      poissonRectangleSideLength T a := by
  fin_cases a <;> rfl

set_option maxHeartbeats 800000 in
-- The combined test has three assembled velocities with the same dependent mesh parameters.
/-- Adding half of each incident cell's normal center test cancels
the slope moments of the shared midpoint test. The resulting assembled
homogeneous test measures only the jump of the physical cell means. -/
theorem stokesRectDiscontinuousAssembledPureMeanJump (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (e : I × Fin 4) (he : ¬ poissonRectangleIsBoundarySide M R e) :
    let f := poissonRectanglePartner M R e he
    ∃ z : stokesZeroBoundaryVelocity Ω,
      (∀ {B : BoundaryData Ω} (tr : B.TraceFamily) (sides : Finset (I × Fin 4)),
        M.AreBoundarySides sides →
          ∀ c, (z : StokesVelocity Ω) c ∈ M.tensorTestSpace G₂ tr sides) ∧
      ∀ p q : Fin 3 → ℝ,
        let P := stokesRectPressurePairExpansion M e.1 f.1 p q
        stokesPressureForm Ω P z =
          ((2 / 3) * poissonRectangleSideNormalSign e.2 *
            poissonRectangleSideLength (M.cells e.1) e.2) *
            (stokesRectanglePressureMean M e.1 P - stokesRectanglePressureMean M f.1 P) := by
  let f := poissonRectanglePartner M R e he
  let n := stokesRectSideNormalCoord e.2
  have hne : f.1 ≠ e.1 := (poissonRectanglePartner_endpoints M R e he).2
  obtain ⟨u, hu, hU⟩ := centerRows_for_pair M e.1 f.1 hne
  obtain ⟨v, hv, hV⟩ := centerRows_for_pair M f.1 e.1 hne.symm
  obtain ⟨s, _, hs, hS⟩ := stokesRectDiscontinuousAssembledSideRows M R hreg e he
  let z : stokesZeroBoundaryVelocity Ω := s + (1 / 2 : ℝ) • (u n + v n)
  refine ⟨z, ?_, ?_⟩
  · intro B tr sides h c
    change (s : StokesVelocity Ω) c + (1 / 2 : ℝ) •
      (((u n : stokesZeroBoundaryVelocity Ω) : StokesVelocity Ω) c +
        ((v n : stokesZeroBoundaryVelocity Ω) : StokesVelocity Ω) c) ∈
      M.tensorTestSpace G₂ tr sides
    exact Submodule.add_mem _ (hs tr sides h c)
      (Submodule.smul_mem _ _ (Submodule.add_mem _ (hu tr sides n c) (hv tr sides n c)))
  intro p q
  let P := stokesRectPressurePairExpansion M e.1 f.1 p q
  have hm := stokesRectPressurePairExpansion_means M e.1 f.1 hne.symm p q
  have hn : stokesRectSideNormalCoord f.2 = n := by
    have hh (a : Fin 4) : stokesRectSideNormalCoord (a + 2) = stokesRectSideNormalCoord a := by
      revert a
      decide
    change stokesRectSideNormalCoord f.2 = stokesRectSideNormalCoord e.2
    rw [poissonRectangle_partner_side_eq_opposite M R e he, hh]
  have hU' := hU p q n
  have hV' : -stokesPressureForm Ω P (v n) =
      (8 / 9) * (![(M.cells f.1).height, (M.cells f.1).width] : Fin 2 → ℝ) n * q n.succ := by
    change -stokesPressureForm Ω (stokesRectPressurePairExpansion M e.1 f.1 p q) (v n) = _
    rw [pressurePair_swap]
    exact hV q p n
  have hL₁ : (![(M.cells e.1).height, (M.cells e.1).width] : Fin 2 → ℝ) n =
      poissonRectangleSideLength (M.cells e.1) e.2 := normal_center_width (M.cells e.1) e.2
  have hL₂ : (![(M.cells f.1).height, (M.cells f.1).width] : Fin 2 → ℝ) n =
      poissonRectangleSideLength (M.cells e.1) e.2 := by
    rw [← hn, normal_center_width, stokesRectSideLength_partner M R e he]
  rw [hL₁] at hU'
  rw [hL₂] at hV'
  have hS' := stokesRectSharedSidePairPressureForm M R e he s hS p q
  dsimp only at hS'
  change stokesPressureForm Ω P
      ((s : StokesVelocity Ω) + (1 / 2 : ℝ) •
        ((u n : StokesVelocity Ω) + (v n : StokesVelocity Ω))) = _
  rw [hm.1, hm.2]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [hS']
  linear_combination -(1 / 2 : ℝ) * hU' - (1 / 2 : ℝ) * hV'

set_option maxHeartbeats 800000 in
-- The two physical center families and the selected partner appear in the pairing types.
/-- Among six affine coefficients on a neighboring pair, the four center
tests and the interior midpoint test annihilate exactly the common
constant pressure. All five velocities belong to the actual assembled
homogeneous tensor space for any exterior side selection. -/
theorem stokesRectDiscontinuousAssembledPairKernel (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (e : I × Fin 4) (he : ¬ poissonRectangleIsBoundarySide M R e) :
    let f := poissonRectanglePartner M R e he
    ∃ (u v : Fin 2 → stokesZeroBoundaryVelocity Ω) (s : stokesZeroBoundaryVelocity Ω),
      (∀ {B : BoundaryData Ω} (tr : B.TraceFamily) (sides : Finset (I × Fin 4)),
        M.AreBoundarySides sides →
        (∀ a c, ((u a : stokesZeroBoundaryVelocity Ω) : StokesVelocity Ω) c ∈
          M.tensorTestSpace G₂ tr sides) ∧
        (∀ a c, ((v a : stokesZeroBoundaryVelocity Ω) : StokesVelocity Ω) c ∈
          M.tensorTestSpace G₂ tr sides) ∧
        ∀ c, (s : StokesVelocity Ω) c ∈ M.tensorTestSpace G₂ tr sides) ∧
      ∀ p q : Fin 3 → ℝ,
        let P := stokesRectPressurePairExpansion M e.1 f.1 p q
        ((∀ a, stokesPressureForm Ω P (u a) = 0) ∧
          (∀ a, stokesPressureForm Ω P (v a) = 0) ∧ stokesPressureForm Ω P s = 0) ↔
        p 1 = 0 ∧ p 2 = 0 ∧ q 1 = 0 ∧ q 2 = 0 ∧ p 0 = q 0 := by
  let f := poissonRectanglePartner M R e he
  have hne : f.1 ≠ e.1 := (poissonRectanglePartner_endpoints M R e he).2
  obtain ⟨u, hu, hU⟩ := centerRows_for_pair M e.1 f.1 hne
  obtain ⟨v, hv, hV⟩ := centerRows_for_pair M f.1 e.1 hne.symm
  obtain ⟨s, _, hs, hS⟩ := stokesRectDiscontinuousAssembledSideRows M R hreg e he
  refine ⟨u, v, s, fun tr sides h => ⟨hu tr sides, hv tr sides, hs tr sides h⟩, ?_⟩
  intro p q
  dsimp only
  have h₁ (a : Fin 2) : (8 / 9 : ℝ) * (![(M.cells e.1).height, (M.cells e.1).width] :
      Fin 2 → ℝ) a ≠ 0 := by
    fin_cases a
    · exact mul_ne_zero (by norm_num) (M.cells e.1).height_pos.ne'
    · exact mul_ne_zero (by norm_num) (M.cells e.1).width_pos.ne'
  have h₂ (a : Fin 2) : (8 / 9 : ℝ) * (![(M.cells f.1).height, (M.cells f.1).width] :
      Fin 2 → ℝ) a ≠ 0 := by
    fin_cases a
    · exact mul_ne_zero (by norm_num) (M.cells f.1).height_pos.ne'
    · exact mul_ne_zero (by norm_num) (M.cells f.1).width_pos.ne'
  have hV' (a : Fin 2) := (pressurePair_swap M e.1 f.1 p q).symm ▸ hV q p a
  have hS' := stokesRectSharedSidePairPressureForm M R e he s hS p q
  dsimp only at hS'
  have hL := (poissonRectangleSideLength_pos (M.cells e.1) e.2).ne'
  have hsign (a : Fin 4) : poissonRectangleSideNormalSign a ≠ 0 := by
    fin_cases a <;> norm_num [poissonRectangleSideNormalSign]
  constructor
  · rintro ⟨hU₀, hV₀, hS₀⟩
    have hp (a : Fin 2) : p a.succ = 0 := by
      have h := hU p q a
      rw [hU₀ a, neg_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (h₁ a)
    have hq (a : Fin 2) : q a.succ = 0 := by
      have h := hV' a
      rw [hV₀ a, neg_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (h₂ a)
    refine ⟨hp 0, hp 1, hq 0, hq 1, sub_eq_zero.mp ?_⟩
    rw [hS₀, hp, hq, add_zero, mul_zero, add_zero] at hS'
    exact (mul_eq_zero.mp hS'.symm).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (hsign _)) hL)
  · rintro ⟨hp₁, hp₂, hq₁, hq₂, hmean⟩
    have hp (a : Fin 2) : p a.succ = 0 := by
      fin_cases a
      · exact hp₁
      · exact hp₂
    have hq (a : Fin 2) : q a.succ = 0 := by
      fin_cases a
      · exact hq₁
      · exact hq₂
    refine ⟨fun a => neg_eq_zero.mp ?_, fun a => neg_eq_zero.mp ?_, ?_⟩
    · rw [hU, hp, mul_zero]
    · rw [hV', hq, mul_zero]
    · rw [hS', hp, hq, hmean, sub_self, add_zero, mul_zero, mul_zero, add_zero]

end

end ElmanSilvesterWathen.Chapter03
