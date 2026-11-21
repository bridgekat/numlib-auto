/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section01

/-! # Ramped hot-wall data on the open square faces -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter10

open Chapter03

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => squareStokesDomain

private def hotWallDenominator (x : V) : ℝ := (1 - x 1 ^ 2) + (1 - x 0)

/-- A bounded lift of the open-face data with separate limits along the two
faces at each hot corner. Its denominator is positive in the open square. -/
def hotWallFaceLift (x : V) : ℝ :=
  ((1 + x 0) / 2) * ((1 - x 1 ^ 2) / hotWallDenominator x)

private theorem hotWallDenominator_pos_of_mem_square {x : V} (hx : x ∈ (G : Set V)) :
    0 < hotWallDenominator x := by
  change x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1 at hx
  have hy : x 1 ^ 2 < 1 := by
    have h := mul_pos (sub_pos.mpr hx.2.2) (show 0 < 1 + x 1 by linarith [hx.2.1])
    nlinarith only [h]
  unfold hotWallDenominator
  linarith only [hy, hx.1.2]

/-- The explicit lift is smooth throughout the physical cavity interior. -/
theorem hotWallFaceLift_contDiffOn {k : WithTop ℕ∞} :
    ContDiffOn ℝ k hotWallFaceLift (G : Set V) := by
  have h₀ : ContDiffOn ℝ k (fun x : V => x 0) (G : Set V) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have h₁ : ContDiffOn ℝ k (fun x : V => x 1) (G : Set V) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  have hn : ContDiffOn ℝ k (fun x : V => 1 - x 1 ^ 2) (G : Set V) :=
    contDiffOn_const.sub (h₁.pow 2)
  have hd : ContDiffOn ℝ k hotWallDenominator (G : Set V) :=
    hn.add (contDiffOn_const.sub h₀)
  exact (contDiffOn_const.add h₀ |>.div_const 2).mul
    (hn.div hd fun x hx => (hotWallDenominator_pos_of_mem_square hx).ne')

/-- The reference lift is bounded between the two wall values on the physical interior. -/
theorem hotWallFaceLift_mem_unitInterval {x : V} (hx : x ∈ (G : Set V)) :
    hotWallFaceLift x ∈ Icc (0 : ℝ) 1 := by
  have hd := hotWallDenominator_pos_of_mem_square hx
  change x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1 at hx
  have hy : 0 ≤ 1 - x 1 ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hx.2.2.le)
      (show 0 ≤ 1 + x 1 by linarith [hx.2.1])
    nlinarith only [h]
  have hq : (1 - x 1 ^ 2) / hotWallDenominator x ≤ 1 := by
    apply (div_le_iff₀ hd).2
    unfold hotWallDenominator
    linarith only [hx.1.2]
  have hnon : 0 ≤ (1 + x 0) / 2 := by linarith [hx.1.1]
  refine ⟨mul_nonneg hnon (div_nonneg hy hd.le), ?_⟩
  exact (mul_le_of_le_one_right hnon hq).trans (by linarith [hx.1.2])

private theorem hotWallDenominator_pos_of_face {x : V}
    (hx : x ∈ example_10_1_2.essentialFaces) : 0 < hotWallDenominator x := by
  change x ∈ squareOpenFace 1 (-1) ∪ squareOpenFace 1 1 ∪
    squareOpenFace 0 (-1) ∪ squareOpenFace 0 1 at hx
  rcases hx with ((hx | hx) | hx) | hx
  · rcases hx with ⟨hy, hx⟩
    change x 0 ∈ Ioo (-1 : ℝ) 1 at hx
    simp only [hotWallDenominator, hy]
    nlinarith only [hx.2]
  · rcases hx with ⟨hy, hx⟩
    change x 0 ∈ Ioo (-1 : ℝ) 1 at hx
    simp only [hotWallDenominator, hy]
    nlinarith only [hx.2]
  · rcases hx with ⟨hx, hy⟩
    change x 1 ∈ Ioo (-1 : ℝ) 1 at hy
    have h := mul_pos (sub_pos.mpr hy.2) (show 0 < 1 + x 1 by linarith [hy.1])
    simp only [hotWallDenominator, hx]
    nlinarith only [h]
  · rcases hx with ⟨hx, hy⟩
    change x 1 ∈ Ioo (-1 : ℝ) 1 at hy
    have h := mul_pos (sub_pos.mpr hy.2) (show 0 < 1 + x 1 by linarith [hy.1])
    simp only [hotWallDenominator, hx]
    nlinarith only [h]

/-- The lift realizes the exact hot/cold values on the physical open faces. -/
theorem hotWallFaceLift_boundary {x : V} (hx : x ∈ example_10_1_2.essentialFaces) :
    ContinuousAt hotWallFaceLift x ∧ hotWallFaceLift x = example_10_1_2.steadyBoundary x := by
  have hd := hotWallDenominator_pos_of_face hx
  have h₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt (x := x)
  have h₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt (x := x)
  have hn : ContinuousAt (fun x : V => 1 - x 1 ^ 2) x :=
    continuousAt_const.sub (h₁.pow 2)
  have he : ContinuousAt hotWallDenominator x := hn.add (continuousAt_const.sub h₀)
  refine ⟨(continuousAt_const.add h₀ |>.div_const 2).mul (hn.div he hd.ne'), ?_⟩
  change x ∈ squareOpenFace 1 (-1) ∪ squareOpenFace 1 1 ∪
    squareOpenFace 0 (-1) ∪ squareOpenFace 0 1 at hx
  change hotWallFaceLift x = (squareOpenFace 0 1).indicator (fun _ => 1) x
  rcases hx with ((hx | hx) | hx) | hx
  · have hx₀ : x 0 < 1 := hx.2.2
    have hn : x ∉ squareOpenFace 0 1 := fun h => hx₀.ne h.1
    rw [Set.indicator_of_notMem hn]
    norm_num [hotWallFaceLift, hx.1]
  · have hx₀ : x 0 < 1 := hx.2.2
    have hn : x ∉ squareOpenFace 0 1 := fun h => hx₀.ne h.1
    rw [Set.indicator_of_notMem hn]
    norm_num [hotWallFaceLift, hx.1]
  · have hn : x ∉ squareOpenFace 0 1 := fun h => by linarith only [hx.1, h.1]
    rw [Set.indicator_of_notMem hn]
    norm_num [hotWallFaceLift, hx.1]
  · rw [Set.indicator_of_mem hx]
    have hh : hotWallDenominator x = 1 - x 1 ^ 2 := by
      rw [hotWallDenominator, hx.1, sub_self, add_zero]
    rw [hotWallFaceLift, hh, hx.1, div_self (hh ▸ hd.ne')]
    norm_num

/-- The hot-wall problem is posed with bounded spatial slices, classical
equations in the interior, and one-sided traces on the open faces. -/
def hotWallSolutionClass (τ : ℝ) (u a : ℝ → V → ℝ) : Prop :=
  equation_10_5 (G : Set V) τ example_10_1_2.diffusivity example_10_1_2.wind u a ∧
    equation_10_6 squareStokesSurface ∅ τ example_10_1_2.steadyBoundary u ∧
    ∀ t ∈ Icc 0 τ, ∃ C : ℝ, ∀ x ∈ (G : Set V), |u t x| ≤ C

private theorem hotWall_mem_squareClosure {a b : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) :
    planeVector a b ∈ closure (G : Set V) := by
  let I := Ioo (-1 : ℝ) 1
  let F (x : ℝ × ℝ) := planeVector x.1 x.2
  have hcont : Continuous F := by
    unfold F planeVector
    fun_prop
  have hmap : MapsTo F (I ×ˢ I) (G : Set V) := by
    intro x hx
    change (planeVector x.1 x.2 0 ∈ I ∧ planeVector x.1 x.2 1 ∈ I)
    change x.1 ∈ I ∧ x.2 ∈ I at hx
    simpa only [planeVector_zero_coord, planeVector_one_coord] using hx
  apply closure_mono hmap.image_subset
  apply image_closure_subset_closure_image hcont
  refine ⟨(a, b), ?_, rfl⟩
  change (a, b) ∈ closure (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)
  rw [closure_prod_eq, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  exact ⟨ha, hb⟩

set_option maxHeartbeats 1400000 in
-- Compare the actual arclength representatives on two open faces at their common endpoint.
/-- At every positive time the hot-wall datum has no continuous lifting on
the closed square, even if the boundary values are imposed in arclength. -/
theorem hotWall_not_continuous_lifting {t : ℝ} (ht : 0 < t) {u : V → ℝ}
    (hu : ContinuousOn u (closure (G : Set V)))
    (hboundary : u =ᵐ[squareStokesArclength] example_10_1_2.boundary t) : False := by
  let I := Ioo (-1 : ℝ) 1
  let J := Icc (-1 : ℝ) 1
  let right := planeVector 1
  let top := fun s => planeVector s 1
  have hrC : Continuous right := by unfold right planeVector; fun_prop
  have htC : Continuous top := by unfold top planeVector; fun_prop
  have hσ : ∀ᵐ x ∂squareStokesArclength, u x = example_10_1_2.boundary t x := hboundary
  rw [squareStokesArclength, ae_add_measure_iff, ae_add_measure_iff, ae_add_measure_iff] at hσ
  have hr : ∀ᵐ s ∂volume.restrict I, u (right s) = example_10_1_2.boundary t (right s) :=
    ae_of_ae_map hrC.measurable.aemeasurable hσ.1.1.2
  have htop : ∀ᵐ s ∂volume.restrict I, u (top s) = example_10_1_2.boundary t (top s) :=
    ae_of_ae_map htC.measurable.aemeasurable hσ.2
  have hI : MeasurableSet I := measurableSet_Ioo
  have heR : (u ∘ right) =ᵐ[volume.restrict I] fun _ => boundaryRamp 5 t := by
    filter_upwards [hr, ae_restrict_mem hI] with s hs hsi
    change u (right s) = _
    rw [hs]
    have hm : right s ∈ squareOpenFace 0 1 := by
      change planeVector 1 s 0 = 1 ∧ planeVector 1 s 1 ∈ I
      simp only [planeVector_zero_coord, planeVector_one_coord, true_and]
      exact hsi
    change boundaryRamp 5 t * (squareOpenFace 0 1).indicator (fun _ => 1) (right s) = _
    rw [Set.indicator_of_mem hm, mul_one]
  have heT : (u ∘ top) =ᵐ[volume.restrict I] fun _ => (0 : ℝ) := by
    filter_upwards [htop, ae_restrict_mem hI] with s hs hsi
    change u (top s) = _
    rw [hs]
    have hm : top s ∉ squareOpenFace 0 1 := by
      intro hh
      exact hsi.2.ne (by simpa only [top, planeVector_zero_coord] using hh.1)
    change boundaryRamp 5 t * (squareOpenFace 0 1).indicator (fun _ => 1) (top s) = _
    rw [Set.indicator_of_notMem hm, mul_zero]
  have hR : ContinuousOn (u ∘ right) J :=
    hu.comp hrC.continuousOn (fun s hs => hotWall_mem_squareClosure (by norm_num) hs)
  have hT : ContinuousOn (u ∘ top) J :=
    hu.comp htC.continuousOn (fun s hs => hotWall_mem_squareClosure hs (by norm_num))
  have hc : J = closure I := (closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)).symm
  have href := (Measure.eqOn_Ioo_of_ae_eq volume heR (hR.mono Ioo_subset_Icc_self)
    continuousOn_const).of_subset_closure hR continuousOn_const Ioo_subset_Icc_self hc.subset
  have htop' := (Measure.eqOn_Ioo_of_ae_eq volume heT (hT.mono Ioo_subset_Icc_self)
    continuousOn_const).of_subset_closure hT continuousOn_const Ioo_subset_Icc_self hc.subset
  have h₁ : 1 ∈ J := by norm_num [J]
  have hright : u (planeVector 1 1) = boundaryRamp 5 t := href h₁
  have hzero : u (planeVector 1 1) = 0 := htop' h₁
  have hpos : 0 < boundaryRamp 5 t := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  exact hpos.ne' (hright.symm.trans hzero)

private theorem hotWall_measurableSet_face (i : Fin 2) (a : ℝ) :
    MeasurableSet (squareOpenFace i a) :=
  ((EuclideanSpace.proj i).continuous.measurable (measurableSet_singleton _)).inter
    ((EuclideanSpace.proj (1 - i)).continuous.measurable measurableSet_Ioo)

private theorem hotWall_ae_mem_openFaces :
    ∀ᵐ x ∂squareStokesArclength, x ∈ example_10_1_2.essentialFaces := by
  let I := Ioo (-1 : ℝ) 1
  have hm : MeasurableSet example_10_1_2.essentialFaces :=
    (((hotWall_measurableSet_face 1 (-1)).union (hotWall_measurableSet_face 1 1)).union
      (hotWall_measurableSet_face 0 (-1))).union (hotWall_measurableSet_face 0 1)
  have he (p : ℝ → V) (hp : Continuous p)
      (h : MapsTo p I example_10_1_2.essentialFaces) :
      ∀ᵐ x ∂(volume.restrict I).map p, x ∈ example_10_1_2.essentialFaces :=
    (ae_map_iff hp.measurable.aemeasurable hm).2
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => h hs)
  simp only [squareStokesArclength, ae_add_measure_iff]
  refine ⟨⟨⟨he _ (by unfold planeVector; fun_prop) ?_,
    he _ (by unfold planeVector; fun_prop) ?_⟩,
    he _ (by unfold planeVector; fun_prop) ?_⟩,
    he _ (by unfold planeVector; fun_prop) ?_⟩
  · intro s hs
    apply Or.inl ∘ Or.inr
    change planeVector (-1) s 0 = -1 ∧ planeVector (-1) s 1 ∈ I
    simpa only [planeVector_zero_coord, planeVector_one_coord, true_and] using hs
  · intro s hs
    right
    change planeVector 1 s 0 = 1 ∧ planeVector 1 s 1 ∈ I
    simpa only [planeVector_zero_coord, planeVector_one_coord, true_and] using hs
  · intro s hs
    left
    left
    left
    change planeVector s (-1) 1 = -1 ∧ planeVector s (-1) 0 ∈ I
    simpa only [planeVector_zero_coord, planeVector_one_coord, true_and] using hs
  · intro s hs
    left
    left
    right
    change planeVector s 1 1 = 1 ∧ planeVector s 1 0 ∈ I
    simpa only [planeVector_zero_coord, planeVector_one_coord, true_and] using hs

/-- The explicit lift attains the prescribed ramped data in the open-face
trace interpretation of Equation (10.6). -/
theorem hotWallFaceLift_ramp_satisfies_equation_10_6 (τ : ℝ) :
    equation_10_6 squareStokesSurface ∅ τ example_10_1_2.steadyBoundary
      (fun t x => boundaryRamp 5 t * hotWallFaceLift x) := by
  intro t _
  constructor
  · change ∀ᵐ x ∂squareStokesArclength.restrict (∅ : Set V)ᶜ,
      ContinuousWithinAt (fun x => boundaryRamp 5 t * hotWallFaceLift x)
        (insert x (G : Set V)) x ∧ _
    rw [compl_empty, Measure.restrict_univ]
    filter_upwards [hotWall_ae_mem_openFaces] with x hx
    obtain ⟨hc, he⟩ := hotWallFaceLift_boundary hx
    exact ⟨(continuousAt_const.mul hc).continuousWithinAt, congrArg (boundaryRamp 5 t * ·) he⟩
  · refine ⟨fderiv ℝ (fun x => boundaryRamp 5 t * hotWallFaceLift x), fun _ _ => rfl, ?_⟩
    simp only [Measure.restrict_empty, ae_zero, Filter.eventually_bot]

end
end ElmanSilvesterWathen.Chapter10
