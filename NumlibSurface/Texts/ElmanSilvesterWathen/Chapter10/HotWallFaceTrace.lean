/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Numlib.Analysis.Sobolev.Embedding.Domain
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PoiseuilleSquareTrace
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.Section01

/-!
# Elman, Silvester and Wathen, Chapter 10: Ramped hot-wall data on the open square faces

This module accompanies Chapter 10 of [elman2014finite]. A bounded lift of the open-face data with
separate limits along the two faces at each hot corner. Its denominator is positive in the open
square.
-/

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

private theorem hotWallFaceLift_partials {x : V} (hx : x ∈ (G : Set V)) :
    let a := (1 + x 0) / 2
    let b := 1 - x 1 ^ 2
    let s := 1 - x 0
    let d := hotWallDenominator x
    fderiv ℝ hotWallFaceLift x (EuclideanSpace.single 0 1) =
      (b / d) / 2 + a * (b / d ^ 2) ∧
    fderiv ℝ hotWallFaceLift x (EuclideanSpace.single 1 1) =
      a * ((-2 * x 1) * s / d ^ 2) := by
  intro a b s d
  let X : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  let Y : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hX := X.hasFDerivAt (x := x)
  have hY := Y.hasFDerivAt (x := x)
  let c (r : ℝ) := hasFDerivAt_const (𝕜 := ℝ) r x
  have hd : d ≠ 0 := (hotWallDenominator_pos_of_mem_square hx).ne'
  have hB := (c 1).sub (hY.pow 2)
  have hS := (c 1).sub hX
  have hA := ((c 1).add hX).const_mul ((2 : ℝ)⁻¹)
  have hD := hB.add hS
  have hI := (hasFDerivAt_inv hd).comp x hD
  have hF := hA.mul (hB.mul hI)
  have he : hotWallFaceLift = (fun y : V => (2 : ℝ)⁻¹ * (1 + y 0)) *
      ((fun y : V => 1 - y 1 ^ 2) * fun y : V => ((1 - y 1 ^ 2) + (1 - y 0))⁻¹) := by
    funext y
    simp only [hotWallFaceLift, hotWallDenominator, Pi.mul_apply, div_eq_mul_inv]
    ring
  change HasFDerivAt ((fun y : V => (2 : ℝ)⁻¹ * (1 + y 0)) *
    ((fun y : V => 1 - y 1 ^ 2) * fun y : V => ((1 - y 1 ^ 2) + (1 - y 0))⁻¹)) _ x at hF
  rw [← he] at hF
  rw [hF.fderiv]
  constructor <;>
    norm_num [X, Y, a, b, s, d, hotWallDenominator, Function.comp_apply, Pi.add_apply,
      Pi.sub_apply, Pi.mul_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      EuclideanSpace.coe_proj, PiLp.single_apply] <;>
    field_simp [show (1 - x 1 ^ 2 + (1 - x 0)) ≠ 0 from hd] <;> ring

private theorem hotWallFaceLift_partial_bound {x : V} (hx : x ∈ (G : Set V)) (j : Fin 2) :
    |fderiv ℝ hotWallFaceLift x (EuclideanSpace.single j 1)| ≤
      1 + 2 / hotWallDenominator x := by
  let a := (1 + x 0) / 2
  let b := 1 - x 1 ^ 2
  let s := 1 - x 0
  let d := hotWallDenominator x
  have hd : 0 < d := hotWallDenominator_pos_of_mem_square hx
  have hder := hotWallFaceLift_partials hx
  change x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1 at hx
  have ha₀ : 0 ≤ a := by dsimp [a]; linarith [hx.1.1]
  have ha₁ : a ≤ 1 := by dsimp [a]; linarith [hx.1.2]
  have hs : 0 ≤ s := sub_nonneg.mpr hx.1.2.le
  have hy : |x 1| ≤ 1 := abs_le.mpr ⟨hx.2.1.le, hx.2.2.le⟩
  have hb : 0 ≤ b := by
    dsimp [b]
    nlinarith only [sq_le_sq.mpr (show |x 1| ≤ |(1 : ℝ)| by simpa using hy)]
  have hbd : b ≤ d := by change b ≤ b + s; linarith only [hs]
  have hsd : s ≤ d := by change s ≤ b + s; linarith only [hb]
  have hratio {p : ℝ} (hp : p ≤ d) : p / d ^ 2 ≤ d⁻¹ := by
    rw [div_le_iff₀ (sq_pos_of_pos hd), pow_two, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
    exact hp
  have hB : b / d ≤ 1 := (div_le_one hd).2 hbd
  have hinv : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
  fin_cases j
  · have h : fderiv ℝ hotWallFaceLift x (EuclideanSpace.single 0 1) =
        (b / d) / 2 + a * (b / d ^ 2) := hder.1
    change |fderiv ℝ hotWallFaceLift x (EuclideanSpace.single 0 1)| ≤ _
    rw [h, abs_of_nonneg (by positivity)]
    have hm : a * (b / d ^ 2) ≤ d⁻¹ :=
      (mul_le_of_le_one_left (by positivity) ha₁).trans (hratio hbd)
    change (b / d) / 2 + a * (b / d ^ 2) ≤ 1 + 2 / d
    rw [div_eq_mul_inv 2 d]
    linarith only [hm, hB, hinv]
  · have h : fderiv ℝ hotWallFaceLift x (EuclideanSpace.single 1 1) =
        a * ((-2 * x 1) * s / d ^ 2) := hder.2
    change |fderiv ℝ hotWallFaceLift x (EuclideanSpace.single 1 1)| ≤ _
    rw [h, abs_mul, abs_of_nonneg ha₀, abs_div, abs_mul, abs_mul,
      abs_of_nonneg hs, abs_of_nonneg (sq_nonneg d), show |(-2 : ℝ)| = 2 by norm_num]
    rw [mul_assoc, mul_div_assoc,
      show |x 1| * s / d ^ 2 = |x 1| * (s / d ^ 2) by rw [mul_div_assoc]]
    calc
      _ ≤ 2 * (1 * (s / d ^ 2)) := by
        calc
          _ ≤ 2 * (|x 1| * (s / d ^ 2)) := mul_le_of_le_one_left (by positivity) ha₁
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (by positivity))
            (by norm_num)
      _ ≤ 2 / d := by
        rw [one_mul, div_eq_mul_inv 2 d]
        exact mul_le_mul_of_nonneg_left (hratio hsd) (by norm_num)
      _ ≤ 1 + 2 / hotWallDenominator x := by change 2 / d ≤ _; linarith

private theorem hotWall_norm_sub_planeVector_le (x : V) (a b : ℝ) :
    ‖x - planeVector a b‖ ≤ |x 0 - a| + |x 1 - b| := by
  have he : x - planeVector a b = planeVector (x 0 - a) (x 1 - b) := by
    apply PiLp.ext
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [PiLp.sub_apply, planeVector_zero_coord, planeVector_one_coord]
  rw [he, planeVector]
  refine (norm_add_le _ _).trans_eq ?_
  simp [norm_smul, PiLp.norm_single, Real.norm_eq_abs]

private theorem hotWall_inverse_denominator_le {x : V} (hx : x ∈ (G : Set V)) :
    (hotWallDenominator x)⁻¹ ≤
      ‖x - planeVector 1 1‖⁻¹ + ‖x - planeVector 1 (-1)‖⁻¹ := by
  change x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1 at hx
  have hn (b : ℝ) : 0 < ‖x - planeVector 1 b‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have h := congrArg (fun x : V => x 0) (sub_eq_zero.mp hz)
    simp only [planeVector_zero_coord] at h
    exact hx.1.2.ne h
  have hx₀ : x 0 - 1 ≤ 0 := by linarith [hx.1.2]
  by_cases hy : 0 ≤ x 1
  · have h : ‖x - planeVector 1 1‖ ≤ hotWallDenominator x := by
      refine (hotWall_norm_sub_planeVector_le x 1 1).trans ?_
      rw [abs_of_nonpos hx₀, abs_of_nonpos (sub_nonpos.mpr hx.2.2.le)]
      unfold hotWallDenominator
      nlinarith only [mul_nonneg hy (sub_nonneg.mpr hx.2.2.le)]
    exact (inv_le_inv₀ (hotWallDenominator_pos_of_mem_square hx) (hn 1)).2 h |>.trans
      (le_add_of_nonneg_right (inv_nonneg.mpr (norm_nonneg _)))
  · have h : ‖x - planeVector 1 (-1)‖ ≤ hotWallDenominator x := by
      refine (hotWall_norm_sub_planeVector_le x 1 (-1)).trans ?_
      rw [abs_of_nonpos hx₀, abs_of_nonneg (sub_nonneg.mpr hx.2.1.le)]
      unfold hotWallDenominator
      nlinarith only [mul_nonneg (neg_nonneg.mpr (le_of_not_ge hy))
        (show 0 ≤ 1 + x 1 by linarith [hx.2.1])]
    exact (inv_le_inv₀ (hotWallDenominator_pos_of_mem_square hx) (hn (-1))).2 h |>.trans
      (le_add_of_nonneg_left (inv_nonneg.mpr (norm_nonneg _)))

set_option maxHeartbeats 1500000 in
-- Translate the radial integrability theorem into the two physical corner coordinates.
private theorem hotWall_cornerWeight_memLp {p : ℝ≥0∞} (hp₀ : 1 ≤ p) (hp : p < 2)
    {b : ℝ} (hb : b ∈ Icc (-1 : ℝ) 1) :
    MemLp (fun x : V => ‖x - planeVector 1 b‖⁻¹) p (volume.restrict (G : Set V)) := by
  have hp_top : p ≠ ⊤ := (hp.trans (by norm_num)).ne
  have hp_zero : p ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hpr : p.toReal < 2 := by
    exact_mod_cast (ENNReal.toReal_lt_toReal hp_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).2 hp
  let U := Metric.ball (0 : V) 5
  have hmeas : AEStronglyMeasurable (fun x : V => ‖x‖⁻¹) (volume.restrict U) :=
    measurable_norm.inv.aestronglyMeasurable
  have hI : IntegrableOn (fun x : V => ‖x‖ ^ (-p.toReal)) U :=
    integrableOn_norm_rpow_ball_zero (μ := (volume : Measure V))
      (by simp) (by simp; linarith) 5
  have hL : MemLp (fun x : V => ‖x‖⁻¹) p (volume.restrict U) := by
    apply (memLp_norm_rpow_iff hmeas hp_zero hp_top).1
    rw [ENNReal.div_self hp_zero hp_top, memLp_one_iff_integrable]
    refine hI.congr_fun (fun x _ => ?_) measurableSet_ball
    change ‖x‖ ^ (-p.toReal) = ‖‖x‖⁻¹‖ ^ p.toReal
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
  let c := planeVector 1 b
  let F : V → V := fun x => x + -c
  have hpM : MeasurePreserving F := measurePreserving_add_right (volume : Measure V) (-c)
  have hs : (G : Set V) ⊆ F ⁻¹' U := by
    intro x hx
    change x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1 at hx
    have ha : |x 0 - 1| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    have hy : |x 1 - b| ≤ 2 := abs_le.mpr
      ⟨by linarith [hx.2.1, hb.2], by linarith [hx.2.2, hb.1]⟩
    have hdist : ‖x - planeVector 1 b‖ < 5 :=
      (hotWall_norm_sub_planeVector_le x 1 b).trans_lt (by linarith only [ha, hy])
    have hnear : dist (F x) (0 : V) < (5 : ℝ) := by
      simpa only [dist_zero_right, F, ← sub_eq_add_neg, c] using hdist
    exact (Metric.mem_ball.mpr hnear : F x ∈ U)
  have h := (hL.comp_measurePreserving (hpM.restrict_preimage measurableSet_ball)).mono_measure
    (Measure.restrict_mono hs le_rfl)
  change MemLp (fun x : V => ‖x + -c‖⁻¹) p (volume.restrict (G : Set V)) at h
  simpa only [← sub_eq_add_neg, c] using h

set_option maxHeartbeats 1600000 in
-- Use the two independent corner centers in the radial integrability estimate.
/-- The bounded hot-wall lift belongs to the physical $W^{1,p}$ spaces for
$1 ≤ p < 2$. Its first derivatives are dominated by the sum of the inverse
distances to the two hot corners. -/
theorem hotWallFaceLift_memW1p {p : ℝ≥0∞} (hp₀ : 1 ≤ p) (hp : p < 2) :
    MemSobolevMultiIndex (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis hotWallFaceLift
      1 p G volume := by
  let : Fact (1 ≤ p) := ⟨hp₀⟩
  let : IsFiniteMeasure (volume.restrict (G : Set V)) :=
    squareStokesBoundaryData.isFiniteMeasure_volume_restrict
  let μG := volume.restrict (G : Set V)
  have hC : ContDiffOn ℝ 1 hotWallFaceLift (G : Set V) := hotWallFaceLift_contDiffOn
  have hm := squareStokesDomain.isOpen.measurableSet
  have hu : MemLp hotWallFaceLift p μG := by
    apply MemLp.of_bound (hC.continuousOn.aestronglyMeasurable hm) 1
    filter_upwards [ae_restrict_mem hm] with x hx
    have hh := hotWallFaceLift_mem_unitInterval hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hh.1] using hh.2
  have h₁ := hotWall_cornerWeight_memLp hp₀ hp (b := 1) (by norm_num)
  have h₂ := hotWall_cornerWeight_memLp hp₀ hp (b := -1) (by norm_num)
  have hW : MemLp (fun x : V => 1 + 2 * (‖x - planeVector 1 1‖⁻¹ +
      ‖x - planeVector 1 (-1)‖⁻¹)) p μG :=
    (memLp_const (1 : ℝ)).add ((h₁.add h₂).const_mul 2)
  have hd (j : Fin 2) : MemLp (fun x => fderiv ℝ hotWallFaceLift x (EuclideanSpace.single j 1))
      p μG := by
    have hm' : AEStronglyMeasurable
        (fun x => fderiv ℝ hotWallFaceLift x (EuclideanSpace.single j 1)) μG :=
      ((hC.continuousOn_fderiv_of_isOpen squareStokesDomain.isOpen (by decide)).clm_apply
        continuousOn_const).aestronglyMeasurable hm
    refine hW.mono' hm' ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    change ‖fderiv ℝ hotWallFaceLift x (EuclideanSpace.single j 1)‖ ≤ _
    rw [Real.norm_eq_abs]
    refine (hotWallFaceLift_partial_bound hx j).trans ?_
    rw [div_eq_mul_inv]
    have h := mul_le_mul_of_nonneg_left (hotWall_inverse_denominator_le hx)
      (by norm_num : 0 ≤ (2 : ℝ))
    linarith only [h]
  exact SobolevEuclidean.memSobolevMultiIndex_one_of_forall hu hd
    (fun j => hC.hasWeakIteratedLineDerivOn_single G j)


end
end ElmanSilvesterWathen.Chapter10
