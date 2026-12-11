/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Domain.Affine
import Numlib.Analysis.Sobolev.Extension.Reflection
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.Section02

/-!
# Elman, Silvester and Wathen, Chapter 8: One-sided Sobolev traces in the Blasius slit channel

This module accompanies Chapter 8 of [elman2014finite]. The physical open channel after the plate
has been removed.
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "C" => rectangularCavity 6 1

/-- The physical open channel after the plate has been removed. -/
def blasiusOpens : Opens V := ⟨blasiusDomain, isOpen_blasiusDomain⟩

/-- The linear isometry orienting the reference half toward its physical fluid side. -/
def blasiusHalfLinear (side : PlateSide) : V ≃ₗᵢ[ℝ] V :=
  match side with
  | .upper => LinearIsometryEquiv.refl ℝ V
  | .lower => hyperplaneReflection (EuclideanSpace.single 1 1)

/-- The two unit-speed charts map the reference rectangle to the upper and
lower portions of the physical channel. Each maps the reference bottom wall
onto the line containing the slit. -/
def blasiusHalfChart (side : PlateSide) (x : V) : V :=
  blasiusHalfLinear side x + planeVector (-1) 0

private theorem blasiusHalfLinear_coordinates (x : V) :
    blasiusHalfLinear .lower x 0 = x 0 ∧ blasiusHalfLinear .lower x 1 = -x 1 := by
  let e₀ : V := EuclideanSpace.single 0 1
  let e₁ : V := EuclideanSpace.single 1 1
  have hx : x = planeVector (x 0) (x 1) := by
    apply PiLp.ext
    exact Fin.forall_fin_two.mpr ⟨(planeVector_zero_coord _ _).symm,
      (planeVector_one_coord _ _).symm⟩
  have h₀ : blasiusHalfLinear .lower e₀ = e₀ := by
    apply hyperplaneReflection_apply_of_inner_eq_zero
    simp [e₀, EuclideanSpace.inner_single_right]
  have h₁ : blasiusHalfLinear .lower e₁ = -e₁ := hyperplaneReflection_apply_self _
  have he : blasiusHalfLinear .lower x = planeVector (x 0) (-x 1) := by
    conv_lhs => rw [hx]
    change blasiusHalfLinear .lower (x 0 • e₀ + x 1 • e₁) = x 0 • e₀ + (-x 1) • e₁
    rw [map_add, map_smul, map_smul, h₀, h₁, smul_neg, neg_smul]
  rw [he]
  exact ⟨planeVector_zero_coord _ _, planeVector_one_coord _ _⟩

/-- Both charts preserve horizontal distances and carry positive reference
height to the corresponding side of the plate. -/
theorem blasiusHalfChart_coordinates (side : PlateSide) (x : V) :
    blasiusHalfChart side x 0 = x 0 - 1 ∧
    blasiusHalfChart side x 1 = match side with | .upper => x 1 | .lower => -x 1 := by
  cases side
  · simp [blasiusHalfChart, blasiusHalfLinear, PiLp.add_apply, sub_eq_add_neg]
  · simp [blasiusHalfChart, PiLp.add_apply, (blasiusHalfLinear_coordinates x).1,
      (blasiusHalfLinear_coordinates x).2, sub_eq_add_neg]

/-- Both charts are Euclidean isometries, including on each wall. -/
theorem blasiusHalfChart_isometry (side : PlateSide) : Isometry (blasiusHalfChart side) :=
  (isometry_add_right (planeVector (-1) 0)).comp (blasiusHalfLinear side).isometry

/-- The interior of each reference half lies in the actual slit domain. -/
theorem blasiusHalfChart_mapsTo (side : PlateSide) :
    MapsTo (blasiusHalfChart side) (C : Set V) blasiusDomain := by
  intro x hx
  change x 0 ∈ Ioo (0 : ℝ) 6 ∧ x 1 ∈ Ioo (0 : ℝ) 1 at hx
  have h := blasiusHalfChart_coordinates side x
  change (blasiusHalfChart side x 0 ∈ Ioo (-1 : ℝ) 5 ∧
      blasiusHalfChart side x 1 ∈ Ioo (-1 : ℝ) 1) ∧
    ¬ (blasiusHalfChart side x 0 ∈ Icc (0 : ℝ) 5 ∧ blasiusHalfChart side x 1 = 0)
  rw [h.1, h.2]
  have hx₀ : x 0 - 1 ∈ Ioo (-1 : ℝ) 5 := ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  cases side
  · exact ⟨⟨hx₀, ⟨by linarith [hx.2.1], hx.2.2⟩⟩, fun hz => hx.2.1.ne' hz.2⟩
  · exact ⟨⟨hx₀, ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩⟩,
      fun hz => hx.2.1.ne' (neg_eq_zero.mp hz.2)⟩

set_option maxHeartbeats 1300000 in
-- Affine invariance transports the Sobolev representative before restriction.
/-- Restrict a physical $H^k$ class to the chosen half and express it in the
reference coordinates. The same construction works for velocity and pressure. -/
theorem blasiusHalf_exists_sobolevPullback (side : PlateSide) {k : ℕ}
    (u : SobolevEuclidean 2 k 2 blasiusOpens) :
    ∃ v : SobolevEuclidean 2 k 2 C, fn v =ᵐ[volume.restrict (C : Set V)]
      fun x => fn u (blasiusHalfChart side x) := by
  let A := (blasiusHalfLinear side).toContinuousLinearEquiv
  have h := memSobolev_comp_affine A (planeVector (-1) 0) (memSobolev_fn u)
  have hsub : C ≤ affinePreimage A (planeVector (-1) 0) blasiusOpens := by
    intro x hx
    exact blasiusHalfChart_mapsTo side hx
  exact ((h.mono_set hsub).memSobolevMultiIndex
    (b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex

/-- Sobolev pullback to the reference rectangle from the selected fluid side. -/
def blasiusHalfPullback (side : PlateSide) {k : ℕ}
    (u : SobolevEuclidean 2 k 2 blasiusOpens) : SobolevEuclidean 2 k 2 C :=
  Classical.choose (blasiusHalf_exists_sobolevPullback side u)

/-- The trace construction starts from the restriction of the actual volume class. -/
theorem blasiusHalfPullback_fn (side : PlateSide) {k : ℕ}
    (u : SobolevEuclidean 2 k 2 blasiusOpens) :
    fn (blasiusHalfPullback side u) =ᵐ[volume.restrict (C : Set V)]
      fun x => fn u (blasiusHalfChart side x) :=
  Classical.choose_spec (blasiusHalf_exists_sobolevPullback side u)

private theorem halfWidth_pos : 0 < (6 : ℝ) := by norm_num
private theorem halfHeight_pos : 0 < (1 : ℝ) := zero_lt_one

local notation "T" => rectangularCavity_traceFamily halfWidth_pos halfHeight_pos
local notation "σ" => rectangularCavityArclength 6 1

/-- The plate occupies the reference bottom wall over the physical
horizontal interval $(0,5)$. -/
def blasiusReferencePlate : Set V := {x | x 1 = 0 ∧ x 0 ∈ Ioo (1 : ℝ) 6}

/-- The labelled plate arclength measures push forward to the same physical
line measure. Each measures a different one-sided trace. -/
theorem blasiusPlate_arclength (side : PlateSide) :
    (Measure.restrict σ blasiusReferencePlate).map (blasiusHalfChart side) =
      (volume.restrict (Ioo (1 : ℝ) 6)).map (fun x => planeVector (x - 1) 0) := by
  let F := CavityWall.bottom.face 6 1
  have hsub : blasiusReferencePlate ⊆ F := by
    rintro x ⟨hx, hlo, hhi⟩
    exact ⟨hx, by linarith, hhi⟩
  have he : Measure.restrict σ blasiusReferencePlate =
      (CavityWall.bottom.arclength 6 1).restrict blasiusReferencePlate := by
    rw [← rectangularCavityArclength_restrict_face halfWidth_pos halfHeight_pos CavityWall.bottom,
      Measure.restrict_restrict_of_subset hsub]
  have hm : MeasurableSet blasiusReferencePlate :=
    ((EuclideanSpace.proj 1).continuous.measurable (measurableSet_singleton _)).inter
      ((EuclideanSpace.proj 0).continuous.measurable measurableSet_Ioo)
  let f := CavityWall.bottom.param 6 1
  have hf : Measurable f := (CavityWall.bottom.isometry_param 6 1).continuous.measurable
  have hpre : f ⁻¹' blasiusReferencePlate = Ioo (1 : ℝ) 6 := by
    ext x
    simp [f, CavityWall.param, blasiusReferencePlate]
  have hrestrict : (CavityWall.bottom.arclength 6 1).restrict blasiusReferencePlate =
      (volume.restrict (Ioo (1 : ℝ) 6)).map f := by
    rw [CavityWall.arclength, Measure.restrict_map hf hm, hpre]
    rw [show CavityWall.bottom.length 6 1 = 6 from rfl,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1))]
  rw [he, hrestrict, Measure.map_map (blasiusHalfChart_isometry side).continuous.measurable hf]
  congr 1
  funext x
  apply PiLp.ext
  have h := blasiusHalfChart_coordinates side (planeVector x 0)
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simpa only [Function.comp_apply, f, CavityWall.param, planeVector_zero_coord] using h.1
  · cases side <;> simpa only [Function.comp_apply, f, CavityWall.param,
      planeVector_one_coord, neg_zero] using h.2

/-- The normalized bottom normal is pushed to the independently oriented
physical outward normal on the chosen plate face. -/
theorem blasiusHalfLinear_plateNormal (side : PlateSide) :
    blasiusHalfLinear side CavityWall.bottom.normal = plateOutwardNormal side := by
  have h : CavityWall.bottom.normal = -EuclideanSpace.single 1 1 := by
    apply PiLp.ext
    exact Fin.forall_fin_two.mpr ⟨by simp [CavityWall.normal], by simp [CavityWall.normal]⟩
  rw [h]
  cases side
  · change -EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = EuclideanSpace.single 1 (-1)
    apply PiLp.ext
    exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
  · rw [map_neg]
    change -hyperplaneReflection (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 1 1) = _
    rw [hyperplaneReflection_apply_self, neg_neg]
    rfl

/-- The one-sided velocity and pressure traces on the plate, with the fluid
side carried as a label and the face measure expressed in its reference chart. -/
def blasiusSlitTraces (side : PlateSide) (u : StokesVelocity blasiusOpens)
    (p : SobolevEuclidean 2 1 2 blasiusOpens) :
    StokesBoundaryValues (Measure.restrict σ blasiusReferencePlate) ×
      Lp ℝ 2 (Measure.restrict σ blasiusReferencePlate) :=
  (stokesBoundaryTrace C T blasiusReferencePlate
    (WithLp.toLp 2 fun i => blasiusHalfPullback side (u i)),
    Chapter01.poissonBoundaryTrace T blasiusReferencePlate (blasiusHalfPullback side p))

/-- On each side, the pressure trace agrees with the continuous representative
up to and including that fluid side of the slit. -/
theorem blasiusSlitTraces_pressure_ae_eq (side : PlateSide) (u : StokesVelocity blasiusOpens)
    (p : SobolevEuclidean 2 1 2 blasiusOpens) {f : V → ℝ}
    (hrep : fn (blasiusHalfPullback side p) =ᵐ[volume.restrict (C : Set V)] f)
    (hf : ContinuousOn f (closure (C : Set V))) :
    ((blasiusSlitTraces side u p).2 : V → ℝ)
      =ᵐ[Measure.restrict σ blasiusReferencePlate] f :=
  (Chapter01.poissonBoundaryTrace_ae_eq T blasiusReferencePlate _).trans
    (ae_mono Measure.restrict_le_self ((T).traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ hrep hf))


/-- On each side, the velocity trace agrees with any continuous representative
on the closure of that half. -/
theorem blasiusSlitTraces_velocity_ae_eq (side : PlateSide) (u : StokesVelocity blasiusOpens)
    (p : SobolevEuclidean 2 1 2 blasiusOpens) (i : Fin 2) {f : V → ℝ}
    (hrep : fn (blasiusHalfPullback side (u i)) =ᵐ[volume.restrict (C : Set V)] f)
    (hf : ContinuousOn f (closure (C : Set V))) :
    ((blasiusSlitTraces side u p).1 i : V → ℝ)
      =ᵐ[Measure.restrict σ blasiusReferencePlate] f :=
  (Chapter01.poissonBoundaryTrace_ae_eq T blasiusReferencePlate _).trans
    (ae_mono Measure.restrict_le_self ((T).traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ hrep hf))

/-- Express the plate, inlet, parallel wall, and natural outlet data on their
actual one-sided Sobolev traces. The right reference normal is horizontal, so
the corresponding viscous traction uses the physical velocity components. -/
def blasiusSlitBoundaryConditions (ν : ℝ)
    (u : Fin 2 → SobolevEuclidean 2 2 2 blasiusOpens)
    (p : SobolevEuclidean 2 1 2 blasiusOpens) : Prop :=
  ∀ side : PlateSide,
    let U := fun i => blasiusHalfPullback side (u i)
    let V₀ := stokesVelocityOfH2 C U
    let P := blasiusHalfPullback side p
    stokesBoundaryTrace C T blasiusReferencePlate V₀ = 0 ∧
    (∀ i, (stokesBoundaryTrace C T (CavityWall.left.face 6 1) V₀ i : V → ℝ)
      =ᵐ[Measure.restrict σ (CavityWall.left.face 6 1)] fun _ => blasiusFreeStream i) ∧
    (∀ i, (stokesBoundaryTrace C T (CavityWall.top.face 6 1) V₀ i : V → ℝ)
      =ᵐ[Measure.restrict σ (CavityWall.top.face 6 1)] fun _ => blasiusFreeStream i) ∧
    ∀ i, (stokesViscousTractionOfH2 C T ν U P i : V → ℝ)
      =ᵐ[Measure.restrict σ (CavityWall.right.face 6 1)] 0

end
end ElmanSilvesterWathen.Chapter08
