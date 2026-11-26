/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementBoundaryFlux
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularQ2SideCorrection

/-! # Conservative pressure rows on a fitted rectangular cell mesh

Each interior face uses the pressure difference for diffusion and
the mean of the two oriented transport fluxes. Exterior faces carry
the prescribed integrated Robin flux of the auxiliary pressure problem.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Matrix MeasureTheory Module Set TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "Incidence" I => (I × Fin 4)

variable {D : Opens V} {I : Type*}
  (M : PoissonRectangleQ1Mesh D I) (R : PoissonRectangleSideRefinement M)

local notation "Interior" => StokesRectangleInteriorSide M R
local notation "opp" => stokesRectangleInteriorSidePartner (M := M) (R := R)

private theorem opposite_involutive (e : Interior) : opp (opp e) = e :=
  (opp).apply_symm_apply e

private def normalWidth (e : Incidence I) : ℝ :=
  if e.2 = 0 ∨ e.2 = 2 then (M.cells e.1).height else (M.cells e.1).width

private def sideLength (e : Incidence I) : ℝ :=
  poissonRectangleSideLength (M.cells e.1) e.2

/-- The two-point pressure diffusion transmissibility is side length
divided by the normal center-to-center distance of the rectangles. -/
def pcdRectanglePressureTransmissibility (e : Interior) : ℝ :=
  (sideLength M e.val + sideLength M (opp e).val) /
    (normalWidth M e.val + normalWidth M (opp e).val)

/-- Matching incidences have the same pressure diffusion coefficient. -/
theorem pcdRectanglePressureTransmissibility_opposite (e : Interior) :
    pcdRectanglePressureTransmissibility M R (opp e) =
      pcdRectanglePressureTransmissibility M R e := by
  unfold pcdRectanglePressureTransmissibility
  rw [opposite_involutive M R e, add_comm (sideLength M (opp e).val),
    add_comm (normalWidth M (opp e).val)]

private def localWindFlux (W : I → Fin 2 → V → ℝ) (e : Incidence I) : ℝ :=
  stokesRectangleSideFlux M (W e.1) e

/-- Every actual interior face has a strictly positive diffusion transmissibility. -/
theorem pcdRectanglePressureTransmissibility_pos (e : Interior) :
    0 < pcdRectanglePressureTransmissibility M R e := by
  have hw (a : Incidence I) : 0 < normalWidth M a := by
    unfold normalWidth
    split_ifs
    · exact (M.cells a.1).height_pos
    · exact (M.cells a.1).width_pos
  exact div_pos
    (add_pos (poissonRectangleSideLength_pos _ _) (poissonRectangleSideLength_pos _ _))
    (add_pos (hw _) (hw _))

/-- On a uniform square grid the viscosity stencil gives unit side weights. -/
theorem pcdRectanglePressureTransmissibility_uniformSquare {h : ℝ} (hh : 0 < h)
    (hw : ∀ i, (M.cells i).width = h) (ht : ∀ i, (M.cells i).height = h) (e : Interior) :
    pcdRectanglePressureTransmissibility M R e = 1 := by
  have hlen (a : Incidence I) : sideLength M a = h := by
    rcases a with ⟨i, a⟩
    fin_cases a <;> first | exact hw i | exact ht i
  have hwd (a : Incidence I) : normalWidth M a = h := by
    unfold normalWidth
    split_ifs
    · exact ht a.1
    · exact hw a.1
  simp only [pcdRectanglePressureTransmissibility, hlen, hwd]
  exact div_self (add_pos hh hh).ne'

/-- A single oriented conservative numerical flux across an interior face.
The piecewise wind is integrated on each physical incidence separately. -/
def pcdRectangleInteriorPressureFlux (ν : ℝ) (W : I → Fin 2 → V → ℝ)
    (p : I → ℝ) (e : Interior) : ℝ :=
  ν * pcdRectanglePressureTransmissibility M R e * (p e.val.1 - p (opp e).val.1) +
    (localWindFlux M W e.val * p e.val.1 -
      localWindFlux M W (opp e).val * p (opp e).val.1) / 2

/-- The opposite side sees precisely the negative numerical pressure flux. -/
theorem pcdRectangleInteriorPressureFlux_opposite (ν : ℝ) (W : I → Fin 2 → V → ℝ)
    (p : I → ℝ) (e : Interior) :
    pcdRectangleInteriorPressureFlux M R ν W p (opp e) =
      -pcdRectangleInteriorPressureFlux M R ν W p e := by
  unfold pcdRectangleInteriorPressureFlux
  rw [opposite_involutive M R e, pcdRectanglePressureTransmissibility_opposite]
  ring

/-- At zero wind only the physical two-point pressure difference remains. -/
theorem pcdRectangleInteriorPressureFlux_zeroWind (ν : ℝ) (p : I → ℝ) (e : Interior) :
    pcdRectangleInteriorPressureFlux M R ν 0 p e =
      ν * pcdRectanglePressureTransmissibility M R e * (p e.val.1 - p (opp e).val.1) := by
  simp [pcdRectangleInteriorPressureFlux, localWindFlux, stokesRectangleSideFlux]

/-- For a single conforming wind, the transport term is the pressure
average times the integrated physical normal velocity. -/
theorem pcdRectangleInteriorPressureFlux_conforming (ν : ℝ) (W : Fin 2 → V → ℝ)
    (p : I → ℝ) (e : Interior) :
    pcdRectangleInteriorPressureFlux M R ν (fun _ => W) p e =
      ν * pcdRectanglePressureTransmissibility M R e * (p e.val.1 - p (opp e).val.1) +
        stokesRectangleSideFlux M W e.val * ((p e.val.1 + p (opp e).val.1) / 2) := by
  unfold pcdRectangleInteriorPressureFlux localWindFlux
  rw [show stokesRectangleSideFlux M W (opp e).val = -stokesRectangleSideFlux M W e.val from
    stokesRectangleSideFlux_partner M R W e.val e.property]
  ring

variable [Fintype I]

local instance boundarySideDecidable (e : Incidence I) :
    Decidable (poissonRectangleIsBoundarySide M R e) := Classical.propDecidable _

/-- The assembled cell row with the exterior integrated Robin datum
and the conservative numerical flux on each fitted interior face. -/
def pcdRectanglePressureFluxRow (ν : ℝ) (W : I → Fin 2 → V → ℝ) (p : I → ℝ)
    (r : (I × Fin 4) → ℝ) (i : I) : ℝ :=
  ∑ a : Fin 4, if h : poissonRectangleIsBoundarySide M R (i, a) then r (i, a) else
    pcdRectangleInteriorPressureFlux M R ν W p ⟨(i, a), h⟩

set_option maxHeartbeats 1500000 in
-- Reindexing by the fitted opposite incidence makes the pressure test jump explicit.
/-- The fitted pressure flux pairs with the difference of the cell tests
across each internal face and with the test trace on each exterior side.
Interior incidences count both orientations, hence the factor of one half. -/
theorem pcdRectanglePressureFluxRow_pairing (ν : ℝ) (W : I → Fin 2 → V → ℝ)
    (p q : I → ℝ) (r : (I × Fin 4) → ℝ) :
    (∑ i, q i * pcdRectanglePressureFluxRow M R ν W p r i) =
      (∑ e : Incidence I, if poissonRectangleIsBoundarySide M R e then q e.1 * r e else 0) +
        (∑ e : Interior, (q e.val.1 - q (opp e).val.1) *
          pcdRectangleInteriorPressureFlux M R ν W p e) / 2 := by
  classical
  let Z (e : Interior) := pcdRectangleInteriorPressureFlux M R ν W p e
  have hreindex : (∑ e : Interior, q (opp e).val.1 * Z e) =
      -(∑ e : Interior, q e.val.1 * Z e) := by
    have h := Equiv.sum_comp opp (fun e => q (opp e).val.1 * Z e)
    simp only [opposite_involutive, Z, pcdRectangleInteriorPressureFlux_opposite,
      mul_neg, Finset.sum_neg_distrib] at h
    exact h.symm
  have hjump : (∑ e : Interior, (q e.val.1 - q (opp e).val.1) * Z e) / 2 =
      ∑ e : Interior, q e.val.1 * Z e := by
    simp only [sub_mul, Finset.sum_sub_distrib, hreindex]
    ring
  unfold pcdRectanglePressureFluxRow
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun e : I × Fin 4 => q e.1 *
    if h : poissonRectangleIsBoundarySide M R e then r e else Z ⟨e, h⟩)]
  have hs (e : Incidence I) :
      q e.1 * (if h : poissonRectangleIsBoundarySide M R e then r e else Z ⟨e, h⟩) =
        (if poissonRectangleIsBoundarySide M R e then q e.1 * r e else 0) +
          (if h : ¬ poissonRectangleIsBoundarySide M R e then
            q e.1 * Z ⟨e, h⟩ else 0) := by
    split_ifs <;> simp_all
  simp only [hs, Finset.sum_add_distrib]
  have hinterior :
      (∑ e : Incidence I, if h : ¬ poissonRectangleIsBoundarySide M R e then
        q e.1 * Z ⟨e, h⟩ else 0) = ∑ e : Interior, q e.val.1 * Z e := by
    refine Finset.sum_congr_set {e | ¬ poissonRectangleIsBoundarySide M R e} _
      (fun e => q e.val.1 * Z e) ?_ ?_
    · intro e he
      exact dite_eq_left he
    · intro e he
      exact dite_eq_right he
  change _ = _ + (∑ e : Interior, (q e.val.1 - q (opp e).val.1) * Z e) / 2
  rw [hinterior, hjump]

/-- Summing the assembled pressure rows leaves exactly the prescribed
exterior Robin flux. This holds for piecewise winds with two distinct
normal traces on an interior face. -/
theorem pcdRectanglePressureFluxRow_sum (ν : ℝ) (W : I → Fin 2 → V → ℝ)
    (p : I → ℝ) (r : (I × Fin 4) → ℝ) :
    (∑ i, pcdRectanglePressureFluxRow M R ν W p r i) =
      ∑ e : Incidence I, if poissonRectangleIsBoundarySide M R e then r e else 0 := by
  simpa using pcdRectanglePressureFluxRow_pairing M R ν W p (fun _ => 1) r

end

end ElmanSilvesterWathen.Chapter09
