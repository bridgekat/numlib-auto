/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularHybridNonagon
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularPMinusOnePressure

/-!
# Instability of enclosed quadratic velocity with discontinuous affine pressure

The boundary-leaf pressure is affine on each cell. It obstructs a positive
inf–sup bound for the physical $P_2$–$P_{-1}$ pair even on the fitted nonagon
with a positive minimum-angle bound. Section 3.3.3 of [elman2014finite] discusses
the instability of this unenriched pair.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V} {T : Triangulation D}

private theorem shiftedLocalBarycentric_affine (i : T.elems) (a : Fin 3) :
    ∃ (c : ℝ) (F : V →L[ℝ] ℝ), ∀ x,
      stokesTriangleLocalBarycentric T i a x - 1 / 4 = c + F (x - i.val 0) := by
  let Q := (T.linearPart i).symm.toContinuousLinearMap
  let F₀ := (EuclideanSpace.proj (0 : Fin 2)).comp Q
  let F₁ := (EuclideanSpace.proj (1 : Fin 2)).comp Q
  fin_cases a
  · refine ⟨3 / 4, -(F₀ + F₁), fun x => ?_⟩
    simp [stokesTriangleLocalBarycentric, baryCoord, F₀, F₁, Q]
    ring
  · refine ⟨-(1 / 4), F₀, fun x => ?_⟩
    simp [stokesTriangleLocalBarycentric, baryCoord, F₀, Q]
    ring
  · refine ⟨-(1 / 4), F₁, fun x => ?_⟩
    simp [stokesTriangleLocalBarycentric, baryCoord, F₁, Q]
    ring

namespace StokesTriangleBoundaryLeaf

variable [IsFiniteMeasure (volume.restrict (D : Set V))] (L : StokesTriangleBoundaryLeaf T)

/-- The mean-zero boundary-leaf obstruction belongs to the physical discontinuous affine space. -/
theorem meanZeroPressure_mem_pMinusOne : L.meanZeroPressure.val ∈
    stokesTrianglePMinusOneMeanZero T := by
  classical
  refine ⟨?_, L.meanZeroPressure.property.2⟩
  have hp : L.pressure ∈ stokesTrianglePMinusOne T := by
    intro i
    by_cases hi : i = L.cell
    · subst i
      obtain ⟨c, F, hF⟩ := shiftedLocalBarycentric_affine L.cell L.tip
      have he := L.pressure_ae L.cell
      rw [ite_eq_left rfl] at he
      exact ⟨c, F, he.trans (Filter.EventuallyEq.of_eq (funext hF))⟩
    · have he := L.pressure_ae i
      rw [ite_eq_right hi] at he
      exact ⟨0, 0, by
        simpa only [zero_apply, add_zero, Pi.zero_def] using he⟩
  have hc : stokesConstantPressure D ∈ stokesTrianglePMinusOne T :=
    stokesTriangleCellConstants_le_pMinusOne T
      (stokesConstantPressure_mem_triangleMacroPressure T id)
  change stokesPressureMeanZeroProjection D L.pressure ∈ stokesTrianglePMinusOne T
  rw [stokesPressureMeanZeroProjection_eq_sub_average]
  exact (stokesTrianglePMinusOne T).sub_mem hp ((stokesTrianglePMinusOne T).smul_mem _ hc)

omit L in
/-- A mesh with a boundary leaf admits no positive full-Sobolev inf–sup
constant for the enclosed $P_2$–$P_{-1}$ pair. -/
theorem no_pMinusOne_infSup (L : StokesTriangleBoundaryLeaf T) (hfront : T.FrontierSubsetEdges)
    {β : ℝ} (hβ : 0 < β) : ¬ ∀ p : stokesTrianglePMinusOneMeanZero T,
      β * ‖p‖ ≤
        ‖(stokesPressureForm D p.val).comp (stokesTriangleP2Velocity T hfront).subtypeL‖ := by
  intro h
  let p : stokesTrianglePMinusOneMeanZero T :=
    ⟨L.meanZeroPressure.val, L.meanZeroPressure_mem_pMinusOne⟩
  have hp : p ≠ 0 := by
    intro hz
    apply L.meanZeroPressure_ne_zero
    apply Subtype.ext
    exact congrArg (fun q : stokesTrianglePMinusOneMeanZero T => q.val) hz
  have htest : (stokesPressureForm D p.val).comp
      (stokesTriangleP2Velocity T hfront).subtypeL = 0 := by
    ext v
    exact L.meanZeroPressure_pairing_zero hfront v
  have hbound := h p
  rw [htest, norm_zero] at hbound
  exact (mul_pos hβ (norm_pos_iff.mpr hp)).not_ge hbound

end StokesTriangleBoundaryLeaf

local instance : IsFiniteMeasure (volume.restrict (stokesNonagonDomain : Set V)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact stokesNonagonTriangulation.isBounded.measure_lt_top⟩

/-- The fitted convex nonagon exhibits the instability of the unenriched
$P_2$–$P_{-1}$ approximation in §3.3.3 of [elman2014finite]. -/
theorem stokesNonagonP2PMinusOne_no_infSup {β : ℝ} (hβ : 0 < β) :
    ¬ ∀ p : stokesTrianglePMinusOneMeanZero stokesNonagonTriangulation, β * ‖p‖ ≤
      ‖(stokesPressureForm stokesNonagonDomain p.val).comp
        (stokesTriangleP2Velocity stokesNonagonTriangulation
          stokesNonagon_frontierSubsetEdges).subtypeL‖ :=
  stokesNonagonHybridBoundaryLeaf.no_pMinusOne_infSup stokesNonagon_frontierSubsetEdges hβ

end

end ElmanSilvesterWathen.Chapter03
