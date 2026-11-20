/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ResidualLocalization
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section02
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Pressure convection fluxes on fitted rectangular cells

The actual conforming Q₁ wind has an affine normal component along each
physical side. The P₀ pressure jump therefore gives the exact midpoint
stencil with half weight per paired side. The one-sided boundary flux
and the cell-divergence correction retain their full weights.
-/

open Matrix Set MeasureTheory EuclideanSpace TopologicalSpace
open scoped Interval Matrix

namespace ElmanSilvesterWathen.Chapter09

open Chapter01

local notation "Plane" => FlowSpace 2

/-- Arclength integration of an affine segment trace is the midpoint rule. -/
theorem integral_edgeMeasure_eq_midpoint_of_affine {P Q : Plane} {f : Plane → ℝ}
    (hc : ContinuousOn f (segment ℝ P Q))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, f (AffineMap.lineMap P Q t) =
      (1 - t) * f P + t * f Q) :
    ∫ x, f x ∂edgeMeasure P Q = ‖Q - P‖ * f (AffineMap.lineMap P Q (1 / 2 : ℝ)) := by
  rw [integral_edgeMeasure hc, hf (1 / 2) (by norm_num)]
  congr 1
  rw [intervalIntegral.integral_congr (fun t ht => hf t (by simpa using ht))]
  have hint : (∫ t in (0 : ℝ)..1, (1 - t) * f P + t * f Q) =
      (∫ t in (0 : ℝ)..1, f P) + (f Q - f P) * ∫ t in (0 : ℝ)..1, t := by
    have he (t : ℝ) : (1 - t) * f P + t * f Q = f P + (f Q - f P) * t := by ring
    simp_rw [he]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
    · exact intervalIntegrable_const
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [hint, intervalIntegral.integral_const, integral_id]
  norm_num
  ring

section PhysicalQ1

variable {Ω : Opens Plane} {ι : Type*} (M : PoissonRectangleQ1Mesh Ω ι)

private noncomputable abbrev pressureSideStart (e : ι × Fin 4) : Plane :=
  (M.cells e.1).vertex (PoissonRectangle.edgeStart e.2)

private noncomputable abbrev pressureSideEnd (e : ι × Fin 4) : Plane :=
  (M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2)

local notation "start[" e "]" => pressureSideStart M e
local notation "stop[" e "]" => pressureSideEnd M e

/-- The oriented normal trace of the actual conforming rectangular Q₁ wind
whose two components come from a common family of vertex data. -/
noncomputable def p0PressureNormalWind (data : Fin 2 → Plane → ℝ) (ν : Plane) (x : Plane) : ℝ :=
  ∑ i : Fin 2, ν i * M.glued (data i) x

/-- The actual normal wind is affine on each physical rectangular side. -/
theorem p0PressureNormalWind_lineMap (data : Fin 2 → Plane → ℝ) (ν : Plane)
    (e : ι × Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    p0PressureNormalWind M data ν (AffineMap.lineMap start[e] stop[e] t) =
      (1 - t) * p0PressureNormalWind M data ν start[e] +
        t * p0PressureNormalWind M data ν stop[e] := by
  have he : AffineMap.lineMap start[e] stop[e] t ∈ (M.cells e.1).edge e.2 := by
    rw [PoissonRectangle.edge, segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  unfold p0PressureNormalWind
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [M.glued_on_cell (data i) e.1 ((M.cells e.1).edge_subset_closure_cell e.2 he),
    (M.cells e.1).interpolate_lineMap (data i) e.2 t,
    M.glued_vertex (data i) e.1, M.glued_vertex (data i) e.1]
  ring

/-- A one-sided pressure flux also has exact midpoint evaluation. It
contributes its full weight on a boundary face. -/
theorem p0PressureConvection_oneSidedFlux (data : Fin 2 → Plane → ℝ) (ν : Plane)
    (e : ι × Fin 4) (p : ℝ) :
    ∫ x, p * p0PressureNormalWind M data ν x ∂poissonRectangleSideMeasure M e =
      ‖stop[e] - start[e]‖ * (p * p0PressureNormalWind M data ν
        (AffineMap.lineMap start[e] stop[e] (1 / 2 : ℝ))) := by
  have hc : ContinuousOn (p0PressureNormalWind M data ν) (segment ℝ start[e] stop[e]) := by
    unfold p0PressureNormalWind
    refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
    refine (M.continuousOn_glued (data i)).mono ?_
    exact ((M.cells e.1).edge_subset_closure_cell e.2).trans (closure_mono (M.cell_le e.1))
  exact integral_edgeMeasure_eq_midpoint_of_affine (continuousOn_const.mul hc)
    (fun t ht => by rw [p0PressureNormalWind_lineMap M data ν e ht]; ring)

/-- **Equations (9.22)–(9.24)** of [elman2014finite]. The two cell fluxes
use the same conforming wind and opposite outward normals. Their sum is
the pressure jump times the arclength and the midpoint normal wind. -/
theorem p0PressureConvection_midpointFlux (data : Fin 2 → Plane → ℝ) (ν : Plane)
    (e : ι × Fin 4) (p q : ℝ) :
    (∫ x, p * p0PressureNormalWind M data ν x ∂poissonRectangleSideMeasure M e) +
      (∫ x, q * p0PressureNormalWind M data (-ν) x ∂poissonRectangleSideMeasure M e) =
    ‖stop[e] - start[e]‖ * directionalPressureJump p q
      (p0PressureNormalWind M data ν (AffineMap.lineMap start[e] stop[e] (1 / 2 : ℝ))) := by
  rw [p0PressureConvection_oneSidedFlux M data ν e p,
    p0PressureConvection_oneSidedFlux M data (-ν) e q]
  have hneg (x : Plane) : p0PressureNormalWind M data (-ν) x = -p0PressureNormalWind M data ν x := by
    simp [p0PressureNormalWind, PiLp.neg_apply, Finset.sum_neg_distrib]
  rw [hneg, directionalPressureJump]
  ring

/-- **Equation (9.24)** of [elman2014finite]. On a cell with four paired sides,
the half contributions from the two outward fluxes assemble to the midpoint
pressure convection stencil. The neighboring pressure values and oriented
outward normals are supplied for those four sides. -/
theorem p0PressureConvectionStencil_eq_integratedFlux
    (data : Fin 2 → Plane → ℝ) (i : ι) (normal : Fin 4 → Plane)
    (p : ℝ) (neighbor : Fin 4 → ℝ) :
    let e (j : Fin 4) : ι × Fin 4 := (i, j)
    let len (j : Fin 4) := ‖stop[e j] - start[e j]‖
    let wind (j : Fin 4) := p0PressureNormalWind M data (normal j)
      (AffineMap.lineMap start[e j] stop[e j] (1 / 2 : ℝ))
    (1 / 2 : ℝ) * ∑ j : Fin 4,
      ((∫ x, p * p0PressureNormalWind M data (normal j) x ∂poissonRectangleSideMeasure M (e j)) +
        (∫ x, neighbor j * p0PressureNormalWind M data (-normal j) x
          ∂poissonRectangleSideMeasure M (e j))) =
      p0PressureConvectionStencil len wind p neighbor := by
  intro e len wind
  rw [p0PressureConvectionStencil]
  congr 1
  exact Finset.sum_congr rfl fun j _ =>
    p0PressureConvection_midpointFlux M data (normal j) (e j) p (neighbor j)

/-- The actual H¹ wind components reconstructed from common Q₁ vertex data. -/
noncomputable def p0PressureQ1Wind (data : Fin 2 → Plane → ℝ) : Chapter03.StokesVelocity Ω :=
  WithLp.toLp 2 (fun i : Fin 2 => M.q1Interp (data i))

/-- **Equation (9.21)** of [elman2014finite]. The volume correction for a
constant cell pressure is minus that value times the integral of the weak
velocity divergence. It drops out under elementwise mass conservation. -/
theorem p0PressureConvection_volumeCorrection
    (data : Fin 2 → Plane → ℝ) (i : ι) (p : ℝ) :
    let T := ((M.cells i).cell : Set Plane)
    let div := Chapter03.stokesDivergence Ω (p0PressureQ1Wind M data);
    -(∫ x in T, p * div x) = -p * (∫ x in T, div x) := by
  intro T div
  rw [integral_const_mul, neg_mul]

end PhysicalQ1

end ElmanSilvesterWathen.Chapter09
