/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.TraceZeroExtension
import Numlib.Analysis.Sobolev.Boundary.SegmentDomainKernel
import NumlibSurface.ElmanSilvesterWathen.Chapter02.KuhnTetrahedralHierarchy
import NumlibSurface.ElmanSilvesterWathen.Chapter03.AffineBrickTrace

/-! # The physical full-Dirichlet trace on the Kuhn hierarchy -/

namespace ElmanSilvesterWathen.Chapter02.KuhnTetrahedra

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex

open scoped ENNReal

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "H" => SobolevEuclidean 3 1 2 unitCube
local notation "H₀" => SobolevEuclideanZero 3 1 2 unitCube

private def cubeLinear : V ≃L[ℝ] V :=
  (LinearEquiv.smulOfNeZero ℝ V (1 / 2 : ℝ) (by norm_num)).toContinuousLinearEquiv

private def cubeCenter : V := WithLp.toLp 2 (fun _ => 1 / 2)

private theorem affineBrick_eq_unitCube : poissonAffineBrick cubeLinear cubeCenter = unitCube := by
  ext x
  rw [Chapter03.StokesAffineBrick.mem_cell_iff_coordinates]
  change _ ↔ x ∈ axisBox (fun _ => 0) (fun _ => 1)
  rw [mem_axisBox]
  have hcoord (k : Fin 3) : poissonBrickCoords cubeLinear cubeCenter x k = 2 * x k - 1 := by
    change ((1 / 2 : ℝ)⁻¹ • (x - cubeCenter)) k = _
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    change (1 / 2 : ℝ)⁻¹ * (x k - 1 / 2) = _
    norm_num
    ring
  simp only [hcoord, mem_Ioo]
  constructor <;> intro h k <;> obtain ⟨h₁, h₂⟩ := h k <;> constructor <;> linarith

private def cubeBoundaryPackage : Σ B : BoundaryData unitCube, B.TraceFamily :=
  affineBrick_eq_unitCube ▸ ⟨Chapter03.StokesAffineBrick.boundaryData cubeLinear cubeCenter,
    Chapter03.StokesAffineBrick.traceFamily cubeLinear cubeCenter⟩

/-- Physical surface measure and weak Green data for the six cube faces. -/
def cubeBoundaryData : BoundaryData unitCube := cubeBoundaryPackage.1

/-- The full physical Dirichlet trace on the unit cube. -/
def cubeTraceD : H →L[ℝ] Lp ℝ 2 cubeBoundaryData.σ :=
  cubeBoundaryPackage.2.traceL 2 ENNReal.ofNat_ne_top

/-- The complementary boundary is empty for the full Dirichlet problem. -/
def cubeTraceN : H →L[ℝ] Lp ℝ 2 (0 : Measure V) := 0

/-- The physical full Dirichlet trace cuts out the homogeneous Sobolev
space used by the fitted nodal assembly. -/
theorem cubeTraceD_ker : cubeTraceD.ker = H₀ := by
  ext u
  change cubeTraceD u = 0 ↔ _
  let T := cubeBoundaryPackage.2
  constructor
  · intro hu
    have hs := (convex_axisBox (d := 3) (fun _ => 0) (fun _ => 1)).hasSegmentProperty
      unitCube.isOpen unitCube_nonempty
    exact hs.mem_zero_of_indicator_memSobolev (axisBox_isBounded _ _) ENNReal.ofNat_ne_top
      (T.indicator_memSobolevMultiIndex_of_traceL_eq_zero 2 ENNReal.ofNat_ne_top hu)
  · exact T.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top

end
end ElmanSilvesterWathen.Chapter02.KuhnTetrahedra
