/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickKnotMesh
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickPhysicalTraceFamily

/-! # Physical trace data on the whole Cartesian knot box -/

namespace ElmanSilvesterWathen.Chapter03.StokesBrickTaylorHoodTensorGrid

open Chapter01 EuclideanSpace Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I} {nx ny nz : ℕ}
  (G : StokesBrickTaylorHoodTensorGrid M nx ny nz)

local notation "nc" => stokesBrickFineTensorCount nx ny nz

private def outerKnot (k : Fin 3) (n : ℕ) : ℝ :=
  if n = 0 then G.knot k 0 else G.knot k (nc k)

private theorem oneCellCount (k : Fin 3) : stokesBrickFineTensorCount 1 1 1 k = 1 := by
  fin_cases k <;> rfl

private theorem outerKnot_strict (hcount : ∀ k, 0 < nc k) (k : Fin 3) :
    StrictMonoOn (G.outerKnot k) (Iic (stokesBrickFineTensorCount 1 1 1 k)) := by
  intro a _ b hb hab
  have hle : b ≤ 1 := by simpa only [oneCellCount] using (Set.mem_Iic.1 hb)
  have ha : a = 0 := by omega
  have hb' : b = 1 := by omega
  subst a
  subst b
  simpa [outerKnot] using G.knot_lt k (hcount k) le_rfl

private def wholeBoxGrid (hcount : ∀ k, 0 < nc k) :=
  stokesBrickTensorGridOfKnots G.outerKnot (G.outerKnot_strict hcount)
    (fun k => by rw [oneCellCount]; exact Nat.one_pos)

private def oneCell : StokesBrickFineTensorIndex 1 1 1 := (0, 0, 0)

/-- The Cartesian chart of the entire box obtained by keeping the first and last knots. -/
def wholeBoxChart (hcount : ∀ k, 0 < nc k) :=
  (G.wholeBoxGrid hcount).cartesianCell oneCell (e := oneCell) rfl

/-- The whole-box chart starts at the first knot on each axis. -/
@[simp]
theorem wholeBoxChart_lower (hcount : ∀ k, 0 < nc k) (a : Fin 3) :
    (G.wholeBoxChart hcount).lower a = G.knot a 0 := by
  fin_cases a <;> rfl

/-- The whole-box chart width is the difference of the extreme knots. -/
@[simp]
theorem wholeBoxChart_width (hcount : ∀ k, 0 < nc k) (a : Fin 3) :
    (G.wholeBoxChart hcount).width a = G.knot a (nc a) - G.knot a 0 := by
  fin_cases a <;> rfl

/-- The normal coordinate of one outer face is the corresponding extreme knot. -/
theorem wholeBoxChart_faceEndpoint (hcount : ∀ k, 0 < nc k) (a : Fin 3) (b : Bool) :
    (G.wholeBoxChart hcount).faceEndpoint (a, b) =
      if b then G.knot a (nc a) else G.knot a 0 := by
  cases b <;> simp [StokesBrickCartesianCell.faceEndpoint]

private theorem wholeBoxCell_eq (hcount : ∀ k, 0 < nc k) :
    (stokesBrickMeshOfKnots G.outerKnot (G.outerKnot_strict hcount)
        (fun k => by rw [oneCellCount]; exact Nat.one_pos)).partition.cell oneCell = Ω := by
  rw [stokesBrickMeshOfKnots_cell_eq]
  calc
    _ = axisBox (fun k => G.knot k 0) (fun k => G.knot k (nc k)) := by
      congr 1
      funext a
      fin_cases a <;> rfl
    _ = Ω := G.domain_eq.symm

private def boxBoundaryPackage (hcount : ∀ k, 0 < nc k) :
    Σ B : BoundaryData Ω, B.TraceFamily :=
  G.wholeBoxCell_eq hcount ▸
    ⟨(G.wholeBoxChart hcount).boundaryData, (G.wholeBoxChart hcount).traceFamily⟩

/-- Physical boundary data for the whole box, with the six outer coordinate faces. -/
def boxBoundaryData (hcount : ∀ k, 0 < nc k) : BoundaryData Ω :=
  (G.boxBoundaryPackage hcount).1

/-- The physical Sobolev trace family and weak Green formulas on the whole box. -/
def boxTraceFamily (hcount : ∀ k, 0 < nc k) : (G.boxBoundaryData hcount).TraceFamily :=
  (G.boxBoundaryPackage hcount).2

private theorem boundaryPackage_sigma_transport {K D : Opens V} (e : K = D)
    (T : Σ B : BoundaryData K, B.TraceFamily) :
    ((e ▸ T : Σ B : BoundaryData D, B.TraceFamily).1).σ = T.1.σ := by
  subst D
  rfl

/-- The whole-box boundary measure is the sum of the six physical outer face measures. -/
theorem boxBoundaryData_measure (hcount : ∀ k, 0 < nc k) :
    (G.boxBoundaryData hcount).σ = ∑ s : Fin 3 × Bool, (G.wholeBoxChart hcount).faceMeasure s :=
  boundaryPackage_sigma_transport (G.wholeBoxCell_eq hcount)
    ⟨(G.wholeBoxChart hcount).boundaryData, (G.wholeBoxChart hcount).traceFamily⟩

private theorem boundaryPackage_normal_transport {K D : Opens V} (e : K = D)
    (T : Σ B : BoundaryData K, B.TraceFamily) :
    ((e ▸ T : Σ B : BoundaryData D, B.TraceFamily).1).ν = T.1.ν := by
  subst D
  rfl

/-- The physical boundary normal of the whole box is its Cartesian chart normal. -/
theorem boxBoundaryData_normal (hcount : ∀ k, 0 < nc k) :
    (G.boxBoundaryData hcount).ν = (G.wholeBoxChart hcount).outwardNormal :=
  boundaryPackage_normal_transport (G.wholeBoxCell_eq hcount)
    ⟨(G.wholeBoxChart hcount).boundaryData, (G.wholeBoxChart hcount).traceFamily⟩

end

end ElmanSilvesterWathen.Chapter03.StokesBrickTaylorHoodTensorGrid
