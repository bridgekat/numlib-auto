/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodAveragingTensorGeometry

/-! # All interior fine faces and signed Cartesian Gauss–Green assembly -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3

variable {nx ny nz : ℕ}

local notation "J" => StokesBrickFineTensorIndex nx ny nz
local notation "ord[" i "]" => stokesBrickFineTensorCoord i
local notation "ncell" => stokesBrickFineTensorCount nx ny nz

/-- Every oriented interior fine face is indexed by its two neighboring
Cartesian cells and its positive normal axis. -/
abbrev StokesBrickInteriorFineFace (nx ny nz : ℕ) :=
  {p : StokesBrickFineTensorIndex nx ny nz × StokesBrickFineTensorIndex nx ny nz × Fin 3 //
    ∀ a, stokesBrickFineTensorCoord p.2.1 a =
      stokesBrickFineTensorCoord p.1 a + if a = p.2.2 then 1 else 0}

local notation "F" => StokesBrickInteriorFineFace nx ny nz

namespace StokesBrickInteriorFineFace

/-- The fine brick on the lower side of the face. -/
abbrev low (e : F) : J := e.val.1

/-- The fine brick on the upper side of the face. -/
abbrev high (e : F) : J := e.val.2.1

/-- The physical coordinate axis of the positive normal. -/
abbrev axis (e : F) : Fin 3 := e.val.2.2

/-- The upper cell index increments exactly on the normal axis. -/
theorem coord_eq (e : F) (a : Fin 3) :
    ord[e.high] a = ord[e.low] a + if a = e.axis then 1 else 0 :=
  e.property a

/-- Interior faces are determined by their lower brick and normal direction. -/
theorem eq_of_low_axis {e f : F} (hl : e.low = f.low) (ha : e.axis = f.axis) : e = f := by
  apply Subtype.ext
  have hc (a : Fin 3) : ord[e.high] a = ord[f.high] a := by
    rw [e.coord_eq, f.coord_eq, hl, ha]
  have hh : e.high = f.high :=
    Prod.ext (Fin.ext (hc 0)) (Prod.ext (Fin.ext (hc 1)) (Fin.ext (hc 2)))
  exact Prod.ext hl (Prod.ext hh ha)

private theorem eq_of_high_axis {e f : F} (hh : e.high = f.high)
    (ha : e.axis = f.axis) : e = f := by
  apply eq_of_low_axis _ ha
  have hc (a : Fin 3) : ord[e.low] a = ord[f.low] a := by
    have h := e.coord_eq a
    rw [hh, ha, f.coord_eq] at h
    omega
  exact Prod.ext (Fin.ext (hc 0)) (Prod.ext (Fin.ext (hc 1)) (Fin.ext (hc 2)))

private def replaceAxis (i : J) (a : Fin 3) (t : ℕ) (ht : t < ncell a) : J :=
  if h₀ : a = 0 then (⟨t, by simpa [h₀, stokesBrickFineTensorCount] using ht⟩, i.2)
  else if h₁ : a = 1 then (i.1, ⟨t, by simpa [h₁, stokesBrickFineTensorCount] using ht⟩, i.2.2)
  else (i.1, i.2.1, ⟨t, by
    have h₂ : a = 2 := by fin_cases a <;> simp_all
    simpa [h₂, stokesBrickFineTensorCount] using ht⟩)

private theorem replaceAxis_coord (i : J) (a : Fin 3) (t : ℕ) (ht : t < ncell a) (k : Fin 3) :
    ord[replaceAxis i a t ht] k = if k = a then t else ord[i] k := by
  fin_cases a <;> fin_cases k <;> simp [replaceAxis, stokesBrickFineTensorCoord]

private def lowerSide : F ↪ J × Fin 3 where
  toFun e := (e.low, e.axis)
  inj' e f h := by
    change (e.low, e.axis) = (f.low, f.axis) at h
    have hl := congrArg (fun p : J × Fin 3 => p.1) h
    have ha := congrArg (fun p : J × Fin 3 => p.2) h
    exact eq_of_low_axis (e := e) (f := f) hl ha

private def upperSide : F ↪ J × Fin 3 where
  toFun e := (e.high, e.axis)
  inj' _ _ h :=
    eq_of_high_axis (congrArg (fun p : J × Fin 3 => p.1) h) (congrArg (fun p : J × Fin 3 => p.2) h)

private theorem mem_range_lowerSide (i : J) (a : Fin 3) (h : ord[i] a + 1 < ncell a) :
    (i, a) ∈ range (lowerSide : F ↪ J × Fin 3) := by
  let j := replaceAxis i a (ord[i] a + 1) h
  have he (k : Fin 3) : ord[j] k = ord[i] k + if k = a then 1 else 0 := by
    rw [replaceAxis_coord]
    split
    · next hk => rw [hk]
    · simp
  exact ⟨⟨(i, j, a), he⟩, rfl⟩

private theorem mem_range_upperSide (i : J) (a : Fin 3) (h : 0 < ord[i] a) :
    (i, a) ∈ range (upperSide : F ↪ J × Fin 3) := by
  have hl : ord[i] a - 1 < ncell a := (Nat.sub_le _ _).trans_lt (stokesBrickFineTensorCoord_lt i a)
  let j := replaceAxis i a (ord[i] a - 1) hl
  have he (k : Fin 3) : ord[i] k = ord[j] k + if k = a then 1 else 0 := by
    rw [replaceAxis_coord]
    split
    · next hk =>
        subst k
        omega
    · simp
  exact ⟨⟨(j, i, a), he⟩, rfl⟩

end StokesBrickInteriorFineFace

/-- Reindex a finite sum by an embedding when every omitted term is zero. -/
theorem stokesBrick_sum_of_zero_off_embedding {α β : Type*} [Fintype α] [Fintype β]
    (f : α ↪ β) (g : β → ℝ) (h : ∀ b, b ∉ range f → g b = 0) :
    ∑ b, g b = ∑ a, g (f a) := by
  classical
  calc
    _ = ∑ b ∈ Finset.univ.map f, g b := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      exact h b fun ⟨a, ha⟩ => hb (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
    _ = _ := Finset.sum_map Finset.univ f g

namespace StokesBrickTaylorHoodTensorGrid

variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I}
  (G : StokesBrickTaylorHoodTensorGrid M nx ny nz)

local notation "U₀" => stokesZeroBoundaryVelocity Ω
local notation "C[" i "]" => G.cartesianCell i (e := G.cells i) rfl
local notation "K[" i "]" => (M.partition.cell (G.cells i) : Set V)

/-- The actual oriented normal integral on an interior fine face, taken from
the lower brick. -/
def fineFaceFlux (e : F) (u : U₀) : ℝ :=
  C[e.low].globalIntegratedTraceL e.axis true (u.val e.axis)

/-- Matching fine-brick faces have one shared oriented integral. -/
theorem fineFaceFlux_eq_high (e : F) (u : U₀) :
    G.fineFaceFlux e u = C[e.high].globalIntegratedTraceL e.axis false (u.val e.axis) := by
  have hn : ord[e.high] e.axis = ord[e.low] e.axis + 1 :=
    (e.coord_eq e.axis).trans (by rw [ite_eq_left rfl])
  have ht (a : Fin 3) (ha : a ≠ e.axis) : ord[e.high] a = ord[e.low] a := by
    simpa only [ite_eq_right ha, add_zero] using e.coord_eq a
  exact C[e.low].globalIntegratedTraceL_eq_of_matching C[e.high] e.axis (G.normal_eq hn)
    (fun a ha => (G.tangent_eq (ht a ha)).1) (fun a ha => (G.tangent_eq (ht a ha)).2) u e.axis

/-- The upper trace vanishes on a fine side at the last global knot. -/
theorem upperTrace_eq_zero_of_last (i : J) (a : Fin 3) (h : ord[i] a + 1 = ncell a) (u : U₀) :
    C[i].globalIntegratedTraceL a true (u.val a) = 0 := by
  apply C[i].globalIntegratedTraceL_eq_zero_of_frontier a true _ u a
  apply G.exterior_face_of_endpoint
  change G.lower i a + G.width i a = G.knot a (ncell a)
  simp only [StokesBrickTaylorHoodTensorGrid.width, add_sub_cancel, h]

/-- The lower trace vanishes on a fine side at the first global knot. -/
theorem lowerTrace_eq_zero_of_first (i : J) (a : Fin 3) (h : ord[i] a = 0) (u : U₀) :
    C[i].globalIntegratedTraceL a false (u.val a) = 0 := by
  apply C[i].globalIntegratedTraceL_eq_zero_of_frontier a false _ u a
  apply G.exterior_face_of_endpoint
  change G.lower i a + 0 = G.knot a 0
  simp only [StokesBrickTaylorHoodTensorGrid.lower, add_zero, h]

set_option maxHeartbeats 2300000 in
-- Reindex each oriented side once. Homogeneous exterior sides vanish.
/-- Weighted physical brick moments assemble into jumps of cell weights
across actual interior fine faces. -/
theorem weighted_cellDivergence_eq_fineFaceFlux (w : J → ℝ) (u : U₀) :
    (∑ i : J, w i * ∫ x in K[i], stokesDivergence Ω u.val x) =
      ∑ e : F, G.fineFaceFlux e u * (w e.low - w e.high) := by
  let g (p : J × Fin 3) (upper : Bool) := w p.1 *
    C[p.1].globalIntegratedTraceL p.2 upper (u.val p.2)
  have hupper : (∑ p : J × Fin 3, g p true) = ∑ e : F, w e.low * G.fineFaceFlux e u := by
    apply stokesBrick_sum_of_zero_off_embedding StokesBrickInteriorFineFace.lowerSide
    rintro ⟨i, a⟩ hp
    have hlt := stokesBrickFineTensorCoord_lt i a
    have hm : ¬ ord[i] a + 1 < ncell a := fun h =>
      hp (StokesBrickInteriorFineFace.mem_range_lowerSide i a h)
    change w i * C[i].globalIntegratedTraceL a true (u.val a) = 0
    rw [G.upperTrace_eq_zero_of_last i a (by omega) u, mul_zero]
  have hlower : (∑ p : J × Fin 3, g p false) = ∑ e : F, w e.high * G.fineFaceFlux e u := by
    calc
      _ = ∑ e : F, g (e.high, e.axis) false := by
        apply stokesBrick_sum_of_zero_off_embedding StokesBrickInteriorFineFace.upperSide
        rintro ⟨i, a⟩ hp
        have hm : ¬ 0 < ord[i] a := fun h =>
          hp (StokesBrickInteriorFineFace.mem_range_upperSide i a h)
        change w i * C[i].globalIntegratedTraceL a false (u.val a) = 0
        rw [G.lowerTrace_eq_zero_of_first i a (by omega) u, mul_zero]
      _ = _ := by
        refine Finset.sum_congr rfl fun e _ => ?_
        exact congrArg (w e.high * ·) (G.fineFaceFlux_eq_high e u).symm
  calc
    _ = (∑ p : J × Fin 3, g p true) - ∑ p : J × Fin 3, g p false := by
      have hrow (i : J) := C[i].integral_divergence_eq_faceTraces u.val
      rw [Fintype.sum_prod_type (fun p : J × Fin 3 => g p true),
        Fintype.sum_prod_type (fun p : J × Fin 3 => g p false)]
      simp only [hrow, g, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    _ = _ := by
      rw [hupper, hlower, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring

end StokesBrickTaylorHoodTensorGrid
end
end ElmanSilvesterWathen.Chapter03
