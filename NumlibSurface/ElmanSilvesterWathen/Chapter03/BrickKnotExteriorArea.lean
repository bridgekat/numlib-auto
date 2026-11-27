/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickKnotBoxTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickKnotFaceIncidence
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodAveragingEstimates

/-! # The exterior fine faces partition the physical boundary measure -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set TopologicalSpace

/-- The exterior incidences of a Cartesian tensor grid, one per exterior fine facet. -/
abbrev StokesBrickExteriorIncidence (nx ny nz : ℕ) :=
  {s : StokesBrickFaceIncidence nx ny nz // s.IsExterior}

namespace StokesBrickTaylorHoodTensorGrid

noncomputable section

local notation "V" => FlowSpace 3
local notation "Side" => Fin 3 × Bool
local notation "P" => Fin 2 → ℝ
variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I} {nx ny nz : ℕ}
  (G : StokesBrickTaylorHoodTensorGrid M nx ny nz)

local notation "J" => StokesBrickFineTensorIndex nx ny nz
local notation "E" => StokesBrickExteriorIncidence nx ny nz
local notation "nc" => stokesBrickFineTensorCount nx ny nz
local notation "ix[" i "," k "]" => stokesBrickFineTensorCoord i k
local notation "C[" i "]" => G.cartesianCell i rfl
local notation "K[" i "]" => closure (M.partition.cell (G.cells i) : Set V)

private abbrev ExteriorOn (s : Side) := {e : E // e.val.2 = s}
private def cellOn {s : Side} (e : ExteriorOn (nx := nx) (ny := ny) (nz := nz) s) : J :=
  e.val.val.1

local notation "cell[" e "]" => cellOn e

private theorem cell_upper (i : J) (k : Fin 3) :
    G.lower i k + G.width i k = G.knot k (ix[i,k] + 1) := by
  simp [width]

private theorem box_upper (hcount : ∀ k, 0 < nc k) (k : Fin 3) :
    (G.wholeBoxChart hcount).lower k + (G.wholeBoxChart hcount).width k = G.knot k (nc k) := by
  simp

private theorem exterior_normal_index (s : Side)
    (e : ExteriorOn (nx := nx) (ny := ny) (nz := nz) s) :
    if s.2 then ix[cell[e],s.1] + 1 = nc s.1 else ix[cell[e],s.1] = 0 := by
  simpa only [StokesBrickFaceIncidence.IsExterior, e.property, cellOn] using e.val.property

private theorem endpoint_eq_on_exterior (hcount : ∀ k, 0 < nc k) (s : Side)
    (e : ExteriorOn (nx := nx) (ny := ny) (nz := nz) s) :
    (C[cell[e]]).faceEndpoint s = (G.wholeBoxChart hcount).faceEndpoint s := by
  have hE := G.faceEndpoint_eq_knot e.val.val
  rw [e.property] at hE
  have hidx := exterior_normal_index s e
  rcases s with ⟨a, b⟩
  cases b <;> simp_all [G.wholeBoxChart_faceEndpoint, cellOn]

private theorem tracePoint_eq_on_exterior (hcount : ∀ k, 0 < nc k) (s : Side)
    (e : ExteriorOn (nx := nx) (ny := ny) (nz := nz) s) :
    (C[cell[e]]).tracePoint s.1 s.2 = (G.wholeBoxChart hcount).tracePoint s.1 s.2 := by
  funext y
  change WithLp.toLp 2 (s.1.insertNth (α := fun _ : Fin 3 => ℝ)
    ((C[cell[e]]).faceEndpoint s) y) = WithLp.toLp 2
      (s.1.insertNth ((G.wholeBoxChart hcount).faceEndpoint s) y)
  rw [G.endpoint_eq_on_exterior hcount s e]

private theorem closed_cell_intervals (i : J) {x : V} (hx : x ∈ K[i]) (k : Fin 3) :
    x k ∈ Icc (G.lower i k) (G.knot k (ix[i,k] + 1)) := by
  rw [G.cell_eq i] at hx
  have h := (mem_closure_axisBox_iff _ _
    (fun k => lt_add_of_pos_right _ (G.width_pos i k))).1 hx k
  simpa only [Pi.add_apply, G.cell_upper] using h

private theorem exterior_of_normal_endpoint (s : Side) (i : J) {x : V} (hx : x ∈ K[i])
    (he : x s.1 = if s.2 then G.knot s.1 (nc s.1) else G.knot s.1 0) :
    (show StokesBrickFaceIncidence nx ny nz from (i, s)).IsExterior := by
  have hi := stokesBrickFineTensorCoord_lt i s.1
  have h := G.closed_cell_intervals i hx s.1
  rcases s with ⟨a, b⟩
  change ix[i,a] < nc a at hi
  cases b
  · have hl : G.knot a ix[i,a] ≤ G.knot a 0 := by
      simpa [lower, he] using h.1
    have hzero : ix[i,a] = 0 := by
      by_contra hn
      exact (not_lt_of_ge hl) (G.knot_lt a (Nat.pos_of_ne_zero hn) hi.le)
    exact hzero
  · have hu : G.knot a (nc a) ≤ G.knot a (ix[i,a] + 1) := by simpa [he] using h.2
    have hlast : ix[i,a] + 1 = nc a := by
      by_contra hn
      have hlt : ix[i,a] + 1 < nc a := by omega
      exact (not_lt_of_ge hu) (G.knot_lt a hlt le_rfl)
    exact hlast

private theorem parameterBox_eq_iUnion (hcount : ∀ k, 0 < nc k) (s : Side) :
    (G.wholeBoxChart hcount).traceParameterBox s.1 =
      ⋃ e : ExteriorOn (nx := nx) (ny := ny) (nz := nz) s,
        (C[cell[e]]).traceParameterBox s.1 := by
  ext y
  constructor
  · intro hy
    let C := G.wholeBoxChart hcount
    let x := C.tracePoint s.1 s.2 y
    have hX (k : Fin 3) : x k ∈ Icc (G.knot k 0) (G.knot k (nc k)) := by
      have hx := C.tracePoint_mem_intervals s.1 s.2 hy k
      change x k ∈ Icc ((G.wholeBoxChart hcount).lower k)
        ((G.wholeBoxChart hcount).lower k + (G.wholeBoxChart hcount).width k) at hx
      rwa [G.box_upper, G.wholeBoxChart_lower] at hx
    have hXΩ : x ∈ closure (Ω : Set V) := by
      have hboxes : x ∈ closure ((axisBox (fun k => G.knot k 0)
          (fun k => G.knot k (nc k))) : Set V) :=
        (mem_closure_axisBox_iff _ _ (fun k => G.knot_lt k (hcount k) le_rfl)).2 hX
      exact G.domain_eq.symm ▸ hboxes
    rw [M.partition.closure_eq] at hXΩ
    obtain ⟨j, hj⟩ := mem_iUnion.1 hXΩ
    let i := G.cells.symm j
    have hx : x ∈ K[i] := by simpa only [i, G.cells.apply_symm_apply] using hj
    have hxN : x s.1 = if s.2 then G.knot s.1 (nc s.1) else G.knot s.1 0 := by
      rw [← G.wholeBoxChart_faceEndpoint hcount s.1 s.2]
      change (s.1.insertNth (α := fun _ : Fin 3 => ℝ) (C.faceEndpoint s) y) s.1 =
        C.faceEndpoint s
      rw [Fin.insertNth_apply_same]
    let e : ExteriorOn (nx := nx) (ny := ny) (nz := nz) s :=
      ⟨⟨(i, s), G.exterior_of_normal_endpoint s i hx hxN⟩, rfl⟩
    refine mem_iUnion.2 ⟨e, ?_⟩
    have hT (l : Fin 2) : x (s.1.succAbove l) = y l := by
      change (s.1.insertNth (α := fun _ : Fin 3 => ℝ) (C.faceEndpoint s) y)
        (s.1.succAbove l) = y l
      rw [Fin.insertNth_apply_succAbove]
    have hcell (l : Fin 2) : y l ∈
        Icc (G.lower i (s.1.succAbove l)) (G.lower i (s.1.succAbove l) +
          G.width i (s.1.succAbove l)) := by
      rw [G.cell_upper, ← hT]
      exact G.closed_cell_intervals i hx (s.1.succAbove l)
    exact ⟨fun l => (hcell l).1, fun l => (hcell l).2⟩
  · intro hy
    obtain ⟨e, he⟩ := mem_iUnion.1 hy
    refine ⟨fun l => ?_, fun l => ?_⟩
    · change (G.wholeBoxChart hcount).lower (s.1.succAbove l) ≤ y l
      rw [G.wholeBoxChart_lower]
      exact (G.knot_le _ (Nat.zero_le _) (stokesBrickFineTensorCoord_lt cell[e] _).le).trans
        (he.1 l)
    · change y l ≤ (G.wholeBoxChart hcount).lower (s.1.succAbove l) +
        (G.wholeBoxChart hcount).width (s.1.succAbove l)
      rw [G.box_upper]
      have h : y l ≤ G.lower cell[e] (s.1.succAbove l) + G.width cell[e] (s.1.succAbove l) :=
        he.2 l
      rw [G.cell_upper] at h
      exact h.trans (G.knot_le _ (stokesBrickFineTensorCoord_lt cell[e] _) le_rfl)

private def openParameterBox (i : J) (a : Fin 3) : Set P :=
  Set.pi univ fun l =>
    Ioo (G.lower i (a.succAbove l)) (G.knot (a.succAbove l) (ix[i,a.succAbove l] + 1))

private theorem parameterBox_ae_eq_open (i : J) (a : Fin 3) :
    (C[i]).traceParameterBox a =ᵐ[volume] G.openParameterBox i a := by
  have h := (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin 2 => (volume : Measure ℝ))
    (f := G.lower i ∘ a.succAbove)
    (g := (G.lower i + G.width i) ∘ a.succAbove)).symm
  change Icc (G.lower i ∘ a.succAbove) ((G.lower i + G.width i) ∘ a.succAbove) =ᵐ[volume] _
  simpa only [openParameterBox, volume_pi,
    Function.comp_apply, Pi.add_apply, G.cell_upper] using h

private theorem openParameterBox_disjoint (s : Side)
    {e f : ExteriorOn (nx := nx) (ny := ny) (nz := nz) s} (hef : e ≠ f) :
    Disjoint (G.openParameterBox cell[e] s.1) (G.openParameterBox cell[f] s.1) := by
  apply Set.disjoint_left.2
  intro y he hf
  have hind (k : Fin 3) : ix[cell[e],k] = ix[cell[f],k] := by
    by_cases hk : k = s.1
    · subst k
      have he' := exterior_normal_index s e
      have hf' := exterior_normal_index s f
      cases hb : s.2 <;> simp [hb] at he' hf' <;> omega
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
      have he' := he l (mem_univ l)
      have hf' := hf l (mem_univ l)
      rcases lt_trichotomy ix[cell[e],s.1.succAbove l] ix[cell[f],s.1.succAbove l] with h | h | h
      · have hb := G.knot_le (s.1.succAbove l) h (stokesBrickFineTensorCoord_lt cell[f] _).le
        exact (lt_irrefl _ (hf'.1.trans (he'.2.trans_le hb))).elim
      · exact h
      · have hb := G.knot_le (s.1.succAbove l) h (stokesBrickFineTensorCoord_lt cell[e] _).le
        exact (lt_irrefl _ (he'.1.trans (hf'.2.trans_le hb))).elim
  apply hef
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (Prod.ext (Fin.ext (hind 0)) (Prod.ext (Fin.ext (hind 1)) (Fin.ext (hind 2))))
    (e.property.trans f.property.symm)

private theorem restrict_parameterBox_eq_sum (hcount : ∀ k, 0 < nc k) (s : Side) :
    (volume : Measure P).restrict ((G.wholeBoxChart hcount).traceParameterBox s.1) =
      ∑ e : ExteriorOn (nx := nx) (ny := ny) (nz := nz) s,
        volume.restrict ((C[cell[e]]).traceParameterBox s.1) := by
  rw [G.parameterBox_eq_iUnion hcount s, ← Measure.sum_fintype]
  apply Measure.restrict_iUnion_ae
  · intro e f hef
    exact (G.openParameterBox_disjoint s hef).aedisjoint.congr
      (G.parameterBox_ae_eq_open cell[e] s.1) (G.parameterBox_ae_eq_open cell[f] s.1)
  · intro e
    exact measurableSet_Icc.nullMeasurableSet

/-- The area measure on a whole outer side is the sum over its exterior fine faces. -/
theorem wholeBoxFaceMeasure_eq_sum (hcount : ∀ k, 0 < nc k) (s : Side) :
    (G.wholeBoxChart hcount).faceMeasure s =
      ∑ e : {e : E // e.val.2 = s}, G.incidenceFaceMeasure e.val.val := by
  rw [StokesBrickCartesianCell.faceMeasure, G.restrict_parameterBox_eq_sum hcount s,
    Measure.map_finset_sum'
      ((G.wholeBoxChart hcount).continuous_tracePoint s).measurable.aemeasurable]
  apply Finset.sum_congr rfl
  intro e _
  have hS : e.val.val.2 = s := e.property
  simp only [incidenceFaceMeasure, StokesBrickCartesianCell.faceMeasure, hS]
  change Measure.map ((G.wholeBoxChart hcount).tracePoint s.1 s.2)
    (volume.restrict ((C[cell[e]]).traceParameterBox s.1)) =
    Measure.map ((C[cell[e]]).tracePoint s.1 s.2)
      (volume.restrict ((C[cell[e]]).traceParameterBox s.1))
  rw [G.tracePoint_eq_on_exterior hcount s e]

/-- The global physical box boundary measure is the sum of the exterior incidence measures. -/
theorem boxBoundaryMeasure_eq_sum_exterior (hcount : ∀ k, 0 < nc k) :
    (G.boxBoundaryData hcount).σ = ∑ e : E, G.incidenceFaceMeasure e.val := by
  rw [G.boxBoundaryData_measure hcount]
  simp_rw [G.wholeBoxFaceMeasure_eq_sum hcount]
  rw [← Fintype.sum_sigma']
  exact Equiv.sum_comp (Equiv.sigmaFiberEquiv (fun e : E => e.val.2))
    (fun e : E => G.incidenceFaceMeasure e.val)

/-- The total area of the box boundary is the sum of the exterior fine facet areas. -/
theorem boxBoundaryArea_eq_sum_exterior (hcount : ∀ k, 0 < nc k) :
    (G.boxBoundaryData hcount).σ.real univ =
      ∑ e : E, (C[e.val.1]).traceArea e.val.2.1 := by
  rw [G.boxBoundaryMeasure_eq_sum_exterior hcount, Measure.real, Measure.finsetSum_apply,
    ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun e _ => (C[e.val.1]).faceMeasure_real_univ e.val.2
  · intro e _
    exact measure_ne_top ((C[e.val.1]).faceMeasure e.val.2) univ

/-- On each exterior facet the box normal is the outward normal of its incident cell. -/
theorem ae_boxBoundaryNormal_eq_exterior (hcount : ∀ k, 0 < nc k) (e : E) :
    (G.boxBoundaryData hcount).ν =ᵐ[G.incidenceFaceMeasure e.val] (C[e.val.1]).outwardNormal := by
  rw [G.boxBoundaryData_normal hcount]
  refine ((C[e.val.1]).ae_mem_relativeOpenFace e.val.2).mono fun x hx => ?_
  let t : ExteriorOn (nx := nx) (ny := ny) (nz := nz) e.val.2 := ⟨e, rfl⟩
  have he : x ∈ (G.wholeBoxChart hcount).relativeOpenFace e.val.2 := by
    refine ⟨hx.1.trans (G.endpoint_eq_on_exterior hcount e.val.2 t), fun k hk => ?_⟩
    have hkx := hx.2 k hk
    change G.lower e.val.1 k < x k ∧ x k < G.lower e.val.1 k + G.width e.val.1 k at hkx
    change (G.wholeBoxChart hcount).lower k < x k ∧
      x k < (G.wholeBoxChart hcount).lower k + (G.wholeBoxChart hcount).width k
    rw [G.cell_upper] at hkx
    rw [G.box_upper, G.wholeBoxChart_lower]
    have hi := stokesBrickFineTensorCoord_lt e.val.1 k
    exact ⟨(G.knot_le k (Nat.zero_le _) hi.le).trans_lt hkx.1,
      hkx.2.trans_le (G.knot_le k hi le_rfl)⟩
  rw [(G.wholeBoxChart hcount).outwardNormal_eq_faceNormal he,
    (C[e.val.1]).outwardNormal_eq_faceNormal hx]

end

end StokesBrickTaylorHoodTensorGrid

end ElmanSilvesterWathen.Chapter03
