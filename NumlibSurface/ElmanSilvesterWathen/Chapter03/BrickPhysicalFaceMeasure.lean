/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPhysicalTrace

/-! # Physical area measures and outward normals on a Cartesian brick -/

namespace ElmanSilvesterWathen.Chapter03.StokesBrickCartesianCell

open Chapter01 EuclideanSpace Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
local notation "Side" => Fin 3 × Bool
variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I} {i : I}
  (C : StokesBrickCartesianCell M i)
local notation "K" => M.partition.cell i

/-- The fixed physical normal coordinate of a face. -/
def faceEndpoint (s : Side) : ℝ := C.lower s.1 + if s.2 then C.width s.1 else 0

/-- Relative interiors of the six physical faces exclude their edges and vertices. -/
def relativeOpenFace (s : Side) : Set V :=
  {x | x s.1 = C.faceEndpoint s ∧
    ∀ k ≠ s.1, x k ∈ Ioo (C.lower k) ((C.lower + C.width) k)}

private theorem hwidth (k : Fin 3) : C.lower k < (C.lower + C.width) k := by
  change C.lower k < C.lower k + C.width k
  linarith only [C.width_pos k]

/-- Inserting the physical normal coordinate is continuous on the tangential plane. -/
theorem continuous_tracePoint (s : Side) : Continuous (C.tracePoint s.1 s.2) := by
  change Continuous (fun y : Fin 2 → ℝ => WithLp.toLp 2
    (s.1.insertNth (α := fun _ : Fin 3 => ℝ) (C.faceEndpoint s) y))
  have h : Continuous (fun y : Fin 2 → ℝ =>
      s.1.insertNth (α := fun _ : Fin 3 => ℝ) (C.faceEndpoint s) y) :=
    continuous_const.finInsertNth s.1 continuous_id
  have hL : Continuous (WithLp.toLp 2 : (Fin 3 → ℝ) → V) := PiLp.continuous_toLp 2 _
  exact hL.comp h

/-- Each face carries the pushforward of Lebesgue area on its physical tangential box. -/
def faceMeasure (s : Side) : Measure V := Measure.map (C.tracePoint s.1 s.2)
  (volume.restrict (C.traceParameterBox s.1))

/-- Physical surface measure is the sum of the six face measures. -/
def surfaceMeasure : Measure V := ∑ s : Side, C.faceMeasure s

instance (s : Side) : IsFiniteMeasure (C.faceMeasure s) := by
  let _ : IsFiniteMeasure (volume.restrict (C.traceParameterBox s.1)) :=
    isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne
  unfold faceMeasure
  infer_instance

instance : IsFiniteMeasure C.surfaceMeasure := by
  unfold surfaceMeasure
  infer_instance

/-- A face measure is dominated by the surface measure of the brick. -/
theorem faceMeasure_le_surfaceMeasure (s : Side) : C.faceMeasure s ≤ C.surfaceMeasure := by
  rw [surfaceMeasure, ← Measure.sum_fintype]
  exact Measure.le_sum _ s

/-- The adjacent upper and lower faces with matching physical endpoint and
tangential intervals carry exactly the same area measure. -/
theorem faceMeasure_eq_of_matching {j : I} (D : StokesBrickCartesianCell M j) (a : Fin 3)
    (hn : C.lower a + C.width a = D.lower a)
    (hl : ∀ k ≠ a, C.lower k = D.lower k) (hw : ∀ k ≠ a, C.width k = D.width k) :
    C.faceMeasure (a, true) = D.faceMeasure (a, false) := by
  have hlo : C.lower ∘ a.succAbove = D.lower ∘ a.succAbove :=
    funext fun l => hl _ (Fin.succAbove_ne _ _)
  have hhi : (C.lower + C.width) ∘ a.succAbove = (D.lower + D.width) ∘ a.succAbove := by
    funext l
    simp only [Function.comp_apply, Pi.add_apply, hl _ (Fin.succAbove_ne _ _),
      hw _ (Fin.succAbove_ne _ _)]
  have hp : C.tracePoint a true = D.tracePoint a false := by
    funext y
    simp only [tracePoint, Bool.false_eq_true, ite_true, ite_false, hn, add_zero]
  change Measure.map (C.tracePoint a true) (volume.restrict (C.traceParameterBox a)) =
    Measure.map (D.tracePoint a false) (volume.restrict (D.traceParameterBox a))
  simp only [hp, traceParameterBox, hlo, hhi]

/-- The total face measure is the product of its two physical tangential widths. -/
theorem faceMeasure_real_univ (s : Side) : (C.faceMeasure s).real univ = C.traceArea s.1 := by
  rw [Measure.real, faceMeasure, Measure.map_apply (C.continuous_tracePoint s).measurable
    MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  change (volume (Icc (fun j : Fin 2 => C.lower (s.1.succAbove j))
    (fun j => (C.lower + C.width) (s.1.succAbove j)))).toReal = _
  rw [Real.volume_Icc_pi_toReal (fun j => (C.hwidth (s.1.succAbove j)).le)]
  simp only [Pi.add_apply, add_sub_cancel_left, traceArea]
  have he := (Finset.mul_prod_erase (s := Finset.univ) C.width (Finset.mem_univ s.1)).symm
  apply mul_left_cancel₀ (C.width_pos s.1).ne'
  exact (Fin.prod_univ_succAbove C.width s.1).symm.trans he

private theorem relativeOpenFace_measurableSet (s : Side) :
    MeasurableSet (C.relativeOpenFace s) := by
  classical
  have he : C.relativeOpenFace s = {x : V | x s.1 = C.faceEndpoint s} ∩
      ⋂ k : Fin 3, {x : V | k ≠ s.1 → x k ∈ Ioo (C.lower k) ((C.lower + C.width) k)} := by
    ext x
    simp [relativeOpenFace]
  rw [he]
  apply MeasurableSet.inter
  · exact measurableSet_eq_fun (EuclideanSpace.proj s.1).continuous.measurable measurable_const
  · apply MeasurableSet.iInter
    intro k
    by_cases hk : k = s.1
    · simp [hk]
    · have he : {x : V | k ≠ s.1 → x k ∈ Ioo (C.lower k) ((C.lower + C.width) k)} =
          (EuclideanSpace.proj k) ⁻¹' (Ioo (C.lower k) ((C.lower + C.width) k)) := by
        ext x
        exact ⟨fun h => h hk, fun h _ => h⟩
      rw [he]
      exact (EuclideanSpace.proj k).continuous.measurable measurableSet_Ioo

private theorem tracePoint_mem_relativeOpenFace (s : Side) {y : Fin 2 → ℝ}
    (hy : ∀ j, y j ∈ Ioo (C.lower (s.1.succAbove j)) ((C.lower + C.width) (s.1.succAbove j))) :
    C.tracePoint s.1 s.2 y ∈ C.relativeOpenFace s := by
  refine ⟨?_, fun k hk => ?_⟩
  · change (s.1.insertNth (α := fun _ : Fin 3 => ℝ) (C.faceEndpoint s) y) s.1 = C.faceEndpoint s
    rw [Fin.insertNth_apply_same]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    change (s.1.insertNth (α := fun _ : Fin 3 => ℝ) (C.faceEndpoint s) y) (s.1.succAbove j) ∈ _
    rw [Fin.insertNth_apply_succAbove]
    exact hy j

/-- Edges and vertices have zero area in each actual face measure. -/
theorem ae_mem_relativeOpenFace (s : Side) : ∀ᵐ x ∂C.faceMeasure s, x ∈ C.relativeOpenFace s := by
  unfold faceMeasure
  refine (ae_map_iff (C.continuous_tracePoint s).measurable.aemeasurable
    (C.relativeOpenFace_measurableSet s)).2 ?_
  let U : Set (Fin 2 → ℝ) := Set.pi univ fun j =>
    Ioo (C.lower (s.1.succAbove j)) ((C.lower + C.width) (s.1.succAbove j))
  have he : U =ᵐ[volume] C.traceParameterBox s.1 := by
    simpa only [U, traceParameterBox, volume_pi, Function.comp_apply] using
      (Measure.univ_pi_Ioo_ae_eq_Icc (f := C.lower ∘ s.1.succAbove)
        (g := (C.lower + C.width) ∘ s.1.succAbove))
  rw [← Measure.restrict_congr_set he]
  have hU : MeasurableSet U := MeasurableSet.pi (to_countable univ) (fun _ _ => measurableSet_Ioo)
  exact (ae_restrict_mem hU).mono fun y hy =>
    C.tracePoint_mem_relativeOpenFace s (fun j => hy j trivial)

/-- The relative interiors lie on the frontier of the actual open physical cell. -/
theorem relativeOpenFace_subset_frontier (s : Side) :
    C.relativeOpenFace s ⊆ frontier (K : Set V) := by
  intro x hx
  rw [frontier, (M.partition.cell i).isOpen.interior_eq, C.cell_eq]
  have hs := hx.1
  refine ⟨(mem_closure_axisBox_iff _ _ C.hwidth).2 (fun k => ?_), fun h => ?_⟩
  · by_cases hk : k = s.1
    · subst k
      rw [hs]
      rcases s with ⟨a, b⟩
      cases b <;> simp [faceEndpoint, (C.width_pos a).le]
    · exact Ioo_subset_Icc_self (hx.2 k hk)
  · have hK := mem_axisBox.1 h s.1
    rw [hs] at hK
    rcases s with ⟨a, b⟩
    cases b <;> simp [faceEndpoint, Pi.add_apply] at hK

private theorem eq_of_mem_relativeOpenFaces {r s : Side} {x : V}
    (hr : x ∈ C.relativeOpenFace r) (hs : x ∈ C.relativeOpenFace s) : r = s := by
  have ha : r.1 = s.1 := by
    by_contra he
    have hx := hs.2 r.1 he
    rw [hr.1] at hx
    rcases r with ⟨a, b⟩
    cases b <;> simp [faceEndpoint, Pi.add_apply] at hx
  rcases r with ⟨a, b⟩
  rcases s with ⟨a', b'⟩
  change a = a' at ha
  subst a'
  have he := hr.1.symm.trans hs.1
  cases b <;> cases b' <;> simp [faceEndpoint] at he ⊢ <;> linarith only [he, C.width_pos a]

/-- The unit outward normal on one physical Cartesian face. -/
def faceNormal (s : Side) : V := single s.1 (if s.2 then 1 else -1)

/-- The upper and lower coordinate normals are opposite. -/
theorem faceNormal_upper_eq_neg_lower (a : Fin 3) :
    faceNormal (a, true) = -faceNormal (a, false) := by
  change EuclideanSpace.single a (1 : ℝ) = -EuclideanSpace.single a (-1 : ℝ)
  unfold EuclideanSpace.single
  rw [← PiLp.single_neg, neg_neg]

/-- The unit normal on the relative interiors, with an arbitrary zero representative elsewhere. -/
def outwardNormal (x : V) : V := by
  classical
  exact if h : ∃ s : Side, x ∈ C.relativeOpenFace s then faceNormal h.choose else 0

/-- The surface normal agrees with the signed coordinate vector on its face. -/
theorem outwardNormal_eq_faceNormal {s : Side} {x : V} (hx : x ∈ C.relativeOpenFace s) :
    C.outwardNormal x = faceNormal s := by
  have he : ∃ t : Side, x ∈ C.relativeOpenFace t := ⟨s, hx⟩
  rw [outwardNormal, dite_eq_left he, C.eq_of_mem_relativeOpenFaces he.choose_spec hx]

/-- The coordinate normal selected by the face has Euclidean norm one. -/
theorem norm_faceNormal (s : Side) : ‖faceNormal s‖ = 1 := by
  rcases s with ⟨a, b⟩
  cases b <;> simp [faceNormal, EuclideanSpace.single, PiLp.norm_single]

/-- Integrals against physical area are the actual tangential parameter integrals. -/
theorem integral_faceMeasure_of_continuousOn (s : Side) {f : V → ℝ}
    (hf : ContinuousOn f (closure (K : Set V))) :
    (∫ x, f x ∂C.faceMeasure s) = ∫ y in C.traceParameterBox s.1, f (C.tracePoint s.1 s.2 y) := by
  have hσ : ∀ᵐ x ∂C.faceMeasure s, x ∈ closure (K : Set V) :=
    (C.ae_mem_relativeOpenFace s).mono fun x hx => (C.relativeOpenFace_subset_frontier s hx).1
  have hm := hf.aestronglyMeasurable (μ := C.faceMeasure s) measurableSet_closure
  rw [Measure.restrict_eq_self_of_ae_mem hσ] at hm
  exact integral_map (C.continuous_tracePoint s).measurable.aemeasurable hm

/-- Functions continuous on the closed cell are integrable on each actual face. -/
theorem integrable_faceMeasure_of_continuousOn (s : Side) {f : V → ℝ}
    (hf : ContinuousOn f (closure (K : Set V))) : Integrable f (C.faceMeasure s) := by
  have hσ : ∀ᵐ x ∂C.faceMeasure s, x ∈ closure (K : Set V) :=
    (C.ae_mem_relativeOpenFace s).mono fun x hx => (C.relativeOpenFace_subset_frontier s hx).1
  have hc := (M.bounded.subset (M.partition.cell_le i)).isCompact_closure
  have hi := hf.integrableOn_compact (μ := C.faceMeasure s) hc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hσ] at hi

end
end ElmanSilvesterWathen.Chapter03.StokesBrickCartesianCell
