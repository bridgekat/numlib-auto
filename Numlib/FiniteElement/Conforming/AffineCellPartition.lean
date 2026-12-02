/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.Integral.IntegrationByPartsOffAffineSubspaces
import Numlib.FiniteElement.Conforming.Triangulation

/-!
# Sobolev conformity on finite affine cell partitions
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

/-- A finite open-cell partition with compact closed cells and with cell
boundaries contained in a finite family of proper affine subspaces. -/
structure AffineCellPartition {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (I J : Type*) where
  cell : I → Opens (EuclideanSpace ℝ (Fin d))
  face : J → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))
  cell_le : ∀ i, cell i ≤ Ω
  closure_eq : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) =
    ⋃ i, closure (cell i : Set (EuclideanSpace ℝ (Fin d)))
  cell_disjoint : Pairwise (fun i j =>
    Disjoint (cell i : Set (EuclideanSpace ℝ (Fin d))) (cell j : Set (EuclideanSpace ℝ (Fin d))))
  bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))
  face_proper : ∀ j, face j ≠ ⊤
  cell_frontier_subset : ∀ i, frontier (cell i : Set (EuclideanSpace ℝ (Fin d))) ⊆
    ⋃ j, (face j : Set (EuclideanSpace ℝ (Fin d)))

namespace AffineCellPartition

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {I J : Type*}

local notation "V" => EuclideanSpace ℝ (Fin d)

variable (M : AffineCellPartition Ω I J)

private theorem cell_compact (i : I) : IsCompact (closure (M.cell i : Set V)) :=
  (M.bounded.subset (SetLike.coe_subset_coe.2 (M.cell_le i))).isCompact_closure

/-- Away from the affine faces, the open cells cover the physical domain. -/
theorem mem_cell_of_off_faces {x : V} (hx : x ∈ Ω)
    (hface : x ∉ ⋃ j, (M.face j : Set V)) : ∃ i, x ∈ M.cell i := by
  have hclose : x ∈ closure (Ω : Set V) := subset_closure hx
  rw [M.closure_eq, Set.mem_iUnion] at hclose
  obtain ⟨i, hi⟩ := hclose
  refine ⟨i, ?_⟩
  by_contra hn
  apply hface
  exact M.cell_frontier_subset i ⟨hi, by rwa [(M.cell i).isOpen.interior_eq]⟩

/-- The open cells cover the domain up to the measure-zero faces. -/
theorem iUnion_cell_ae_eq [Finite J] :
    (⋃ i, (M.cell i : Set V)) =ᵐ[volume] (Ω : Set V) := by
  have hnull : (volume : Measure V) (⋃ j, (M.face j : Set V)) = 0 :=
    measure_iUnion_null fun j => Measure.addHaar_affineSubspace volume _ (M.face_proper j)
  have hfaces : ∀ᵐ x ∂(volume : Measure V), x ∉ ⋃ j, (M.face j : Set V) := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [hfaces] with x hx
  apply propext
  refine ⟨?_, fun h => Set.mem_iUnion.2 (M.mem_cell_of_off_faces h hx)⟩
  intro h
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
  exact M.cell_le i hi

/-- The volume measure of the domain is the sum of the open-cell measures. -/
theorem volume_restrict_eq_sum [Fintype I] [Finite J] :
    volume.restrict (Ω : Set V) = ∑ i, volume.restrict (M.cell i : Set V) := by
  rw [Measure.restrict_congr_set M.iUnion_cell_ae_eq.symm,
    Measure.restrict_iUnion M.cell_disjoint (fun i => (M.cell i).isOpen.measurableSet),
    Measure.sum_fintype]

/-- A family of cell functions is compatible when it takes the same values
on intersections of the closed cells. -/
def Compatible (g : I → V → ℝ) : Prop :=
  ∀ i j, EqOn (g i) (g j) (closure (M.cell i : Set V) ∩ closure (M.cell j : Set V))

/-- A compatible family determines a function on the closed domain. -/
noncomputable def glue (g : I → V → ℝ) (x : V) : ℝ := by
  classical
  exact if h : ∃ i, x ∈ closure (M.cell i : Set V) then g h.choose x else 0

/-- The glued function agrees with each cell function on its closed cell. -/
theorem glue_eqOn {g : I → V → ℝ} (hg : M.Compatible g) (i : I) :
    EqOn (M.glue g) (g i) (closure (M.cell i : Set V)) := by
  classical
  intro x hx
  unfold glue
  rw [dite_eq_left ⟨i, hx⟩]
  exact hg _ i ⟨(show ∃ i, x ∈ closure (M.cell i : Set V) from ⟨i, hx⟩).choose_spec, hx⟩

/-- Finitely many continuous compatible pieces glue continuously up to the boundary. -/
theorem continuousOn_glue [Finite I] {g : I → V → ℝ} (hg : M.Compatible g)
    (hc : ∀ i, ContinuousOn (g i) (closure (M.cell i : Set V))) :
    ContinuousOn (M.glue g) (closure (Ω : Set V)) := by
  rw [M.closure_eq]
  exact (locallyFinite_of_finite _).continuousOn_iUnion (fun _ => isClosed_closure)
    (fun i => (hc i).congr (M.glue_eqOn hg i))

variable [Fintype I]

/-- The cellwise derivative, with values on the negligible cell boundaries
chosen to be zero. -/
noncomputable def pieceFDeriv (g : I → V → ℝ) (x : V) : V →L[ℝ] ℝ :=
  ∑ i, (M.cell i : Set V).indicator (fderiv ℝ (g i)) x

/-- The cellwise derivative on an open cell is its classical derivative. -/
theorem pieceFDeriv_of_mem (g : I → V → ℝ) (i : I) {x : V} (hx : x ∈ M.cell i) :
    M.pieceFDeriv g x = fderiv ℝ (g i) x := by
  classical
  unfold pieceFDeriv
  rw [Finset.sum_eq_single i]
  · rw [indicator_of_mem hx]
  · intro j _ hj
    exact indicator_of_notMem (fun hy => Set.disjoint_left.1 (M.cell_disjoint hj.symm) hx hy) _
  · simp

private theorem memLp_top_pieceFDeriv {g : I → V → ℝ} (hg : ∀ i, ContDiff ℝ 1 (g i)) :
    MemLp (M.pieceFDeriv g) ⊤ (volume.restrict (Ω : Set V)) := by
  have hmeas : Measurable (M.pieceFDeriv g) := by
    unfold pieceFDeriv
    exact Finset.measurable_sum Finset.univ fun i _ =>
      ((hg i).continuous_fderiv one_ne_zero).measurable.indicator (M.cell i).isOpen.measurableSet
  have hnorm (i : I) : ∃ C : ℝ, ∀ x ∈ M.cell i, ‖fderiv ℝ (g i) x‖ ≤ C := by
    obtain ⟨C, hC⟩ := (M.cell_compact i).exists_bound_of_continuousOn
      ((hg i).continuous_fderiv one_ne_zero).continuousOn
    exact ⟨C, fun x hx => hC x (subset_closure hx)⟩
  choose C hC using hnorm
  refine memLp_top_of_bound hmeas.aestronglyMeasurable (∑ i, max (C i) 0)
    (Filter.Eventually.of_forall fun x => (norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hx : x ∈ M.cell i
  · rw [indicator_of_mem hx]
    exact (hC i x hx).trans (le_max_left _ _)
  · rw [indicator_of_notMem hx, norm_zero]
    exact le_max_right _ _

/-- A continuous piecewise smooth function has its cellwise classical
derivative as weak derivative on the domain. -/
theorem hasWeakFDerivOn_of_piecewise [Finite J] (hd : 2 ≤ d) {u : V → ℝ} (hu : ContinuousOn u Ω)
    {g : I → V → ℝ} (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hug : ∀ i, EqOn u (g i) (M.cell i : Set V)) :
    HasWeakFDerivOn u (M.pieceFDeriv g) Ω volume := by
  have hloc := (M.memLp_top_pieceFDeriv hg).locallyIntegrableOn le_top
  have huloc : LocallyIntegrableOn u (Ω : Set V) volume :=
    hu.locallyIntegrableOn Ω.isOpen.measurableSet
  rw [hasWeakFDerivOn_iff]
  refine ⟨huloc, hloc, fun φ v => ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [show fderiv ℝ (φ : V → ℝ) x v = 0 from (φ.fderivApply v).eq_zero_of_notMem hx,
        zero_smul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [φ.eq_zero_of_notMem hx, zero_smul])]
  refine integral_fderiv_smul_eq_neg_smul_fderiv_of_integrable_off_affineSubspaces (μ := volume)
    (by rwa [finrank_euclideanSpace_fin]) v (S := M.face) M.face_proper ?_ ?_ ?_ ?_
      (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
  · exact (hloc.comp_continuousLinearMap (ContinuousLinearMap.apply ℝ ℝ v))
      |>.integrable_smul_left_of_tsupport_subset φ.continuous φ.hasCompactSupport φ.tsupport_subset
  · exact huloc.integrable_smul_left_of_tsupport_subset (φ.fderivApply v).continuous
      (φ.fderivApply v).hasCompactSupport (φ.fderivApply v).tsupport_subset
  · exact fun x hx => hu.continuousAt (Ω.isOpen.mem_nhds (φ.tsupport_subset hx))
  · intro x hx hf
    obtain ⟨i, hi⟩ := M.mem_cell_of_off_faces (φ.tsupport_subset hx) hf
    rw [M.pieceFDeriv_of_mem g i hi]
    refine ((hg i).differentiable one_ne_zero x).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [(M.cell i).isOpen.mem_nhds hi] with y hy
    exact hug i hy

omit [Fintype I] in
/-- Compatible smooth cell functions glue to a first-order Sobolev function. -/
theorem memSobolev_glue [Finite I] [Finite J] (hd : 2 ≤ d) {g : I → V → ℝ}
    (hg : M.Compatible g) (hc : ∀ i, ContDiff ℝ 1 (g i)) (p : ℝ≥0∞) :
    MemSobolev (M.glue g) 1 p Ω volume := by
  let _ := Fintype.ofFinite I
  have hcont := M.continuousOn_glue hg (fun i => (hc i).continuous.continuousOn)
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set V)) :=
    isFiniteMeasure_restrict.2 M.bounded.measure_lt_top.ne
  refine (M.hasWeakFDerivOn_of_piecewise hd (hcont.mono subset_closure) hc
    (fun i => (M.glue_eqOn hg i).mono subset_closure)).memSobolev ?_ ?_
  · obtain ⟨C, hC⟩ := M.bounded.isCompact_closure.exists_bound_of_continuousOn hcont
    exact MemLp.of_bound ((hcont.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet) C
      ((ae_restrict_iff' Ω.isOpen.measurableSet).2
        (Filter.Eventually.of_forall fun x hx => hC x (subset_closure hx)))
  · exact (M.memLp_top_pieceFDeriv hc).mono_exponent le_top

end AffineCellPartition
