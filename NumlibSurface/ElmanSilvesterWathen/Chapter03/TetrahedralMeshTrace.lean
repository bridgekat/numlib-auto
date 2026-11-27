/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Numlib.Analysis.Sobolev.Boundary.HausdorffBoundaryMeasure
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralMeshBoundary

/-! # The global physical trace on a fitted Lipschitz tetrahedral mesh -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set StokesTetrahedronFacetIncidence
  TopologicalSpace
open scoped ContDiff InnerProductSpace

noncomputable section

private theorem integrable_normal_coordinate {N : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin N))} (B : BoundaryData U) (k : Fin N) :
    Integrable (fun x => B.ν x k) B.σ :=
  Integrable.of_bound (B.aestronglyMeasurable_ν_apply k) 1 <| by
    simpa only [Real.norm_eq_abs] using B.ae_abs_ν_apply_le k

-- Restricting the surface measure of a BoundaryData while preserving
-- Gauss–Green can only remove a null set, since the normal has unit length.
private theorem boundaryData_agree_of_measure_restrict {N : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin N))} (B D : BoundaryData U)
    {s : Set (EuclideanSpace ℝ (Fin N))} (hσ : B.σ = D.σ.restrict s) :
    B.σ = D.σ ∧ B.ν =ᵐ[B.σ] D.ν := by
  let S := toMeasurable D.σ s
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hσS : B.σ = D.σ.restrict S := by
    change B.σ = D.σ.restrict (toMeasurable D.σ s)
    rwa [Measure.restrict_toMeasurable (measure_ne_top D.σ s)]
  have hν (k : Fin N) :
      S.indicator (fun x => B.ν x k) =ᵐ[D.σ] (fun x => D.ν x k) := by
    have hB : Integrable (S.indicator fun x => B.ν x k) D.σ := by
      rw [integrable_indicator_iff hS, IntegrableOn, ← hσS]
      exact integrable_normal_coordinate B k
    refine ae_eq_of_integral_contDiff_smul_eq hB.locallyIntegrable
      (integrable_normal_coordinate D k).locallyIntegrable ?_
    intro φ hφ _
    have hf : ContDiff ℝ 1 (fun x => φ x • (single k 1 : EuclideanSpace ℝ (Fin N))) :=
      (hφ.of_le (by simp)).smul_const _
    have hflux := (B.integral_div_eq_of_contDiff hf).symm.trans
      (D.integral_div_eq_of_contDiff hf)
    have he : (fun x => φ x • S.indicator (fun y => B.ν y k) x) =
        S.indicator (fun x => φ x • B.ν x k) := by
      funext x
      by_cases hx : x ∈ S <;> simp [hx]
    rw [he, integral_indicator hS, ← hσS]
    simpa only [real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial,
      one_mul, smul_eq_mul] using hflux
  have hs : ∀ᵐ x ∂D.σ, x ∈ S := by
    filter_upwards [ae_all_iff.2 hν, D.ae_norm_ν] with x hx hn
    by_contra hnot
    have hz : D.ν x = 0 := by
      ext k
      exact (hx k).symm.trans (indicator_of_notMem hnot _)
    simp [hz] at hn
  have heq : B.σ = D.σ := hσS.trans (Measure.restrict_eq_self_of_ae_mem hs)
  refine ⟨heq, ?_⟩
  rw [heq]
  filter_upwards [hs, ae_all_iff.2 hν] with x hx hN
  ext k
  exact (indicator_of_mem hx _).symm.trans (hN k)

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonTetrahedralMesh Ω I)

local notation "E" => StokesTetrahedronExteriorIncidence M

/-- The physical exterior facet measure and normal agree with the Lipschitz graph atlas data. -/
theorem stokesTetrahedronMeshBoundaryData_agrees_lipschitz
    (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V)) :
    let B := stokesTetrahedronMeshBoundaryData_of_isLipschitzDomain M hΩ
    let D := hΩ.boundaryData M.bounded
    B.σ = D.σ ∧ B.ν =ᵐ[B.σ] D.ν := by
  dsimp only
  let S := ⋃ e : E, openFace M e.val
  have hS : S ⊆ frontier (Ω : Set V) := by
    intro x hx
    obtain ⟨e, he⟩ := mem_iUnion.1 hx
    exact (not_isInterior_iff_subset_frontier M e.val).1 e.property he
  apply boundaryData_agree_of_measure_restrict (s := S)
  change stokesTetrahedronMeshExteriorMeasure M = (hΩ.boundaryData M.bounded).σ.restrict S
  rw [stokesTetrahedronMeshExteriorMeasure_eq_hausdorff M hΩ.interior_closure_eq,
    hΩ.boundaryData_σ_eq_restrict_euclideanHausdorffMeasure M.bounded,
    Measure.restrict_restrict_of_subset hS]

/-- The exterior measure is the full normalized Hausdorff area of the Lipschitz frontier. -/
theorem stokesTetrahedronMeshExteriorMeasure_eq_frontier
    (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V)) :
    stokesTetrahedronMeshExteriorMeasure M = (μHE[2] : Measure V).restrict (frontier (Ω : Set V)) :=
  (stokesTetrahedronMeshBoundaryData_agrees_lipschitz M hΩ).1.trans
    (hΩ.boundaryData_σ_eq_restrict_euclideanHausdorffMeasure M.bounded)

/-- The Lipschitz atlas transversal field is also transversal for the physical mesh exterior. -/
theorem stokesTetrahedronMeshBoundaryData_hasTransversalField
    (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V)) :
    (stokesTetrahedronMeshBoundaryData_of_isLipschitzDomain M hΩ).HasTransversalField := by
  let B := stokesTetrahedronMeshBoundaryData_of_isLipschitzDomain M hΩ
  let D := hΩ.boundaryData M.bounded
  obtain ⟨hσ, hν⟩ := stokesTetrahedronMeshBoundaryData_agrees_lipschitz M hΩ
  obtain ⟨w, hw, hc, ha⟩ := (hΩ.lipschitzGraphAtlas M.bounded).hasTransversalField hΩ M.bounded
  refine ⟨w, hw, hc, ?_⟩
  change ∀ᵐ x ∂D.σ, 1 ≤ ⟪w x, D.ν x⟫_ℝ at ha
  have hm : ∀ᵐ x ∂B.σ, 1 ≤ ⟪w x, D.ν x⟫_ℝ := hσ.symm ▸ ha
  exact (hν.and hm).mono fun x hx => by simpa only [hx.1] using hx.2

/-- The global Sobolev trace family on the physical boundary of a finite fitted Lipschitz mesh. -/
def stokesTetrahedronMeshTraceFamily
    (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V)) :
    (stokesTetrahedronMeshBoundaryData_of_isLipschitzDomain M hΩ).TraceFamily :=
  (stokesTetrahedronMeshBoundaryData_of_isLipschitzDomain M hΩ).traceFamily
    (stokesTetrahedronMeshBoundaryData_hasTransversalField M hΩ)
    (fun _ _ hp => hΩ.hasSmoothDensity M.bounded hp)
    (fun _ _ hp => hΩ.hasUniformSmoothDensity M.bounded hp)

end

end ElmanSilvesterWathen.Chapter03
