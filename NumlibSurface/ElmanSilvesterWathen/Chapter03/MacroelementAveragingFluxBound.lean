/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementFluxOverlap
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementSideComparison
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularAveragingGradient

/-!
# Elman, Silvester and Wathen, Chapter 3: Normalized averaging flux defects

This module accompanies Chapter 3 of [elman2014finite]. The normal flux defect on a physical fine
side is bounded by its length and the derivatives on the incident cell's vertex patch.
-/

open EuclideanSpace MeasureTheory TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "normalCoord" => (![1, 0, 1, 0] : Fin 4 → Fin 2)

variable {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)

/-- The normal flux defect on a physical fine side is bounded by its length
and the derivatives on the incident cell's vertex patch. -/
theorem stokesRectangleAveraging_sideFluxDefect_le
    (f : Fin 2 → V → ℝ) (hf : ∀ k, ContDiff ℝ 1 (f k))
    (hz : ∀ k e, e ∈ poissonRectangleDirichletSides M R →
      Set.EqOn (f k) 0 ((M.cells e.1).edge e.2))
    {ρ : ℝ} (ha : ∀ i, (M.cells i).aspect ≤ ρ) (G : I → ℝ)
    (hG : ∀ i (a k : Fin 2), Real.sqrt (∫ x in ((M.cells i).cell : Set V),
      (fderiv ℝ (f k) x (EuclideanSpace.single a 1)) ^ 2) ≤ G i) (e : I × Fin 4) :
    let g := fun k => poissonRectangleAveragingData M (poissonRectangleDirichletSides M R) (f k)
    ‖stokesRectangleSideFlux M f e - stokesRectangleNodalSideFlux (M := M) e g‖ ≤
      poissonRectangleSideLength (M.cells e.1) e.2 * (8 * Real.sqrt ρ *
        Real.sqrt (∑ i ∈ poissonRectangleVertexPatch M e.1, G i ^ 2)) := by
  let k := normalCoord e.2
  let v := poissonRectangleAveragingData M (poissonRectangleDirichletSides M R) (f k)
  let K := Real.sqrt (∑ i ∈ poissonRectangleVertexPatch M e.1, G i ^ 2)
  let E := 7 * Real.sqrt ρ * K
  have hbound (a : Fin 4) : ‖v ((M.cells e.1).vertex a) -
      poissonRectangleCellMean (M.cells e.1) (f k)‖ ≤ E :=
    poissonRectangleAveragingData_nodal_patch_bound M R (hf k) (hz k) ha G
      (fun i a => hG i a k) e.1 a
  have hs := poissonRectangle_q1Interp_side_flux_defect_le M R (hf k) v e
    (hbound (PoissonRectangle.edgeStart e.2)) (hbound (PoissonRectangle.edgeEnd e.2))
  rw [← poissonRectangleSideLength_eq_endpoint_dist M e] at hs
  let a := poissonRectangleSideNormalSign e.2
  have hunit (b : Fin 4) : ‖poissonRectangleSideNormalSign b‖ = 1 := by
    fin_cases b <;> norm_num [poissonRectangleSideNormalSign]
  have hn : stokesRectangleNodalSideFlux (M := M) e (fun b =>
        poissonRectangleAveragingData M (poissonRectangleDirichletSides M R) (f b)) =
      a * ∫ x, poissonRectangleSideTrace M R e (M.q1Interp v) x ∂poissonRectangleSideMeasure M e :=
    congrArg (a * ·) (poissonRectangle_q1Interp_side_integral M R v e).symm
  have hself : G e.1 ≤ K := by
    have hm : e.1 ∈ poissonRectangleVertexPatch M e.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (0 : Fin 4), 0, rfl⟩
    apply (sq_le_sq₀ ((Real.sqrt_nonneg _).trans (hG e.1 0 k)) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.single_le_sum (f := fun i => G i ^ 2) (fun _ _ => sq_nonneg _) hm
  have hd : Real.sqrt (M.cells e.1).aspect *
        Real.sqrt (∫ x in ((M.cells e.1).cell : Set V),
          (fderiv ℝ (f k) x (EuclideanSpace.single k 1)) ^ 2) + E ≤
      8 * Real.sqrt ρ * K := by
    have hle := mul_le_mul (Real.sqrt_le_sqrt (ha e.1)) ((hG e.1 k k).trans hself)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg ρ)
    exact (add_le_add hle (le_refl E)).trans_eq (by dsimp only [E]; ring)
  dsimp only
  rw [hn]
  unfold stokesRectangleSideFlux
  change ‖a * _ - a * _‖ ≤ _
  have hnorm : ‖a‖ = 1 := hunit e.2
  rw [← mul_sub, norm_mul, hnorm, one_mul]
  exact hs.trans (mul_le_mul_of_nonneg_left hd (poissonRectangleSideLength_pos _ _).le)

set_option maxHeartbeats 2500000 in
-- The flux is the signed sum of physical side integrals with distinct dependent cell patches.
set_option linter.unusedFintypeInType false in
/-- The coefficient of the interface hat is controlled by the patch
derivative norms along that interface. The constant uses only the common
aspect cap and the four-cell reference incidence. -/
theorem stokesRectangleAveragingPairFluxDefect_div_le
    {j k : J} (d : StokesRectangleInterfaceNode A j k)
    (ref : StokesRectangleMacroelementReference (id : Fin 4 → Fin 4) (fun a => a + 1) A j)
    (f : Fin 2 → V → ℝ) (hf : ∀ a, ContDiff ℝ 1 (f a))
    (hz : ∀ a e, e ∈ poissonRectangleDirichletSides M R →
      Set.EqOn (f a) 0 ((M.cells e.1).edge e.2))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ) (G : I → ℝ)
    (hG : ∀ i (a b : Fin 2), Real.sqrt (∫ x in ((M.cells i).cell : Set V),
      (fderiv ℝ (f b) x (EuclideanSpace.single a 1)) ^ 2) ≤ G i) :
    let F := stokesRectangleMacroelementPairSides A j k
    let g := fun a => poissonRectangleAveragingData M (poissonRectangleDirichletSides M R) (f a)
    let L := poissonRectangleInterfaceHatIntegral M R F d.vertex
    ‖(stokesRectanglePairFlux A f j k - stokesRectangleNodalPairFlux A j k g) / L‖ ≤
      (16 * ρ ^ 4 * Real.sqrt ρ) * (∑ e ∈ F,
        Real.sqrt (∑ i ∈ poissonRectangleVertexPatch M e.1, G i ^ 2)) := by
  classical
  let F := stokesRectangleMacroelementPairSides A j k
  let g := fun a => poissonRectangleAveragingData M (poissonRectangleDirichletSides M R) (f a)
  let L := poissonRectangleInterfaceHatIntegral M R F d.vertex
  let K (e : I × Fin 4) := Real.sqrt (∑ i ∈ poissonRectangleVertexPatch M e.1, G i ^ 2)
  obtain ⟨f₀, hf₀, he₀⟩ := d.incident
  have hL : 0 < L := poissonRectangleInterfaceHatIntegral_pos M R F d.vertex d.incident
  have hlen₀ : poissonRectangleSideLength (M.cells f₀.1) f₀.2 ≤ 2 * L := by
    have h := poissonRectangleInterfaceHatIntegral_ge_half_side M R F d.vertex f₀ hf₀ he₀
    rw [poissonRectangleSideMeasure_real_univ_eq,
      ← poissonRectangleSideLength_eq_endpoint_dist M f₀] at h
    change poissonRectangleSideLength (M.cells f₀.1) f₀.2 / 2 ≤ L at h
    linarith
  have howner (e : I × Fin 4) (he : e ∈ F) : A.owner e.1 = j := by
    obtain ⟨_, h, _⟩ := (mem_stokesRectangleMacroelementPairSides_iff A j k e).mp he
    exact h
  have hlen (e : I × Fin 4) (he : e ∈ F) :
      poissonRectangleSideLength (M.cells e.1) e.2 ≤ ρ ^ 4 * (2 * L) :=
    (stokesRectangleMacroelement_sideLength_le ref hρ ha e f₀ (howner e he) (howner f₀ hf₀)).trans
      (mul_le_mul_of_nonneg_left hlen₀ (by positivity))
  change ‖(stokesRectanglePairFlux A f j k - stokesRectangleNodalPairFlux A j k g) / L‖ ≤
    (16 * ρ ^ 4 * Real.sqrt ρ) * ∑ e ∈ F, K e
  rw [norm_div, Real.norm_of_nonneg hL.le, div_le_iff₀ hL]
  unfold stokesRectanglePairFlux stokesRectangleNodalPairFlux
  rw [LinearMap.sum_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ e ∈ F, (ρ ^ 4 * (2 * L)) * (8 * Real.sqrt ρ * K e) := by
      refine Finset.sum_le_sum fun e he =>
        (stokesRectangleAveraging_sideFluxDefect_le (M := M) (R := R) f hf hz ha G hG e).trans ?_
      exact mul_le_mul_of_nonneg_right (hlen e he) (by positivity)
    _ = _ := by
      simp only [show ∀ e, ρ ^ 4 * (2 * L) * (8 * Real.sqrt ρ * K e) =
        ((16 * ρ ^ 4 * Real.sqrt ρ) * L) * K e by intro e; ring, ← Finset.mul_sum]
      ring

end
end ElmanSilvesterWathen.Chapter03
