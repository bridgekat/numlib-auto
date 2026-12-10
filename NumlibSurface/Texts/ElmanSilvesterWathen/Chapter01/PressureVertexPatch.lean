/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularAveragingL2

/-!
# Elman, Silvester and Wathen, Chapter 1: Side-connected vertex patches for pressure interpolation

This module accompanies Chapter 1 of [elman2014finite]. All cells needed for an incident-cell nodal
average can be joined along at most three fitted sides through the vertex patch. This is the side
connectivity needed when pressure has no essential boundary.
-/

open EuclideanSpace MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2

/-- All cells needed for an incident-cell nodal average can be joined
along at most three fitted sides through the vertex patch. This is
the side connectivity needed when pressure has no essential boundary. -/
def PoissonRectangleAveragingVertexConnectivity {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M) : Prop :=
  ∀ (i : I) (a : Fin 4),
    let z : M.Vertex := ⟨(M.cells i).vertex a, ⟨(i, a), rfl⟩⟩
    ∃ (cells : ℕ → I) (m : ℕ), m ≤ 3 ∧ cells 0 = i ∧
      cells m = poissonRectangleAveragingCell M z ∧
      (∀ k ≤ m, ∃ b : Fin 4, (M.cells (cells k)).vertex b = z.val) ∧
      ∀ k < m, ∃ e : I × Fin 4, ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
        cells k = e.1 ∧ cells (k + 1) = (poissonRectanglePartner M R e he).1

/-- The all-free cell average at a vertex is close to the current cell
average. Its error is controlled by the physical gradient on the
side-connected vertex patch. -/
theorem poissonRectangleAveragingData_allFree_patch_bound
    {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M) (hpatch :
      PoissonRectangleAveragingVertexConnectivity M R)
    {f : V → ℝ} (hf : ContDiff ℝ 1 f)
    {ρ : ℝ} (ha : ∀ i, (M.cells i).aspect ≤ ρ) (G : I → ℝ)
    (hG : ∀ i (a : Fin 2), Real.sqrt (∫ x in ((M.cells i).cell : Set V),
      (fderiv ℝ f x (EuclideanSpace.single a 1)) ^ 2) ≤ G i)
    (i : I) (a : Fin 4) :
    ‖poissonRectangleAveragingData M ∅ f ((M.cells i).vertex a) -
      poissonRectangleCellMean (M.cells i) f‖ ≤
      6 * Real.sqrt ρ * Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i, G j ^ 2) := by
  let z : M.Vertex := ⟨(M.cells i).vertex a, ⟨(i, a), rfl⟩⟩
  let K := Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i, G j ^ 2)
  have hVert (j : I) (hj : ∃ b : Fin 4, (M.cells j).vertex b = z.val) : G j ≤ K := by
    obtain ⟨b, hb⟩ := hj
    have hp : j ∈ poissonRectangleVertexPatch M i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, hb.symm⟩
    have hG₀ : 0 ≤ G j := (Real.sqrt_nonneg _).trans (hG j 0)
    apply (sq_le_sq₀ hG₀ (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) hp
  obtain ⟨cells, m, hm, hstart, hend, hnodes, hpath⟩ := hpatch i a
  have hz : z.val ∉ M.essentialSides ∅ := by simp [PoissonRectangleQ1Mesh.essentialSides]
  have h := poissonRectangleAveragingData_free_error_le M R ∅ hf z hz ha G hG cells m hend hpath
  rw [hstart] at h
  have hsum : (∑ k ∈ Finset.range m, (G (cells k) + G (cells (k + 1)))) ≤ 6 * K := by
    calc
      _ ≤ ∑ _k ∈ Finset.range m, 2 * K := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        exact (add_le_add (hVert _ (hnodes k hk'.le))
          (hVert _ (hnodes (k+1) (Nat.succ_le_of_lt hk')))).trans_eq (by ring)
      _ = (m : ℝ) * (2 * K) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (3 : ℝ) * (2 * K) := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
      _ = 6 * K := by ring
  exact h.trans ((mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg ρ)).trans_eq (by ring))

local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => (volume.restrict (Ω : Set V))

/-- The all-free averaging interpolant approximates smooth functions
to first order in (L^2), uniformly on aspect-ratio-bounded fitted meshes. -/
theorem exists_poissonRectangleAveragingInterpolant_allFree_L2_error_le :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (u : H[Ω]) {f : V → ℝ} (_hf : ContDiff ℝ 1 f) (_hu : fn u =ᵐ[μ[Ω]] f)
      (_hpatch : PoissonRectangleAveragingVertexConnectivity M R)
      {ρ h : ℝ} (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (_hh : ∀ i, (M.cells i).size ≤ h),
      ‖weakDeriv (u - poissonRectangleAveragingInterpolant M ∅ f) 0‖ ≤
        (4 * C + 24 * Real.sqrt ρ) * h * gradNorm u := by
  obtain ⟨C, hC, hL⟩ := exists_poissonRectangle_averaging_L2_error_of_patch_bound
  refine ⟨C, hC, ?_⟩
  intro Ω I _ _ M R u f hf hu hpatch ρ h ha hh
  simpa only [show (4 : ℝ) * (6 * Real.sqrt ρ) = 24 * Real.sqrt ρ by ring] using
    hL M ∅ u hf hu (by positivity : 0 ≤ 6 * Real.sqrt ρ) hh
      (fun G hG i a => poissonRectangleAveragingData_allFree_patch_bound M R hpatch hf ha G hG i a)

end
end ElmanSilvesterWathen.Chapter01
