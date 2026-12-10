/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleLocalQ1Bounds
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectanglePartitionNorm
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleVertexPaths
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleVertexPatch
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularVertexAverages

/-!
# Elman, Silvester and Wathen, Chapter 1: Gradient stability of rectangular averaging interpolation

This module accompanies Chapter 1 of [elman2014finite]. A chain of at most three whole sides from a
cell at a vertex to the averaging cell at a free vertex, or to a cell with a selected side at an
essential vertex. Every cell of the chain contains the vertex.
-/

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
private abbrev restrictQ1H1 {T Ω : Opens V} (h : T ≤ Ω) (u : H[Ω]) : H[T] :=
  restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume h u

/-- A chain of at most three whole sides from a cell at a vertex to the
averaging cell at a free vertex, or to a cell with a selected side at
an essential vertex. Every cell of the chain contains the vertex. -/
def PoissonRectangleAveragingSideChain {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (sides : Finset (I × Fin 4)) (i : I) (a : Fin 4) : Prop :=
  let z : M.Vertex := ⟨(M.cells i).vertex a, ⟨(i, a), rfl⟩⟩
  ∃ (cells : ℕ → I) (m : ℕ), m ≤ 3 ∧ cells 0 = i ∧
    (∀ k ≤ m, ∃ b : Fin 4, (M.cells (cells k)).vertex b = z.val) ∧
    (∀ k < m, ∃ e : I × Fin 4, ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
      cells k = e.1 ∧ cells (k + 1) = (poissonRectanglePartner M R e he).1) ∧
    ((z.val ∈ M.essentialSides sides ∧ ∃ e : Fin 4, (cells m, e) ∈ sides) ∨
      (z.val ∉ M.essentialSides sides ∧ cells m = poissonRectangleAveragingCell M z))

/-- On a fitted full-Dirichlet mesh, the free and essential vertex
geometry supplies the chain required by incident-cell averaging. -/
theorem poissonRectangleAveragingSideChain_fullDirichlet {Ω : Opens V} {I : Type*} [Fintype I]
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M) (i : I) (a : Fin 4) :
    PoissonRectangleAveragingSideChain M R (poissonRectangleDirichletSides M R) i a := by
  let z : M.Vertex := ⟨(M.cells i).vertex a, ⟨(i, a), rfl⟩⟩
  by_cases hz : z.val ∈ M.essentialSides (poissonRectangleDirichletSides M R)
  · obtain ⟨cells, m, e, hm, hstart, he, _, hnodes, hpath⟩ :=
      poissonRectangle_essential_vertex_sideChain M R z hz i ⟨a, rfl⟩
    exact ⟨cells, m, hm, hstart, hnodes, hpath, Or.inl ⟨hz, e, he⟩⟩
  · obtain ⟨cells, m, hm, hstart, hend, hnodes, hpath⟩ :=
      poissonRectangle_free_vertex_sideChain M R z hz i (poissonRectangleAveragingCell M z) ⟨a, rfl⟩
        (poissonRectangleAveragingCell_hasVertex M z)
    exact ⟨cells, m, hm, hstart, fun k _ => hnodes k, hpath,
      Or.inr ⟨hz, hend⟩⟩

set_option maxHeartbeats 900000 in
-- The side-chain estimates are applied in both trace cases on one physical patch.
/-- Given an incident-cell averaging chain, the neighbor and terminal
cell mean estimates imply a nodal discrepancy bound on the vertex patch. -/
theorem poissonRectangleAveragingData_nodal_patch_bound_of_sideBounds
    {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M) (sides : Finset (I × Fin 4))
    (f : V → ℝ) (i : I) (a : Fin 4)
    (hgeometry : PoissonRectangleAveragingSideChain M R sides i a)
    (ρ : ℝ) (G : I → ℝ) (hG : ∀ j, 0 ≤ G j)
    (hneighbor : ∀ (e : I × Fin 4) (he : ¬ poissonRectangleIsBoundarySide M R e),
      e.1 ∈ poissonRectangleVertexPatch M i →
      (poissonRectanglePartner M R e he).1 ∈ poissonRectangleVertexPatch M i →
      ‖poissonRectangleCellMean (M.cells e.1) f -
        poissonRectangleCellMean (M.cells (poissonRectanglePartner M R e he).1) f‖ ≤
        Real.sqrt ρ * (G e.1 + G (poissonRectanglePartner M R e he).1))
    (hboundary : ∀ e ∈ sides,
      e.1 ∈ poissonRectangleVertexPatch M i →
      ‖poissonRectangleCellMean (M.cells e.1) f‖ ≤ Real.sqrt ρ * G e.1) :
    ‖poissonRectangleAveragingData M sides f ((M.cells i).vertex a) -
      poissonRectangleCellMean (M.cells i) f‖ ≤
      7 * Real.sqrt ρ * Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i, G j ^ 2) := by
  classical
  let z : M.Vertex := ⟨(M.cells i).vertex a, ⟨(i, a), rfl⟩⟩
  let K := Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i, G j ^ 2)
  let A (j : I) := poissonRectangleCellMean (M.cells j) f
  have hk : 0 ≤ K := Real.sqrt_nonneg _
  have hmem (j : I) (hj : ∃ b : Fin 4, (M.cells j).vertex b = z.val) :
      j ∈ poissonRectangleVertexPatch M i := by
    obtain ⟨b, hb⟩ := hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, hb.symm⟩
  have hVertex (j : I) (hj : ∃ b : Fin 4, (M.cells j).vertex b = z.val) : G j ≤ K := by
    apply (sq_le_sq₀ (hG j) hk).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (hmem j hj)
  have hChain (cells : ℕ → I) (m : ℕ) (hm : m ≤ 3)
      (hnodes : ∀ k ≤ m, ∃ b : Fin 4, (M.cells (cells k)).vertex b = z.val)
      (hpath : ∀ k < m, ∃ e : I × Fin 4, ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
        cells k = e.1 ∧ cells (k + 1) = (poissonRectanglePartner M R e he).1) :
      ‖A (cells 0) - A (cells m)‖ ≤ 6 * Real.sqrt ρ * K := by
    change dist (A (cells 0)) (A (cells m)) ≤ _
    calc
      _ ≤ ∑ _ ∈ Finset.range m, Real.sqrt ρ * (2 * K) := by
        refine dist_le_range_sum_of_dist_le (f := fun k => A (cells k)) m ?_
        intro k hk
        have hleft := hmem _ (hnodes k hk.le)
        have hright := hmem _ (hnodes (k + 1) hk)
        have hsum := add_le_add (hVertex _ (hnodes k hk.le)) (hVertex _ (hnodes (k + 1) hk))
        obtain ⟨e, he, h₀, h₁⟩ := hpath k hk
        simp only [h₀, h₁] at hleft hright hsum ⊢
        rw [dist_eq_norm]
        exact (hneighbor e he hleft hright).trans
          (mul_le_mul_of_nonneg_left (hsum.trans_eq (by ring)) (Real.sqrt_nonneg _))
      _ = (m : ℝ) * (Real.sqrt ρ * (2 * K)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (3 : ℝ) * (Real.sqrt ρ * (2 * K)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
      _ = _ := by ring
  change ‖poissonRectangleAveragingData M sides f z.val - A i‖ ≤ 7 * Real.sqrt ρ * K
  obtain ⟨cells, m, hm, hstart, hnodes, hpath, hterminal⟩ := hgeometry
  rcases hterminal with ⟨hz, e, he⟩ | ⟨hz, hend⟩
  · have hb := (hboundary (cells m, e) he (hmem _ (hnodes m le_rfl))).trans
      (mul_le_mul_of_nonneg_left (hVertex _ (hnodes m le_rfl)) (Real.sqrt_nonneg _))
    rw [poissonRectangleAveragingData, ite_eq_left hz, zero_sub, norm_neg, ← hstart]
    calc
      ‖A (cells 0)‖ = ‖(A (cells 0) - A (cells m)) + A (cells m)‖ := by rw [sub_add_cancel]
      _ ≤ ‖A (cells 0) - A (cells m)‖ + ‖A (cells m)‖ := norm_add_le _ _
      _ ≤ 6 * Real.sqrt ρ * K + Real.sqrt ρ * K := add_le_add (hChain cells m hm hnodes hpath) hb
      _ = _ := by ring
  · rw [poissonRectangleAveragingData_free M sides f z hz, ← hend, norm_sub_rev, ← hstart]
    exact (hChain cells m hm hnodes hpath).trans (by
      nlinarith only [mul_nonneg (Real.sqrt_nonneg ρ) hk])

/-- Each nodal value of the full-Dirichlet averaging interpolant differs
from the cell mean by at most seven times the square root of the aspect
cap times the patch derivative norm. -/
theorem poissonRectangleAveragingData_nodal_patch_bound
    {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M) {f : V → ℝ} (hf : ContDiff ℝ 1 f)
    (hzero : ∀ e ∈ poissonRectangleDirichletSides M R, Set.EqOn f 0 ((M.cells e.1).edge e.2))
    {ρ : ℝ} (ha : ∀ i, (M.cells i).aspect ≤ ρ) (G : I → ℝ)
    (hG : ∀ i (a : Fin 2), Real.sqrt (∫ x in ((M.cells i).cell : Set V),
      (fderiv ℝ f x (EuclideanSpace.single a 1)) ^ 2) ≤ G i)
    (i : I) (a : Fin 4) :
    ‖poissonRectangleAveragingData M (poissonRectangleDirichletSides M R) f ((M.cells i).vertex a) -
      poissonRectangleCellMean (M.cells i) f‖ ≤
      7 * Real.sqrt ρ * Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i, G j ^ 2) := by
  refine poissonRectangleAveragingData_nodal_patch_bound_of_sideBounds M R _ f i a
    (poissonRectangleAveragingSideChain_fullDirichlet M R i a) ρ G
    (fun j => (Real.sqrt_nonneg _).trans (hG j 0)) ?_ ?_
  · intro e he _ _
    rw [mul_add]
    refine (poissonRectangle_neighbor_cellMean_le M R e he hf).trans (add_le_add ?_ ?_)
    · exact mul_le_mul (Real.sqrt_le_sqrt (ha _)) (hG _ _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · exact mul_le_mul (Real.sqrt_le_sqrt (ha _)) (hG _ _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · intro e he _
    exact (poissonRectangle_cellMean_le_of_zero_on_side (M.cells e.1) e.2 hf (hzero e he)).trans
      (mul_le_mul (Real.sqrt_le_sqrt (ha _)) (hG _ _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- A coordinate derivative of a smooth representative is controlled
by the physical Sobolev gradient on the cell. -/
theorem poissonRectangle_classicalPartial_norm_le_gradNorm (T : PoissonRectangle)
    (w : H[T.cell]) {g : V → ℝ} (hg : ContDiff ℝ 1 g)
    (hw : fn w =ᵐ[volume.restrict (T.cell : Set V)] g) (a : Fin 2) :
    Real.sqrt (∫ x in (T.cell : Set V), (fderiv ℝ g x (EuclideanSpace.single a 1)) ^ 2) ≤
      gradNorm w := by
  let d := weakDeriv w (MultiIndexLE.single a)
  have hd : (d : V → ℝ) =ᵐ[volume.restrict (T.cell : Set V)]
      fun x => fderiv ℝ g x (EuclideanSpace.single a 1) :=
    Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn T.cell hg.contDiffOn hw a
  have hI : ‖d‖ ^ 2 =
      ∫ x in (T.cell : Set V), (fderiv ℝ g x (EuclideanSpace.single a 1)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
    exact integral_congr_ae ((hd.mul hd).mono (fun _ h => by
      simpa only [Pi.mul_apply, pow_two] using h))
  rw [← hI, Real.sqrt_sq (norm_nonneg _)]
  exact norm_weakDeriv_single_le_gradNorm w a

private theorem q1_interpolate_contDiff (T : PoissonRectangle) (g : V → ℝ) :
    ContDiff ℝ 1 (T.interpolate g) := by
  obtain ⟨a, b, c, d, h⟩ := Chapter06.poissonRectangle_interpolate_eq_rectangularQ1 T g
  rw [h]
  unfold Chapter06.rectangularQ1
  fun_prop

/-- Subtracting a cell constant from the local interpolant preserves its weak gradient norm. -/
theorem poissonRectangle_restrict_q1_gradNorm_eq_of_centered {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (i : I) (g : V → ℝ) (c : ℝ)
    (e : H[(M.cells i).cell]) (he : fn e =ᵐ[volume.restrict ((M.cells i).cell : Set V)]
      (fun x => (M.cells i).interpolate g x - c)) :
    gradNorm (poissonRectangleRestrictH1 M i (M.q1Interp g)) = gradNorm e := by
  let T := (M.cells i).cell
  let w := restrictQ1H1 (M.cell_le i) (M.q1Interp g)
  let v := (M.cells i).interpolate g
  have hv : ContDiff ℝ 1 v := q1_interpolate_contDiff (M.cells i) g
  have hw : fn w =ᵐ[volume.restrict (T : Set V)] v :=
    (fn_restrictL (M.cell_le i) (M.q1Interp g)).trans (M.fn_q1Interp_on_cell g i)
  have hwh (a : Fin 2) :
      weakDeriv w (MultiIndexLE.single a) = weakDeriv e (MultiIndexLE.single a) := by
    apply Lp.ext
    refine (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn T hv.contDiffOn hw a).trans ?_
    have hd := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn T
      ((hv.sub contDiff_const).contDiffOn) he a
    refine Filter.EventuallyEq.trans ?_ hd.symm
    filter_upwards with x
    have hh := ((hv.differentiable one_ne_zero x).hasFDerivAt.sub_const c).fderiv
    exact (congrArg (fun L : V →L[ℝ] ℝ => L (EuclideanSpace.single a 1)) hh).symm
  change gradNorm w = gradNorm e
  simp only [Elliptic.gradNorm_eq_sqrt, hwh]

set_option maxHeartbeats 2500000 in
-- The local Sobolev restrictions and physical patch sums use dependent cell domains.
/-- An aspect-uniform nodal discrepancy bound from cell constants gives
gradient stability of the conforming fitted rectangular Q₁ interpolant. -/
theorem poissonRectangle_q1Interp_gradNorm_le_of_nodal_patch_bound
    {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
    (u : H[Ω]) (v : V → ℝ) (mean : I → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (hnodal : ∀ i a, ‖v ((M.cells i).vertex a) - mean i‖ ≤
      7 * Real.sqrt ρ * Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i,
        gradNorm (poissonRectangleRestrictH1 M j u) ^ 2)) :
    gradNorm (M.q1Interp v) ≤ 112 * ρ * gradNorm u := by
  let G (i : I) := gradNorm (restrictQ1H1 (M.cell_le i) u)
  let J (i : I) := ∑ j ∈ poissonRectangleVertexPatch M i, G j ^ 2
  have hJ (i : I) : 0 ≤ J i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg (i : I) : gradNorm (restrictQ1H1 (M.cell_le i) (M.q1Interp v)) ≤
      28 * ρ * Real.sqrt (J i) := by
    let E := 7 * Real.sqrt ρ * Real.sqrt (J i)
    have hE : 0 ≤ E := by dsimp only [E]; positivity
    obtain ⟨e, he, hle⟩ := exists_poissonRectangle_interpolate_sub_const_gradNorm_le (M.cells i) v
      (mean i) hE (hnodal i)
    change gradNorm (poissonRectangleRestrictH1 M i (M.q1Interp v)) ≤
      28 * ρ * Real.sqrt (J i)
    rw [poissonRectangle_restrict_q1_gradNorm_eq_of_centered M i v _ e he]
    have hq : Real.sqrt ((2 / 3) * (M.cells i).aspect) ≤ Real.sqrt ρ := by
      apply Real.sqrt_le_sqrt
      have h := (zero_le_one.trans (M.cells i).one_le_aspect)
      have hle := ha i
      linarith
    have hb : 4 * Real.sqrt ((2 / 3) * (M.cells i).aspect) * E ≤ 4 * Real.sqrt ρ * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num)) hE
    refine hle.trans (hb.trans_eq ?_)
    dsimp only [E]
    rw [show 4 * Real.sqrt ρ * (7 * Real.sqrt ρ * Real.sqrt (J i)) =
      28 * Real.sqrt ρ ^ 2 * Real.sqrt (J i) by ring, Real.sq_sqrt hρ]
  have hbound : 0 ≤ 112 * ρ * gradNorm u :=
    mul_nonneg (mul_nonneg (by norm_num) hρ) (gradNorm_nonneg _)
  apply (sq_le_sq₀ (gradNorm_nonneg _) hbound).mp
  rw [← poissonRectanglePartition_gradNorm_sq_sum M.toPoissonRectanglePartition (M.q1Interp v)]
  calc
    _ ≤ ∑ i, (28 * ρ) ^ 2 * J i := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [mul_pow, Real.sq_sqrt (hJ i)] using
        (sq_le_sq₀ (gradNorm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hρ)
          (Real.sqrt_nonneg _))).mpr (hg i)
    _ = (28 * ρ) ^ 2 * ∑ i, J i := by rw [Finset.mul_sum]
    _ ≤ (28 * ρ) ^ 2 * (16 * ∑ i, G i ^ 2) :=
      mul_le_mul_of_nonneg_left
        (poissonRectangle_vertexPatch_energy_sum_le M _ (fun _ => sq_nonneg _)) (sq_nonneg _)
    _ = _ := by
      change (28 * ρ) ^ 2 * (16 * ∑ i, gradNorm (restrictQ1H1 (M.cell_le i) u) ^ 2) = _
      rw [poissonRectanglePartition_gradNorm_sq_sum M.toPoissonRectanglePartition u]
      ring

set_option maxHeartbeats 2500000 in
-- The local Sobolev restrictions and physical patch sums use dependent cell domains.
/-- The full-Dirichlet fitted rectangular averaging interpolant is
uniformly bounded in the gradient norm on aspect-ratio-bounded meshes. -/
theorem poissonRectangleAveragingInterpolant_gradNorm_le
    {Ω : Opens V} {I : Type*} [Fintype I] [Nonempty I] (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M) (u : H[Ω]) {f : V → ℝ} (hf : ContDiff ℝ 1 f)
    (hu : fn u =ᵐ[volume.restrict (Ω : Set V)] f)
    (hzero : ∀ e ∈ poissonRectangleDirichletSides M R, Set.EqOn f 0 ((M.cells e.1).edge e.2))
    {ρ : ℝ} (ha : ∀ i, (M.cells i).aspect ≤ ρ) :
    gradNorm (poissonRectangleAveragingInterpolant M (poissonRectangleDirichletSides M R) f) ≤
      112 * ρ * gradNorm u := by
  let S := poissonRectangleDirichletSides M R
  let v := poissonRectangleAveragingData M S f
  let G (i : I) := gradNorm (restrictQ1H1 (M.cell_le i) u)
  have hρ : 0 ≤ ρ := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((zero_le_one.trans (M.cells i).one_le_aspect).trans (ha i))
  have hG (i : I) (a : Fin 2) : Real.sqrt (∫ x in ((M.cells i).cell : Set V),
      (fderiv ℝ f x (EuclideanSpace.single a 1)) ^ 2) ≤ G i := by
    apply poissonRectangle_classicalPartial_norm_le_gradNorm _ _ hf _ a
    exact (fn_restrictL (M.cell_le i) u).trans
      (hu.filter_mono (ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl)))
  exact poissonRectangle_q1Interp_gradNorm_le_of_nodal_patch_bound M u v
    (fun i => poissonRectangleCellMean (M.cells i) f) hρ ha
      (fun i a => poissonRectangleAveragingData_nodal_patch_bound M R hf hzero ha G hG i a)

end
end ElmanSilvesterWathen.Chapter01
