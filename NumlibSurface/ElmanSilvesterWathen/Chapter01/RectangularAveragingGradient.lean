/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleLocalQ1Bounds
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectanglePartitionNorm
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleVertexPaths
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleVertexPatch
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularVertexAverages

/-!
# Gradient stability of rectangular averaging interpolation
-/

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
private abbrev restrictQ1H1 {T Ω : Opens V} (h : T ≤ Ω) (u : H[Ω]) : H[T] :=
  restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume h u

set_option maxHeartbeats 800000 in
-- The side-chain estimates are applied in both trace cases on one physical patch.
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
  classical
  let z : M.Vertex := ⟨(M.cells i).vertex a, ⟨(i, a), rfl⟩⟩
  let S := poissonRectangleDirichletSides M R
  let K := Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i, G j ^ 2)
  have hk : 0 ≤ K := Real.sqrt_nonneg _
  have hVertex (j : I) (hj : ∃ b : Fin 4, (M.cells j).vertex b = z.val) : G j ≤ K := by
    obtain ⟨b, hb⟩ := hj
    have hm : j ∈ poissonRectangleVertexPatch M i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, hb.symm⟩
    have hn : 0 ≤ G j := (Real.sqrt_nonneg _).trans (hG j 0)
    apply (sq_le_sq₀ hn hk).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) hm
  have hChain (cells : ℕ → I) (m : ℕ) (hm : m ≤ 3)
      (h : ∀ k ≤ m, ∃ b : Fin 4, (M.cells (cells k)).vertex b = z.val) :
      (∑ k ∈ Finset.range m, (G (cells k) + G (cells (k + 1)))) ≤ 6 * K := by
    calc
      _ ≤ ∑ _ ∈ Finset.range m, 2 * K := by
        refine Finset.sum_le_sum fun k hₖ => ?_
        have hₖ := Finset.mem_range.mp hₖ
        exact (add_le_add (hVertex _ (h k hₖ.le))
          (hVertex _ (h (k + 1) (Nat.succ_le_of_lt hₖ)))).trans_eq (by ring)
      _ = (m : ℝ) * (2 * K) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (3 : ℝ) * (2 * K) := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
      _ = _ := by ring
  change ‖poissonRectangleAveragingData M S f z.val - poissonRectangleCellMean (M.cells i) f‖ ≤
    7 * Real.sqrt ρ * K
  by_cases hz : z.val ∈ M.essentialSides S
  · obtain ⟨cells, m, e, hm, hstart, he, _, hnodes, hpath⟩ :=
      poissonRectangle_essential_vertex_sideChain M R z hz i ⟨a, rfl⟩
    have h := poissonRectangleAveragingData_essential_error_le M R S hf z hz ha G hG cells m e
      (hzero (cells m, e) he) hpath
    rw [hstart] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (hChain cells m hm hnodes)
      (hVertex _ (hnodes m le_rfl))) (Real.sqrt_nonneg _)).trans_eq ?_)
    ring
  · let j := poissonRectangleAveragingCell M z
    obtain ⟨cells, m, hm, hstart, hend, hnodes, hpath⟩ :=
      poissonRectangle_free_vertex_sideChain M R z hz i j ⟨a, rfl⟩
        (poissonRectangleAveragingCell_hasVertex M z)
    have h := poissonRectangleAveragingData_free_error_le M R S hf z hz ha G hG cells m hend hpath
    rw [hstart] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (hChain cells m hm (fun k _ => hnodes k))
      (Real.sqrt_nonneg _)).trans ?_)
    nlinarith only [mul_nonneg (Real.sqrt_nonneg ρ) hk]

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
    exact integral_congr_ae ((hd.mul hd).mono (fun _ h => by simpa only [Pi.mul_apply, pow_two] using h))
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
  have hwh (a : Fin 2) : weakDeriv w (MultiIndexLE.single a) = weakDeriv e (MultiIndexLE.single a) := by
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
  let J (i : I) := ∑ j ∈ poissonRectangleVertexPatch M i, G j ^ 2
  have hJ (i : I) : 0 ≤ J i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hρ : 0 ≤ ρ := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((zero_le_one.trans (M.cells i).one_le_aspect).trans (ha i))
  have hG (i : I) (a : Fin 2) : Real.sqrt (∫ x in ((M.cells i).cell : Set V),
      (fderiv ℝ f x (EuclideanSpace.single a 1)) ^ 2) ≤ G i := by
    apply poissonRectangle_classicalPartial_norm_le_gradNorm _ _ hf _ a
    exact (fn_restrictL (M.cell_le i) u).trans
      (hu.filter_mono (ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl)))
  have hg (i : I) : gradNorm (restrictQ1H1 (M.cell_le i) (M.q1Interp v)) ≤
      28 * ρ * Real.sqrt (J i) := by
    let E := 7 * Real.sqrt ρ * Real.sqrt (J i)
    have hE : 0 ≤ E := by dsimp only [E]; positivity
    obtain ⟨e, he, hle⟩ := exists_poissonRectangle_interpolate_sub_const_gradNorm_le (M.cells i) v
      (poissonRectangleCellMean (M.cells i) f) hE
      (fun a => poissonRectangleAveragingData_nodal_patch_bound M R hf hzero ha G hG i a)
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
  change gradNorm (M.q1Interp v) ≤ _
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
      mul_le_mul_of_nonneg_left (poissonRectangle_vertexPatch_energy_sum_le M _ (fun _ => sq_nonneg _))
        (sq_nonneg _)
    _ = _ := by
      change (28 * ρ) ^ 2 * (16 * ∑ i, gradNorm (restrictQ1H1 (M.cell_le i) u) ^ 2) = _
      rw [poissonRectanglePartition_gradNorm_sq_sum M.toPoissonRectanglePartition u]
      ring

end
end ElmanSilvesterWathen.Chapter01
