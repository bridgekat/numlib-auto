/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2SideCorrection
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementAveragingFluxBound
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.CoarsePressureFlux
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularAveragingGradient

/-!
# Elman, Silvester and Wathen, Chapter 3: Cellwise conservative transfer to the fitted Q₂ space

This module accompanies Chapter 3 of [elman2014finite]. For a smooth zero-boundary representative,
the conforming averaging velocity plus normal Q₂ midpoint corrections preserves every cellwise
constant pressure moment. Its full Sobolev norm is uniform in the mesh.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I : Type*} [Fintype I] {M : PoissonRectangleQ1Mesh Ω I}
  {R : PoissonRectangleSideRefinement M}

local notation "E" => StokesRectangleInteriorSide M R
local notation "X" => stokesRectangleQ2VelocitySpace M

private theorem averaging_zero (f : V → ℝ) {x : V}
    (hx : x ∈ M.essentialSides (poissonRectangleDirichletSides M R)) :
    poissonRectangleAveragingData M (poissonRectangleDirichletSides M R) f x = 0 := by
  classical
  simp [poissonRectangleAveragingData, hx]

private theorem fitted_averaging_mem_q2
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) (f : Fin 2 → V → ℝ) :
    (WithLp.toLp 2 fun k =>
      poissonRectangleAveragingInterpolant M (poissonRectangleDirichletSides M R) (f k) :
        StokesVelocity Ω) ∈ X := by
  let S := poissonRectangleDirichletSides M R
  let g (k : Fin 2) := poissonRectangleAveragingData M S (f k)
  let hI := M.triangulation.interiorEdgesSubset_of_regularOpen hreg
  have hfrontier : frontier (Ω : Set V) = M.essentialSides S := by
    dsimp only [S]
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      M.triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    rfl
  apply stokesRectangleQ1VelocityTestSpace_le_q2 M R hI hfrontier.le
  intro k
  refine ⟨M.q1Interp_mem (g k), ?_⟩
  have he : M.AgreeOnSideVertices S (g k) 0 := by
    intro e hm
    have hz (x : V) (hx : x ∈ (M.cells e.1).edge e.2) : g k x = 0 :=
      averaging_zero (f k) (mem_iUnion₂.mpr ⟨e, hm, hx⟩)
    exact ⟨hz _ (left_mem_segment ℝ _ _), hz _ (right_mem_segment ℝ _ _)⟩
  change poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides S)
    (M.q1Interp (g k)) = 0
  rw [M.q1Interp_trace_eq_of_agree _ _ he,
    show M.q1Interp 0 = 0 from M.q1InterpLinear.map_zero, map_zero]

private theorem flux_defect_boundary_zero (f : Fin 2 → V → ℝ)
    (hz : ∀ k e, e ∈ poissonRectangleDirichletSides M R → EqOn (f k) 0 ((M.cells e.1).edge e.2))
    (e : I × Fin 4) (he : poissonRectangleIsBoundarySide M R e) :
    stokesRectangleSideFlux M f e - stokesRectangleNodalSideFlux (M := M) e
      (fun k => poissonRectangleAveragingData M
        (poissonRectangleDirichletSides M R) (f k)) = 0 := by
  classical
  let S := poissonRectangleDirichletSides M R
  let g (k : Fin 2) := poissonRectangleAveragingData M S (f k)
  let k := (![1, 0, 1, 0] : Fin 4 → Fin 2) e.2
  let P := (poissonRectangleSideEndpoints M e).1
  let Q := (poissonRectangleSideEndpoints M e).2
  have hm : e ∈ S := by simp [S, poissonRectangleDirichletSides, he]
  have hzero : f k =ᵐ[poissonRectangleSideMeasure M e] 0 :=
    (ae_mem_segment P Q).mono fun x hx => hz k e hm hx
  have hn (x : V) (hx : x ∈ (M.cells e.1).edge e.2) : g k x = 0 :=
    averaging_zero (f k) (mem_iUnion₂.mpr ⟨e, hm, hx⟩)
  have hP : g k P = 0 := hn P (left_mem_segment ℝ P Q)
  have hQ : g k Q = 0 := hn Q (right_mem_segment ℝ P Q)
  let σ := poissonRectangleSideNormalSign e.2
  change σ * (∫ x, f k x ∂poissonRectangleSideMeasure M e) -
    σ * (‖Q - P‖ * ((g k P + g k Q) / 2)) = 0
  rw [integral_congr_ae hzero]
  simp [hP, hQ]

open Classical in
private theorem vertexPatch_incidence_sq_sum_le (G : I → ℝ) :
    (∑ e : E, ∑ j ∈ poissonRectangleVertexPatch M e.val.1, G j ^ 2) ≤
      64 * ∑ i, G i ^ 2 := by
  let P (i : I) := ∑ j ∈ poissonRectangleVertexPatch M i, G j ^ 2
  have hP (i : I) : 0 ≤ P i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let S := (Finset.univ : Finset (I × Fin 4)).filter
    (fun e => ¬ poissonRectangleIsBoundarySide M R e)
  change ∑ e : E, P e.val.1 ≤ _
  calc
    _ = ∑ e ∈ S, P e.1 :=
      (Finset.sum_subtype S (fun e => by simp [S]) (fun e => P e.1)).symm
    _ ≤ ∑ e : I × Fin 4, P e.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e _ _ => hP e.1)
    _ = 4 * ∑ i, P i := by
      rw [Fintype.sum_prod_type' (fun i (_ : Fin 4) => P i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    _ ≤ 4 * (16 * ∑ i, G i ^ 2) := mul_le_mul_of_nonneg_left
      (poissonRectangle_vertexPatch_energy_sum_le M _ (fun _ => sq_nonneg _)) (by norm_num)
    _ = _ := by ring

set_option maxHeartbeats 6000000 in
-- The norm is restricted cellwise for the defect estimate and globally for coercivity.
open Classical in
/-- For a smooth zero-boundary representative, the conforming averaging
velocity plus normal Q₂ midpoint corrections preserves every cellwise
constant pressure moment. Its full Sobolev norm is uniform in the mesh. -/
theorem stokesRectangleQ2_smoothPZeroTransfer [Nonempty I]
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {ρ α : ℝ} (hρ : 0 ≤ ρ) (hα : 0 < α) (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (hcoer : ∀ v ∈ stokesZeroBoundaryVelocity Ω, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (u : StokesVelocity Ω) (f : Fin 2 → V → ℝ)
    (hf : ∀ k, ContDiff ℝ 1 (f k))
    (hu : ∀ k, fn (u k) =ᵐ[volume.restrict (Ω : Set V)] f k)
    (hz : ∀ k e, e ∈ poissonRectangleDirichletSides M R → EqOn (f k) 0 ((M.cells e.1).edge e.2)) :
    ∃ v : X, ‖v‖ ≤ (496 * ρ / Real.sqrt α) * ‖u‖ ∧
      ∀ c : I → ℝ, stokesPressureForm Ω (stokesRectanglePZeroExpansion M c) v =
        stokesPressureForm Ω (stokesRectanglePZeroExpansion M c) u := by
  let S := poissonRectangleDirichletSides M R
  let g (k : Fin 2) := poissonRectangleAveragingData M S (f k)
  let y : StokesVelocity Ω := WithLp.toLp 2 fun k => M.q1Interp (g k)
  have hy : y ∈ X := fitted_averaging_mem_q2 (R := R) hreg f
  let δ₀ (e : I × Fin 4) :=
    stokesRectangleSideFlux M f e - stokesRectangleNodalSideFlux (M := M) e g
  let δ (e : E) := δ₀ e.val
  let opp := stokesRectangleInteriorSidePartner (M := M) (R := R)
  have hnodal (e : I × Fin 4) : stokesRectangleNodalSideFlux (M := M) e g =
      stokesRectangleSideFlux M (fun k => M.glued (g k)) e :=
    (stokesRectangleSideFlux_glued R g e).symm
  have hδ (e : E) : δ (opp e) = -δ e := by
    change δ₀ (poissonRectanglePartner M R e.val e.property) = -δ₀ e.val
    dsimp only [δ₀]
    rw [hnodal, hnodal, stokesRectangleSideFlux_partner M R f e.val e.property,
      stokesRectangleSideFlux_partner M R (fun k => M.glued (g k)) e.val e.property]
    ring
  obtain ⟨w, hw, hwpair⟩ := stokesRectangleQ2_sideCorrection hreg hα ha hcoer δ hδ
  let G (i : I) := Real.sqrt (∑ k : Fin 2, gradNorm (poissonRectangleRestrictH1 M i (u k)) ^ 2)
  have hrep (i : I) (k : Fin 2) : fn (u k) =ᵐ[volume.restrict ((M.cells i).cell : Set V)] f k :=
    (hu k).filter_mono (ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl))
  have hG (i : I) (a k : Fin 2) : Real.sqrt (∫ x in ((M.cells i).cell : Set V),
      (fderiv ℝ (f k) x (EuclideanSpace.single a 1)) ^ 2) ≤ G i := by
    have hr := (fn_restrictL (M.cell_le i) (u k)).trans (hrep i k)
    refine (poissonRectangle_classicalPartial_norm_le_gradNorm _ _ (hf k) hr a).trans ?_
    apply (sq_le_sq₀ (gradNorm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.single_le_sum
      (f := fun j : Fin 2 => gradNorm (poissonRectangleRestrictH1 M i (u j)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have hGnorm : (∑ i, G i ^ 2) ≤ ‖u‖ ^ 2 := by
    dsimp only [G]
    simp only [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_comm]
    exact Finset.sum_le_sum fun k _ => (poissonRectanglePartition_gradNorm_sq_sum
      M.toPoissonRectanglePartition (u k)).le.trans
        ((sq_le_sq₀ (gradNorm_nonneg _) (norm_nonneg _)).mpr (gradNorm_le_norm (u k)))
  let L (e : E) := poissonRectangleSideLength (M.cells e.val.1) e.val.2
  let P (i : I) := ∑ j ∈ poissonRectangleVertexPatch M i, G j ^ 2
  have hP (i : I) : 0 ≤ P i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcoef (e : E) : (δ e / L e) ^ 2 ≤ (64 * ρ) * P e.val.1 := by
    have hL : 0 < L e := poissonRectangleSideLength_pos _ _
    have h := stokesRectangleAveraging_sideFluxDefect_le (M := M) (R := R) f hf hz ha G hG e.val
    change ‖δ e‖ ≤ L e * (8 * Real.sqrt ρ * Real.sqrt (P e.val.1)) at h
    have hn : ‖δ e / L e‖ ≤ 8 * Real.sqrt ρ * Real.sqrt (P e.val.1) := by
      rw [norm_div, Real.norm_of_nonneg hL.le, div_le_iff₀ hL, mul_comm]
      exact h
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hn
    rw [Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, Real.sq_sqrt hρ,
      Real.sq_sqrt (hP _)] at hs
    exact hs.trans_eq (by ring)
  have hcoeff : (∑ e : E, (δ e / L e) ^ 2) ≤ (4096 * ρ) * ‖u‖ ^ 2 := by
    calc
      _ ≤ ∑ e : E, (64 * ρ) * P e.val.1 := Finset.sum_le_sum fun e _ => hcoef e
      _ ≤ (64 * ρ) * (64 * ∑ i, G i ^ 2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (vertexPatch_incidence_sq_sum_le (R := R) G) (by positivity)
      _ ≤ (64 * ρ) * (64 * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGnorm (by norm_num)) (by positivity)
      _ = _ := by ring
  have hgrad : stokesVelocityForm Ω y y ≤ (112 * ρ) ^ 2 * ‖u‖ ^ 2 := by
    rw [stokesVelocityForm_apply, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Elliptic.dirichletForm_self_eq_gradNorm_sq, ← mul_pow]
    apply (sq_le_sq₀ (gradNorm_nonneg _) (by positivity)).2
    change gradNorm (poissonRectangleAveragingInterpolant M S (f k)) ≤ _
    exact (poissonRectangleAveragingInterpolant_gradNorm_le M R (u k) (hf k) (hu k)
      (hz k) ha).trans (mul_le_mul_of_nonneg_left (gradNorm_le_norm _) (by positivity))
  have hαs : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hys : ‖y‖ ≤ (112 * ρ / Real.sqrt α) * ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, div_pow, Real.sq_sqrt hα.le, div_mul_eq_mul_div, le_div_iff₀ hα, mul_comm _ α]
    exact (hcoer y (fun k => (hy k).2)).trans hgrad
  have hws : ‖w‖ ≤ (384 * ρ / Real.sqrt α) * ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, div_pow, Real.sq_sqrt hα.le]
    exact (hw.trans (mul_le_mul_of_nonneg_left hcoeff (by positivity))).trans_eq (by ring)
  let v : X := ⟨y, hy⟩ + w
  refine ⟨v, (norm_add_le _ _).trans ((add_le_add hys hws).trans_eq (by ring)), ?_⟩
  intro c
  let b := stokesPressureForm Ω (stokesRectanglePZeroExpansion M c)
  have hdiff (i : I) :
      (∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω u x) -
        (∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω y x) =
        ∑ a : Fin 4, δ₀ (i, a) := by
    rw [stokesRectangle_integral_divergence_eq_side_flux M i u f hf (hrep i),
      show y = WithLp.toLp 2 (fun k => M.q1Interp (g k)) from rfl,
      stokesRectangleQ1_integral_divergence_eq_nodalFlux M R, ← Finset.sum_sub_distrib]
    rfl
  have hb : b u - b y = ∑ e : E, c e.val.1 * δ e := by
    dsimp only [b]
    rw [stokesPressureForm_rectanglePZeroExpansion, stokesPressureForm_rectanglePZeroExpansion,
      ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, hdiff, Finset.mul_sum]
    rw [← Fintype.sum_prod_type' (fun i a => c i * δ₀ (i, a))]
    let sides := (Finset.univ : Finset (I × Fin 4)).filter
      (fun e => ¬ poissonRectangleIsBoundarySide M R e)
    calc
      _ = ∑ e ∈ sides, c e.1 * δ₀ e := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro e _ he
        have hb : poissonRectangleIsBoundarySide M R e := by simpa [sides] using he
        rw [show δ₀ e = 0 from flux_defect_boundary_zero f hz e hb, mul_zero]
      _ = _ := Finset.sum_subtype sides (fun e => by simp [sides]) (fun e => c e.1 * δ₀ e)
  change b (y + (w : StokesVelocity Ω)) = b u
  rw [map_add, show b w = _ from hwpair c]
  linarith only [hb]

end
end ElmanSilvesterWathen.Chapter03
