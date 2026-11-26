/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangleClementDefect
import NumlibSurface.ElmanSilvesterWathen.Chapter06.ConvectionTriangleResidualDual

/-! # Corrected reliability for conforming triangular streamline diffusion -/

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 Chapter03 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)
local notation "L²[" Ω "]" => Lp ℝ 2 μ[Ω]

variable {Ω : Opens V} (M : Triangulation Ω)

local notation "Γ[" Ω "]" => frontier (Ω : Set V)
local notation "σN[" M "," Ω "]" => Measure.restrict (Triangulation.boundaryMeasure M) (Γ[Ω] \ Γ[Ω])
local notation "h[" M "," K "]" => poissonTriangleSize (poissonTriangleSimplex M K)

/-- The actual open triangular cells and the empty Neumann part of a fitted
full-Dirichlet problem. The measure type retains the physical trace measure. -/
def convectionTriangleDirichletPartition : PoissonElementPartition Ω σN[M,Ω] M.elems :=
  .ofTriangulation M (fun _ => ∅) (fun _ => empty_subset _) (fun _ => MeasurableSet.empty)
    (by simp) (by simp [Pairwise, AEDisjoint])

private theorem fullTrace_zero_iff (hI : M.InteriorEdgesSubset) (v : H[Ω]) :
    poissonBoundaryTrace (M.traceFamily hI) Γ[Ω] v = 0 ↔ M.traceL 2 (by norm_num) v = 0 := by
  let γ := poissonBoundaryTrace (M.traceFamily hI) Γ[Ω] v
  let t := M.traceL 2 (by norm_num) v
  have hμ : M.boundaryMeasure.restrict Γ[Ω] = M.boundaryMeasure :=
    Measure.restrict_eq_self_of_ae_mem M.boundaryData.ae_mem_frontier
  have ht : (γ : V → ℝ) =ᵐ[M.boundaryMeasure.restrict Γ[Ω]] (t : V → ℝ) :=
    poissonBoundaryTrace_ae_eq (M.traceFamily hI) Γ[Ω] v
  constructor
  · intro h
    apply Lp.eq_zero_iff_ae_eq_zero.2
    exact ae_mono hμ.symm.le (ht.symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 h))
  · intro h
    apply Lp.eq_zero_iff_ae_eq_zero.2
    exact ht.trans (ae_mono Measure.restrict_le_self (Lp.eq_zero_iff_ae_eq_zero.1 h))

set_option maxHeartbeats 2400000 in
-- The trial and test equations use the actual dependent element and trace spaces.
/-- The physical triangular trial and test spaces, with an exact essential
trace and an actual fitted streamline form and load, admit a uniform upper
bound in terms of the solved corrections and both oscillation terms. -/
theorem theorem_6_9_triangularP1_streamline {θ b : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3)
    (hb : 0 ≤ b) :
    ∃ C > 0, ∀ {Ω : Opens V} (M : Triangulation Ω) (hI : M.InteriorEdgesSubset),
      interior (closure (Ω : Set V)) = Ω → M.ConnectedVertexStars →
      (∀ K, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M K)) →
      ∀ {ε : ℝ} (hε : 0 < ε) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω]) (δ : M.elems → ℝ),
        (∀ K, 0 ≤ δ K) →
        (∀ K, δ K * ‖streamlineCellWind (convectionTriangleDirichletPartition M) w K‖ ≤
          b * h[M,K]) →
        ∀ (gD : Lp ℝ 2 (M.boundaryMeasure.restrict Γ[Ω])) (gN : Lp ℝ 2 σN[M,Ω])
          (u : H[Ω]) (uh : M.polySpace 2 1)
          (B : StreamlineBrokenH2 (convectionTriangleDirichletPartition M) (M.polySpace 2 1)),
        let T := M.traceFamily hI
        let γD := poissonBoundaryTrace T Γ[Ω]
        let γN := poissonBoundaryTrace T (Γ[Ω] \ Γ[Ω])
        let a := convectionDiffusionForm Ω ε w
        γD (uh : H[Ω]) = gD →
        IsWeakConvectionDiffusionSolution Ω T Γ[Ω] ε w gD gN f u →
        (∀ v : M.polySpace 2 1, γD (v : H[Ω]) = 0 →
          streamlineDiffusionForm (convectionTriangleDirichletPartition M) B ε w δ uh v =
            streamlineDiffusionLoad (convectionTriangleDirichletPartition M) ε w δ γN gN f v) →
        (∀ v : H[Ω], γD v = 0 → ε * gradNorm v ^ 2 ≤ a v v) →
        let U := fun K => B.cellH2 K uh
        let r := fun K => triangulationCellResidual M ε f w K (U K)
        gradNorm (u - (uh : H[Ω])) ≤
          C * Real.sqrt (convectionTriangleReliabilitySq M isClosed_frontier.measurableSet
            gN U hε r (fun _ => Finset.univ)) := by
  obtain ⟨A, hA, havg⟩ := exists_poissonTriangleP1Averaging_weightedDefect_le hθ hθ'
  obtain ⟨G, hG, hgrad⟩ := exists_poissonTriangleP1Averaging_gradNorm_le_of_minAngle hθ hθ'
  obtain ⟨D, hD, hsquare⟩ := exists_convectionTriangleWeightedSq_le_reliabilitySq hθ hθ'
  let C := A + b * G
  have hC : 0 < C := add_pos_of_pos_of_nonneg hA (mul_nonneg hb hG.le)
  refine ⟨C * Real.sqrt D, mul_pos hC (Real.sqrt_pos.2 hD), ?_⟩
  intro Ω M hI hreg hstars hangle ε hε f w δ hδ hcap gD gN u uh B T γD γN a htr hu hg hcoer U r
  let P := convectionTriangleDirichletPartition M
  let hΓ : MeasurableSet Γ[Ω] := isClosed_frontier.measurableSet
  let e := u - (uh : H[Ω])
  let χ := poissonTriangleP1AveragingInterpolant M e
  let p (K : M.elems) : L²[M.Kopens K] := ε⁻¹ • r K
  let s (K : M.elems) (a : Fin 3) : Lp ℝ 2 (poissonTriangleIncidenceMeasure M K a) :=
    edgeResidual ((triangulationCorrectionFaces M hΓ gN U K).data a)
  let L := poissonTriangleVolumeEdgeDual M p s
  let Q := poissonTriangleVolumeEdgeWeightedSq M p s
  let W := Real.sqrt Q
  let osc := convectionTriangleReliabilitySq M hΓ gN U hε r (fun _ => Finset.univ)
  have hU (K : M.elems) : transportLowerOrder (U K) =
      triangulationRestrictH1 M K (uh : H[Ω]) := B.compatible K uh
  have heD : γD e = 0 := by
    have huD : γD u = gD := hu.1
    exact (map_sub γD u (uh : H[Ω])).trans (sub_eq_zero.mpr (huD.trans htr.symm))
  have het : M.traceL 2 (by norm_num) e = 0 := (fullTrace_zero_iff M hI e).1 heD
  have hχD : γD (χ : H[Ω]) = 0 := (fullTrace_zero_iff M hI _).2
    (poissonTriangleP1AveragingInterpolant_mem_closed M hI hreg e).2
  have hre (v : H[Ω]) (hv : γD v = 0) : a e v = ε * L v :=
    convectionDiffusionTriangle_residualDual_eq M hΓ gN U hI hε f w gD u uh hU hu v hv
  have hχG : gradNorm (χ : H[Ω]) ≤ G * gradNorm e := hgrad M hreg hstars hangle e het
  have hdef : |L (e - (χ : H[Ω]))| ≤ W * (A * gradNorm e) :=
    (poissonTriangleVolumeEdgeDual_abs_le M p s _).trans
      (mul_le_mul_of_nonneg_left (havg M hreg hstars hangle e het) (Real.sqrt_nonneg Q))
  let d (K : M.elems) : L²[M.Kopens K] := streamlineCellDerivative P w K (χ : H[Ω])
  let S := ∑ K, δ K * ⟪p K, d K⟫_ℝ
  have hS : ε * S = ∑ K, δ K * ⟪r K, d K⟫_ℝ := by
    unfold S
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    let ρ : L²[M.Kopens K] := r K
    change ε * (δ K * ⟪ε⁻¹ • ρ, d K⟫_ℝ) = δ K * ⟪ρ, d K⟫_ℝ
    rw [real_inner_smul_left]
    calc
      _ = (ε * ε⁻¹) * (δ K * ⟪ρ, d K⟫_ℝ) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hε.ne', one_mul]
  have hχEq : L (χ : H[Ω]) = -S := by
    apply (mul_right_inj' hε.ne').mp
    have h := streamlineDiffusion_residual_eq P B ε w δ γN gN f uh χ
    rw [← hg χ hχD, sub_self] at h
    have hR (K : M.elems) :
        elementResidual ε (streamlineCellSource P f K) (streamlineCellWind P w K)
          (poissonCellRestriction P K (uh : H[Ω])) (streamlineCellLaplacian B K uh) = r K := by
      change elementResidual ε (streamlineCellSource P f K) (streamlineCellWind P w K)
        (triangulationRestrictH1 M K (uh : H[Ω])) (streamlineCellLaplacian B K uh) = r K
      exact (congrArg (fun z => elementResidual ε (streamlineCellSource P f K)
        (streamlineCellWind P w K) z (streamlineCellLaplacian B K uh)) (hU K)).symm.trans rfl
    simp only [hR] at h
    have h0 : 0 = convectionDiffusionLoad Ω ε γN f gN χ - a uh χ +
        ∑ K, δ K * ⟪r K, d K⟫_ℝ := h
    have huχ : a u χ = convectionDiffusionLoad Ω ε γN f gN χ := hu.2 χ hχD
    have hsub : a e χ = a u χ - a uh χ :=
      congrArg (fun l : H[Ω] →L[ℝ] ℝ => l χ) (map_sub a u uh)
    linarith only [h0, huχ, hsub, hre χ hχD, hS]
  have hvol : Real.sqrt (∑ K, (h[M,K] * ‖p K‖) ^ 2) ≤ W := by
    apply Real.sqrt_le_sqrt
    unfold Q poissonTriangleVolumeEdgeWeightedSq
    refine Finset.sum_le_sum fun K _ => ?_
    rw [mul_pow]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ =>
      mul_nonneg (poissonTriangleIncidenceLength_pos M K a).le (sq_nonneg _))
  have hcoarse : |L (χ : H[Ω])| ≤ b * (G * gradNorm e) * W := by
    rw [hχEq, abs_neg]
    refine (convectionStreamlineDefect_abs_le P w δ (fun K => h[M,K]) hδ hb hcap p χ).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hχG hb) hvol
      (Real.sqrt_nonneg _) (mul_nonneg hb (mul_nonneg hG.le (gradNorm_nonneg _)))
  have henergy : gradNorm e ^ 2 ≤ |L e| := by
    have h := hcoer e heD
    rw [hre e heD] at h
    exact (le_of_mul_le_mul_left h hε).trans (le_abs_self _)
  have hr : |L e| ≤ C * gradNorm e * W := by
    calc
      |L e| = |L (e - (χ : H[Ω])) + L (χ : H[Ω])| := by rw [← map_add, sub_add_cancel]
      _ ≤ |L (e - (χ : H[Ω]))| + |L (χ : H[Ω])| := abs_add_le _ _
      _ ≤ W * (A * gradNorm e) + b * (G * gradNorm e) * W := add_le_add hdef hcoarse
      _ = _ := by dsimp only [C]; ring
  have hw : W ≤ Real.sqrt D * Real.sqrt osc := by
    rw [← Real.sqrt_mul hD.le]
    exact Real.sqrt_le_sqrt (hsquare M hΓ gN U hangle hε r _ (by simp))
  have hg₀ : 0 ≤ gradNorm e := gradNorm_nonneg _
  change gradNorm e ≤ C * Real.sqrt D * Real.sqrt osc
  rcases eq_or_lt_of_le hg₀ with h0 | hpos
  · rw [← h0]
    positivity
  · apply le_of_mul_le_mul_left (a := gradNorm e) _ hpos
    calc
      gradNorm e * gradNorm e ≤ |L e| := (pow_two _).symm.trans_le henergy
      _ ≤ C * gradNorm e * W := hr
      _ ≤ C * gradNorm e * (Real.sqrt D * Real.sqrt osc) :=
        mul_le_mul_of_nonneg_left hw (mul_nonneg hC.le hg₀)
      _ = _ := by ring

end

end ElmanSilvesterWathen.Chapter06
