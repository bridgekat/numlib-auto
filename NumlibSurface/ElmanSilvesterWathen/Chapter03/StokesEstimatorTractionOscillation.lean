/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorMixedSideComparison

/-! # Prescribed traction oscillation for fitted rectangular Stokes estimators -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2

private abbrev edgeArclength (T : PoissonRectangle) (a : Fin 4) : Measure V :=
  edgeMeasure (T.vertex (PoissonRectangle.edgeStart a)) (T.vertex (PoissonRectangle.edgeEnd a))

local notation "σ[" T "," a "]" => edgeArclength T a

private theorem midpointMoment_sub (T : PoissonRectangle) (a : Fin 4) (s t : Lp ℝ 2 σ[T,a]) :
    rectangleMidpointResidualMoment T a (s - t) =
      rectangleMidpointResidualMoment T a s - rectangleMidpointResidualMoment T a t := by
  let P := T.vertex (PoissonRectangle.edgeStart a)
  let Q := T.vertex (PoissonRectangle.edgeEnd a)
  let φ := poissonRectangleBubble T (some a)
  have hφ : Continuous φ :=
    ((referenceTensorShape_contDiff q2Axis _ 1).comp
      (T.linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))).continuous
  let : IsFiniteMeasure σ[T,a] := isFiniteMeasure_edgeMeasure P Q
  have hLp : MemLp φ 2 σ[T,a] := by
    have hc : IsCompact (closure (segment ℝ P Q)) := by
      rw [(isCompact_segment P Q).isClosed.closure_eq]
      exact isCompact_segment P Q
    have h := hφ.memLp_restrict_of_isCompact_closure (μ := σ[T,a]) (p := (2 : ℝ≥0∞)) hc
    rwa [show (σ[T,a]).restrict (segment ℝ P Q) = σ[T,a] from
      Measure.restrict_eq_self_of_ae_mem (ae_mem_segment P Q)] at h
  let : ENNReal.HolderTriple 2 2 1 := ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
  have hInt (u : Lp ℝ 2 σ[T,a]) : Integrable (fun x => u x * φ x) σ[T,a] :=
    (Lp.memLp u).integrable_mul hLp
  unfold rectangleMidpointResidualMoment
  change (∫ x, (s - t) x * φ x ∂σ[T,a]) = _
  rw [← integral_sub (hInt s) (hInt t)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub s t] with x hx
  rw [hx, Pi.sub_apply, sub_mul]

private theorem midpointProjection_sub (T : PoissonRectangle) (a : Fin 4) (s t : Lp ℝ 2 σ[T,a]) :
    rectangleMidpointWeightedProjection T a (s - t) =
      rectangleMidpointWeightedProjection T a s - rectangleMidpointWeightedProjection T a t := by
  let : IsFiniteMeasure σ[T,a] := isFiniteMeasure_edgeMeasure _ _
  unfold rectangleMidpointWeightedProjection
  rw [midpointMoment_sub, mul_sub]
  apply Lp.ext
  refine (Lp.coeFn_const _ _ _).trans ?_
  exact ((Lp.coeFn_sub _ _).trans ((Lp.coeFn_const _ _ _).sub (Lp.coeFn_const _ _ _))).symm

variable {Ω : Opens V} {I : Type*} {M : PoissonRectangleQ1Mesh Ω I}
  (R : PoissonRectangleSideRefinement M)
  (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
  (D : Finset (I × Fin 4))
  (wT : ∀ i, Fin 2 → SobolevEuclidean 2 2 2 (M.cells i).cell)
  (pT : ∀ i, SobolevEuclidean 2 1 2 (M.cells i).cell)
  (hσs : ∀ e : I × Fin 4,
    (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)
  (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 (poissonRectangleSideMeasure M e))

local notation "λ[" e "]" => poissonRectangleSideMeasure M e
local notation "ℓ[" e "]" => poissonRectangleSideLength (M.cells e.1) e.2
local notation "μ[" i "]" => volume.restrict (PoissonRectangle.cell (M.cells i) : Set V)

private def naturalPart (e : I × Fin 4) (k : Fin 2) : Lp ℝ 2 λ[e] := by
  classical
  exact if poissonRectangleIsBoundarySide M R e ∧ e ∉ D then n e k else 0

private def sideDefect (e : I × Fin 4) (s : Lp ℝ 2 λ[e]) : ℝ :=
  let p : Lp ℝ 2 λ[e] := rectangleMidpointWeightedProjection (M.cells e.1) e.2 s
  Real.sqrt ℓ[e] * ‖s - p‖

/-- The known prescribed traction contributes only its midpoint-constant
defect on natural exterior sides. -/
def stokesRectangleNaturalTractionOscillationSq [Fintype I] : ℝ :=
  ∑ k : Fin 2, ∑ e : I × Fin 4, sideDefect e (naturalPart R D n e k) ^ 2

private theorem mixedStress_sub_naturalPart (e : I × Fin 4) (k : Fin 2) :
    stokesRectangleMixedStress R B tr D wT pT hσs n k e =
      stokesRectangleMixedStress R B tr D wT pT hσs 0 k e - naturalPart R D n e k := by
  classical
  let J (n' : ∀ f, Fin 2 → Lp ℝ 2 λ[f]) := stokesRectangleMixedStress R B tr D wT pT hσs n' k e
  have hae (n' : ∀ f, Fin 2 → Lp ℝ 2 λ[f]) :
      (J n' : V → ℝ) =ᵐ[λ[e]] stokesRectangleSubtractedStressResidual R B tr wT pT D
        (fun f j => (n' f j : V → ℝ)) e k := MemLp.coeFn_toLp _
  change J n = J 0 - naturalPart R D n e k
  by_cases h : poissonRectangleIsBoundarySide M R e ∧ e ∉ D
  · rw [naturalPart, ite_eq_left h]
    let τ := stokesOutwardTraction (tr e.1) 1 (wT e.1) (pT e.1) k
    have h₁ : (J n : V → ℝ) =ᵐ[λ[e]] (τ : V → ℝ) - n e k := by
      refine (hae n).trans (Eventually.of_forall fun x => ?_)
      simp only [stokesRectangleSubtractedStressResidual, ite_eq_left h.1,
        neg_stokesRectangleStressResidual_natural R B tr wT pT D
          (fun f j => (n f j : V → ℝ)) e h.1 h.2 k, τ]
    have h₀ : (J 0 : V → ℝ) =ᵐ[λ[e]] (τ : V → ℝ) := by
      filter_upwards [hae 0, Lp.coeFn_zero ℝ 2 λ[e]] with x hx hz
      have hz' : ((0 : ∀ f, Fin 2 → Lp ℝ 2 λ[f]) e k : V → ℝ) x = 0 := hz
      rw [stokesRectangleSubtractedStressResidual, ite_eq_left h.1,
        neg_stokesRectangleStressResidual_natural R B tr wT pT D _ e h.1 h.2 k] at hx
      change J 0 x = τ x - ((0 : ∀ f, Fin 2 → Lp ℝ 2 λ[f]) e k : V → ℝ) x at hx
      rwa [hz', sub_zero] at hx
    exact Lp.ext (h₁.trans ((Lp.coeFn_sub _ _).trans (h₀.sub EventuallyEq.rfl)).symm)
  · rw [naturalPart, ite_eq_right h, sub_zero]
    apply Lp.ext
    have heq : stokesRectangleSubtractedStressResidual R B tr wT pT D
        (fun f j => (n f j : V → ℝ)) e k =ᵐ[λ[e]]
          stokesRectangleSubtractedStressResidual R B tr wT pT D
            (fun f j => (((0 : ∀ g, Fin 2 → Lp ℝ 2 λ[g]) f j) : V → ℝ)) e k := by
      apply Eventually.of_forall
      intro x
      by_cases hb : poissonRectangleIsBoundarySide M R e
      · have hd : e ∈ D := by by_contra hn; exact h ⟨hb, hn⟩
        simp [stokesRectangleSubtractedStressResidual, stokesRectangleStressResidual, hb, hd]
      · simp [stokesRectangleSubtractedStressResidual, stokesRectangleStressResidual, hb]
    exact (hae n).trans (heq.trans (hae 0).symm)

private theorem sideDefect_sub_sq (e : I × Fin 4) (s t : Lp ℝ 2 λ[e]) :
    sideDefect e (s - t) ^ 2 ≤ 2 * sideDefect e s ^ 2 + 2 * sideDefect e t ^ 2 := by
  let T := M.cells e.1
  let P : Lp ℝ 2 λ[e] → Lp ℝ 2 λ[e] := rectangleMidpointWeightedProjection T e.2
  have hP : P (s - t) = P s - P t := midpointProjection_sub T e.2 s t
  have hd : sideDefect e (s - t) ≤ sideDefect e s + sideDefect e t := by
    change Real.sqrt ℓ[e] * ‖s - t - P (s - t)‖ ≤
      Real.sqrt ℓ[e] * ‖s - P s‖ + Real.sqrt ℓ[e] * ‖t - P t‖
    rw [← mul_add, hP, show s - t - (P s - P t) = s - P s - (t - P t) by abel]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg _)
  have hs : 0 ≤ sideDefect e (s - t) := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  exact (pow_le_pow_left₀ hs hd 2).trans (by
    nlinarith only [sq_nonneg (sideDefect e s - sideDefect e t)])

set_option maxHeartbeats 4500000 in
-- Sum the projected traction defects on the original arclength spaces.
/-- For zero volume residual and arbitrary natural traction, the mixed
oscillation is controlled by the discrete divergence and the prescribed
traction oscillation alone. -/
theorem stokesRectangleMixedOscillationSq_le_divergence_traction [Fintype I]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (hD : ∀ e ∈ D, poissonRectangleIsBoundarySide M R e)
    (A b c d : I → Fin 2 → ℝ) (p₀ : I → ℝ)
    (hw : ∀ i k, fn (wT i k) =ᵐ[μ[i]]
      Chapter06.rectangularQ1 (A i k) (b i k) (c i k) (d i k))
    (hp : ∀ i, fn (pT i) =ᵐ[μ[i]] fun _ => p₀ i)
    (hν : ∀ (e : I × Fin 4) (j : Fin 2),
      (fun x => (B e.1).ν x j) =ᵐ[λ[e]]
        fun _ => if j = stokesRectSideNormalCoord e.2 then
          poissonRectangleSideNormalSign e.2 else 0)
    (w : StokesVelocity Ω)
    (hwT : ∀ i, stokesRectangleRestrictVelocity M i w =
      stokesVelocityOfH2 (M.cells i).cell (wT i)) :
    stokesRectangleResidualOscillationSq M 0 (stokesRectangleMixedStress R B tr D wT pT hσs n) ≤
      32 * ρ ^ 3 * (∑ i, ‖stokesRectangleRestrictPressure M i (stokesDivergence Ω w)‖ ^ 2) +
        2 * stokesRectangleNaturalTractionOscillationSq R D n := by
  let s := stokesRectangleMixedStress R B tr D wT pT hσs n
  let s₀ := stokesRectangleMixedStress R B tr D wT pT hσs 0
  let v (i : I) := ((M.cells i).size * ‖(0 : StokesPressure (M.cells i).cell) -
    rectangleCenterWeightedProjection (M.cells i) 0‖) ^ 2
  have hv (i : I) : 0 ≤ v i := sq_nonneg _
  have hside (k : Fin 2) (i : I) (a : Fin 4) :
      sideDefect (i, a) (s k (i, a)) ^ 2 ≤
        2 * sideDefect (i, a) (s₀ k (i, a)) ^ 2 +
          2 * sideDefect (i, a) (naturalPart R D n (i, a) k) ^ 2 := by
    have h := sideDefect_sub_sq (i, a) (s₀ k (i, a)) (naturalPart R D n (i, a) k)
    rw [← mixedStress_sub_naturalPart R B tr D wT pT hσs n (i, a) k] at h
    exact h
  have hsplit :
      stokesRectangleResidualOscillationSq M 0 s ≤
        2 * stokesRectangleResidualOscillationSq M 0 s₀ +
          2 * stokesRectangleNaturalTractionOscillationSq R D n := by
    unfold stokesRectangleNaturalTractionOscillationSq
    simp_rw [Fintype.sum_prod_type]
    change (∑ k : Fin 2, ∑ i, (v i + ∑ a, sideDefect (i, a) (s k (i, a)) ^ 2)) ≤
      2 * (∑ k : Fin 2, ∑ i, (v i + ∑ a, sideDefect (i, a) (s₀ k (i, a)) ^ 2)) +
        2 * ∑ k : Fin 2, ∑ i, ∑ a, sideDefect (i, a) (naturalPart R D n (i, a) k) ^ 2
    have hcell (k : Fin 2) (i : I) :
        v i + (∑ a, sideDefect (i, a) (s k (i, a)) ^ 2) ≤
          2 * (v i + ∑ a, sideDefect (i, a) (s₀ k (i, a)) ^ 2) +
            2 * ∑ a, sideDefect (i, a) (naturalPart R D n (i, a) k) ^ 2 := by
      calc
        _ ≤ 2 * v i + (∑ a, (2 * sideDefect (i, a) (s₀ k (i, a)) ^ 2 +
            2 * sideDefect (i, a) (naturalPart R D n (i, a) k) ^ 2)) :=
          add_le_add (by linarith only [hv i]) (Finset.sum_le_sum fun a _ => hside k i a)
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
    refine (Finset.sum_le_sum fun k _ =>
      Finset.sum_le_sum fun i _ => hcell k i).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hzero := stokesRectangleMixedOscillationSq_le_divergence R B tr D wT pT hσs 0
    hρ ha hD (stokesRectangleConstantNaturalTraction_zero R D) A b c d p₀ hw hp hν w hwT
  refine hsplit.trans
    ((add_le_add (mul_le_mul_of_nonneg_left hzero (by norm_num)) le_rfl).trans_eq ?_)
  ring

end
end ElmanSilvesterWathen.Chapter03
