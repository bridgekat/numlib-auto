/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorExplicitReliability
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorSideComparison
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorCellData

/-! # Global reliability of the solved rectangular Stokes estimator -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T
local notation "μ[" T "]" => volume.restrict (T : Set V)

section Comparison

variable {Ω : Opens V} {I : Type*} [Fintype I] {M : PoissonRectangleQ1Mesh Ω I}
  (R : PoissonRectangleSideRefinement M)
  (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
  (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell])
  (hσs : ∀ e : I × Fin 4,
    (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)

local notation "S" => poissonRectangleDirichletSides M R

private theorem sum_over_incidences (f : I → ℝ) :
    (∑ e : I × Fin 4, f e.1) = 4 * ∑ i, f i := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [nsmul_eq_mul]

set_option maxHeartbeats 5000000 in
-- All scalar side terms are grouped by physical incidence, then by cell.
/-- The explicit Stokes indicator is bounded by the actual solved midpoint
and divergence estimator for physical Q₁–P₀ cells. The divergence terms
control the odd affine stress components left over from midpoint testing. -/
theorem stokesRectangleExplicitSq_le_enclosedEstimator_sq
    {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (A b c d : I → Fin 2 → ℝ) (p₀ : I → ℝ)
    (hw : ∀ i k, fn (wT i k) =ᵐ[μ[(M.cells i).cell]]
      Chapter06.rectangularQ1 (A i k) (b i k) (c i k) (d i k))
    (hp : ∀ i, fn (pT i) =ᵐ[μ[(M.cells i).cell]] fun _ => p₀ i)
    (hν : ∀ (e : I × Fin 4) (j : Fin 2),
      (fun x => (B e.1).ν x j) =ᵐ[poissonRectangleSideMeasure M e]
        fun _ => if j = stokesRectSideNormalCoord e.2 then
            poissonRectangleSideNormalSign e.2 else 0) :
    stokesRectangleExplicitEstimatorSq R B tr wT pT hσs ≤
      (36 * ρ + (16 * ρ ^ 3 + 1)) *
        stokesRectangleEstimator R B tr wT pT S 0 hσs (fun _ _ => MemLp.zero) ^ 2 := by
  classical
  let g (i : I) (k : Fin 2) := gradNorm
    (stokesRectangleEnclosedCorrection R B tr wT pT hσs i k : H[(M.cells i).cell]) ^ 2
  let D (i : I) := ‖stokesDivergence (M.cells i).cell
    (stokesVelocityOfH2 (M.cells i).cell (wT i))‖ ^ 2
  let G := ∑ i, ∑ k : Fin 2, g i k
  let P := ∑ i, D i
  let s (k : Fin 2) (e : I × Fin 4) := stokesRectanglePhysicalStress R B tr wT pT hσs e k
  let r (k : Fin 2) (i : I) := (stokesAposterioriResiduals (wT i) (pT i)).1 k
  have hr (i : I) (k : Fin 2) : r k i = 0 :=
    stokesCellMomentum_eq_zero_of_q1_pzero (wT i) (pT i) (A i) (b i) (c i) (d i)
      (p₀ i) (hw i) (hp i) k
  have hside (k : Fin 2) : poissonRectangleVolumeSideWeightedSq M (r k) (s k) ≤
      36 * ρ * (∑ i, g i k) + 8 * ρ ^ 3 * P := by
    unfold poissonRectangleVolumeSideWeightedSq
    simp only [hr, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    rw [← Fintype.sum_prod_type (fun e : I × Fin 4 =>
      poissonRectangleSideLength (M.cells e.1) e.2 * ‖s k e‖ ^ 2)]
    have hpartner : (∑ e : I × Fin 4, D (stokesRectangleSidePartnerPerm R e).1) =
        ∑ e : I × Fin 4, D e.1 :=
      Equiv.sum_comp (stokesRectangleSidePartnerPerm R) (fun e => D e.1)
    have hgradSum : (∑ e : I × Fin 4, g e.1 k) = 4 * ∑ i, g i k :=
      sum_over_incidences (fun i => g i k)
    calc
      _ ≤ ∑ e : I × Fin 4, (9 * ρ * g e.1 k +
          ρ ^ 3 * (D e.1 + D (stokesRectangleSidePartnerPerm R e).1)) :=
        Finset.sum_le_sum fun e _ =>
          stokesRectangle_scaledStress_sq_le_corrections R B tr wT pT hσs
            hρ ha A b c d p₀ hw hp hν e k
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hpartner]
        simp only [hgradSum, sum_over_incidences]
        dsimp only [P]
        ring
  have hExp : stokesRectangleExplicitEstimatorSq R B tr wT pT hσs ≤
      36 * ρ * G + (16 * ρ ^ 3 + 1) * P := by
    change (∑ k, poissonRectangleVolumeSideWeightedSq M (r k) (s k)) + P ≤ _
    calc
      _ ≤ (∑ k : Fin 2, (36 * ρ * (∑ i, g i k) + 8 * ρ ^ 3 * P)) + P :=
        add_le_add (Finset.sum_le_sum fun k _ => hside k) le_rfl
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        simp [G, nsmul_eq_mul]
        ring
  have hsol : stokesRectangleEstimator R B tr wT pT S 0 hσs (fun _ _ => MemLp.zero) ^ 2 =
      G + P := by
    rw [stokesRectangleEstimator_sq]
    exact Finset.sum_add_distrib
  rw [hsol]
  refine hExp.trans ?_
  rw [mul_add]
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hG)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hP)

end Comparison

set_option maxHeartbeats 6000000 in
-- The explicit and solved estimators share the same physical side classes and cell data.
/-- **Equation (3.147)** of [elman2014finite] for enclosed fitted rectangular
Q₁–P₀ Stokes with no volume force. The cells carry their arclength measures
and outward normals. The discrete solution satisfies the stabilized
mixed equations, while the error is measured in the continuous B-stable
velocity and pressure spaces. -/
theorem theorem_3_18_reliability_enclosed (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I]
      {M : PoissonRectangleQ1Mesh Ω I} (R : PoissonRectangleSideRefinement M)
      (_hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ)
      (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
      (_hσ : ∀ i, (B i).σ = ∑ a : Fin 4, poissonRectangleSideMeasure M (i, a))
      (hσs : ∀ e : I × Fin 4,
        (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)
      (_hν : ∀ (e : I × Fin 4) (j : Fin 2),
        (fun x => (B e.1).ν x j) =ᵐ[poissonRectangleSideMeasure M e]
          fun _ => if j = stokesRectSideNormalCoord e.2 then
            poissonRectangleSideNormalSign e.2 else 0)
      (u w : StokesVelocity Ω) (p ph : StokesPressure Ω)
      (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell])
      (_hw : ∀ i, stokesRectangleRestrictVelocity M i w =
        stokesVelocityOfH2 (M.cells i).cell (wT i))
      (_hp : ∀ i, stokesRectangleRestrictPressure M i ph = weakDeriv (pT i) 0)
      (_hQ1 : ∀ i, ∃ A b c d : Fin 2 → ℝ, ∀ k, fn (wT i k) =ᵐ[μ[(M.cells i).cell]]
        Chapter06.rectangularQ1 (A k) (b k) (c k) (d k))
      (_hP0 : ∀ i, ∃ c : ℝ, fn (pT i) =ᵐ[μ[(M.cells i).cell]] fun _ => c)
      (Q Qh : Submodule ℝ (StokesPressure Ω))
      (c : StokesPressure Ω →L[ℝ] StokesPressure Ω →L[ℝ] ℝ)
      {γ : ℝ}, 0 < γ →
      let X := stokesZeroBoundaryVelocity Ω
      let hI := M.triangulation.interiorEdgesSubset_of_regularOpen _hreg
      let Xh := stokesRectangleQ1VelocityTestSpace M R hI
      stokesBStability Ω X Q γ →
      (u - w) ∈ X → (p - ph) ∈ Q →
      (∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = 0) →
      stokesDivergence Ω u = 0 →
      (∀ (v : Xh) (q : Qh), stabilizedStokesMixedForm Ω c (w, ph) (v, q) = 0) →
      Real.sqrt (∑ k : Fin 2, gradNorm ((u - w) k) ^ 2) + ‖p - ph‖ ≤
        (C / γ) * stokesRectangleEstimator R B tr wT pT
          (poissonRectangleDirichletSides M R) 0 hσs (fun _ _ => MemLp.zero) := by
  obtain ⟨K, hK, hexplicit⟩ := theorem_3_18_explicitReliability_enclosed ρ hρ
  let C₀ := 36 * ρ + (16 * ρ ^ 3 + 1)
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨K * Real.sqrt C₀, by positivity, ?_⟩
  intro Ω I _ M R hreg ha B tr hσ hσs hν u w p ph wT pT hw hp hQ1 hP0 Q Qh c γ hγ
    X hI Xh hstable he hpErr hMom hDiv hdisc
  classical
  choose A b c₁ d hw₁ using hQ1
  choose p₀ hp₁ using hP0
  have hcmp := stokesRectangleExplicitSq_le_enclosedEstimator_sq R B tr wT pT hσs
    hρ ha A b c₁ d p₀ hw₁ hp₁ hν
  let η := stokesRectangleEstimator R B tr wT pT
    (poissonRectangleDirichletSides M R) 0 hσs (fun _ _ => MemLp.zero)
  have hη : 0 ≤ η := Real.sqrt_nonneg _
  have hsqrt : Real.sqrt (stokesRectangleExplicitEstimatorSq R B tr wT pT hσs) ≤
      Real.sqrt C₀ * η := by
    have hh := Real.sqrt_le_sqrt hcmp
    change _ ≤ Real.sqrt (C₀ * η ^ 2) at hh
    simpa only [Real.sqrt_mul hC₀.le, Real.sqrt_sq hη] using hh
  apply (hexplicit R hreg ha B tr hσ hσs u w p ph wT pT hw hp Q Qh c hγ
    hstable he hpErr hMom hDiv hdisc).trans
  calc
    _ ≤ (K / γ) * (Real.sqrt C₀ * η) :=
      mul_le_mul_of_nonneg_left hsqrt (div_nonneg hK.le hγ.le)
    _ = _ := by ring

end

end ElmanSilvesterWathen.Chapter03
