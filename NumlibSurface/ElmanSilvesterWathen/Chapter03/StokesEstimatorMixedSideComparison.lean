/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorMixedLoads
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorSideComparison

/-! # Absorbing affine stress oscillation by the mixed Stokes divergence estimator -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex
  TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T

variable {Ω : Opens V} {I : Type*} {M : PoissonRectangleQ1Mesh Ω I}
  (R : PoissonRectangleSideRefinement M)
  (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
  (D : Finset (I × Fin 4))
  (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell])
  (hσs : ∀ e : I × Fin 4,
    (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)
  (n : ∀ e : I × Fin 4, Fin 2 → Lp ℝ 2 (poissonRectangleSideMeasure M e))

local notation "λ[" e "]" => poissonRectangleSideMeasure M e
local notation "μ[" i "]" => volume.restrict (PoissonRectangle.cell (M.cells i) : Set V)
local notation "P[" e "]" => Prod.fst (poissonRectangleSideEndpoints M e)
local notation "Q[" e "]" => Prod.snd (poissonRectangleSideEndpoints M e)
local notation "ℓ[" e "]" => poissonRectangleSideLength (M.cells e.1) e.2

/-- The supplied traction is constant componentwise on each natural physical side. -/
def StokesRectangleConstantNaturalTraction : Prop :=
  ∀ e : I × Fin 4, poissonRectangleIsBoundarySide M R e → e ∉ D → ∀ k : Fin 2,
    ∃ c : ℝ, (n e k : V → ℝ) =ᵐ[λ[e]] fun _ => c

/-- Zero natural outflow traction is constant on every natural side. -/
theorem stokesRectangleConstantNaturalTraction_zero :
    StokesRectangleConstantNaturalTraction R D
      (0 : ∀ e, Fin 2 → Lp ℝ 2 λ[e]) := by
  intro e _ _ k
  refine ⟨0, ?_⟩
  change ((0 : Lp ℝ 2 λ[e]) : V → ℝ) =ᵐ[λ[e]] (0 : V → ℝ)
  exact Lp.coeFn_zero ℝ 2 λ[e]

private theorem mixedStress_ae (e : I × Fin 4) (k : Fin 2) :
    (stokesRectangleMixedStress R B tr D wT pT hσs n k e : V → ℝ) =ᵐ[λ[e]]
      stokesRectangleSubtractedStressResidual R B tr wT pT D (fun e k => (n e k : V → ℝ)) e k :=
  MemLp.coeFn_toLp _

private theorem sign_sq (a : Fin 4) : poissonRectangleSideNormalSign a ^ 2 = 1 := by
  fin_cases a <;> norm_num [poissonRectangleSideNormalSign]

private theorem half_sum_sq_le (l x y : ℝ) :
    (l * ((x + y) / 2)) ^ 2 / 3 ≤ (l * x) ^ 2 / 3 + (l * y) ^ 2 / 3 := by
  nlinarith only [sq_nonneg (l * x - l * y), sq_nonneg (l * x), sq_nonneg (l * y)]

set_option maxHeartbeats 5200000 in
-- The dependent side spaces carry the arclength measures of their incidences.
/-- The midpoint-constant defect of the physical mixed stress is controlled
by the cell divergence energies. A constant prescribed natural traction
changes the midpoint value and leaves the odd coefficient unchanged. -/
theorem stokesRectangleMixedStress_sideOscillationSq_le_divergence
    {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (hD : ∀ e ∈ D, poissonRectangleIsBoundarySide M R e)
    (hN : StokesRectangleConstantNaturalTraction R D n)
    (A b c d : I → Fin 2 → ℝ) (p₀ : I → ℝ)
    (hw : ∀ i k, fn (wT i k) =ᵐ[μ[i]]
      Chapter06.rectangularQ1 (A i k) (b i k) (c i k) (d i k))
    (hp : ∀ i, fn (pT i) =ᵐ[μ[i]] fun _ => p₀ i)
    (hν : ∀ (e : I × Fin 4) (j : Fin 2),
      (fun x => (B e.1).ν x j) =ᵐ[λ[e]]
        fun _ => if j = stokesRectSideNormalCoord e.2 then
          poissonRectangleSideNormalSign e.2 else 0)
    (e : I × Fin 4) (k : Fin 2) :
    let s := stokesRectangleMixedStress R B tr D wT pT hσs n k e
    let p : Lp ℝ 2 λ[e] := rectangleMidpointWeightedProjection (M.cells e.1) e.2 s
    let E (i : I) := ‖stokesDivergence (M.cells i).cell
      (stokesVelocityOfH2 (M.cells i).cell (wT i))‖ ^ 2
    (Real.sqrt ℓ[e] * ‖s - p‖) ^ 2 ≤ ρ ^ 3 *
      (E e.1 + E (stokesRectangleSidePartnerPerm R e).1) := by
  classical
  let s := stokesRectangleMixedStress R B tr D wT pT hσs n k e
  let E (i : I) := ‖stokesDivergence (M.cells i).cell
    (stokesVelocityOfH2 (M.cells i).cell (wT i))‖ ^ 2
  let β (g : I × Fin 4) := poissonRectangleSideNormalSign g.2 * (ℓ[g] * d g.1 k / 2)
  let p : Lp ℝ 2 λ[e] := rectangleMidpointWeightedProjection (M.cells e.1) e.2 s
  change (Real.sqrt ℓ[e] * ‖s - p‖) ^ 2 ≤ _
  have hβ (g : I × Fin 4) : (ℓ[g] * β g) ^ 2 / 3 ≤ ρ ^ 3 * E g.1 := by
    have hsq : (ℓ[g] * β g) ^ 2 = (ℓ[g] * (ℓ[g] * d g.1 k / 2)) ^ 2 := by
      dsimp only [β]
      rw [mul_left_comm, mul_pow, sign_sq, one_mul]
    rw [hsq]
    exact stokesRectangle_q1_sideSlope_sq_le_divergence (M.cells g.1) (ha g.1) (wT g.1)
      (A g.1) (b g.1) (c g.1) (d g.1) (hw g.1) g.2 k
  have hT (g : I × Fin 4) : ∃ (F : V → ℝ) (m : ℝ), Continuous F ∧
      (stokesOutwardTraction (tr g.1) 1 (wT g.1) (pT g.1) k : V → ℝ) =ᵐ[λ[g]] F ∧
      ∀ t : ℝ, F (AffineMap.lineMap P[g] Q[g] t) = m + β g * (2 * t - 1) :=
    stokesRectangleQ1PZeroTraction_affine (M.cells g.1) (tr g.1) g.2 (wT g.1) (pT g.1)
      (A g.1) (b g.1) (c g.1) (d g.1) (p₀ g.1) (hw g.1) (hp g.1) (hσs g) (hν g) k
  have hdefect (F : V → ℝ) (m δ : ℝ) (hF : Continuous F)
      (hline : ∀ t : ℝ, F (AffineMap.lineMap P[e] Q[e] t) = m + δ * (2 * t - 1))
      (hs : (s : V → ℝ) =ᵐ[λ[e]] F) :
      (Real.sqrt ℓ[e] * ‖s - p‖) ^ 2 = (ℓ[e] * δ) ^ 2 / 3 :=
    rectangleMidpointDefect_sq_of_affine (M.cells e.1) e.2 F hF m δ hline s hs
  change _ ≤ ρ ^ 3 * (E e.1 + E (stokesRectangleSidePartnerPerm R e).1)
  by_cases he : poissonRectangleIsBoundarySide M R e
  · by_cases hd : e ∈ D
    · have hs : s = 0 :=
        stokesRectangleMixedStress_eq_zero_of_essential R B tr D wT pT hσs n hD k e hd
      have hs' : (s : V → ℝ) =ᵐ[λ[e]] fun _ => (0 : ℝ) := by
        rw [hs]
        change ((0 : Lp ℝ 2 λ[e]) : V → ℝ) =ᵐ[λ[e]] (0 : V → ℝ)
        exact Lp.coeFn_zero ℝ 2 λ[e]
      rw [hdefect (fun _ => 0) 0 0 continuous_const (by simp) hs']
      simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
      exact mul_nonneg (pow_nonneg hρ _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    · obtain ⟨F, m, hC, hF, hline⟩ := hT e
      obtain ⟨c₀, hn⟩ := hN e he hd k
      have hs : (s : V → ℝ) =ᵐ[λ[e]] fun x => F x - c₀ := by
        refine (mixedStress_ae R B tr D wT pT hσs n e k).trans ?_
        filter_upwards [hF, hn] with x hF' hn'
        simp only [stokesRectangleSubtractedStressResidual, ite_eq_left he,
          neg_stokesRectangleStressResidual_natural R B tr wT pT D
            (fun e k => (n e k : V → ℝ)) e he hd k, Pi.sub_apply, hF', hn']
      have hline' (t : ℝ) :
          F (AffineMap.lineMap P[e] Q[e] t) - c₀ = (m - c₀) + β e * (2 * t - 1) := by
        rw [hline]
        ring
      rw [hdefect (fun x => F x - c₀) (m - c₀) (β e) (hC.sub continuous_const) hline' hs]
      exact (hβ e).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
        (pow_nonneg hρ _))
  · let f := poissonRectanglePartner M R e he
    rw [stokesRectangleSidePartnerPerm_interior R e he]
    have hend : poissonRectangleSideEndpoints M f = poissonRectangleSideEndpoints M e :=
      (poissonRectanglePartner_endpoints M R e he).1
    have hpq : P[f] = P[e] ∧ Q[f] = Q[e] := ⟨congrArg Prod.fst hend, congrArg Prod.snd hend⟩
    have hμ : λ[f] = λ[e] := by
      change edgeMeasure P[f] Q[f] = edgeMeasure P[e] Q[e]
      rw [hpq.1, hpq.2]
    obtain ⟨F₁, m₁, hC₁, hF₁, hm₁⟩ := hT e
    obtain ⟨F₂, m₂, hC₂, hF₂, hm₂⟩ := hT f
    rw [hμ] at hF₂
    let F (x : V) := (F₁ x + F₂ x) / 2
    have hs : (s : V → ℝ) =ᵐ[λ[e]] F := by
      refine (mixedStress_ae R B tr D wT pT hσs n e k).trans ?_
      filter_upwards [hF₁, hF₂] with x h₁ h₂
      simp only [stokesRectangleSubtractedStressResidual, ite_eq_right he,
        stokesRectangleStressResidual, dite_eq_right he, stokesInteriorStressResidual]
      change ((stokesOutwardTraction (tr e.1) 1 (wT e.1) (pT e.1) k : V → ℝ) x +
        (stokesOutwardTraction (tr f.1) 1 (wT f.1) (pT f.1) k : V → ℝ) x) / 2 = F x
      rw [h₁, h₂]
    have hC : Continuous F := (hC₁.add hC₂).div_const _
    have hline (t : ℝ) : F (AffineMap.lineMap P[e] Q[e] t) =
        (m₁ + m₂) / 2 + ((β e + β f) / 2) * (2 * t - 1) := by
      have h₂ := hm₂ t
      rw [hpq.1, hpq.2] at h₂
      dsimp only [F]
      rw [hm₁, h₂]
      ring
    have hl : ℓ[f] = ℓ[e] := stokesRectSideLength_partner M R e he
    rw [hdefect F ((m₁ + m₂) / 2) ((β e + β f) / 2) hC hline hs]
    calc
      _ ≤ (ℓ[e] * β e) ^ 2 / 3 + (ℓ[e] * β f) ^ 2 / 3 := half_sum_sq_le _ _ _
      _ = (ℓ[e] * β e) ^ 2 / 3 + (ℓ[f] * β f) ^ 2 / 3 := by rw [hl]
      _ ≤ _ := by rw [mul_add]; exact add_le_add (hβ e) (hβ f)

private theorem centerProjection_zero (T : PoissonRectangle) :
    rectangleCenterWeightedProjection T (0 : StokesPressure T.cell) = 0 := by
  have h : rectangleCenterWeightedMean T (0 : StokesPressure T.cell) = 0 := by
    unfold rectangleCenterWeightedMean
    have hp : (∫ x in (T.cell : Set V),
        (0 : StokesPressure T.cell) x * poissonRectangleBubble T none x) = 0 := by
      refine (integral_congr_ae ((Lp.coeFn_zero ℝ 2 (volume.restrict (T.cell : Set V))).mono
        (fun x hx => ?_))).trans (integral_zero _ _)
      rw [hx, Pi.zero_apply, zero_mul]
    rw [hp, zero_div]
  simp [rectangleCenterWeightedProjection, h]

set_option maxHeartbeats 4500000 in
-- Group the side contributions using the whole-side incidence permutation.
/-- With zero volume residual, the total mixed oscillation for sidewise
constant natural traction is bounded by the actual discrete divergence. -/
theorem stokesRectangleMixedOscillationSq_le_divergence [Fintype I]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (hD : ∀ e ∈ D, poissonRectangleIsBoundarySide M R e)
    (hN : StokesRectangleConstantNaturalTraction R D n)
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
      16 * ρ ^ 3 * ∑ i, ‖stokesRectangleRestrictPressure M i (stokesDivergence Ω w)‖ ^ 2 := by
  classical
  let E (i : I) := ‖stokesRectangleRestrictPressure M i (stokesDivergence Ω w)‖ ^ 2
  let Z (k : Fin 2) (e : I × Fin 4) : ℝ :=
    let s := stokesRectangleMixedStress R B tr D wT pT hσs n k e
    let p : Lp ℝ 2 λ[e] := rectangleMidpointWeightedProjection (M.cells e.1) e.2 s
    (Real.sqrt ℓ[e] * ‖s - p‖) ^ 2
  let τ := stokesRectangleSidePartnerPerm R
  have hE (i : I) : ‖stokesDivergence (M.cells i).cell
      (stokesVelocityOfH2 (M.cells i).cell (wT i))‖ ^ 2 = E i := by
    dsimp only [E]
    rw [stokesRectangleRestrictPressure_divergence, hwT i]
  have hside (k : Fin 2) (e : I × Fin 4) : Z k e ≤ ρ ^ 3 * (E e.1 + E (τ e).1) := by
    simpa only [Z, τ, hE] using
      stokesRectangleMixedStress_sideOscillationSq_le_divergence R B tr D wT pT hσs n
        hρ ha hD hN A b c d p₀ hw hp hν e k
  have hinci : (∑ e : I × Fin 4, E e.1) = 4 * ∑ i, E i := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [nsmul_eq_mul]
  have hpartner : (∑ e : I × Fin 4, E (τ e).1) = ∑ e : I × Fin 4, E e.1 :=
    Equiv.sum_comp τ (fun e => E e.1)
  have hcomponent (k : Fin 2) : (∑ i, ∑ a, Z k (i, a)) ≤ 8 * ρ ^ 3 * ∑ i, E i := by
    rw [← Fintype.sum_prod_type (Z k)]
    calc
      _ ≤ ∑ e : I × Fin 4, ρ ^ 3 * (E e.1 + E (τ e).1) :=
        Finset.sum_le_sum fun e _ => hside k e
      _ = ρ ^ 3 * ((4 * ∑ i, E i) + (4 * ∑ i, E i)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hpartner, hinci]
      _ = _ := by ring
  change (∑ k : Fin 2, ∑ i,
      (((M.cells i).size * ‖(0 : StokesPressure (M.cells i).cell) -
        rectangleCenterWeightedProjection (M.cells i) 0‖) ^ 2 + ∑ a, Z k (i, a))) ≤
      16 * ρ ^ 3 * ∑ i, E i
  simp only [centerProjection_zero, sub_zero, norm_zero, mul_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  exact (Finset.sum_le_sum fun k _ => hcomponent k).trans_eq (by rw [Fin.sum_univ_two]; ring)

set_option maxHeartbeats 5000000 in
-- Reuse the exact solved estimator and its divergence term.
/-- The oscillation-corrected energy is controlled by the unaugmented
solved estimator for sidewise constant prescribed natural traction. -/
theorem stokesRectangleMixedForcedEstimator_oscillation_le [Fintype I]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (hD : ∀ e ∈ D, poissonRectangleIsBoundarySide M R e)
    (hN : StokesRectangleConstantNaturalTraction R D n)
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
    let s := stokesRectangleMixedStress R B tr D wT pT hσs n
    stokesRectangleForcedEstimatorSq M R D 0 s w + stokesRectangleResidualOscillationSq M 0 s ≤
      (1 + 16 * ρ ^ 3) * stokesRectangleForcedEstimatorSq M R D 0 s w := by
  let s := stokesRectangleMixedStress R B tr D wT pT hσs n
  let E := stokesRectangleForcedEstimatorSq M R D 0 s w
  have hDle : (∑ i, ‖stokesRectangleRestrictPressure M i (stokesDivergence Ω w)‖ ^ 2) ≤ E := by
    unfold E stokesRectangleForcedEstimatorSq
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h := stokesRectangleMixedOscillationSq_le_divergence R B tr D wT pT hσs n
    hρ ha hD hN A b c d p₀ hw hp hν w hwT
  change E + stokesRectangleResidualOscillationSq M 0 s ≤ (1 + 16 * ρ ^ 3) * E
  calc
    _ ≤ E + 16 * ρ ^ 3 * E :=
      add_le_add le_rfl (h.trans (mul_le_mul_of_nonneg_left hDle (by positivity)))
    _ = _ := by ring

set_option maxHeartbeats 5800000 in
-- The explicit side-weighted sum and the solved energy share the global divergence term.
/-- The mixed explicit indicator is controlled by the actual solved
Poisson estimator and divergence alone at zero volume residual with
sidewise constant prescribed natural traction. -/
theorem stokesRectangleMixedExplicitSq_le_estimator_sq [Fintype I]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (hD : ∀ e ∈ D, poissonRectangleIsBoundarySide M R e)
    (hN : StokesRectangleConstantNaturalTraction R D n)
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
    let s := stokesRectangleMixedStress R B tr D wT pT hσs n
    ∃ C ≥ 1, (∑ k : Fin 2, poissonRectangleVolumeSideWeightedSq M 0 (s k)) +
        (∑ i, ‖stokesRectangleRestrictPressure M i (stokesDivergence Ω w)‖ ^ 2) ≤
      C * stokesRectangleForcedEstimatorSq M R D 0 s w := by
  obtain ⟨K, hK, hcompare⟩ := stokesRectangleWeightedSq_le_correction_oscillation ρ hρ
  let s := stokesRectangleMixedStress R B tr D wT pT hσs n
  let U := stokesRectangleForcedEstimatorSq M R D 0 s w
  let O := stokesRectangleResidualOscillationSq M 0 s
  let E := ∑ i, ‖stokesRectangleRestrictPressure M i (stokesDivergence Ω w)‖ ^ 2
  let g (k : Fin 2) (i : I) :=
    gradNorm (stokesRectangleMomentumCorrection M R D 0 (s k) i : H[(M.cells i).cell]) ^ 2
  let ξ (k : Fin 2) (i : I) :=
    ((M.cells i).size * ‖(0 : StokesPressure (M.cells i).cell) -
      rectangleCenterWeightedProjection (M.cells i) 0‖) ^ 2 +
      ∑ a : Fin 4, let p : Lp ℝ 2 λ[(i, a)] :=
        rectangleMidpointWeightedProjection (M.cells i) a (s k (i, a))
      (Real.sqrt ℓ[(i, a)] * ‖s k (i, a) - p‖) ^ 2
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hE₀ : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hterm (k : Fin 2) : poissonRectangleVolumeSideWeightedSq M 0 (s k) ≤
      K * ∑ i, (g k i + ξ k i) := by
    have h := hcompare M R D ha 0 (s k)
      (stokesRectangleMixedStress_eq_zero_of_essential R B tr D wT pT hσs n hD k)
    change _ ≤ K * ∑ i, (g k i + ((M.cells i).size * ‖(0 : StokesPressure (M.cells i).cell) -
      rectangleCenterWeightedProjection (M.cells i) 0‖) ^ 2 +
      (∑ a : Fin 4, let p : Lp ℝ 2 λ[(i, a)] :=
        rectangleMidpointWeightedProjection (M.cells i) a (s k (i, a))
      (Real.sqrt ℓ[(i, a)] * ‖s k (i, a) - p‖) ^ 2)) at h
    simp only [ξ, add_assoc] at *
    exact h
  have hsum : (∑ k : Fin 2, poissonRectangleVolumeSideWeightedSq M 0 (s k)) + E ≤
      K * (U + O) := by
    calc
      _ ≤ (∑ k : Fin 2, K * ∑ i, (g k i + ξ k i)) + K * E :=
        add_le_add (Finset.sum_le_sum fun k _ => hterm k)
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hE₀)
      _ = _ := by
        change _ = K * (((∑ k : Fin 2, ∑ i, g k i) + E) + ∑ k : Fin 2, ∑ i, ξ k i)
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
  have habs := stokesRectangleMixedForcedEstimator_oscillation_le R B tr D wT pT hσs n
    hρ ha hD hN A b c d p₀ hw hp hν w hwT
  have hconst : 1 ≤ 1 + 16 * ρ ^ 3 := le_add_of_nonneg_right (by positivity)
  refine ⟨K * (1 + 16 * ρ ^ 3),
    by simpa only [one_mul] using mul_le_mul hK hconst zero_le_one hK₀, ?_⟩
  exact hsum.trans ((mul_le_mul_of_nonneg_left habs hK₀).trans_eq (mul_assoc _ _ _).symm)

end
end ElmanSilvesterWathen.Chapter03
