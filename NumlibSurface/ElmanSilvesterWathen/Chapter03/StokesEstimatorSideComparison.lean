/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorMomentRecovery
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorDivergenceSlopes
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorAffineTraction
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousSideRows

/-! # Scaled stress controlled by midpoint and divergence corrections -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T
local notation "μ[" T "]" => volume.restrict (T : Set V)

variable {Ω : Opens V} {I : Type*} {M : PoissonRectangleQ1Mesh Ω I}
  (R : PoissonRectangleSideRefinement M)

/-- The partner permutation reverses interior incidences and fixes exterior
ones. Both orientations of the physical stress are counted in (3.150). -/
def stokesRectangleSidePartnerPerm : Equiv.Perm (I × Fin 4) := by
  classical
  let f (e : I × Fin 4) := if he : poissonRectangleIsBoundarySide M R e then e
    else poissonRectanglePartner M R e he
  refine (show Function.Involutive f from fun e => ?_).toPerm f
  by_cases he : poissonRectangleIsBoundarySide M R e
  · simp [f, he]
  · have hn := poissonRectanglePartner_not_boundary M R e he
    simpa only [f, dite_eq_right he, dite_eq_right hn] using
      poissonRectanglePartner_partner M R e he

/-- On an interior incidence the permutation gives precisely the whole-side partner. -/
theorem stokesRectangleSidePartnerPerm_interior (e : I × Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide M R e) :
    stokesRectangleSidePartnerPerm R e = poissonRectanglePartner M R e he := by
  unfold stokesRectangleSidePartnerPerm
  exact dite_eq_right he

variable [Fintype I]
  (B : ∀ i, BoundaryData (M.cells i).cell) (tr : ∀ i, (B i).TraceFamily)
  (wT : ∀ i, Fin 2 → H₂[(M.cells i).cell]) (pT : ∀ i, H[(M.cells i).cell])
  (hσs : ∀ e : I × Fin 4,
    (B e.1).σ.restrict ((M.cells e.1).edge e.2) = poissonRectangleSideMeasure M e)

local notation "S" => poissonRectangleDirichletSides M R
local notation "λ[" e "]" => poissonRectangleSideMeasure M e

/-- Exterior Dirichlet sides contribute zero to the explicit stress indicator. -/
theorem stokesRectanglePhysicalStress_eq_zero_exterior (e : I × Fin 4)
    (he : poissonRectangleIsBoundarySide M R e) (k : Fin 2) :
    stokesRectanglePhysicalStress R B tr wT pT hσs e k = 0 := by
  classical
  have hm : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  exact (stokesRectanglePhysicalStress_ae R B tr wT pT hσs e k).trans
    (Filter.Eventually.of_forall fun x => by
      simp only [stokesRectangleSubtractedStressResidual, ite_eq_left he,
        stokesRectangleStressResidual, dite_eq_left he, ite_eq_left hm, neg_zero, Pi.zero_apply])

private theorem sign_sq (a : Fin 4) : poissonRectangleSideNormalSign a ^ 2 = 1 := by
  fin_cases a <;> norm_num [poissonRectangleSideNormalSign]

private theorem half_sum_sq_le (l x y : ℝ) :
    (l * ((x + y) / 2)) ^ 2 / 3 ≤ (l * x) ^ 2 / 3 + (l * y) ^ 2 / 3 := by
  nlinarith only [sq_nonneg (l * x - l * y), sq_nonneg (l * x), sq_nonneg (l * y)]

set_option maxHeartbeats 5000000 in
-- A whole-side pair uses pressure and velocity traces from its two incident cells.
/-- The scaled square of the actual stress is controlled by the solved
midpoint correction and the divergence energies of the two incident cells.
For bilinear velocity and constant pressure the odd part of the stress
comes entirely from the mixed velocity coefficients. -/
theorem stokesRectangle_scaledStress_sq_le_corrections
    {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (A b c d : I → Fin 2 → ℝ) (p₀ : I → ℝ)
    (hw : ∀ i k, fn (wT i k) =ᵐ[μ[(M.cells i).cell]]
      Chapter06.rectangularQ1 (A i k) (b i k) (c i k) (d i k))
    (hp : ∀ i, fn (pT i) =ᵐ[μ[(M.cells i).cell]] fun _ => p₀ i)
    (hν : ∀ (e : I × Fin 4) (j : Fin 2),
      (fun x => (B e.1).ν x j) =ᵐ[poissonRectangleSideMeasure M e]
        fun _ => if j = stokesRectSideNormalCoord e.2 then
            poissonRectangleSideNormalSign e.2 else 0)
    (e : I × Fin 4) (k : Fin 2) :
    let z := stokesRectangleEnclosedCorrection R B tr wT pT hσs e.1 k
    let D (i : I) := ‖stokesDivergence (M.cells i).cell
      (stokesVelocityOfH2 (M.cells i).cell (wT i))‖ ^ 2
    poissonRectangleSideLength (M.cells e.1) e.2 *
        ‖stokesRectanglePhysicalStress R B tr wT pT hσs e k‖ ^ 2 ≤
      9 * ρ * gradNorm (z : H[(M.cells e.1).cell]) ^ 2 +
        ρ ^ 3 * (D e.1 + D (stokesRectangleSidePartnerPerm R e).1) := by
  classical
  dsimp only
  let D (i : I) := ‖stokesDivergence (M.cells i).cell
    (stokesVelocityOfH2 (M.cells i).cell (wT i))‖ ^ 2
  by_cases he : poissonRectangleIsBoundarySide M R e
  · rw [stokesRectanglePhysicalStress_eq_zero_exterior R B tr wT pT hσs e he k,
      norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  let f := poissonRectanglePartner M R e he
  rw [stokesRectangleSidePartnerPerm_interior R e he]
  let ℓ (g : I × Fin 4) := poissonRectangleSideLength (M.cells g.1) g.2
  let β (g : I × Fin 4) := poissonRectangleSideNormalSign g.2 * (ℓ g * d g.1 k / 2)
  let P (g : I × Fin 4) := (poissonRectangleSideEndpoints M g).1
  let Q (g : I × Fin 4) := (poissonRectangleSideEndpoints M g).2
  have hend : poissonRectangleSideEndpoints M f = poissonRectangleSideEndpoints M e :=
    (poissonRectanglePartner_endpoints M R e he).1
  have hpq : P f = P e ∧ Q f = Q e := ⟨congrArg Prod.fst hend, congrArg Prod.snd hend⟩
  have hμ : λ[f] = λ[e] := by
    change edgeMeasure (P f) (Q f) = edgeMeasure (P e) (Q e)
    rw [hpq.1, hpq.2]
  have hT (g : I × Fin 4) : ∃ (F : V → ℝ) (m : ℝ), Continuous F ∧
      (stokesOutwardTraction (tr g.1) 1 (wT g.1) (pT g.1) k : V → ℝ) =ᵐ[λ[g]] F ∧
      ∀ t : ℝ, F (AffineMap.lineMap (P g) (Q g) t) = m + β g * (2 * t - 1) :=
    stokesRectangleQ1PZeroTraction_affine (M.cells g.1) (tr g.1) g.2 (wT g.1) (pT g.1)
      (A g.1) (b g.1) (c g.1) (d g.1) (p₀ g.1) (hw g.1) (hp g.1) (hσs g) (hν g) k
  obtain ⟨F₁, m₁, hC₁, hF₁, hm₁⟩ := hT e
  obtain ⟨F₂, m₂, hC₂, hF₂, hm₂⟩ := hT f
  rw [hμ] at hF₂
  let F (x : V) := (F₁ x + F₂ x) / 2
  let s := stokesRectanglePhysicalStress R B tr wT pT hσs e k
  have hs : (s : V → ℝ) =ᵐ[λ[e]] F := by
    refine (stokesRectanglePhysicalStress_ae R B tr wT pT hσs e k).trans ?_
    filter_upwards [hF₁, hF₂] with x h₁ h₂
    simp only [stokesRectangleSubtractedStressResidual, ite_eq_right he,
      stokesRectangleStressResidual, dite_eq_right he, stokesInteriorStressResidual]
    change ((stokesOutwardTraction (tr e.1) 1 (wT e.1) (pT e.1) k : V → ℝ) x +
      (stokesOutwardTraction (tr f.1) 1 (wT f.1) (pT f.1) k : V → ℝ) x) / 2 = F x
    rw [h₁, h₂]
  have hC : Continuous F := (hC₁.add hC₂).div_const _
  have hline (t : ℝ) : F (AffineMap.lineMap (P e) (Q e) t) =
      (m₁ + m₂) / 2 + ((β e + β f) / 2) * (2 * t - 1) := by
    have h₂ := hm₂ t
    rw [hpq.1, hpq.2] at h₂
    dsimp only [F]
    rw [hm₁, h₂]
    ring
  let moment := ∫ x, s x * poissonRectangleBubble (M.cells e.1) (some e.2) x ∂λ[e]
  have hsplit : ℓ e * ‖s‖ ^ 2 = (9 / 4) * moment ^ 2 + (ℓ e * ((β e + β f) / 2)) ^ 2 / 3 :=
    stokesRectangleAffineSide_scaledNorm_sq (M.cells e.1) e.2 F hC ((m₁ + m₂) / 2)
      ((β e + β f) / 2) hline s hs
  let z := stokesRectangleEnclosedCorrection R B tr wT pT hσs e.1 k
  have hA : e.2 ∈ poissonRectangleActiveBubbleSides S e.1 := by
    simp [poissonRectangleActiveBubbleSides, poissonRectangleDirichletSides, he]
  have hm : (9 / 4) * moment ^ 2 ≤ 9 * ρ * gradNorm (z : H[(M.cells e.1).cell]) ^ 2 := by
    have hm' := stokesRectangleEnclosedCorrection_controls_midpoint R B tr wT pT hσs e.1 e.2 hA k
    change |moment| ≤ 2 * Real.sqrt (M.cells e.1).aspect *
      gradNorm (z : H[(M.cells e.1).cell]) at hm'
    have hs' := pow_le_pow_left₀ (abs_nonneg _) hm' 2
    rw [sq_abs, mul_pow, mul_pow,
      Real.sq_sqrt (zero_le_one.trans (M.cells e.1).one_le_aspect)] at hs'
    have ht := mul_le_mul_of_nonneg_right (ha e.1)
      (sq_nonneg (gradNorm (z : H[(M.cells e.1).cell])))
    nlinarith only [hs', ht]
  have hl : ℓ f = ℓ e := stokesRectSideLength_partner M R e he
  have hβ (g : I × Fin 4) : (ℓ g * β g) ^ 2 / 3 ≤ ρ ^ 3 * D g.1 := by
    have hsq : (ℓ g * β g) ^ 2 = (ℓ g * (ℓ g * d g.1 k / 2)) ^ 2 := by
      dsimp only [β]
      rw [mul_left_comm, mul_pow, sign_sq, one_mul]
    rw [hsq]
    exact stokesRectangle_q1_sideSlope_sq_le_divergence (M.cells g.1) (ha g.1) (wT g.1)
      (A g.1) (b g.1) (c g.1) (d g.1) (hw g.1) g.2 k
  change ℓ e * ‖s‖ ^ 2 ≤ 9 * ρ * gradNorm (z : H[(M.cells e.1).cell]) ^ 2 +
    ρ ^ 3 * (D e.1 + D f.1)
  rw [hsplit]
  apply add_le_add hm
  calc
    _ ≤ (ℓ e * β e) ^ 2 / 3 + (ℓ e * β f) ^ 2 / 3 := half_sum_sq_le _ _ _
    _ = (ℓ e * β e) ^ 2 / 3 + (ℓ f * β f) ^ 2 / 3 := by rw [hl]
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hβ e) (hβ f)

end

end ElmanSilvesterWathen.Chapter03
