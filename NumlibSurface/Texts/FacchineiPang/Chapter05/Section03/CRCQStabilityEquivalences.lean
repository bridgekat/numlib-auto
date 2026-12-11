/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.CRCQActiveDirections
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.CriticalBasisStability

/-!
# The strong stability equivalences under MFCQ and CRCQ
-/

open AffineVI Constrained ConvexAnalysis Set

namespace FacchineiPang.Chapter05

variable {m n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => EuclideanSpace ℝ (Fin m)

/-- The alternatives in **Theorem 5.3.24(a)–(i)** of [facchinei2003finite]
are equivalent for the actual VI, with MFCQ and feasible-relative CRCQ.
The weighted normal maps use the same critical cone and their respective
multiplier-dependent metrics. -/
theorem theorem_5_3_24_equivalences_of_mfcq_crcq
    (degree : BrouwerDegree E) {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hFc : ContinuousOn F (inequalityFeasible g)) (hF : ContDiffAt ℝ 1 F x)
    (hgc : ∀ j, Continuous (g j)) (hg : ∀ j, ContDiffAt ℝ 2 (g j) x)
    (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x)
    (Property : (E → E) → Prop)
    (hProperty : Property = Function.Injective ∨ Property = Function.Bijective ∨
      Property = IsGloballyLipschitzHomeomorphism ∨ Property = IsCoherentlyOriented) :
    let K := inequalityFeasible g
    let z := x - F x
    let C := criticalConeAt K x (-F x)
    let N := variationalInequalityNormalMap K F
    let D := bouligandDerivative N z
    let A := (fderiv ℝ F x).toLinearMap
    let Λ := inequalityMultiplierSet (activeSet g x) (fun i => gradient (g i) x) (F x)
    let h (ell : M) := variationalInequalityNormalMap C
      (fixedInequalityLagrangianJacobian F g x ell).toEuclideanLin
    let a := IsVIStronglyStableSolution K F x
    let b := IsEquationStronglyStableZero univ N z
    let c := IsLocallyLipschitzHomeomorphAtOn univ N z
    let i := ∃ ell ∈ Λ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ J,
      IsCriticalConeGradientBasis g x C J →
      0 < σ * (signedKKTMatrix (J := J) (fixedInequalityLagrangianJacobian F g x ell)
        (fun j => gradient (g j) x)).det
    ∃ f : M → E → E,
      (∀ ell ∈ Λ,
        let G := projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 (fun j => ell j))
        ∃ (hne : C.Nonempty) (hcl : IsClosed C) (hcvC : Convex ℝ C) (hG : G.IsCoercive),
          f ell = directionalNormalModel A (coerciveProjection hne hcl hcvC hG)) ∧
      (a ↔ b) ∧ (b ↔ c) ∧ (c ↔ Property D) ∧
      (Property D ↔ ∀ ell ∈ Λ, Property (f ell)) ∧
      ((∀ ell ∈ Λ, Property (f ell)) ↔ ∃ ell ∈ Λ, Property (f ell)) ∧
      ((∃ ell ∈ Λ, Property (f ell)) ↔ ∀ ell ∈ Λ, Property (h ell)) ∧
      ((∀ ell ∈ Λ, Property (h ell)) ↔ ∃ ell ∈ Λ, Property (h ell)) ∧
      ((∃ ell ∈ Λ, Property (h ell)) ↔ i) := by
  dsimp only
  let K := inequalityFeasible g
  let z := x - F x
  let C := criticalConeAt K x (-F x)
  let N := variationalInequalityNormalMap K F
  let D := bouligandDerivative N z
  let A := (fderiv ℝ F x).toLinearMap
  let P := bouligandDerivative (bestApprox K) z
  let Λ := inequalityMultiplierSet (activeSet g x) (fun j => gradient (g j) x) (F x)
  let H (ell : M) := variationalInequalityNormalMap C
    (fixedInequalityLagrangianJacobian F g x ell).toEuclideanLin
  obtain ⟨hab, hbc, _⟩ := theorem_5_3_24_of_mfcq_crcq degree hFc hF hgc hg hcv hx hM hCRC
  have had := theorem_5_3_24_a_iff_d_of_active_incidence degree hFc hF hgc hg hcv hx hM hCRC
    (hCRC.eventually_exists_exact_active_direction hgc hg hcv hM)
  obtain ⟨_, hΛ, hBij, hHomeo, hOrient, hFamily⟩ :=
    theorem_5_3_24_critical_models_of_mfcq_crcq degree hF hgc hg hcv hx hM hCRC
  obtain ⟨ell₀, hell₀⟩ : Λ.Nonempty := hΛ
  have hDI : Function.Injective D ↔ Property D := by
    rcases hProperty with rfl | rfl | rfl | rfl
    · rfl
    · exact hBij
    · exact hHomeo
    · exact hOrient
  have hDH (ell : M) (hell : ell ∈ Λ) : Property D ↔ Property (H ell) := by
    obtain ⟨_, _, _, hI, hB, hH, hO, _⟩ := hFamily ell hell
    rcases hProperty with rfl | rfl | rfl | rfl
    · exact hI
    · exact hB
    · exact hH
    · exact hO
  have hWeighted (ell : M) (hell : ell ∈ Λ) :
      let G := projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 (fun j => ell j))
      ∃ (hne : C.Nonempty) (hcl : IsClosed C) (hcvC : Convex ℝ C) (hG : G.IsCoercive),
        D = directionalNormalModel A (coerciveProjection hne hcl hcvC hG) := by
    dsimp only
    obtain ⟨T, hT, hpoly, _, _, _, _⟩ :=
      theorem_5_4_12_weighted_directional_model_of_local_c2 hF hgc hg hcv hx hM hCRC
    have hTC : (T : Set E) = C := hT
    have hCp : Polyhedral C := hTC ▸ hpoly
    have hne : C.Nonempty := ⟨0, hTC ▸ T.zero_mem⟩
    obtain ⟨hG, hPV, hD, _⟩ := hFamily ell hell
    let G := projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 (fun j => ell j))
    have hG' : G.IsCoercive := hG
    have hP : P = coerciveProjection hne hCp.isClosed hCp.convex hG' := by
      funext v
      obtain ⟨ε, hε, hm⟩ := hG'
      exact IsVariationalInequalitySolution.unique hε hm.isStronglyMonotoneWith (hPV v)
        (coerciveProjection_spec hne hCp.isClosed hCp.convex ⟨ε, hε, hm⟩ v)
    exact ⟨hne, hCp.isClosed, hCp.convex, hG', hD.trans (congrArg (directionalNormalModel A) hP)⟩
  have hIE := theorem_5_3_24_i_iff_injective_directional_model degree hF hgc hg hcv hx hM hCRC
  refine ⟨fun _ => D, hWeighted, hab, hbc,
    (hab.trans hbc).symm.trans (had.trans hDI), ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun h _ _ => h, fun h => h ell₀ hell₀⟩
  · exact ⟨fun h => ⟨ell₀, hell₀, h ell₀ hell₀⟩, fun ⟨_, _, h⟩ _ _ => h⟩
  · exact ⟨fun ⟨_, _, h⟩ ell hell => (hDH ell hell).mp h,
      fun h => ⟨ell₀, hell₀, (hDH ell₀ hell₀).mpr (h ell₀ hell₀)⟩⟩
  · exact ⟨fun h => ⟨ell₀, hell₀, h ell₀ hell₀⟩,
      fun ⟨ell, hell, h⟩ μ hμ => (hDH μ hμ).mp ((hDH ell hell).mpr h)⟩
  · exact ⟨fun ⟨ell, hell, h⟩ => hIE.mp (hDI.mpr ((hDH ell hell).mpr h)),
      fun h => ⟨ell₀, hell₀, (hDH ell₀ hell₀).mp (hDI.mp (hIE.mpr h))⟩⟩

end FacchineiPang.Chapter05
