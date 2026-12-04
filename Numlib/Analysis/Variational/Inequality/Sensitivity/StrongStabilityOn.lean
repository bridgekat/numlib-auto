/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.NormalStability

/-!
# Strong stability with continuity on the feasible set
-/

open Metric Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F H : E → E} {x : E}

/-- Strong stability is determined by the field on the feasible set. -/
theorem isVIStronglyStableSolution_iff_of_eqOn (he : EqOn F H K) :
    IsVIStronglyStableSolution K F x ↔ IsVIStronglyStableSolution K H x := by
  have h (F₁ F₂ : E → E) (he : EqOn F₁ F₂ K) :
      IsVIStronglyStableSolution K F₁ x → IsVIStronglyStableSolution K F₂ x := by
    rintro ⟨hx, c, hc, R, hR, ε, hε, hex, hb⟩
    have hx' := isVariationalInequalitySolution_zero_zero_iff.mp hx
    have hp (G : E → E) (hG : VIFieldPerturbationWithin K F₂ x R ε G) :
        VIFieldPerturbationWithin K F₁ x R ε G :=
      ⟨hG.1, fun y hy => by rw [he hy.1]; exact hG.2 y hy⟩
    refine ⟨isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hx'.1, fun y hy => ?_⟩,
      c, hc, R, hR, ε, hε, fun G hG => hex G (hp G hG), ?_⟩
    · rw [← he hx'.1]
      exact hx'.2 y hy
    · intro G hG J hJ y hy z hz hys hzs
      have h := hb G (hp G hG) J (hp J hJ) y hy z hz hys hzs
      rwa [he hys.1, he hzs.1] at h
  exact ⟨h F H he, h H F he.symm⟩

/-- The normal-map equivalence for strong stability only needs continuity
of the VI field on its feasible set. -/
theorem isVIStronglyStableSolution_iff_normalMap_of_continuousOn [CompleteSpace E]
    [FiniteDimensional ℝ E]
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hx : IsVariationalInequalitySolution F 0 0 K x) {δ : ℝ} (hδ : 0 < δ)
    {L : ℝ≥0} (hL : LipschitzOnWith L F (ball x δ)) :
    IsVIStronglyStableSolution K F x ↔
      IsVIStronglyStableSolution univ (variationalInequalityNormalMap K F) (x - F x) := by
  let P := bestApprox K
  let F' := F ∘ P
  have hne : K.Nonempty := ⟨x, hx.1⟩
  have hp y : P y ∈ K := bestApprox_mem hne hcl hK y
  have hPL := lipschitzWith_bestApprox hne hcl hK
  have he : EqOn F F' K := fun y hy => by
    change F y = F (bestApprox K y)
    rw [bestApprox_eq_self_of_mem hK hy]
  have hf' : Continuous F' := continuousOn_univ.mp
    (hF.comp hPL.continuous.continuousOn (fun y _ => hp y))
  have hxF : F x = F' x := he hx.1
  have hx' : IsVariationalInequalitySolution F' 0 0 K x := by
    have h := isVariationalInequalitySolution_zero_zero_iff.mp hx
    exact isVariationalInequalitySolution_zero_zero_iff.mpr
      ⟨h.1, fun y hy => hxF ▸ h.2 y hy⟩
  have hPL' (y : E) (hy : y ∈ ball x δ) : P y ∈ ball x δ := by
    rw [mem_ball] at hy ⊢
    have hh : dist (P y) (P x) ≤ dist y x := by
      simpa only [NNReal.coe_one, one_mul] using (hPL.dist_le_mul y x)
    have he : P x = x := bestApprox_eq_self_of_mem hK hx.1
    rw [he] at hh
    exact hh.trans_lt hy
  have hLf' : LipschitzOnWith L F' (ball x δ) := by
    simpa only [mul_one] using hL.comp hPL.lipschitzOnWith hPL'
  have hN : variationalInequalityNormalMap K F' = variationalInequalityNormalMap K F := by
    funext y
    unfold variationalInequalityNormalMap
    rw [← he (hp y)]
  have h := isVIStronglyStableSolution_iff_normalMap hcl hK hf' hx' hδ hLf'
  rw [hN, ← hxF] at h
  exact (isVIStronglyStableSolution_iff_of_eqOn he).trans h
