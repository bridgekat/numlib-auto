/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.DGapGlobalErrorBound
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section03.ErrorBound

/-!
# The global D-gap error bound
-/

open Set

namespace FacchineiPang.Chapter10

variable {N : ℕ} {n : Fin N → ℕ}
local notation "V" => PiLp 2 (fun i : Fin N => EuclideanSpace ℝ (Fin (n i)))

/-- **Proposition 10.3.11** of [facchinei2003finite], with the regularity hypotheses
restored from Proposition 6.3.1, which the proof invokes. Uniform P and either a
global field growth bound at the solution or compact feasibility with local
Lipschitz continuity give a global square-root D-gap error bound. -/
theorem proposition_10_3_11
    {K : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {F : V → V}
    (hne : (ProductVI.feasible K).Nonempty) (hcl : ∀ i, IsClosed (K i))
    (hcv : ∀ i, Convex ℝ (K i)) (hF : Continuous F) (hP : ProductVI.IsUniformlyPOn F univ)
    (hreg : (∃ x₀ : V, IsVariationalInequalitySolution F 0 0 (ProductVI.feasible K) x₀ ∧
        ∃ L > (0 : ℝ), ∀ x : V, ‖F x - F x₀‖ ≤ L * ‖x - x₀‖) ∨
      (IsCompact (ProductVI.feasible K) ∧ LocallyLipschitzOn univ F))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let P := ProductVI.feasible K
    ∃ x₀ : V, IsVariationalInequalitySolution F 0 0 P x₀ ∧
      (∀ y, IsVariationalInequalitySolution F 0 0 P y → y = x₀) ∧
      ∃ η > (0 : ℝ), ∀ x : V, ‖x - x₀‖ ≤ η / Real.sqrt (b - a) *
        Real.sqrt (2 * DGap.value P LinearMap.id F a b x) := by
  let P := ProductVI.feasible K
  have hP' : ProductVI.IsUniformlyPOn F P := by
    obtain ⟨μ, hμ, h⟩ := hP
    exact ⟨μ, hμ, fun {x} _ {y} _ => h (mem_univ x) (mem_univ y)⟩
  obtain ⟨x₀, hx₀, huniq⟩ := hP'.existsUnique_solution hne hcl hcv hF.continuousOn
  have hGrowth : (∃ L ≥ 0, ∀ x : V, ‖F x - F x₀‖ ≤ L * ‖x - x₀‖) ∨
      (IsCompact P ∧ LocallyLipschitzOn univ F) := by
    rcases hreg with ⟨y, hy, L, hL, h⟩ | hc
    · rw [huniq _ hy] at h
      exact Or.inl ⟨L, hL.le, h⟩
    · exact Or.inr hc
  obtain ⟨η, hη, h⟩ := DGap.exists_norm_sub_le_mul_residualNorm_of_uniformlyP
    hcl hcv (ha.trans hab) hx₀ hP hGrowth
  refine ⟨x₀, hx₀, huniq, η, hη, fun x => ?_⟩
  have hs := DGap.sqrt_sub_mul_residualNorm_le_sqrt_two_value hne
    (ProductVI.isClosed_feasible hcl) (ProductVI.convex_feasible hcv) ha hab F x
  have hb : DGap.residualNorm P F b x ≤ Real.sqrt (2 * DGap.value P LinearMap.id F a b x) /
      Real.sqrt (b - a) := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr hab))).mpr
    rw [mul_comm]
    exact hs
  calc
    _ ≤ η * DGap.residualNorm P F b x := h x
    _ ≤ η * (Real.sqrt (2 * DGap.value P LinearMap.id F a b x) / Real.sqrt (b - a)) :=
      mul_le_mul_of_nonneg_left hb hη.le
    _ = _ := by ring

end FacchineiPang.Chapter10
