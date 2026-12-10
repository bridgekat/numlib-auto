/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.LineSearch.SafeguardedArmijo
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.Algorithm

/-!
# Cluster points of the global Fischer–Burmeister iteration

Source: [facchinei2003finite], Volume II, Theorem 9.1.29(a)–(c), printed pages 830–831.
-/

open Complementarity Filter LineSearch Metric Set Topology

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Theorem 9.1.29(a)–(c). Cluster points are stationary, FB-regular
cluster points are solutions, and an isolated cluster point attracts
the whole run. -/
theorem theorem_9_1_29_abc {F : E → E} {T : E → Set (E →L[ℝ] E)}
    {ρ p γ : ℝ} {x d : ℕ → E} {H : ℕ → E →L[ℝ] E} {i : ℕ → ℕ}
    (hF : ContDiff ℝ 1 F)
    (hT : ∀ a, Newton.IsLinearApproximationAt (fischerBurmeisterResidual F) T a)
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (h : algorithm_9_1_10 F T ρ p γ x d H i) :
    (∀ a, MapClusterPt a atTop x → gradient (fischerBurmeisterMerit F) a = 0) ∧
    (∀ a, MapClusterPt a atTop x → IsFischerBurmeisterRegular F a → IsNonlinearSolution F a) ∧
    (∀ a, MapClusterPt a atTop x →
      (∃ r > (0 : ℝ), ∀ z, dist z a < r → MapClusterPt z atTop x → z = a) →
      Tendsto x atTop (𝓝 a)) := by
  have hstat (a : E) (ha : MapClusterPt a atTop x) :
      gradient (fischerBurmeisterMerit F) a = 0 := by
    obtain ⟨κ, hκ, hlim⟩ := ha.tendsto_subseq
    exact (theorem_9_1_11 hF hT hρ hp hγ h).1 a κ hκ hlim
  refine ⟨hstat, fun a ha hreg ↦ (theorem_9_1_14 hF (hstat a ha)).mpr hreg, ?_⟩
  intro a ha haI
  obtain ⟨κ, hκ, hlim⟩ := ha.tendsto_subseq
  have hθ : ContDiff ℝ 1 (fischerBurmeisterMerit F) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_fischerBurmeisterMerit hF.contDiffAt
  have hRun : SafeguardedArmijoRun (fischerBurmeisterMerit F) ρ p γ x d i := by
    refine ⟨h.nonstationary, ?_, h.leastIndex, h.next⟩
    intro k
    rcases h.direction k with hd | ⟨hd, _⟩
    · refine Or.inr ⟨?_, ?_⟩
      · intro he
        have hdesc := (h.direction k).descent (hF.differentiable one_ne_zero _)
          hρ (h.nonstationary k)
        rw [he, map_zero] at hdesc
        exact (lt_irrefl _ hdesc)
      · linarith only [hd.2]
    · exact Or.inl hd
  apply hRun.tendsto_of_isolated_subseqLimit hρ hp hγ hθ hκ hlim
  obtain ⟨r, hr, hrI⟩ := haI
  exact ⟨r, hr, fun z hz ⟨φ, hφ, hφl⟩ ↦
    hrI z hz (MapClusterPt.of_comp hφ.tendsto_atTop hφl.mapClusterPt)⟩

end FacchineiPang.Chapter09
