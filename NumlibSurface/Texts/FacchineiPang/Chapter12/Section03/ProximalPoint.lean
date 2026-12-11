/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.ProximalIteration
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section03.MaximalMonotonicity

/-!
# Inexact relaxed proximal point method
-/

open Bornology ConvexAnalysis Filter Set FacchineiPang.Chapter01
open scoped Topology

namespace FacchineiPang.Chapter12

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 12.3.7** of [facchinei2003finite]. The relaxed inexact
proximal iteration converges to a zero of a maximal monotone relation
under summable errors and uniform step and relaxation safeguards. -/
theorem theorem_12_3_7 {T : SetRel E E} (hT : definition_12_3_2 T)
    {x w : ℕ → E} {c ρ ε : ℕ → ℝ} {cm rm rM : ℝ}
    (hcm : 0 < cm) (hrm : 0 < rm) (hrM : rM < 2)
    (hc : ∀ k, cm ≤ c k) (hρ : ∀ k, ρ k ∈ Icc rm rM)
    (hε : Summable ε) (hεν : ∀ k, 0 ≤ ε k)
    (hstep : ∀ k, x (k + 1) = (1 - ρ k) • x k + ρ k • w k)
    (herr : ∀ k, ‖w k - hT.resolvent (hcm.trans_le (hc k)) (x k)‖ ≤ ε k)
    (hne : ∃ a : E, (a, 0) ∈ T) :
    ∃ a, (a, 0) ∈ T ∧ Tendsto x atTop (𝓝 a) := by
  let y (k : ℕ) := hT.resolvent (hcm.trans_le (hc k)) (x k)
  have hy (k : ℕ) : (x k, y k) ∈ resolventRel T (c k) :=
    (hT.mem_resolventRel_iff (hcm.trans_le (hc k)) (x k) (y k)).mpr rfl
  have h : IsInexactProximalIteration T c ρ ε x y w := fun k ↦ ⟨hy k, herr k, hstep k⟩
  exact h.tendsto_mem_zero hT hcm hrm hrM hc hρ hε hεν hne

/-- **Algorithm 12.3.8** of [facchinei2003finite]. The inexact resolvent
evaluation uses a positive step and the update uses relaxation in $(0,2)$.
A terminated trajectory is continued by a constant solution. -/
def algorithm_12_3_8 (K : Set E) (F : E → E) (c ρ ε : ℕ → ℝ)
    (x y w : ℕ → E) : Prop :=
  IsInexactProximalIteration (normalFieldRel K F) c ρ ε x y w ∧
    (∀ k, 0 < c k ∧ 0 ≤ ε k ∧ ρ k ∈ Ioo (0 : ℝ) 2) ∧
    ∀ k, x k ∈ solutionSet K F → x (k + 1) = x k

/-- **Theorem 12.3.9** of [facchinei2003finite]. A proximal trajectory
converges to a VI solution if one exists. Its range is unbounded if there
are no solutions. -/
theorem theorem_12_3_9 {K : Set E} {F : E → E}
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hm : IsMonotoneOperatorOn F K)
    {x y w : ℕ → E} {c ρ ε : ℕ → ℝ} {cm rm rM : ℝ}
    (hcm : 0 < cm) (hrm : 0 < rm) (hrM : rM < 2)
    (hc : ∀ k, cm ≤ c k) (hρ : ∀ k, ρ k ∈ Icc rm rM)
    (hε : Summable ε) (h : algorithm_12_3_8 K F c ρ ε x y w) :
    ((solutionSet K F).Nonempty → ∃ a ∈ solutionSet K F, Tendsto x atTop (𝓝 a)) ∧
    (solutionSet K F = ∅ → ¬ IsBounded (range x)) := by
  have hen (k : ℕ) : 0 ≤ ε k := (h.2.1 k).2.1
  refine ⟨fun hne ↦ h.1.tendsto_solution hcl hK hF hm hcm hrm hrM hc hρ hε hen hne,
    fun hem hb ↦ ?_⟩
  obtain ⟨a, ha⟩ :=
    h.1.exists_solution_of_isBounded_range hcl hK hF hm hcm hrm hrM hc hρ hε hen hb
  change a ∈ solutionSet K F at ha
  rw [hem] at ha
  exact ha

end FacchineiPang.Chapter12
