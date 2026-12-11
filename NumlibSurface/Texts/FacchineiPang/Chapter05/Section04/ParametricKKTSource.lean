/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.ParametricKKTBranch
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.ParametricKKTDerivative
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.StrictParametricKKTBranch

/-!
# The implicit KKT branch and its directional derivatives
-/

open Constrained Filter InnerProductSpace Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "M" => EuclideanSpace ℝ ι

/-- **Theorem 5.4.15** of [facchinei2003finite]. Under LICQ and SCOC, the local
VI solution and its multipliers form a unique piecewise C¹ branch. Its
directional derivative solves the linearized KKT system uniquely. Strict
complementarity makes this same branch C¹ near the reference parameter. -/
theorem theorem_5_4_15
    {F : E × P → E} {g : ι → E × P → ℝ} {x : E} {p₀ : P}
    (hF : ContDiffAt ℝ 1 F (x, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0
      {y | ∀ i, g i (y, p₀) ≤ 0} x)
    (hind : LinearIndependent ℝ (fun i : {i // g i (x, p₀) = 0} =>
      partialGradient (g i) (x, p₀)))
    (hscoc : HasStrongCoherentOrientation {i | g i (x, p₀) = 0}
      (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀))
      (parametricLagrangianPrimalJacobian F g (x, p₀))) :
    ∃! ell : M, IsShiftedParametricKKT F g (0, p₀) (x, ell) ∧
      ∃ (z : P → E × M) (N : Set E) (W : Set P) (k : ℕ) (B : Fin k → P → E × M),
        IsOpen N ∧ x ∈ N ∧ IsOpen W ∧ p₀ ∈ W ∧ z p₀ = (x, ell) ∧
        IsPiecewiseC1WithOn z B W ∧
        (∀ p ∈ W, (z p).1 ∈ N ∧
          ∀ s : E × M, s.1 ∈ N → (IsShiftedParametricKKT F g (0, p) s ↔ s = z p)) ∧
        HasBouligandDerivativeAt z (bouligandDerivative z p₀) p₀ ∧
        (∀ (dp : P) (d : E × M),
          IsParametricDirectionalKKT F g (x, p₀) ell dp d ↔ d = bouligandDerivative z p₀ dp) ∧
        ((∀ i, 0 < ell i - g i (x, p₀)) → ContDiffAt ℝ 1 z p₀) := by
  let g₀ i (y : E) := g i (y, p₀)
  let h₀ (i : Fin 0) (_ : E) : ℝ := i.elim0
  have hlicq : IsLICQPoint h₀ g₀ x := by
    refine ⟨?_, ?_⟩
    · rw [mem_feasible]
      exact ⟨fun i => i.elim0, hx.1⟩
    · let f : Fin 0 ⊕ activeSet g₀ x → {i // g i (x, p₀) = 0} :=
        Sum.elim Fin.elim0 (fun i => i)
      have hf : Function.Injective f := by
        intro i j h
        rcases i with i | i
        · exact i.elim0
        rcases j with j | j
        · exact j.elim0
        exact congrArg Sum.inr h
      convert hind.comp f hf using 1
      funext i
      rcases i with i | i
      · exact i.elim0
      · rfl
  have hM : ∃ d : E, ∀ i, g i (x, p₀) = 0 → ⟪partialGradient (g i) (x, p₀), d⟫ < 0 := by
    obtain ⟨_, _, d, _, hd⟩ := isMFCQPoint_iff_direction.mp hlicq.isMFCQPoint
    exact ⟨d, fun i hi => by simpa only [partialGradient, inner_gradient_left] using hd i hi⟩
  obtain ⟨_, _, hclose⟩ := eventually_parametric_viInequalityMultipliers_close hx
    (fun i => (hg i).of_le (by decide)) hF.continuousAt hM
  obtain ⟨ell, hell⟩ := (hclose.self_of_nhds hx).1
  have hK : IsShiftedParametricKKT F g (0, p₀) (x, ell) := by
    refine ⟨hell.2.2, fun i => ⟨hell.1 i, hx.1 i, ?_⟩⟩
    by_cases hi : g i (x, p₀) = 0
    · rw [hi, mul_zero]
    · rw [hell.2.1 i hi, zero_mul]
  obtain ⟨z, N, W, k, B, hN, hxN, hW, hpW, hz, hPC, hpair⟩ :=
    theorem_5_4_15_a hF hg hK hind hscoc
  have hzK (p : P) (hp : p ∈ W) : IsShiftedParametricKKT F g (0, p) (z p) :=
    ((hpair p hp).2 (z p) (hpair p hp).1).mpr rfl
  obtain ⟨hD, hDK⟩ := theorem_5_4_15_b hF hg hK hind hscoc hW hpW hz hPC hzK
  have hW₀ : ∀ᶠ p in 𝓝 p₀, p ∈ W := hW.mem_nhds hpW
  have hcont := (hPC.1.1 p₀ hpW).continuousAt (hW.mem_nhds hpW)
  have hc (hstrict : ∀ i, 0 < ell i - g i (x, p₀)) : ContDiffAt ℝ 1 z p₀ :=
    theorem_5_4_15_c hF hg hK hind hscoc hstrict hz hcont (hW₀.mono hzK)
  refine ⟨ell, ⟨hK, z, N, W, k, B, hN, hxN, hW, hpW, hz, hPC, hpair, hD, hDK, hc⟩, ?_⟩
  intro μ hμ
  have he := ((hpair p₀ hpW).2 (x, μ) hxN).mp hμ.1
  rw [hz] at he
  exact congrArg Prod.snd he

end FacchineiPang.Chapter05
