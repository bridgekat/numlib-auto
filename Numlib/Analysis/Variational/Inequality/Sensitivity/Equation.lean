/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Equation.StrongStability
import Numlib.Analysis.Variational.Inequality.Sensitivity.NormalStability

/-!
# Strong stability of whole-space variational inequalities
-/

open Filter Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : E → E} {a : E}

/-- For a continuous field on the whole space, the local-ball VI and
the all-neighborhood root formulations of strong stability coincide. -/
theorem isVIStronglyStableSolution_univ_iff_isEquationStronglyStableZero (hF : Continuous F) :
    IsVIStronglyStableSolution univ F a ↔ IsEquationStronglyStableZero univ F a := by
  constructor
  · intro h
    obtain ⟨ha, c, hc, R, hR, ε, hε, hex, hpair⟩ := h.isVIStronglyRegularSolution hF
    rw [isVariationalInequalitySolution_zero_zero_univ_iff] at ha
    let V := ball a R ∩ F ⁻¹' (ball 0 ε)
    have hV : IsOpen V := isOpen_ball.inter (isOpen_ball.preimage hF)
    have haV : a ∈ V := ⟨mem_ball_self hR, by simp [ha, hε]⟩
    have hImage : F '' V ∈ 𝓝 (0 : E) := by
      refine mem_of_superset (ball_mem_nhds _ hε) ?_
      intro q hq
      obtain ⟨x, hx, hzero⟩ := hex (-q)
        (by simpa only [norm_neg] using mem_ball_zero_iff.mp hq)
      have hxq : F x = q := by
        simpa only [isVariationalInequalitySolution_zero_zero_univ_iff,
          neg_add_eq_sub, sub_eq_zero] using hzero
      have hx' : F x ∈ ball 0 ε := hxq.symm ▸ hq
      exact ⟨x, ⟨hx, hx'⟩, hxq⟩
    have hdist (x : E) (hx : x ∈ V) (y : E) (hy : y ∈ V) :
        ‖x - y‖ ≤ c * ‖F x - F y‖ := by
      have hshift (z : E) : IsVariationalInequalitySolution (fun w ↦ -F z + F w) 0 0 univ z :=
        isVariationalInequalitySolution_zero_zero_univ_iff.mpr (neg_add_cancel _)
      have h := hpair (-F x) (by simpa only [norm_neg] using mem_ball_zero_iff.mp hx.2)
        (-F y) (by simpa only [norm_neg] using mem_ball_zero_iff.mp hy.2)
        x hx.1 y hy.1 (hshift x) (hshift y)
      simpa only [neg_sub_neg, norm_sub_rev] using h
    exact (IsEquationStronglyRegularZero.of_local_inverse hF.continuousOn ha (subset_univ V)
      hV haV hImage hc hdist).isEquationStronglyStableZero hF.continuousOn
  · intro h
    obtain ⟨U, hU⟩ := h.1.2
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU.isOpen a hU.mem
    have hB := hU.mono hball isOpen_ball (mem_ball_self hr)
    obtain ⟨ε, hε, c, hc, hex, hpair⟩ := h.2 (ball a r) hB
    have hClose (G : E → E) (hG : VIFieldPerturbationWithin univ F a r ε G) :
        EquationPerturbationWithin univ F (closure (ball a r)) ε G :=
      ⟨hG.1.continuousOn, fun x hx ↦ hG.2 x ⟨mem_univ _, closure_ball_subset_closedBall hx⟩⟩
    refine ⟨isVariationalInequalitySolution_zero_zero_univ_iff.mpr h.1.1,
      c, hc, r, hr, ε, hε, ?_, ?_⟩
    · intro G hG
      obtain ⟨x, hx, hz⟩ := hex G (hClose G hG)
      exact ⟨x, hx, isVariationalInequalitySolution_zero_zero_univ_iff.mpr hz⟩
    · intro G hG H hH x hx y hy hxsol hysol
      have hxz := isVariationalInequalitySolution_zero_zero_univ_iff.mp hxsol
      have hyz := isVariationalInequalitySolution_zero_zero_univ_iff.mp hysol
      simpa only [hxz, hyz, zero_sub, neg_sub_neg, norm_sub_rev] using
        hpair G (hClose G hG) H (hClose H hH) x hx y hy hxz hyz
