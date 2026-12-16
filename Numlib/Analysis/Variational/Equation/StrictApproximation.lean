/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Numlib.Analysis.InnerProductSpace.Projection.Convex
import Numlib.Analysis.Variational.Equation.StrongStability

/-!
# Stability under strictly first-order approximation
-/

open Filter Metric Set Topology
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {D : Set E} {f g : E → F} {a : E}

/-- Strong stability survives a perturbation with zero strict derivative
and the same root. Projecting the approximation error onto a small ball
before applying strong stability gives solvability for all small shifts. -/
theorem IsEquationStronglyStableZero.of_hasStrictFDerivAt_sub_zero
    (hf : IsEquationStronglyStableZero D f a)
    (hfC : ContinuousOn f D) (hgC : ContinuousOn g D) (ha : g a = 0)
    (h₀ : HasStrictFDerivAt (fun x => g x - f x) (0 : E →L[ℝ] F) a) :
    IsEquationStronglyStableZero D g a := by
  obtain ⟨U, hU⟩ := hf.1.2
  obtain ⟨ε, hε, c, hc, hex, hb⟩ := hf.2 U hU
  have hfa : f a = 0 := hf.1.1
  let e (x : E) := g x - f x
  have hea : e a = 0 := by simp [e, ha, hfa]
  have heD : ContinuousOn e D := hgC.sub hfC
  let L : ℝ≥0 := ⟨(4 * c)⁻¹, by positivity⟩
  have hLc : c * (L : ℝ) = 1 / 4 := by
    change c * (4 * c)⁻¹ = 1 / 4
    field_simp
  obtain ⟨W, hW, hLip⟩ := h₀.exists_lipschitzOnWith_of_nnNorm_lt L (by
    change ‖(0 : E →L[ℝ] F)‖₊ < L
    simp only [nnNorm_zero]
    exact (show (0 : ℝ) < (4 * c)⁻¹ from inv_pos.mpr (by positivity)))
  have hUD := subset_closure.trans hU.closure_subset
  have hD := mem_of_superset (hU.isOpen.mem_nhds hU.mem) hUD
  have hFnear : ∀ᶠ x in 𝓝 a, ‖f x‖ < ε :=
    ((hfC a (mem_of_mem_nhds hD)).continuousAt hD).norm.eventually_lt continuousAt_const
      (by simpa only [hfa, norm_zero] using hε)
  have hUnear : ∀ᶠ x in 𝓝 a, x ∈ U := hU.isOpen.mem_nhds hU.mem
  have hWnear : ∀ᶠ x in 𝓝 a, x ∈ W := hW
  obtain ⟨R, hR, hBall⟩ := Metric.eventually_nhds_iff_ball.mp
    (hUnear.and (hWnear.and hFnear))
  let r := min (R / 2) (c * ε)
  have hr : 0 < r := lt_min (half_pos hR) (mul_pos hc hε)
  have hrR : r < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  let C := closedBall a r
  let V := ball a r
  have hCR : C ⊆ ball a R := closedBall_subset_ball hrR
  have hCD : C ⊆ D := fun x hx => hUD (hBall x (hCR hx)).1
  have hWlip (x y : E) (hx : x ∈ C) (hy : y ∈ C) :
      ‖e x - e y‖ ≤ (L : ℝ) * ‖x - y‖ :=
    hLip.norm_sub_le (hBall x (hCR hx)).2.1 (hBall y (hCR hy)).2.1
  have hbase (x y : E) (hx : x ∈ C) (hy : y ∈ C) :
      ‖x - y‖ ≤ c * ‖f x - f y‖ := by
    have hshift (z : E) (hz : z ∈ C) :
        EquationPerturbationWithin D f (closure U) ε (fun w => f w - f z) :=
      ⟨hfC.sub continuousOn_const, fun w _ => by
        simpa only [sub_sub_cancel_left, norm_neg] using (hBall z (hCR hz)).2.2⟩
    exact hb _ (hshift x hx) _ (hshift y hy)
      x (hBall x (hCR hx)).1 y (hBall y (hCR hy)).1 (sub_self _) (sub_self _)
  have hpair : ∀ x ∈ V, ∀ y ∈ V, ‖x - y‖ ≤ (2 * c) * ‖g x - g y‖ := by
    intro x hx y hy
    have he : f x - f y = (g x - g y) - (e x - e y) := by dsimp only [e]; abel
    have hnorm := (hbase x y (ball_subset_closedBall hx) (ball_subset_closedBall hy)).trans
      (mul_le_mul_of_nonneg_left ((congrArg norm he).le.trans (norm_sub_le _ _)) hc.le)
    have h := hWlip x y (ball_subset_closedBall hx) (ball_subset_closedBall hy)
    have hnorm' := hnorm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) hc.le)
    rw [mul_add, ← mul_assoc c (L : ℝ), hLc] at hnorm'
    linarith only [hnorm', mul_nonneg hc.le (norm_nonneg (g x - g y))]
  let _ := FiniteDimensional.completeSpace ℝ E
  let P := bestApprox C
  have hCne : C.Nonempty := ⟨a, mem_closedBall_self hr.le⟩
  have hCcv : Convex ℝ C := convex_closedBall _ _
  have hPm (x : E) : P x ∈ C := bestApprox_mem hCne isClosed_closedBall hCcv x
  have hPc : Continuous P := (lipschitzWith_bestApprox hCne isClosed_closedBall hCcv).continuous
  have hPa (x : E) : ‖e (P x)‖ ≤ (L : ℝ) * r := by
    have h := hWlip (P x) a (hPm x) (mem_closedBall_self hr.le)
    rw [hea, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by
      simpa only [C, mem_closedBall, dist_eq_norm] using hPm x) L.2)
  have hεr : (L : ℝ) * r ≤ ε / 4 := by
    calc
      _ ≤ (L : ℝ) * (c * ε) := mul_le_mul_of_nonneg_left (min_le_right _ _) L.2
      _ = _ := by rw [← mul_assoc, mul_comm (L : ℝ) c, hLc]; ring
  let ρ := min (ε / 2) (r / (4 * c))
  have hρ : 0 < ρ := lt_min (half_pos hε) (div_pos hr (by positivity))
  have hImg : g '' V ∈ 𝓝 (0 : F) := by
    refine mem_of_superset (ball_mem_nhds (0 : F) hρ) ?_
    intro q hq
    have hqn := mem_ball_zero_iff.mp hq
    let G (x : E) := f x + e (P x) - q
    have hpert : EquationPerturbationWithin D f (closure U) ε G := by
      refine ⟨(hfC.add (heD.comp hPc.continuousOn (fun x _ => hCD (hPm x)))).sub
        continuousOn_const, fun x _ => ?_⟩
      have hh : G x - f x = e (P x) - q := by dsimp only [G]; abel
      rw [hh]
      have hq' := hqn.trans_le (min_le_left (ε / 2) (r / (4 * c)))
      have hn := (norm_sub_le (e (P x)) q).trans (add_le_add (hPa x) hq'.le)
      exact hn.trans_lt (by linarith only [hε, hεr])
    obtain ⟨x, hx, hzero⟩ := hex G hpert
    have hff : EquationPerturbationWithin D f (closure U) ε f :=
      ⟨hfC, fun _ _ => by simpa only [sub_self, norm_zero] using hε⟩
    have hdist := hb G hpert f hff x hx a hU.mem hzero hfa
    have hfx : f x = q - e (P x) := by
      have hh : f x + e (P x) = q := sub_eq_zero.mp hzero
      exact eq_sub_of_add_eq hh
    rw [hfa, sub_zero, hfx] at hdist
    have hnorm : ‖x - a‖ ≤ c * (‖q‖ + (L : ℝ) * r) := hdist.trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add le_rfl (hPa x))) hc.le)
    have hs : c * ‖q‖ ≤ r / 4 := by
      have hh := hqn.le.trans (min_le_right _ _ : ρ ≤ r / (4 * c))
      rw [le_div_iff₀ (by positivity : 0 < 4 * c)] at hh
      linarith only [show ‖q‖ * (4 * c) = 4 * (c * ‖q‖) by ring, hh]
    rw [mul_add, ← mul_assoc c (L : ℝ), hLc] at hnorm
    have hxV : x ∈ V := by
      change x ∈ ball a r
      rw [mem_ball, dist_eq_norm]
      linarith only [hnorm, hs, hr]
    refine ⟨x, hxV, ?_⟩
    have heq : P x = x := bestApprox_eq_self_of_mem hCcv (ball_subset_closedBall hxV)
    rw [heq] at hfx
    dsimp only [e] at hfx
    calc
      g x = f x + (g x - f x) := by abel
      _ = q := eq_sub_iff_add_eq.mp hfx
  have hreg := IsEquationStronglyRegularZero.of_local_inverse (c := 2 * c) hgC ha
    (ball_subset_closedBall.trans hCD) isOpen_ball (mem_ball_self hr) hImg (by positivity) hpair
  exact hreg.isEquationStronglyStableZero hgC


omit [NormedSpace ℝ F] in
/-- A single isolating neighborhood with the strong stability estimates
gives strong stability on all isolating neighborhoods. -/
theorem IsEquationStronglyStableZero.of_rootNeighborhood {U : Set E}
    (hU : IsEquationRootNeighborhood D f a U) (hfC : ContinuousOn f D) (ha : f a = 0)
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hex : ∀ G, EquationPerturbationWithin D f (closure U) ε G → ∃ x ∈ U, G x = 0)
    (hpair : ∀ G, EquationPerturbationWithin D f (closure U) ε G →
      ∀ H, EquationPerturbationWithin D f (closure U) ε H →
        ∀ x ∈ U, ∀ y ∈ U, G x = 0 → H y = 0 → ‖x - y‖ ≤ c * ‖f x - f y‖) :
    IsEquationStronglyStableZero D f a := by
  let V := U ∩ f ⁻¹' ball (0 : F) ε
  have hC : ContinuousOn f U := hfC.mono (subset_closure.trans hU.closure_subset)
  have hV : IsOpen V := hC.isOpen_inter_preimage hU.isOpen isOpen_ball
  have haV : a ∈ V := ⟨hU.mem, by simp only [mem_preimage, ha, mem_ball_self hε]⟩
  have hshift (q : F) (hq : ‖q‖ < ε) :
      EquationPerturbationWithin D f (closure U) ε (fun x => f x - q) :=
    ⟨hfC.sub continuousOn_const, fun x _ => by rwa [sub_sub_cancel_left, norm_neg]⟩
  have hImg : f '' V ∈ 𝓝 (0 : F) := by
    refine mem_of_superset (ball_mem_nhds 0 hε) (fun q hq => ?_)
    obtain ⟨x, hx, hxq⟩ := hex _ (hshift q (mem_ball_zero_iff.mp hq))
    have h := sub_eq_zero.mp hxq
    exact ⟨x, ⟨hx, show f x ∈ ball 0 ε by rwa [h]⟩, h⟩
  refine (IsEquationStronglyRegularZero.of_local_inverse hfC ha
    (inter_subset_left.trans (subset_closure.trans hU.closure_subset)) hV haV hImg hc
    ?_).isEquationStronglyStableZero hfC
  intro x hx y hy
  exact hpair _ (hshift (f x) (mem_ball_zero_iff.mp hx.2))
    _ (hshift (f y) (mem_ball_zero_iff.mp hy.2)) x hx.1 y hy.1 (sub_self _) (sub_self _)

omit [FiniteDimensional ℝ E] in
/-- Local surjectivity at the center of a positively homogeneous map
extends to global surjectivity by scaling the right-hand side. -/
theorem IsEquationRegularZero.surjective_of_nonneg_homogeneous_about
    (h : IsEquationRegularZero D f a)
    (hhom : ∀ t : ℝ, 0 ≤ t → ∀ v : E, f (a + t • v) = t • f (a + v)) :
    Function.Surjective f := by
  obtain ⟨U, hU⟩ := h.1.2
  obtain ⟨ε, hε, _, _, hex, _⟩ := h.2 U hU
  intro q
  let t := ε / (2 * (‖q‖ + 1))
  have ht : 0 < t := div_pos hε (by positivity)
  have hsmall : ‖t • q‖ < ε := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    calc
      _ ≤ t * (‖q‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.le
      _ = ε / 2 := by dsimp only [t]; field_simp
      _ < ε := half_lt_self hε
  obtain ⟨x, _, hx⟩ := hex _ hsmall
  refine ⟨a + t⁻¹ • (x - a), ?_⟩
  rw [hhom _ (inv_nonneg.mpr ht.le), add_sub_cancel, hx, inv_smul_smul₀ ht.ne']
