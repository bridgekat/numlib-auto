/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter05.Section01
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.StreamlineError

/-!
# Elman, Silvester and Wathen, Chapter 5: Boundary data and approximation of the control targets

This module accompanies Chapter 5 of [elman2014finite]. The biquadratic reference target is
continuous across both coordinate axes.
-/

open EuclideanSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter05

noncomputable section

/-- The biquadratic reference target is continuous across both coordinate axes. -/
theorem continuous_biquadraticTarget : Continuous biquadraticTarget := by
  unfold biquadraticTarget
  fun_prop

/-- The prescribed trace in **Example 5.1.1** is the lower-left
biquadratic function restricted to the square boundary. -/
theorem example_5_1_1_boundaryTrace {B : BoundaryData squareControlDomain}
    (T : B.TraceFamily) :
    (T.traceL 2 ENNReal.ofNat_ne_top example_5_1_1.lift : FlowSpace 2 → ℝ) =ᵐ[B.σ]
      lowerLeftQuadrant.indicator (fun x => x 0 ^ 2 * x 1 ^ 2) := by
  refine (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ example_5_1_1_lift_ae
    continuous_biquadraticTarget.continuousOn).trans ?_
  exact B.ae_mem_frontier.mono fun _ hx => biquadraticTarget_eq_of_mem_closure
    (frontier_subset_closure hx)

/-- The prescribed trace in **Example 5.1.4** is the Gaussian
restricted to the boundary of the L-shaped domain. -/
theorem example_5_1_4_boundaryTrace {B : BoundaryData lShapedControlDomain}
    (T : B.TraceFamily) :
    (T.traceL 2 ENNReal.ofNat_ne_top example_5_1_4.lift : FlowSpace 2 → ℝ) =ᵐ[B.σ]
      gaussianTarget := by
  apply T.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ example_5_1_4_lift_ae
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (Real.continuous_exp.comp ((h0.pow 2).add (h1.pow 2)).neg).continuousOn

end
end ElmanSilvesterWathen.Chapter05

namespace ElmanSilvesterWathen.Chapter05

open Chapter01 SobolevMultiIndex Approximation

noncomputable section

local notation "V" => FlowSpace 2
local notation "Ω" => squareControlDomain
local notation "H" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" D "]" => volume.restrict (D : Set V)

/-- On an axis-aligned rectangle whose interior meets the lower-left
quadrant, the target from Example 5.1.1 cannot be represented by Q1. -/
theorem biquadraticTarget_not_ae_q1 (T : PoissonRectangle)
    (hT : ∃ x ∈ (T.cell : Set V), x 0 < 0 ∧ x 1 < 0) (a b c d : ℝ) :
    ¬ biquadraticTarget =ᵐ[μ[T.cell]] Chapter06.rectangularQ1 a b c d := by
  intro h
  have he : EqOn biquadraticTarget (Chapter06.rectangularQ1 a b c d) (T.cell : Set V) := by
    apply Measure.eqOn_open_of_ae_eq h T.cell.isOpen continuous_biquadraticTarget.continuousOn
    unfold Chapter06.rectangularQ1
    fun_prop
  let S := (T.cell : Set V) ∩ {x : V | x 0 < 0} ∩ {x : V | x 1 < 0}
  have hS : IsOpen S :=
    (T.cell.isOpen.inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      continuous_const)).inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      continuous_const)
  obtain ⟨x, hx, hx₀, hx₁⟩ := hT
  have hmem : x ∈ S := ⟨⟨hx, hx₀⟩, hx₁⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hS x hmem
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  let v := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let line (t : ℝ) : V := x + t • v
  have hvnorm : ‖v‖ = 1 := by
    change ‖PiLp.single (β := fun _ : Fin 2 => ℝ) 2 (0 : Fin 2) (1 : ℝ)‖ = 1
    rw [PiLp.norm_single, norm_one]
  have hline (t : ℝ) (ht : |t| < ε) : line t ∈ S := by
    apply hb
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖x + t • v - x‖ < ε
    simpa only [add_sub_cancel_left, norm_smul, hvnorm, mul_one, Real.norm_eq_abs] using ht
  have hcalc (t : ℝ) (ht : |t| < ε) :
      (x 0 + t) ^ 2 * (x 1) ^ 2 =
        a + b * (x 0 + t) + c * x 1 + d * (x 0 + t) * x 1 := by
    have hq := hline t ht
    have h0 : line t 0 = x 0 + t := by
      simp [line, v, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]
    have h1 : line t 1 = x 1 := by
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp [line, v, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, hne]
    have hn₀ : line t 0 < 0 := hq.1.2
    have hn₁ : line t 1 < 0 := hq.2
    have hq₀ : line t ∈ (T.cell : Set V) := hq.1.1
    have h := he hq₀
    change min (line t 0) 0 ^ 2 * min (line t 1) 0 ^ 2 =
      a + b * line t 0 + c * line t 1 + d * (line t 0 * line t 1) at h
    rw [min_eq_left hn₀.le, min_eq_left hn₁.le, h0, h1] at h
    simpa only [mul_assoc] using h
  have ht : |r| < ε := by rw [abs_of_pos hr]; exact half_lt_self hε
  have ht' : |-r| < ε := by rwa [abs_neg]
  have hn : 0 < r ^ 2 * (x 1) ^ 2 := mul_pos (sq_pos_of_pos hr) (sq_pos_of_ne_zero hx₁.ne)
  nlinarith only [hcalc r ht, hcalc (-r) ht', hcalc 0 (by simpa using hε), hn]

/-- On a mesh aligned with the two coordinate axes, the continuous
target from Example 5.1.1 is an H¹ state with a Q2 polynomial
representative on every physical cell. -/
theorem example_5_1_1_conformingQ2
    {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
    (hfit : ∀ i a, (∀ x ∈ ((M.cells i).cell : Set V), x a ≤ 0) ∨
      ∀ x ∈ ((M.cells i).cell : Set V), 0 ≤ x a) :
    ∀ i, ∃ f ∈ TensorLagrange.space ℝ (Fin 2) 3,
      fn example_5_1_1.lift =ᵐ[μ[(M.cells i).cell]] fun x => f x.ofLp := by
  intro i
  have hrep := ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl) example_5_1_1_lift_ae
  have hmem : ∀ᵐ x ∂μ[(M.cells i).cell], x ∈ ((M.cells i).cell : Set V) :=
    ae_restrict_mem (M.cells i).cell.isOpen.measurableSet
  rcases hfit i 0 with h₀ | h₀
  · rcases hfit i 1 with h₁ | h₁
    · let p : Polynomial ℝ := Polynomial.X ^ 2
      let f (x : Fin 2 → ℝ) := ∏ a : Fin 2, p.eval (x a)
      refine ⟨f, Submodule.subset_span ⟨fun _ => p, fun _ => ?_, rfl⟩, ?_⟩
      · exact (Polynomial.degree_X_pow_le 2).trans_lt (by norm_num)
      · filter_upwards [hrep, hmem] with x hx hxT
        rw [hx]
        simp only [biquadraticTarget, min_eq_left (h₀ x hxT), min_eq_left (h₁ x hxT),
          f, p, Fin.prod_univ_two, Polynomial.eval_pow, Polynomial.eval_X]
    · refine ⟨0, Submodule.zero_mem _, ?_⟩
      filter_upwards [hrep, hmem] with x hx hxT
      rw [hx]
      simp [biquadraticTarget, min_eq_right (h₁ x hxT)]
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    filter_upwards [hrep, hmem] with x hx hxT
    rw [hx]
    simp [biquadraticTarget, min_eq_right (h₀ x hxT)]

/-- **Example 5.1.1** of [elman2014finite]. On an axis-aligned fitted
grid the target is representable by conforming Q2 states and has the
prescribed boundary trace. Every Q1 state has strictly positive
tracking objective if some cell meets the lower-left quadrant. -/
theorem example_5_1_1_target_degree
    {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
    (hfit : ∀ i a, (∀ x ∈ ((M.cells i).cell : Set V), x a ≤ 0) ∨
      ∀ x ∈ ((M.cells i).cell : Set V), 0 ≤ x a)
    {B : BoundaryData Ω} (tr : B.TraceFamily)
    (i₀ : I) (hi : ∃ x ∈ ((M.cells i₀).cell : Set V), x 0 < 0 ∧ x 1 < 0) :
    (∀ i, ∃ f ∈ TensorLagrange.space ℝ (Fin 2) 3,
      fn example_5_1_1.lift =ᵐ[μ[(M.cells i).cell]] fun x => f x.ofLp) ∧
    (tr.traceL 2 ENNReal.ofNat_ne_top example_5_1_1.lift : V → ℝ) =ᵐ[B.σ]
      lowerLeftQuadrant.indicator (fun x => x 0 ^ 2 * x 1 ^ 2) ∧
    ∀ (y : M.q1Space) (u : ControlL2 Ω) (β : ℝ), 0 ≤ β →
      0 < equation_5_1 β example_5_1_1.target y u := by
  refine ⟨example_5_1_1_conformingQ2 M hfit, example_5_1_1_boundaryTrace tr, fun y u β hβ => ?_⟩
  have hne : stateL2 Ω y ≠ example_5_1_1.target := by
    intro he
    change weakDeriv (y : H) 0 = weakDeriv example_5_1_1.lift 0 at he
    have heq : fn (y : H) =ᵐ[μ[(M.cells i₀).cell]] biquadraticTarget :=
      ae_mono (Measure.restrict_mono (M.cell_le i₀) le_rfl)
        ((show fn (y : H) = fn example_5_1_1.lift from congrArg
          (fun q : ControlL2 Ω => (q : V → ℝ)) he) ▸ example_5_1_1_lift_ae)
    obtain ⟨v, hv⟩ := y.property
    change M.q1Interp v = (y : H) at hv
    obtain ⟨a, b, c, d, hcell⟩ :=
      Chapter06.poissonRectangle_interpolate_eq_rectangularQ1 (M.cells i₀) v
    have hrep := M.fn_q1Interp_on_cell v i₀
    rw [hv, hcell] at hrep
    exact biquadraticTarget_not_ae_q1 (M.cells i₀) hi a b c d (heq.symm.trans hrep)
  have hp : 0 < ‖stateL2 Ω y - example_5_1_1.target‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  unfold equation_5_1
  exact add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_pos hp) (by norm_num))
    (mul_nonneg (div_nonneg hβ (by norm_num)) (sq_nonneg _))

end
end ElmanSilvesterWathen.Chapter05
