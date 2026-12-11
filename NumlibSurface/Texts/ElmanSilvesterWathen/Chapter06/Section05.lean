/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section03
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section04
import Numlib.LinearAlgebra.Matrix.Special.TridiagonalToeplitz
import Numlib.FiniteElement.AdvectionDiffusion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Elman, Silvester and Wathen, Section 6.5: Matrix properties

Section 6.5 of [elman2014finite]. Offsets in a molecule increase in each coordinate. The north row
therefore has second offset index 2.

## Deviations from the source

* The load in (6.67) carries the factor $\epsilon$ on the Neumann term, as in (6.15). The stabilized
  load also includes the cell source term from (6.41).
* In the quotient after (6.70) the flux contribution carries the factor $1/2$.
* In (6.73)–(6.75) the lower block has eigenvalues $\theta_i$ and the upper block has eigenvalues
  $\sigma_i$.
* In Lemma 6.15 a high mode at small Péclet number can have two negative roots. The larger root can
  be negative. The alternating component is governed by the dominant negative root. Theorem 6.16
  uses top data in the first sine mode to give the existence assertion.
* The endpoint limits after (6.87) are for $\delta_i^c/h$ as $k$ grows at fixed $P_h$. The stated
  high-Péclet limit of $1/2$ also uses this normalization. On the unit square $h=1/k$, with
  $\epsilon=h/(2P_h)$ along a refinement sequence at fixed $P_h$.

## Not formalized

* The passage from a conforming global nodal Sobolev basis to the local patch matrices remains open.
  The square interval moments, separated product integrals and common-cell sums, and the affine
  triangle source moments are proved here.
* The boundary flux formula behind (6.70) and the scaled operator norm conclusion of Problem 6.11
  remain open.
* The all-grid constant-top superposition in the proof of Theorem 6.16 remains open. The $3\times3$
  example proves a strict subcritical sign alternation for those data. Theorem 6.18 concerns
  negative characteristic roots.
-/

open Matrix MeasureTheory
open scoped Interval BigOperators ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter06

section SquareCell

/-- The two affine nodal functions on the reference interval. -/
def q1ReferenceHat (a : Fin 2) (t : ℝ) : ℝ := if a = 0 then 1 - t else t

/-- Reference derivatives of the affine nodal functions. -/
def q1ReferenceSlope (a : Fin 2) : ℝ := if a = 0 then -1 else 1

/-- The reference Q1 hat function has the stated piecewise derivative. -/
theorem q1ReferenceHat_hasDerivAt (a : Fin 2) (t : ℝ) :
    HasDerivAt (q1ReferenceHat a) (q1ReferenceSlope a) t := by
  fin_cases a
  · change HasDerivAt (fun x : ℝ => 1 - x) (-1) t
    convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
    · rfl
    · norm_num
  · change HasDerivAt id 1 t
    exact hasDerivAt_id t

private theorem integral_quadratic_unit (a b c : ℝ) :
    (∫ t in (0 : ℝ)..1, a + b * t + c * t ^ 2) = a + b / 2 + c / 3 := by
  have ha : Continuous (fun t : ℝ => a + b * t) := by fun_prop
  have hb : Continuous (fun t : ℝ => b * t) := by fun_prop
  have hc : Continuous (fun t : ℝ => c * t ^ 2) := by fun_prop
  rw [intervalIntegral.integral_add (ha.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (hb.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_id, integral_pow]
  norm_num
  ring

/-- The reference mass moments of the affine nodal functions. -/
theorem q1Reference_mass (i j : Fin 2) :
    (∫ t in (0 : ℝ)..1, q1ReferenceHat i t * q1ReferenceHat j t) =
      if i = j then 1 / 3 else 1 / 6 := by
  fin_cases i <;> fin_cases j <;> simp only [q1ReferenceHat, Fin.isValue] <;>
    norm_num <;>
    first
    | rw [show (fun t : ℝ => (1-t)*(1-t)) = (fun t => 1 + (-2)*t + 1*t^2) by funext t; ring]
      rw [integral_quadratic_unit]
      norm_num
    | rw [show (fun t : ℝ => (1-t)*t) = (fun t => 0 + 1*t + (-1)*t^2) by funext t; ring]
      rw [integral_quadratic_unit]
      norm_num
    | rw [show (fun t : ℝ => t*(1-t)) = (fun t => 0 + 1*t + (-1)*t^2) by funext t; ring]
      rw [integral_quadratic_unit]
      norm_num
    | rw [show (fun t : ℝ => t*t) = (fun t => 0 + 0*t + 1*t^2) by funext t; ring]
      rw [integral_quadratic_unit]
      norm_num

/-- A reference test hat integrates to one half. -/
theorem q1Reference_hat_integral (i : Fin 2) :
    (∫ t in (0 : ℝ)..1, q1ReferenceHat i t) = 1 / 2 := by
  fin_cases i <;> simp only [q1ReferenceHat, Fin.isValue] <;> norm_num
  · rw [show (fun t : ℝ => 1-t) = (fun t => 1 + (-1)*t + 0*t^2) by funext t; ring]
    rw [integral_quadratic_unit]
    norm_num

/-- One-dimensional cell matrices. The derivative in the convection matrix
acts on the trial column. -/
noncomputable def q1IntervalMass (h : ℝ) (i j : Fin 2) : ℝ :=
  h * ∫ t in (0 : ℝ)..1, q1ReferenceHat i t * q1ReferenceHat j t

/-- The interval Q1 stiffness matrix is the matrix with the specified local entries. -/
noncomputable def q1IntervalStiffness (h : ℝ) (i j : Fin 2) : ℝ :=
  (∫ _ in (0 : ℝ)..1, q1ReferenceSlope i * q1ReferenceSlope j) / h

/-- The interval Q1 convection matrix is the matrix with the specified local entries. -/
noncomputable def q1IntervalConvection (i j : Fin 2) : ℝ :=
  ∫ t in (0 : ℝ)..1, q1ReferenceHat i t * q1ReferenceSlope j

/-- The interval Q1 mass matrix acts on a vector by the stated two component formulas. -/
theorem q1IntervalMass_apply (h : ℝ) (i j : Fin 2) :
    q1IntervalMass h i j = h * (if i = j then 1 / 3 else 1 / 6) := by
  rw [q1IntervalMass, q1Reference_mass]

/-- The interval Q1 stiffness matrix acts on a vector by the stated two component formulas. -/
theorem q1IntervalStiffness_apply (h : ℝ) (i j : Fin 2) :
    q1IntervalStiffness h i j = q1ReferenceSlope i * q1ReferenceSlope j / h := by
  simp [q1IntervalStiffness]

/-- The interval Q1 convection matrix acts on a vector by the stated two component formulas. -/
theorem q1IntervalConvection_apply (i j : Fin 2) :
    q1IntervalConvection i j = q1ReferenceSlope j / 2 := by
  simp only [q1IntervalConvection, intervalIntegral.integral_mul_const,
    q1Reference_hat_integral]
  ring

/-- The entries at offsets $-1,0,1$ assemble the two intervals sharing the
central node. At offset zero both cell diagonal contributions are included. -/
def intervalInteriorRow (B : Fin 2 → Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![B 1 0, B 0 0 + B 1 1, B 0 1]

/-- The interior row of the interval Q1 mass matrix has the stated neighboring coefficients. -/
theorem intervalInteriorRow_mass (h : ℝ) :
    intervalInteriorRow (q1IntervalMass h) = ![h / 6, 2 * h / 3, h / 6] := by
  funext j
  fin_cases j <;> norm_num [intervalInteriorRow, q1IntervalMass_apply] <;> ring

/-- The interior row of the interval Q1 stiffness matrix has the stated neighboring coefficients. -/
theorem intervalInteriorRow_stiffness (h : ℝ) :
    intervalInteriorRow (q1IntervalStiffness h) = ![-1 / h, 2 / h, -1 / h] := by
  funext j
  fin_cases j <;> norm_num [intervalInteriorRow, q1IntervalStiffness_apply, q1ReferenceSlope]
  ring

/-- The interior row of the interval Q1 convection matrix has the stated neighboring coefficients.
-/
theorem intervalInteriorRow_convection :
    intervalInteriorRow q1IntervalConvection = ![-1 / 2, 0, 1 / 2] := by
  funext j
  fin_cases j <;> norm_num [intervalInteriorRow, q1IntervalConvection_apply, q1ReferenceSlope]

/-- The Q₁ molecule assembled from the tensor products of the interval rows.
It uses translated axis-aligned squares of side $h$, constant wind
$(w_x,w_y)$, and one constant streamline weight $\delta$. The two mixed
streamline terms use $C^T=-C$ in the assembled interval row. -/
noncomputable def convectionDiffusionMolecule (h ε wx wy δ : ℝ) (x y : Fin 3) : ℝ :=
  let m := intervalInteriorRow (q1IntervalMass h)
  let k := intervalInteriorRow (q1IntervalStiffness h)
  let c := intervalInteriorRow q1IntervalConvection
  ε * (k x * m y + m x * k y) + wx * c x * m y + wy * m x * c y +
    δ * (wx^2 * k x * m y + wy^2 * m x * k y - 2 * wx * wy * c x * c y)

/-- Figure 6.16 in increasing-coordinate order. The three terms give diffusion,
convection and streamline diffusion, including the mixed wind contribution. -/
theorem diffusionConvectionTensorStencil {h : ℝ} (hh : h ≠ 0) (ε wx wy δ : ℝ)
    (x y : Fin 3) :
    convectionDiffusionMolecule h ε wx wy δ x y =
      (ε / 3) * (!![-1, -1, -1; -1, 8, -1; -1, -1, -1] : Matrix (Fin 3) (Fin 3) ℝ) y x +
      (h / 12) * (!![-wx-wy, -4*wy, wx-wy; -4*wx, 0, 4*wx;
        -wx+wy, 4*wy, wx+wy] : Matrix (Fin 3) (Fin 3) ℝ) y x +
      δ * (
        (wx^2 / 6) * (!![-1, 2, -1; -4, 8, -4; -1, 2, -1] : Matrix (Fin 3) (Fin 3) ℝ) y x +
        (wy^2 / 6) * (!![-1, -4, -1; 2, 8, 2; -1, -4, -1] : Matrix (Fin 3) (Fin 3) ℝ) y x +
        (wx*wy / 2) * (!![-1, 0, 1; 0, 0, 0; 1, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ) y x) := by
  simp only [convectionDiffusionMolecule, intervalInteriorRow_mass,
    intervalInteriorRow_stiffness, intervalInteriorRow_convection]
  fin_cases x <;> fin_cases y <;> simp <;> field_simp <;> ring

end SquareCell

section VerticalModes

/-- The lower, diagonal, and upper coefficients of (6.76). -/
structure VerticalMode where
  lower : ℝ
  diagonal : ℝ
  upper : ℝ

/-- The characteristic polynomial in (6.77). -/
def VerticalMode.characteristic (a : VerticalMode) (r : ℝ) : ℝ :=
  a.upper * r^2 + a.diagonal * r + a.lower

/-- The vertical mode discriminant is the quadratic discriminant associated with its recurrence. -/
def VerticalMode.discriminant (a : VerticalMode) : ℝ :=
  a.diagonal^2 - 4 * a.upper * a.lower

/-- The roots of (6.77) in the order printed in the book. The root theorem
requires a nonzero upper coefficient and a nonnegative discriminant. -/
noncomputable def verticalModeRoots (a : VerticalMode) : ℝ × ℝ :=
  ((-a.diagonal + Real.sqrt a.discriminant) / (2 * a.upper),
    (-a.diagonal - Real.sqrt a.discriminant) / (2 * a.upper))

/-- The two vertical mode roots satisfy the defining quadratic equation and root relations. -/
theorem verticalModeRoots_spec (a : VerticalMode) (ha : a.upper ≠ 0)
    (hd : 0 ≤ a.discriminant) :
    a.characteristic (verticalModeRoots a).1 = 0 ∧
      a.characteristic (verticalModeRoots a).2 = 0 := by
  have hs : Real.sqrt a.discriminant ^ 2 = a.diagonal ^ 2 - 4 * a.upper * a.lower :=
    Real.sq_sqrt hd
  constructor <;> simp only [verticalModeRoots, VerticalMode.characteristic] <;> field_simp <;>
    linear_combination hs

/-- A zero upper coefficient gives the single first-order characteristic root. -/
theorem VerticalMode.linear_root_iff (a : VerticalMode) (hu : a.upper = 0)
    (hd : a.diagonal ≠ 0) (r : ℝ) :
    a.characteristic r = 0 ↔ r = -a.lower / a.diagonal := by
  rw [VerticalMode.characteristic, hu, zero_mul, zero_add, eq_div_iff hd]
  rw [mul_comm r a.diagonal]
  constructor <;> intro hr <;> linarith

/-- The coefficients of (6.73) from the vertical unit-wind Q₁ molecule.
Here $c$ is the cosine of the horizontal sine angle. -/
noncomputable def q1VerticalMode (h ε δ c : ℝ) : VerticalMode where
  lower := -ε * (1 + 2*c) / 3 - (h / 2 + δ) * (2+c) / 3
  diagonal := ε * (8 - 2*c) / 3 + δ * (4+2*c) / 3
  upper := -ε * (1 + 2*c) / 3 + (h / 2 - δ) * (2+c) / 3

/-- The Q1 vertical mode satisfies the recurrence induced by the interior matrix molecule. -/
theorem q1VerticalMode_of_molecule {h : ℝ} (hh : h ≠ 0) (ε δ c : ℝ) :
    q1VerticalMode h ε δ c = ⟨
      convectionDiffusionMolecule h ε 0 1 δ 1 0 + 2 * c * convectionDiffusionMolecule h ε 0 1 δ 0 0,
      convectionDiffusionMolecule h ε 0 1 δ 1 1 + 2 * c * convectionDiffusionMolecule h ε 0 1 δ 0 1,
      convectionDiffusionMolecule h ε 0 1 δ 1 2 +
      2 * c * convectionDiffusionMolecule h ε 0 1 δ 0 2⟩ := by
  simp only [diffusionConvectionTensorStencil hh]
  simp [q1VerticalMode]
  constructor
  · ring
  · constructor <;> ring

/-- The modal row sum is the horizontal diffusion. -/
theorem q1VerticalMode_rowSum (h ε δ c : ℝ) :
    (q1VerticalMode h ε δ c).characteristic 1 = 2 * ε * (1 - c) := by
  unfold VerticalMode.characteristic q1VerticalMode
  dsimp
  ring

/-- The Q1 vertical mode discriminant equals the explicit expression in mesh and convection
parameters. -/
theorem q1VerticalMode_discriminant (h ε δ c : ℝ) :
    (q1VerticalMode h ε δ c).discriminant =
      h^2 * (2+c)^2 / 9 + 4 * ε^2 * (1-c) * (5+c) / 3 +
        8 * ε * δ * (1-c) * (2+c) / 3 := by
  simp only [VerticalMode.discriminant, q1VerticalMode]
  ring

/-- Under the stated parameter hypotheses, the Q1 vertical mode discriminant is positive. -/
theorem q1VerticalMode_discriminant_pos {h ε δ c : ℝ} (hh : 0 < h)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hc₁ : -1 < c) (hc₂ : c < 1) :
    0 < (q1VerticalMode h ε δ c).discriminant := by
  rw [q1VerticalMode_discriminant]
  have hc₃ : 0 < 2+c := by linarith
  have hc₅ : 0 < 5+c := by linarith
  have hc' : 0 < 1-c := by linarith
  positivity

/-- The diagonal coefficient in the Q1 vertical mode recurrence is positive. -/
theorem q1VerticalMode_diagonal_pos {h ε δ c : ℝ} (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hc₁ : -1 < c) (hc₂ : c < 1) :
    0 < (q1VerticalMode h ε δ c).diagonal := by
  have hc₃ : 0 < 8 - 2*c := by linarith
  have hc₄ : 0 < 4 + 2*c := by linarith
  change 0 < ε * (8 - 2*c) / 3 + δ * (4+2*c) / 3
  positivity

/-- The mode-dependent factor in (6.83) and (6.86). -/
noncomputable def q1ModeFactor (c : ℝ) : ℝ := (1 + 2*c) / (2+c)

/-- The critical streamline weight (6.86), expressed without dividing by the
Péclet number. -/
noncomputable def q1CriticalStreamlineWeight (h ε c : ℝ) : ℝ := h / 2 - ε * q1ModeFactor c

/-- Equation (6.86) in terms of the mesh Péclet number $P_h=h/(2\epsilon)$
for the unit vertical wind. -/
theorem q1CriticalStreamlineWeight_div_mesh {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (c : ℝ) :
    q1CriticalStreamlineWeight h ε c / h =
      1 / 2 * (1 - q1ModeFactor c / AdvectionDiffusion.localPeclet 1 h ε) := by
  let P := AdvectionDiffusion.localPeclet 1 h ε
  have hP : 0 < P := by
    simp only [P, AdvectionDiffusion.localPeclet, abs_one, one_mul]
    exact div_pos hh (mul_pos (by norm_num) hε)
  have hscale : ε = h / (2 * P) := by
    change ε = h / (2 * (|1| * h / (2 * ε)))
    simp only [abs_one, one_mul]
    field_simp
  change (h / 2 - ε * q1ModeFactor c) / h = 1 / 2 * (1 - q1ModeFactor c / P)
  rw [hscale]
  field_simp [hh.ne', hP.ne']

/-- The upper Q1 vertical mode root has the stated closed form. -/
theorem q1VerticalMode_upper_eq (h ε δ c : ℝ) (hc : c ≠ -2) :
    (q1VerticalMode h ε δ c).upper = (2+c)/3 * (q1CriticalStreamlineWeight h ε c - δ) := by
  simp only [q1VerticalMode, q1CriticalStreamlineWeight, q1ModeFactor]
  have hd : 2+c ≠ 0 := by intro hz; exact hc (by linarith)
  field_simp
  ring

/-- The lower coefficient of the Q1 vertical mode equals its upper coefficient minus $h(2+c)/3$. -/
theorem q1VerticalMode_lower_sub_upper (h ε δ c : ℝ) :
    (q1VerticalMode h ε δ c).lower = (q1VerticalMode h ε δ c).upper - h*(2+c)/3 := by
  simp only [q1VerticalMode]
  ring

/-- In the square vertical-wind model a negative characteristic root exists
exactly below the critical weight. At equality the recurrence is first order,
with a positive root. This criterion applies to every positive Péclet number. -/
theorem lemma_6_17 {h ε δ c : ℝ} (hh : 0 < h) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hc₁ : -1 < c) (hc₂ : c < 1) :
    (∃ r : ℝ, r < 0 ∧ (q1VerticalMode h ε δ c).characteristic r = 0) ↔
      δ < q1CriticalStreamlineWeight h ε c := by
  have hc : 0 < (2+c)/3 := by linarith
  have hu := q1VerticalMode_upper_eq h ε δ c (by linarith)
  have hmain := q1VerticalMode_diagonal_pos (h := h) hε hδ hc₁ hc₂
  constructor
  · rintro ⟨r, hr, hzero⟩
    by_contra! hcδ
    have hu' : (q1VerticalMode h ε δ c).upper ≤ 0 := by
      rw [hu]
      exact mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr hcδ)
    have hlo : (q1VerticalMode h ε δ c).lower < 0 := by
      rw [q1VerticalMode_lower_sub_upper]
      nlinarith [mul_pos hh hc]
    have h₁ := mul_nonpos_of_nonpos_of_nonneg hu' (sq_nonneg r)
    have h₂ := mul_neg_of_pos_of_neg hmain hr
    unfold VerticalMode.characteristic at hzero
    linarith
  · intro hcδ
    have hu' : 0 < (q1VerticalMode h ε δ c).upper := by
      rw [hu]
      exact mul_pos hc (sub_pos.mpr hcδ)
    have hd := q1VerticalMode_discriminant_pos hh hε hδ hc₁ hc₂
    refine ⟨(verticalModeRoots (q1VerticalMode h ε δ c)).2, ?_,
      (verticalModeRoots_spec _ hu'.ne' hd.le).2⟩
    have hs := Real.sqrt_nonneg (q1VerticalMode h ε δ c).discriminant
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- At the critical parameter, the Q1 vertical mode has the stated limiting value. -/
theorem q1VerticalMode_at_critical {h ε c : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hc₁ : -1 < c) (hc₂ : c < 1) (hδ : 0 ≤ q1CriticalStreamlineWeight h ε c) :
    let a := q1VerticalMode h ε (q1CriticalStreamlineWeight h ε c) c
    a.upper = 0 ∧ 0 < -a.lower / a.diagonal ∧
      ∀ r, a.characteristic r = 0 ↔ r = -a.lower / a.diagonal := by
  dsimp only
  have hu : (q1VerticalMode h ε (q1CriticalStreamlineWeight h ε c) c).upper = 0 := by
    rw [q1VerticalMode_upper_eq _ _ _ _ (by linarith), sub_self, mul_zero]
  have hd := q1VerticalMode_diagonal_pos (h := h) hε hδ hc₁ hc₂
  refine ⟨hu, div_pos ?_ hd, fun r => VerticalMode.linear_root_iff _ hu hd.ne' r⟩
  rw [q1VerticalMode_lower_sub_upper, hu, zero_sub, neg_neg]
  have : 0 < 2+c := by linarith
  positivity

/-- The strict brackets of (6.87) hold for every interior sine angle. -/
theorem streamlineDiffusionCriticalBounds {h ε c : ℝ} (hε : 0 < ε)
    (hc₁ : -1 < c) (hc₂ : c < 1) :
    h/2 - ε < q1CriticalStreamlineWeight h ε c ∧
      q1CriticalStreamlineWeight h ε c < h/2 + ε := by
  have hc : 0 < 2+c := by linarith
  have hlow : -1 < q1ModeFactor c := by
    rw [q1ModeFactor, lt_div_iff₀ hc]
    linarith
  have hhigh : q1ModeFactor c < 1 := by
    rw [q1ModeFactor, div_lt_iff₀ hc]
    linarith
  unfold q1CriticalStreamlineWeight
  constructor <;> nlinarith [mul_lt_mul_of_pos_left hlow hε, mul_lt_mul_of_pos_left hhigh hε]

/-- The uniform upper parameter in Theorem 6.18 rules out negative
characteristic roots in every interior mode. -/
theorem theorem_6_18 {h ε δ c : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hδ : h / 2 + ε ≤ δ) (hc₁ : -1 < c) (hc₂ : c < 1) :
    ∀ r, (q1VerticalMode h ε δ c).characteristic r = 0 → 0 ≤ r := by
  intro r hr
  by_contra! hn
  have hm := (lemma_6_17 hh hε (by linarith) hc₁ hc₂).mp ⟨r, hn, hr⟩
  exact (not_lt_of_ge hδ) (hm.trans (streamlineDiffusionCriticalBounds (h := h) hε hc₁ hc₂).2)

end VerticalModes

/-- Positive upper and lower coefficients make both real roots negative.
This case occurs for high Galerkin modes at sufficiently small Péclet number. -/
theorem VerticalMode.roots_neg_of_pos_offDiagonal (a : VerticalMode)
    (hu : 0 < a.upper) (hl : 0 < a.lower) (hm : 0 < a.diagonal)
    (hd : 0 ≤ a.discriminant) :
    (verticalModeRoots a).1 < 0 ∧ (verticalModeRoots a).2 < 0 := by
  have hs := Real.sqrt_nonneg a.discriminant
  have hs' : Real.sqrt a.discriminant < a.diagonal := by
    apply (sq_lt_sq₀ hs hm.le).mp
    rw [Real.sq_sqrt hd, VerticalMode.discriminant]
    nlinarith [mul_pos hu hl]
  have hp : 0 < 2 * a.upper := by positivity
  exact ⟨div_neg_of_neg_of_pos (by linarith) hp, div_neg_of_neg_of_pos (by linarith) hp⟩

/-- On the $4\times4$ unit-square grid the third Galerkin sine mode has two
negative roots at $\epsilon=1/2$, hence at mesh Péclet number $1/4$. -/
theorem q1Galerkin_two_negative_roots :
    let c := Real.cos (3 * Real.pi / 4)
    let a := q1VerticalMode (1/4) (1/2) 0 c
    (verticalModeRoots a).1 < 0 ∧ (verticalModeRoots a).2 < 0 ∧
      a.characteristic (verticalModeRoots a).1 = 0 ∧
      a.characteristic (verticalModeRoots a).2 = 0 := by
  dsimp only
  have hc : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs₁ : (4/3 : ℝ) < Real.sqrt 2 := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [hs]
    norm_num
  have hs₂ : Real.sqrt 2 < 2 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [hs]
    norm_num
  let c := Real.cos (3 * Real.pi / 4)
  change (verticalModeRoots (q1VerticalMode (1/4) (1/2) 0 c)).1 < 0 ∧ _
  have hc₁ : -1 < c := by dsimp [c]; linarith
  have hc₂ : c < 1 := by dsimp [c]; linarith
  have hc₃ : c < -(2/3 : ℝ) := by dsimp [c]; linarith
  have hl : 0 < (q1VerticalMode (1/4) (1/2) 0 c).lower := by
    simp only [q1VerticalMode]
    linarith
  have hu : 0 < (q1VerticalMode (1/4) (1/2) 0 c).upper := by
    simp only [q1VerticalMode]
    linarith
  have hm := q1VerticalMode_diagonal_pos (h := (1/4 : ℝ)) (by norm_num : (0 : ℝ) < 1/2)
    (le_refl 0) hc₁ hc₂
  have hd := (q1VerticalMode_discriminant_pos (by norm_num : (0 : ℝ) < 1/4)
    (by norm_num : (0 : ℝ) < 1/2) (le_refl 0) hc₁ hc₂).le
  obtain ⟨h₁,h₂⟩ := VerticalMode.roots_neg_of_pos_offDiagonal _ hu hl hm hd
  exact ⟨h₁,h₂,verticalModeRoots_spec _ hu.ne' hd⟩

/-- In the high modes of Lemma 6.15, the zero-weight method has a negative
characteristic root at every positive mesh Péclet number. -/
theorem lemma_6_15 {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) {n : ℕ} (i : Fin n)
    (hi : 2 * (n + 1) < 3 * ((i : ℕ) + 1)) :
    let c := Real.cos ((((i : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))
    ∃ r, r < 0 ∧ (q1VerticalMode h ε 0 c).characteristic r = 0 := by
  dsimp only
  let a := (((i : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  change ∃ r, r < 0 ∧ (q1VerticalMode h ε 0 (Real.cos a)).characteristic r = 0
  have ha := Matrix.angle_pos n i
  have hb := Matrix.angle_lt_pi n i
  have hc₁ : -1 < Real.cos a := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi ha.le le_rfl hb
  have hc₂ : Real.cos a < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hb.le ha
  have hi' : 2 * Real.pi / 3 < a := by
    have hi'' : 2 * ((n : ℝ)+1) < 3 * (((i : ℕ) : ℝ)+1) := by exact_mod_cast hi
    dsimp [a]
    apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by positivity)).mpr
    nlinarith [mul_lt_mul_of_pos_right hi'' Real.pi_pos]
  have hc : Real.cos a < -(1/2 : ℝ) := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi / 3) hb.le hi'
    rwa [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at h
  apply (lemma_6_17 hh hε (le_refl 0) hc₁ hc₂).mpr
  have hf : q1ModeFactor (Real.cos a) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  unfold q1CriticalStreamlineWeight
  linarith [mul_neg_of_pos_of_neg hε hf]

section GridExamples

/-- Apply the full nine-point row, retaining prescribed values at boundary
neighbors. Natural coordinates may be used since the row center is interior. -/
noncomputable def q1GridRow (h ε δ : ℝ) (u : ℕ → ℕ → ℝ) (x y : ℕ) : ℝ :=
  ∑ j : Fin 3, ∑ i : Fin 3, convectionDiffusionMolecule h ε 0 1 δ i j *
    u (x - 1 + i) (y - 1 + j)

/-- Zero-source equations on a $k$ by $k$ unit-square grid. Boundary nodes
are part of the nodal field and occur in the adjacent rows. -/
def IsQ1VerticalGridSolution (k : ℕ) (ε δ : ℝ) (g u : ℕ → ℕ → ℝ) : Prop :=
  (∀ x ≤ k, ∀ y ≤ k, x = 0 ∨ x = k ∨ y = 0 ∨ y = k → u x y = g x y) ∧
    ∀ x y, 0 < x → x < k → 0 < y → y < k → q1GridRow (1 / (k : ℝ)) ε δ u x y = 0

/-- Unit outflow values at interior top nodes and zero at all other boundary nodes. -/
def q1TopPulse (k x y : ℕ) : ℝ := if 0 < x ∧ x < k ∧ y = k then 1 else 0

private noncomputable def q1SubcriticalSolution (x y : ℕ) : ℝ :=
  if 0 < x ∧ x < 3 ∧ y = 1 then 1/801
  else if 0 < x ∧ x < 3 ∧ y = 2 then -28/801
  else q1TopPulse 3 x y

/-- Nonnegative boundary data produce two alternating interior levels even
at mesh Péclet number $9/10$ on a $3\times3$ square grid. -/
theorem q1Galerkin_subcritical_oscillation :
    AdvectionDiffusion.localPeclet 1 (1/3) (5/27) = 9/10 ∧
      ∃ u, IsQ1VerticalGridSolution 3 (5/27) 0 (q1TopPulse 3) u ∧
        (∀ x, 0 < x → x < 3 → 0 < u x 1 ∧ u x 2 < 0 ∧ 0 < u x 3) := by
  refine ⟨by norm_num [AdvectionDiffusion.localPeclet], q1SubcriticalSolution, ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy hb
    rcases hb with h | h | h | h <;> simp [h, q1SubcriticalSolution]
  · intro x y hx hx' hy hy'
    interval_cases x <;> interval_cases y <;>
      norm_num [q1GridRow, Fin.sum_univ_three, diffusionConvectionTensorStencil,
        q1SubcriticalSolution, q1TopPulse]
  · intro x hx hx'
    interval_cases x <;> norm_num [q1SubcriticalSolution, q1TopPulse]

end GridExamples


section CoefficientMatrices

open SobolevMultiIndex

variable {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {ι : Type*} [Fintype ι]

local notation "H" => SobolevEuclidean n 1 2 Ω
local notation "Wind" => Lp (EuclideanSpace ℝ (Fin n)) ⊤
  (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))

/-- The coefficient matrix (6.68). The test indexes rows and the trial
indexes columns. -/
noncomputable def convectionDiffusionMatrix (ε : ℝ) (w : Wind) (φ : ι → H) :
    Matrix ι ι ℝ := (convectionDiffusionForm Ω ε w).gramMatrix φ

/-- The convection coefficient matrix in (6.69). -/
noncomputable def convectionMatrix (w : Wind) (φ : ι → H) : Matrix ι ι ℝ :=
  (convectionForm Ω w).gramMatrix φ

omit [Fintype ι] in
/-- The assembled convection diffusion matrix equals the stated combination of mass, stiffness, and
convection matrices. -/
theorem convectionDiffusionMatrix_eq (ε : ℝ) (w : Wind) (φ : ι → H) :
    convectionDiffusionMatrix ε w φ =
      ε • (Elliptic.dirichletForm Ω).gramMatrix φ + convectionMatrix w φ := by
  ext i j
  exact convectionDiffusionForm_apply Ω ε w (φ j) (φ i)

/-- The matrix load after eliminating prescribed Dirichlet data. When
$\ell$ is the weak convection–diffusion load, its Neumann term is scaled by
$\epsilon$ as in (6.15). -/
def convectionDiffusionReducedLoad {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (a : SesqForm ℝ V) (ℓ : V →L[ℝ] ℝ)
    (φ : ι → V) (lift : V) : ι → ℝ :=
  fun i => ℓ (φ i) - a lift (φ i)

/-- The reduced load condition is equivalent to the stated full system load condition. -/
theorem convectionDiffusionReducedLoad_iff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (a : SesqForm ℝ V) (ℓ : V →L[ℝ] ℝ)
    (φ : ι → V) (lift : V) (x : ι → ℝ) :
    a.gramMatrix φ *ᵥ x = convectionDiffusionReducedLoad a ℓ φ lift ↔
      ∀ i, a (lift + ∑ j, x j • φ j) (φ i) = ℓ (φ i) := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [SesqForm.gramMatrix_mulVec_apply, convectionDiffusionReducedLoad,
    map_add, add_apply]
  constructor <;> intro h <;> linarith

/-- The coefficient form of (6.70). The entrywise identity with the
normal-flux integral on the Neumann boundary is the input from (6.14). -/
theorem convectionDiffusionMatrix_symmPart (ε : ℝ) (w : Wind) (φ : ι → H)
    (B : Matrix ι ι ℝ)
    (hflux : ∀ i j, B i j = convectionForm Ω w (φ j) (φ i) +
      convectionForm Ω w (φ i) (φ j)) (x : ι → ℝ) :
    B = convectionMatrix w φ + (convectionMatrix w φ)ᵀ ∧
      x ⬝ᵥ (convectionDiffusionMatrix ε w φ *ᵥ x) =
        ε * (x ⬝ᵥ ((Elliptic.dirichletForm Ω).gramMatrix φ *ᵥ x)) +
          (x ⬝ᵥ (B *ᵥ x)) / 2 := by
  have he : B = convectionMatrix w φ + (convectionMatrix w φ)ᵀ := Matrix.ext hflux
  have ht : x ⬝ᵥ ((convectionMatrix w φ)ᵀ *ᵥ x) =
      x ⬝ᵥ (convectionMatrix w φ *ᵥ x) := by
    rw [dotProduct_transpose_mulVec, dotProduct_comm]
  refine ⟨he, ?_⟩
  rw [convectionDiffusionMatrix_eq, he]
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, ht]
  ring

variable {E : Type*} [Fintype E] {W : E → Type*}
  [∀ e, NormedAddCommGroup (W e)] [∀ e, InnerProductSpace ℝ (W e)]

open scoped InnerProductSpace in
/-- The matrix of cell streamline derivative pairings in (6.71). Each
$D_e$ is the directional derivative restricted to its cell Hilbert space. -/
noncomputable def streamlineDiffusionStabilization (δ : E → ℝ)
    (D : ∀ e, H →L[ℝ] W e) (φ : ι → H) : Matrix ι ι ℝ :=
  ∑ e, δ e • Matrix.of (fun i j => ⟪D e (φ j), D e (φ i)⟫_ℝ)

/-- The lowest-order matrix of (6.71), for spaces with a zero cell Laplacian. -/
noncomputable def streamlineDiffusionMatrix (ε : ℝ) (w : Wind)
    (δ : E → ℝ) (D : ∀ e, H →L[ℝ] W e) (φ : ι → H) : Matrix ι ι ℝ :=
  convectionDiffusionMatrix ε w φ + streamlineDiffusionStabilization δ D φ

open scoped InnerProductSpace in
private noncomputable def cellStreamlineGram (D : ∀ e, H →L[ℝ] W e) (e : E) : SesqForm ℝ H :=
  ((innerSL ℝ).comp (D e)).flip.comp (D e) |>.flip

/-- The streamline stabilization energy is a weighted sum of squared cell
directional derivatives of the reconstructed trial field. -/
theorem streamlineDiffusionMatrix_stabilization_quadratic (δ : E → ℝ)
    (D : ∀ e, H →L[ℝ] W e) (φ : ι → H) (x : ι → ℝ) :
    x ⬝ᵥ (streamlineDiffusionStabilization δ D φ *ᵥ x) =
      ∑ e, δ e * ‖D e (∑ j, x j • φ j)‖ ^ 2 := by
  have he (e : E) : Matrix.of (fun i j => inner ℝ (D e (φ j)) (D e (φ i))) =
      (cellStreamlineGram D e).gramMatrix φ := rfl
  simp only [streamlineDiffusionStabilization, he, sum_mulVec, dotProduct_sum, smul_mulVec,
    dotProduct_smul, smul_eq_mul, SesqForm.dotProduct_gramMatrix_mulVec_real,
    cellStreamlineGram, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, real_inner_self_eq_norm_sq]

omit [Fintype ι] in
/-- Nonnegative cell weights give a symmetric positive semidefinite
stabilization matrix. -/
theorem streamlineDiffusionMatrix_stabilization_posSemidef [Finite ι] (δ : E → ℝ)
    (D : ∀ e, H →L[ℝ] W e) (φ : ι → H) (hδ : ∀ e, 0 ≤ δ e) :
    (streamlineDiffusionStabilization δ D φ).PosSemidef := by
  let _ := Fintype.ofFinite ι
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, streamlineDiffusionStabilization,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun e _ => congrArg (δ e * ·) (real_inner_comm _ _)
  · intro x
    simp only [star_trivial, streamlineDiffusionMatrix_stabilization_quadratic]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (hδ e) (sq_nonneg _)

/-- The stabilized load includes the additional cell source tests and subtracts
the whole stabilized operator applied to the prescribed lift. -/
noncomputable def streamlineDiffusionReducedLoad (ε : ℝ) (w : Wind) (ℓ : H →L[ℝ] ℝ)
    (δ : E → ℝ) (D : ∀ e, H →L[ℝ] W e) (f : ∀ e, W e) (φ : ι → H) (lift : H) :
    ι → ℝ :=
  fun i => convectionDiffusionReducedLoad (convectionDiffusionForm Ω ε w) ℓ φ lift i +
    ∑ e, δ e * ⟪f e - D e lift, D e (φ i)⟫_ℝ

/-- The stabilization matrix applied to coefficients pairs the reconstructed
trial derivative against each test derivative. -/
theorem streamlineDiffusionStabilization_mulVec (δ : E → ℝ)
    (D : ∀ e, H →L[ℝ] W e) (φ : ι → H) (x : ι → ℝ) (i : ι) :
    (streamlineDiffusionStabilization δ D φ *ᵥ x) i =
      ∑ e, δ e * ⟪D e (∑ j, x j • φ j), D e (φ i)⟫_ℝ := by
  have he (e : E) : Matrix.of (fun i j => inner ℝ (D e (φ j)) (D e (φ i))) =
      (cellStreamlineGram D e).gramMatrix φ := rfl
  simp only [streamlineDiffusionStabilization, he, sum_mulVec, Finset.sum_apply, smul_mulVec,
    Pi.smul_apply, smul_eq_mul, SesqForm.gramMatrix_mulVec_apply,
    cellStreamlineGram, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]

/-- The coefficient form of the low-order streamline diffusion equations with
a prescribed lift and cell source values. -/
theorem streamlineDiffusionMatrix_solution_iff (ε : ℝ) (w : Wind) (ℓ : H →L[ℝ] ℝ)
    (δ : E → ℝ) (D : ∀ e, H →L[ℝ] W e) (f : ∀ e, W e)
    (φ : ι → H) (lift : H) (x : ι → ℝ) :
    streamlineDiffusionMatrix ε w δ D φ *ᵥ x =
      streamlineDiffusionReducedLoad ε w ℓ δ D f φ lift ↔
      ∀ i, convectionDiffusionForm Ω ε w (lift + ∑ j, x j • φ j) (φ i) +
        ∑ e, δ e * ⟪D e (lift + ∑ j, x j • φ j), D e (φ i)⟫_ℝ =
        ℓ (φ i) + ∑ e, δ e * ⟪f e, D e (φ i)⟫_ℝ := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  simp only [streamlineDiffusionMatrix, streamlineDiffusionReducedLoad,
    convectionDiffusionMatrix, convectionDiffusionReducedLoad, add_mulVec, Pi.add_apply,
    SesqForm.gramMatrix_mulVec_apply, streamlineDiffusionStabilization_mulVec, map_add, add_apply,
    inner_add_left, inner_sub_left, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

set_option maxHeartbeats 1200000 in
-- The Galerkin carrier, volume restriction, and coefficient spaces synthesize nested instances.
set_option synthInstance.maxHeartbeats 150000 in
/-- When the reconstructed trial function has zero cell Laplacian, the
actual broken streamline form reduces to the low-order matrix of (6.71). -/
theorem streamlineDiffusionMatrix_actual_cell_solution_iff
    {σ : Measure (FlowSpace n)} (M : Chapter01.PoissonElementPartition Ω σ E)
    {X : Submodule ℝ H} (B : StreamlineBrokenH2 M X) (ε : ℝ) (w : Wind)
    (δ : E → ℝ) (traceN : H →L[ℝ] Lp ℝ 2 σ) (g : Lp ℝ 2 σ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n))))
    (φ : ι → X) (lift : X) (x : ι → ℝ)
    (hZero : ∀ e, streamlineCellLaplacian B e (lift + ∑ j, x j • φ j) = 0) :
    let Φ : ι → H := fun j => φ j
    let u := lift + ∑ j, x j • φ j
    streamlineDiffusionMatrix ε w δ (streamlineCellDerivative M w) Φ *ᵥ x =
      streamlineDiffusionReducedLoad ε w (convectionDiffusionLoad Ω ε traceN f g) δ
        (streamlineCellDerivative M w) (streamlineCellSource M f) Φ lift ↔
      ∀ i, streamlineDiffusionForm M B ε w δ u (φ i) =
        streamlineDiffusionLoad M ε w δ traceN g f (φ i) := by
  intro Φ u
  rw [streamlineDiffusionMatrix_solution_iff]
  have hu : (u : H) = (lift : H) + ∑ j, x j • Φ j := by simp [u, Φ]
  apply forall_congr'
  intro i
  rw [← hu, streamlineDiffusionForm_apply, streamlineDiffusionLoad_apply]
  have hop (e : E) : streamlineCellOperator M B ε w e u = streamlineCellDerivative M w e u := by
    simp [streamlineCellOperator, hZero e, u]
  simp only [hop, Φ]

/-- The coefficient pairing in Problem 6.11. The test field uses the
Poincaré constant $L$ on the homogeneous trial space. -/
theorem convectionMatrix_pairing_le (w : Wind) (φ : ι → H) (x y : ι → ℝ) (L : ℝ)
    (hP : ‖fnL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 1 2 Ω volume
        (∑ j, y j • φ j)‖ ≤ L * gradNorm (∑ j, y j • φ j)) :
    |y ⬝ᵥ (convectionMatrix w φ *ᵥ x)| ≤
      ‖w‖ * L * Real.sqrt (x ⬝ᵥ ((Elliptic.dirichletForm Ω).gramMatrix φ *ᵥ x)) *
        Real.sqrt (y ⬝ᵥ ((Elliptic.dirichletForm Ω).gramMatrix φ *ᵥ y)) := by
  rw [convectionMatrix, SesqForm.dotProduct_gramMatrix_mulVec_real,
    SesqForm.dotProduct_gramMatrix_mulVec_real, SesqForm.dotProduct_gramMatrix_mulVec_real,
    Elliptic.dirichletForm_self_eq_gradNorm_sq, Elliptic.dirichletForm_self_eq_gradNorm_sq,
    Real.sqrt_sq (gradNorm_nonneg _), Real.sqrt_sq (gradNorm_nonneg _)]
  refine (abs_convectionForm_le Ω w _ _).trans ?_
  calc
    _ ≤ ‖w‖ * gradNorm (∑ j, x j • φ j) * (L * gradNorm (∑ j, y j • φ j)) :=
      mul_le_mul_of_nonneg_left hP (mul_nonneg (norm_nonneg _) (gradNorm_nonneg _))
    _ = _ := by ring

end CoefficientMatrices


section SineTransform

open Filter
open scoped Kronecker Topology

/-- The cosine of the interior horizontal sine angle. The textbook index is
one greater than the corresponding element of $\operatorname{Fin}(n)$. -/
noncomputable def interiorSineCosine {n : ℕ} (i : Fin n) : ℝ :=
  Real.cos ((((i : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))

private theorem firstSineCosine_tendsto :
    Tendsto (fun n : ℕ => interiorSineCosine (0 : Fin (n + 1))) atTop (𝓝 1) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hangle : Tendsto (fun n : ℕ => Real.pi / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnat
  simpa [Function.comp_def, interiorSineCosine, Nat.cast_add, add_assoc, one_add_one_eq_two] using
    (Real.continuous_cos.continuousAt (x := 0)).tendsto.comp hangle

private theorem lastSineCosine_tendsto :
    Tendsto (fun n : ℕ => interiorSineCosine (Fin.last n)) atTop (𝓝 (-1)) := by
  convert firstSineCosine_tendsto.neg using 1
  funext n
  simp only [interiorSineCosine, Fin.val_last, Fin.val_zero, Nat.cast_zero, zero_add, one_mul]
  rw [show ((n : ℝ) + 1) * Real.pi / ((↑(n + 1) : ℝ) + 1) =
      Real.pi - Real.pi / ((↑(n + 1) : ℝ) + 1) by push_cast; field_simp; ring,
    Real.cos_pi_sub]

private theorem normalizedCriticalWeight_tendsto {P c₀ : ℝ} {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 c₀)) (hd : 2 + c₀ ≠ 0) :
    Tendsto (fun n => 1 / 2 * (1 - q1ModeFactor (c n) / P))
      atTop (𝓝 (1 / 2 * (1 - q1ModeFactor c₀ / P))) := by
  have hf : Tendsto (fun n => q1ModeFactor (c n)) atTop (𝓝 (q1ModeFactor c₀)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hc)).div
      (tendsto_const_nhds.add hc) hd
  exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (hf.div_const P))

/-- The dimensionless critical weights for the first and last interior
sine angles tend to the lower and upper bounds in (6.87) divided by $h$.
Here $k=n+2$ is the number of cells on a side and the positive mesh Péclet
number is held fixed. -/
theorem streamlineDiffusionCriticalEndpointLimits (h ε : ℕ → ℝ) {P : ℝ}
    (hh : ∀ n, 0 < h n) (hε : ∀ n, 0 < ε n)
    (hPe : ∀ n, AdvectionDiffusion.localPeclet 1 (h n) (ε n) = P) :
    Tendsto (fun n : ℕ =>
        q1CriticalStreamlineWeight (h n) (ε n) (interiorSineCosine (0 : Fin (n + 1))) / h n)
      atTop (𝓝 (1 / 2 * (1 - 1 / P))) ∧
    Tendsto (fun n : ℕ =>
        q1CriticalStreamlineWeight (h n) (ε n) (interiorSineCosine (Fin.last n)) / h n)
      atTop (𝓝 (1 / 2 * (1 + 1 / P))) := by
  have hweight (n : ℕ) (c : ℝ) :
      q1CriticalStreamlineWeight (h n) (ε n) c / h n = 1 / 2 * (1 - q1ModeFactor c / P) := by
    rw [q1CriticalStreamlineWeight_div_mesh (hh n) (hε n), hPe n]
  have hfirst : q1ModeFactor 1 = 1 := by norm_num [q1ModeFactor]
  have hlast : q1ModeFactor (-1) = -1 := by norm_num [q1ModeFactor]
  simp_rw [hweight]
  constructor
  · simpa only [hfirst] using
      (normalizedCriticalWeight_tendsto (P := P) firstSineCosine_tendsto (by norm_num))
  · simpa only [hlast, neg_div, sub_neg_eq_add] using
      (normalizedCriticalWeight_tendsto (P := P) lastSineCosine_tendsto (by norm_num))

/-- The two bounds in (6.87), divided by $h$, both tend to $1/2$ as the
mesh Péclet number tends to infinity. -/
theorem streamlineDiffusionCriticalBounds_highPeclet :
    Tendsto (fun P : ℝ => 1 / 2 * (1 - 1 / P)) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun P : ℝ => 1 / 2 * (1 + 1 / P)) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun P : ℝ => 1 / P) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  constructor
  · simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub h :
      Tendsto (fun P : ℝ => 1 - 1 / P) atTop (𝓝 (1 - 0)))
  · simpa using tendsto_const_nhds.mul (tendsto_const_nhds.add h :
      Tendsto (fun P : ℝ => 1 + 1 / P) atTop (𝓝 (1 + 0)))

/-- The square matrix of normalized sine columns in (6.73). -/
noncomputable def horizontalSineMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun x i => Real.sqrt (2 / ((n : ℝ) + 1)) * Matrix.sineVec n i x

/-- Proposition 6.12, with normalization and $n=k-1$. -/
theorem proposition_6_12 (n : ℕ) (a b : ℝ) (i : Fin n) :
    Matrix.symmTridiagonalToeplitz n a b *ᵥ (horizontalSineMatrix n).col i =
      (b + 2*a*interiorSineCosine i) • (horizontalSineMatrix n).col i := by
  change Matrix.symmTridiagonalToeplitz n a b *ᵥ
      (Real.sqrt (2 / ((n : ℝ) + 1)) • Matrix.sineVec n i) =
    (b + 2*a*interiorSineCosine i) • (Real.sqrt (2 / ((n : ℝ) + 1)) • Matrix.sineVec n i)
  rw [mulVec_smul, Matrix.symmTridiagonalToeplitz_mulVec_sineVec, smul_comm]
  rfl

/-- Distinct horizontal sine modes are orthogonal for the specified matrix pairing. -/
theorem horizontalSineMatrix_orthogonal (n : ℕ) :
    (horizontalSineMatrix n)ᵀ * horizontalSineMatrix n = 1 := by
  ext i j
  let s := Real.sqrt (2 / ((n : ℝ) + 1))
  change (∑ x, (s * Matrix.sineVec n i x) * (s * Matrix.sineVec n j x)) = _
  have he : (∑ x, (s * Matrix.sineVec n i x) * (s * Matrix.sineVec n j x)) =
      s^2 * (Matrix.sineVec n i ⬝ᵥ Matrix.sineVec n j) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [he, Matrix.dotProduct_sineVec]
  have hs : s^2 = 2 / ((n : ℝ) + 1) := Real.sq_sqrt (by positivity)
  by_cases hij : i = j
  · rw [ite_eq_left hij, hs, Matrix.one_apply, ite_eq_left hij]
    field_simp
  · simp [hij]

private theorem horizontalSineMatrix_conjugate (n : ℕ) (a b : ℝ) :
    (horizontalSineMatrix n)ᵀ * Matrix.symmTridiagonalToeplitz n a b *
      horizontalSineMatrix n =
      Matrix.diagonal (fun i => b + 2*a*interiorSineCosine i) := by
  let V := horizontalSineMatrix n
  let d : Fin n → ℝ := fun i => b + 2*a*interiorSineCosine i
  have he : Matrix.symmTridiagonalToeplitz n a b * V = V * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    have h := congrFun (proposition_6_12 n a b j) i
    change _ = V i j * d j
    rw [mul_comm]
    exact h
  change Vᵀ * Matrix.symmTridiagonalToeplitz n a b * V = Matrix.diagonal d
  rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, horizontalSineMatrix_orthogonal, one_mul]

/-- Block tridiagonal system (6.72), with an ordered pair of vertical and
horizontal indices. Both triples give coefficients in south, center, north
order. The horizontal off-diagonal coefficients are shared by east and west. -/
noncomputable def symmetricHorizontalBlockMatrix (n : ℕ) (a b : Fin 3 → ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.tridiagonalToeplitz n 1 0 0 ⊗ₖ Matrix.symmTridiagonalToeplitz n (a 0) (b 0) +
  (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.symmTridiagonalToeplitz n (a 1) (b 1) +
  Matrix.tridiagonalToeplitz n 0 0 1 ⊗ₖ Matrix.symmTridiagonalToeplitz n (a 2) (b 2)

/-- Proposition 6.13. Indexing the transformed entries by $(i,y)$ gives one
vertical tridiagonal matrix per horizontal mode. The coordinate swap here is
the permutation of (6.75). The left transform also applies to the load. -/
theorem proposition_6_13 (n : ℕ) (a b : Fin 3 → ℝ) (i j y z : Fin n) :
    let V := (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ horizontalSineMatrix n
    let d := fun t => b t + 2 * a t * interiorSineCosine i
    (Vᵀ * symmetricHorizontalBlockMatrix n a b * V) (y,i) (z,j) =
      if i = j then Matrix.tridiagonalToeplitz n (d 0) (d 1) (d 2) y z else 0 := by
  dsimp only
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  let V := horizontalSineMatrix n
  have ht : (I ⊗ₖ V)ᵀ = I ⊗ₖ Vᵀ := by
    ext ⟨x, i⟩ ⟨y, j⟩
    change I y x * V j i = I x y * V j i
    simp [I, Matrix.one_apply, eq_comm]
  have hk (A B : Matrix (Fin n) (Fin n) ℝ) :
      (I ⊗ₖ Vᵀ) * (A ⊗ₖ B) * (I ⊗ₖ V) = A ⊗ₖ (Vᵀ * B * V) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp [I]
  change (((I ⊗ₖ V)ᵀ * symmetricHorizontalBlockMatrix n a b) * (I ⊗ₖ V)) _ _ = _
  rw [ht]
  simp only [symmetricHorizontalBlockMatrix, Matrix.mul_add, Matrix.add_mul, hk,
    V, horizontalSineMatrix_conjugate, Matrix.add_apply, kronecker_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, Matrix.one_apply, Matrix.tridiagonalToeplitz_apply,
      ← Fin.val_inj]
    split_ifs <;> ring
  · simp [hij]

end SineTransform


section Recurrence

/-- Apply the three-term recurrence (6.76) at consecutive indices
$m,m+1,m+2$. -/
def VerticalMode.applyRecurrence (a : VerticalMode) (u : ℕ → ℝ) (m : ℕ) : ℝ :=
  a.lower * u m + a.diagonal * u (m+1) + a.upper * u (m+2)

/-- Powers of a vertical mode root satisfy the recurrence induced by its characteristic polynomial.
-/
theorem VerticalMode.power_recurrence (a : VerticalMode) {r : ℝ}
    (hr : a.characteristic r = 0) (m : ℕ) :
    a.applyRecurrence (fun j => r^j) m = 0 := by
  unfold VerticalMode.applyRecurrence
  simp only [pow_succ]
  unfold VerticalMode.characteristic at hr
  linear_combination r^m * hr

/-- The two boundary response functions in (6.79). -/
noncomputable def verticalModeBoundaryFunctions (s r : ℝ) (k : ℕ) : (ℕ → ℝ) × (ℕ → ℝ) :=
  let G := fun m : ℕ => (s^m - r^m) / (s^k - r^k)
  (G, fun m => 1 - s^m - (1 - s^k) * G m)

/-- Lemma 6.14 in recurrence form. The forcing after incorporating a constant
side mode is the row sum times that side coefficient. The top and bottom modes
are imposed at indices $k$ and $0$. -/
theorem lemma_6_14 (a : VerticalMode) {s r : ℝ} {k : ℕ}
    (hs : a.characteristic s = 0) (hr : a.characteristic r = 0) (hk : s ^ k ≠ r ^ k)
    (bottom side top : ℝ) :
    let G := verticalModeBoundaryFunctions s r k
    let u := fun m => bottom + (top - bottom)*G.1 m + (side - bottom)*G.2 m
    u 0 = bottom ∧ u k = top ∧
      ∀ m, a.applyRecurrence u m = (a.lower + a.diagonal + a.upper) * side := by
  dsimp only
  let G := verticalModeBoundaryFunctions s r k
  have hG0 : G.1 0 = 0 ∧ G.2 0 = 0 := by
    simp [G, verticalModeBoundaryFunctions]
  have hGk : G.1 k = 1 ∧ G.2 k = 0 := by
    simp [G, verticalModeBoundaryFunctions, sub_ne_zero.mpr hk]
  have hG1 (m : ℕ) : a.applyRecurrence G.1 m = 0 := by
    have hs' := a.power_recurrence hs m
    have hr' := a.power_recurrence hr m
    simp only [VerticalMode.applyRecurrence, G, verticalModeBoundaryFunctions, div_eq_mul_inv] at *
    linear_combination (s^k - r^k)⁻¹ * hs' - (s^k - r^k)⁻¹ * hr'
  have hG2 (m : ℕ) : a.applyRecurrence G.2 m = a.lower + a.diagonal + a.upper := by
    have he (j : ℕ) : G.2 j = 1 - s^j - (1 - s^k) * G.1 j := rfl
    have hf := hG1 m
    have hs' := a.power_recurrence hs m
    simp only [VerticalMode.applyRecurrence, he] at *
    linear_combination -hs' - (1 - s^k) * hf
  change (bottom + (top - bottom)*G.1 0 + (side - bottom)*G.2 0 = bottom) ∧
    (bottom + (top - bottom)*G.1 k + (side - bottom)*G.2 k = top) ∧ _
  refine ⟨by simp [hG0.1, hG0.2], by simp [hGk.1, hGk.2], fun m => ?_⟩
  have h₁ := hG1 m
  have h₂ := hG2 m
  change a.applyRecurrence (fun j => bottom + (top-bottom)*G.1 j + (side-bottom)*G.2 j) m = _
  simp only [VerticalMode.applyRecurrence] at *
  linear_combination (top - bottom) * h₁ + (side - bottom) * h₂

/-- If the upper coefficient is zero, (6.76) determines each interior value
from the previous value and its forcing. The top value is separate. -/
theorem VerticalMode.firstOrderStep (a : VerticalMode) (hu : a.upper = 0)
    (hd : a.diagonal ≠ 0) (u : ℕ → ℝ) (m : ℕ) (f : ℝ) :
    a.applyRecurrence u m = f ↔
      u (m+1) = (f - a.lower * u m) / a.diagonal := by
  rw [VerticalMode.applyRecurrence, hu, zero_mul, add_zero, eq_div_iff hd, mul_comm (u (m+1))]
  constructor <;> intro h <;> linarith

/-- In the alternating regime the root with negative numerator has larger
absolute value, regardless of the sign of the other root. -/
theorem VerticalMode.root_dominance (a : VerticalMode) (hu : 0 < a.upper)
    (hm : 0 < a.diagonal) (hd : 0 < a.discriminant) :
    (verticalModeRoots a).2 < 0 ∧ |(verticalModeRoots a).1| < |(verticalModeRoots a).2| := by
  have hs := Real.sqrt_pos.2 hd
  have hp : 0 < 2*a.upper := by positivity
  have hn : (verticalModeRoots a).2 < 0 := div_neg_of_neg_of_pos (by linarith) hp
  refine ⟨hn, ?_⟩
  rw [abs_of_neg hn]
  simp only [verticalModeRoots, abs_div, abs_of_pos hp, ← neg_div]
  apply (div_lt_div_iff_of_pos_right hp).mpr
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The response to top data has strict alternating signs on consecutive
positive levels when the dominant root is negative. The parity is anchored
at the top level $k$. -/
theorem verticalModeBoundaryFunctions_alternates {s r : ℝ} (hr : r < 0)
    (hdom : |s| < |r|) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    0 < (-1 : ℝ)^m * (-1 : ℝ)^k * (verticalModeBoundaryFunctions s r k).1 m := by
  have hp (j : ℕ) (hj : 0 < j) : (s/r)^j < 1 := by
    apply (le_abs_self _).trans_lt
    rw [abs_pow]
    apply pow_lt_one₀ (abs_nonneg _) _ hj.ne'
    rw [abs_div, div_lt_one (abs_pos.mpr hr.ne)]
    exact hdom
  have hf : 0 < ((s/r)^m - 1) / ((s/r)^k - 1) :=
    div_pos_of_neg_of_neg (sub_neg.mpr (hp m hm)) (sub_neg.mpr (hp k hk))
  have he (j : ℕ) : s^j - r^j = ((s/r)^j - 1) * r^j := by
    rw [div_pow]
    field_simp [pow_ne_zero _ hr.ne]
  have hpos : 0 < ((-1 : ℝ)^m * (-1 : ℝ)^k) * (r^m / r^k) := by
    have hsign (j : ℕ) : (-1 : ℝ)^j * r^j = (-r)^j := by rw [← mul_pow, neg_one_mul]
    have hsquared : (-1 : ℝ)^k * (-1 : ℝ)^k = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      _ = ((-1 : ℝ)^m * r^m) / ((-1 : ℝ)^k * r^k) := by
        have hn := pow_ne_zero k hr.ne
        have hs : (-1 : ℝ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
        apply (eq_div_iff (mul_ne_zero hs hn)).mpr
        calc
          _ = (((-1 : ℝ)^m * r^m) * ((-1 : ℝ)^k * (-1 : ℝ)^k)) *
                ((r^k)⁻¹ * r^k) := by rw [div_eq_mul_inv]; ring
          _ = _ := by rw [hsquared, inv_mul_cancel₀ hn, mul_one, mul_one]
      _ = (-r)^m / (-r)^k := by rw [hsign, hsign]
      _ > 0 := div_pos (pow_pos (neg_pos.mpr hr) _) (pow_pos (neg_pos.mpr hr) _)
  change 0 < _ * ((s^m - r^m) / (s^k - r^k))
  rw [he m, he k, mul_div_mul_comm]
  calc
    _ = (((-1 : ℝ)^m * (-1 : ℝ)^k) * (r^m / r^k)) *
        (((s/r)^m - 1) / ((s/r)^k - 1)) := by ring
    _ > 0 := mul_pos hpos hf

end Recurrence


section PhysicalSquare

/-- The affine hat on a physical interval of length $h$ with left endpoint
at zero. Translation gives the same cell moments on any interval. -/
noncomputable def q1PhysicalHat (h : ℝ) (i : Fin 2) (x : ℝ) : ℝ :=
  q1ReferenceHat i (x/h)

/-- The physical Q1 hat function has the stated derivative on each side of its node. -/
theorem q1PhysicalHat_hasDerivAt (h : ℝ) (i : Fin 2) (x : ℝ) :
    HasDerivAt (q1PhysicalHat h i) (q1ReferenceSlope i / h) x := by
  have hx : HasDerivAt (fun t : ℝ => t/h) (1/h) x := (hasDerivAt_id x).div_const h
  have ht := (q1ReferenceHat_hasDerivAt i (x/h)).comp x hx
  have he : q1ReferenceSlope i * (1 / h) = q1ReferenceSlope i / h := by rw [div_eq_mul_inv]; ring
  rw [he] at ht
  exact ht

/-- The interval Q1 mass matrix entries equal the integrals of products of reference hat functions.
-/
theorem q1IntervalMass_eq_integral {h : ℝ} (hh : h ≠ 0) (i j : Fin 2) :
    q1IntervalMass h i j = ∫ x in (0 : ℝ)..h, q1PhysicalHat h i x * q1PhysicalHat h j x := by
  simpa [q1IntervalMass, q1PhysicalHat, hh] using
    (intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := h)
      (f := fun t => q1ReferenceHat i t * q1ReferenceHat j t) hh).symm

/-- The interval Q1 stiffness matrix entries equal the integrals of products of hat derivatives. -/
theorem q1IntervalStiffness_eq_integral {h : ℝ} (hh : h ≠ 0) (i j : Fin 2) :
    q1IntervalStiffness h i j =
      ∫ x in (0 : ℝ)..h, deriv (q1PhysicalHat h i) x * deriv (q1PhysicalHat h j) x := by
  simp only [(q1PhysicalHat_hasDerivAt h i _).deriv, (q1PhysicalHat_hasDerivAt h j _).deriv,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, q1IntervalStiffness_apply]
  field_simp

/-- The interval Q1 convection matrix entries equal the integrals of a hat function times a hat
derivative. -/
theorem q1IntervalConvection_eq_integral {h : ℝ} (hh : h ≠ 0) (i j : Fin 2) :
    q1IntervalConvection i j = ∫ x in (0 : ℝ)..h,
      q1PhysicalHat h i x * deriv (q1PhysicalHat h j) x := by
  have hd (x : ℝ) := (q1PhysicalHat_hasDerivAt h j x).deriv
  simp only [hd, intervalIntegral.integral_mul_const, q1PhysicalHat]
  rw [intervalIntegral.integral_comp_div (f := q1ReferenceHat i) hh,
    zero_div, div_self hh, smul_eq_mul, q1Reference_hat_integral, q1IntervalConvection_apply]
  field_simp

/-- The two-dimensional integrals of separated factors on the square are the
products of the actual one-dimensional cell integrals. -/
theorem squareIntegral_separated {h : ℝ} (hh : 0 ≤ h) (p q : ℝ → ℝ) :
    (∫ z in (Set.Ioc 0 h) ×ˢ (Set.Ioc 0 h), p z.1 * q z.2 ∂(volume.prod volume)) =
      (∫ x in (0 : ℝ)..h, p x) * (∫ y in (0 : ℝ)..h, q y) := by
  rw [intervalIntegral.integral_of_le hh, intervalIntegral.integral_of_le hh,
    ← Measure.prod_restrict]
  exact MeasureTheory.integral_prod_mul p q

/-- Local test/trial index pairs in all common cells at the specified offset. -/
def intervalCommonCellPairs (d : Fin 3) : Finset (Fin 2 × Fin 2) :=
  ![{(1,0)}, {(0,0), (1,1)}, {(0,1)}] d

/-- The entries in the interior row of the interval Q1 matrix sum to the stated value. -/
theorem intervalInteriorRow_sum (B : Fin 2 → Fin 2 → ℝ) (d : Fin 3) :
    (∑ p ∈ intervalCommonCellPairs d, B p.1 p.2) = intervalInteriorRow B d := by
  fin_cases d <;> simp [intervalCommonCellPairs, intervalInteriorRow]

/-- On an interior square patch, common cells of the two nodes are exactly
the products of the common intervals in the two directions. The cell
contributions of each separated term assemble to the product of the two rows. -/
theorem q1Patch_tensorAssembly (A B : Fin 2 → Fin 2 → ℝ) (x y : Fin 3) :
    (∑ a ∈ intervalCommonCellPairs x, ∑ b ∈ intervalCommonCellPairs y,
      A a.1 a.2 * B b.1 b.2) = intervalInteriorRow A x * intervalInteriorRow B y := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, intervalInteriorRow_sum]

end PhysicalSquare


section TrianglePatch

open Approximation.SimplexLagrange MvPolynomial EuclideanSpace

local notation "V₂" => EuclideanSpace ℝ (Fin 2)

/-- The local convection moment of each barycentric test function is one
third of the area. This uses affine triangle quadrature from §1.4.1. -/
theorem triangleP1_hat_integral (A B C : V₂)
    (h : LinearIndependent ℝ ![B - A, C - A]) (i : Fin 3) :
    (∫ x in openTriangle A B C, Chapter01.triangleMappedPolynomial A B C h (bary i) x) =
      |(Chapter01.triangleJacobian A B C).det| / 6 := by
  have hdeg : (1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 0 := by simp
  have hq := Chapter01.triangleVolumeLoadQuadrature (k := 0) (r := 1)
    Quadrature.isExactOn_centroid A B C h hdeg (totalDegree_bary i)
  have hone (x : V₂) : Chapter01.triangleMappedPolynomial A B C h 1 x = 1 := by
    simp [Chapter01.triangleMappedPolynomial, evalBasis_basisFun]
  have h0 (x : Fin 2 → ℝ) : eval x (bary (0 : Fin 3)) = 1 - (x 0 + x 1) := by
    change eval x (1 - ∑ a : Fin 2, X a) = _
    simp [Fin.sum_univ_two]
  have h1 (x : Fin 2 → ℝ) : eval x (bary (1 : Fin 3)) = x 0 := eval_X _
  have h2 (x : Fin 2 → ℝ) : eval x (bary (2 : Fin 3)) = x 1 := eval_X _
  fin_cases i <;> simp [hone, h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one] at hq <;>
    exact hq.trans (by ring)

/-- Vertices of the six triangles touching an interior node. The center
is $(1,1)$ in the indices of the $3\times3$ patch. Each triangle has its
right-angle vertex first and unit legs in signed coordinate directions. -/
def p1TrianglePatchVertices : Fin 6 → Fin 3 → Fin 3 × Fin 3 :=
  ![![(1,1),(2,1),(1,2)], ![(0,1),(1,1),(0,2)], ![(1,2),(0,2),(1,1)],
    ![(1,0),(2,0),(1,1)], ![(2,1),(1,1),(2,0)], ![(1,1),(0,1),(1,0)] ]

private def p1PatchGradient (t : Fin 6) (p : Fin 3 × Fin 3) (d : Fin 2) : ℝ :=
  let sign : ℝ := (![1, 1, -1, 1, -1, -1] : Fin 6 → ℝ) t
  let v := p1TrianglePatchVertices t
  sign * (if p = v 0 then -1 else if p = v (if d = 0 then 1 else 2) then 1 else 0)

/-- The uniform northwest–southeast P₁ patch row from Fig. 6.15.
For unit reference gradients $g$ and $b$ of trial and test hats, diffusion
has cell factor $g\cdot b/2$, convection $h(w\cdot g)/6$, and stabilization
$\delta(w\cdot g)(w\cdot b)/2$. Absent vertices contribute zero. -/
noncomputable def p1ConvectionDiffusionMolecule (h ε wx wy δ : ℝ) (x y : Fin 3) : ℝ :=
  ∑ t : Fin 6,
    let g := p1PatchGradient t (x,y)
    let b := p1PatchGradient t (1,1)
    (ε/2) * (g 0*b 0 + g 1*b 1) + (h/6) * (wx*g 0 + wy*g 1) +
      (δ/2) * (wx*g 0 + wy*g 1) * (wx*b 0 + wy*b 1)

/-- The affine-triangle patch contributions give all entries in Fig. 6.15. -/
theorem p1ConvectionDiffusionMolecule_eq (h ε wx wy δ : ℝ) (x y : Fin 3) :
    p1ConvectionDiffusionMolecule h ε wx wy δ x y =
      ε * (!![0,-1,0; -1,4,-1; 0,-1,0] : Matrix (Fin 3) (Fin 3) ℝ) y x +
      (h/6) * (!![0,-(wx+2*wy),wx-wy; -(2*wx+wy),0,2*wx+wy;
        -wx+wy,wx+2*wy,0] : Matrix (Fin 3) (Fin 3) ℝ) y x +
      δ * (!![0,-(wx*wy+wy^2),wx*wy;
        -(wx^2+wx*wy),2*(wx^2+wy^2+wx*wy),-(wx^2+wx*wy);
        wx*wy,-(wx*wy+wy^2),0] : Matrix (Fin 3) (Fin 3) ℝ) y x := by
  fin_cases x <;> fin_cases y <;>
    norm_num [p1ConvectionDiffusionMolecule, p1PatchGradient, p1TrianglePatchVertices,
      Fin.sum_univ_succ] <;> ring

end TrianglePatch


section SquareModes

private theorem verticalMolecule_east_eq_west {h : ℝ} (hh : h ≠ 0) (ε δ : ℝ)
    (j : Fin 3) :
    convectionDiffusionMolecule h ε 0 1 δ 2 j = convectionDiffusionMolecule h ε 0 1 δ 0 j := by
  fin_cases j <;> simp [diffusionConvectionTensorStencil hh]

/-- Separation of a full nine-point row on the product of a horizontal sine
and a vertical sequence. This includes the supplied boundary nodal values. -/
theorem q1GridRow_sineMode {h : ℝ} (hh : h ≠ 0) (ε δ angle : ℝ)
    (u : ℕ → ℝ) {x y : ℕ} (hx : 0 < x) :
    q1GridRow h ε δ (fun x' y' => Real.sin ((x' : ℝ) * angle) * u y') x y =
      Real.sin ((x : ℝ) * angle) *
        (q1VerticalMode h ε δ (Real.cos angle)).applyRecurrence u (y-1) := by
  have hs : Real.sin (((x-1 : ℕ) : ℝ)*angle) +
      Real.sin (((x+1 : ℕ) : ℝ)*angle) = 2 * Real.cos angle * Real.sin ((x : ℝ)*angle) := by
    rw [Nat.cast_sub hx, Nat.cast_one, Nat.cast_add, Nat.cast_one,
      sub_mul, add_mul, one_mul, Real.sin_sub, Real.sin_add]
    ring
  let b (j : Fin 3) := convectionDiffusionMolecule h ε 0 1 δ 1 j +
    2 * Real.cos angle * convectionDiffusionMolecule h ε 0 1 δ 0 j
  have hrow (j : Fin 3) :
      (∑ i : Fin 3, convectionDiffusionMolecule h ε 0 1 δ i j *
        (Real.sin (((x-1+i : ℕ) : ℝ)*angle) * u (y-1+j))) =
      b j * Real.sin ((x : ℝ)*angle) * u (y-1+j) := by
    have hx₁ : x-1+1 = x := by omega
    have hx₂ : x-1+2 = x+1 := by omega
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
    rw [hx₁, hx₂, verticalMolecule_east_eq_west hh]
    dsimp only [b]
    linear_combination convectionDiffusionMolecule h ε 0 1 δ 0 j * u (y-1+j) * hs
  unfold q1GridRow
  simp_rw [hrow]
  rw [q1VerticalMode_of_molecule hh]
  simp only [VerticalMode.applyRecurrence, Fin.sum_univ_three,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
  dsimp only [b]
  ring

/-- Theorem 6.16. On every square grid with an interior node, supercritical
mesh Péclet number admits data for which the first vertical line strictly
alternates about zero. The top values here excite the first sine mode. The
bottom and both characteristic sides have zero values. -/
theorem theorem_6_16 {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hPe : 1 < AdvectionDiffusion.localPeclet 1 (1 / (k : ℝ)) ε) :
    ∃ g u, IsQ1VerticalGridSolution k ε 0 g u ∧
      (∀ x, g x 0 = 0) ∧ (∀ y, g 0 y = 0 ∧ g k y = 0) ∧
      ∀ m, 0 < m → m ≤ k → 0 < (-1 : ℝ)^m * (-1 : ℝ)^k * u 1 m := by
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk₁ : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  let h := 1 / (k : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  let angle := Real.pi / (k : ℝ)
  have ha : 0 < angle := by dsimp [angle]; positivity
  have hap : angle < Real.pi := by
    dsimp [angle]
    exact (div_lt_iff₀ hk₀).mpr (by nlinarith [mul_lt_mul_of_pos_left hk₁ Real.pi_pos])
  let c := Real.cos angle
  have hc₁ : -1 < c := by
    change -1 < Real.cos angle
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi ha.le le_rfl hap
  have hc₂ : c < 1 := by
    change Real.cos angle < 1
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hap.le ha
  have hscale : ε < h/2 := by
    unfold AdvectionDiffusion.localPeclet at hPe
    rw [abs_one, one_mul, lt_div_iff₀ (by positivity : 0 < 2*ε)] at hPe
    dsimp [h]
    linarith
  let a := q1VerticalMode h ε 0 c
  have hu : 0 < a.upper := by
    change 0 < (q1VerticalMode h ε 0 c).upper
    rw [q1VerticalMode_upper_eq _ _ _ _ (by linarith)]
    apply mul_pos (by linarith)
    linarith [(streamlineDiffusionCriticalBounds (h := h) hε hc₁ hc₂).1]
  have hm : 0 < a.diagonal := q1VerticalMode_diagonal_pos hε le_rfl hc₁ hc₂
  have hd : 0 < a.discriminant := q1VerticalMode_discriminant_pos hh hε le_rfl hc₁ hc₂
  let s := (verticalModeRoots a).1
  let r := (verticalModeRoots a).2
  obtain ⟨hr,hdom⟩ := a.root_dominance hu hm hd
  have hpow : s^k ≠ r^k := by
    intro he
    have hl := pow_lt_pow_left₀ hdom (abs_nonneg s) (show k ≠ 0 by omega)
    rw [← abs_pow, ← abs_pow, he] at hl
    exact (lt_irrefl _) hl
  obtain ⟨h₁,h₂⟩ := verticalModeRoots_spec a hu.ne' hd.le
  let G := (verticalModeBoundaryFunctions s r k).1
  have hsol : G 0 = 0 ∧ G k = 1 ∧ ∀ m, a.applyRecurrence G m = 0 := by
    simpa [G] using lemma_6_14 a h₁ h₂ hpow 0 0 1
  let g := fun x y : ℕ => if y=k then Real.sin ((x : ℝ)*angle) else 0
  let u := fun x y : ℕ => Real.sin ((x : ℝ)*angle) * G y
  have hkSin : Real.sin ((k : ℝ)*angle) = 0 := by
    dsimp [angle]
    rw [show (k : ℝ) * (Real.pi / (k : ℝ)) = Real.pi by field_simp, Real.sin_pi]
  have hk' : 0 ≠ k := by omega
  refine ⟨g,u,⟨?_,?_⟩,?_,?_,?_⟩
  · intro x _ y _ hb
    rcases hb with hx | hx | hy | hy
    · subst x; simp [g, u]
    · subst x; simp [g, u, hkSin]
    · subst y; simp [g, u, hk', hsol.1]
    · subst y; simp [g, u, hsol.2.1]
  · intro x y hx _ _ _
    change q1GridRow h ε 0 u x y = 0
    rw [q1GridRow_sineMode hh.ne' ε 0 angle G hx]
    change Real.sin ((x : ℝ)*angle) * a.applyRecurrence G (y-1) = 0
    rw [hsol.2.2, mul_zero]
  · intro x; simp [g, hk']
  · intro y; simp [g, hkSin]
  · intro m hm' _
    have hG := verticalModeBoundaryFunctions_alternates hr hdom hm' (show 0 < k by omega)
    have hsin := Real.sin_pos_of_pos_of_lt_pi ha hap
    have he : (-1 : ℝ)^m * (-1 : ℝ)^k * u 1 m =
        Real.sin angle * ((-1 : ℝ)^m * (-1 : ℝ)^k * G m) := by dsimp [u]; norm_num; ring
    rw [he]
    exact mul_pos hsin hG

end SquareModes

/-- The high horizontal modes exhibit strict alternating signs in the top-boundary response. -/
theorem highMode_alternating_top_response {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    {n : ℕ} (i : Fin n) (hi : 2 * (n + 1) < 3 * ((i : ℕ) + 1)) :
    let a := q1VerticalMode h ε 0 (interiorSineCosine i)
    let s := (verticalModeRoots a).1
    let r := (verticalModeRoots a).2
    ∀ m, 0 < m → 0 < (-1 : ℝ)^m * (-1 : ℝ)^(n+1) *
      (verticalModeBoundaryFunctions s r (n+1)).1 m := by
  dsimp only
  let t := (((i : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  have ht := Matrix.angle_pos n i
  have hπ := Matrix.angle_lt_pi n i
  have hc₁ : -1 < interiorSineCosine i := by
    change -1 < Real.cos t
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi ht.le le_rfl hπ
  have hc₂ : interiorSineCosine i < 1 := by
    change Real.cos t < 1
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le ht
  have hex : ∃ r, r < 0 ∧ (q1VerticalMode h ε 0 (interiorSineCosine i)).characteristic r = 0 :=
    lemma_6_15 hh hε i hi
  have hcrit := (lemma_6_17 hh hε le_rfl hc₁ hc₂).mp hex
  have hU : 0 < (q1VerticalMode h ε 0 (interiorSineCosine i)).upper := by
    rw [q1VerticalMode_upper_eq _ _ _ _ (by linarith)]
    exact mul_pos (by linarith) (sub_pos.mpr hcrit)
  obtain ⟨hr, hdom⟩ := (q1VerticalMode h ε 0 (interiorSineCosine i)).root_dominance hU
    (q1VerticalMode_diagonal_pos hε le_rfl hc₁ hc₂)
    (q1VerticalMode_discriminant_pos hh hε le_rfl hc₁ hc₂)
  intro m hm
  exact verticalModeBoundaryFunctions_alternates hr hdom hm (Nat.succ_pos n)

end ElmanSilvesterWathen.Chapter06
