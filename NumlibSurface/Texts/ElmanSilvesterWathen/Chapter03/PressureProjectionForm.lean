/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PressureApproximation

/-!
# Elman, Silvester and Wathen, Chapter 3: Physical pressure fluctuation and projection stabilization

This module accompanies Chapter 3 of [elman2014finite]. The mean-free pressure projector associated
with the fitted fine cells.
-/

open ContinuousLinearMap MeasureTheory TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I : Type*} [Fintype I]
  (M : PoissonRectangleQ1Mesh Ω I)

local notation "P" => StokesPressure Ω
local notation "μ[" D "]" => volume.restrict (D : Set V)

/-- The mean-free pressure projector associated with the fitted fine cells. -/
def stokesRectanglePressureFluctuation : P →L[ℝ] P :=
  ContinuousLinearMap.id ℝ P - stokesRectanglePZeroProjection M

/-- Orthogonal removal of the fine-cell means is a contraction. -/
theorem stokesRectanglePressureFluctuation_norm_le (p : P) :
    ‖stokesRectanglePressureFluctuation M p‖ ≤ ‖p‖ := by
  let Q := (stokesRectanglePZeroExpansion M).range
  change ‖p - Q.starProjection p‖ ≤ ‖p‖
  rw [← Q.starProjection_orthogonal_val]
  exact Qᗮ.norm_starProjection_apply_le p

/-- The pressure projection stabilization of (3.135) as a bounded
bilinear form on the physical square-integrable pressures. -/
def stokesRectanglePressureProjectionForm : P →L[ℝ] P →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (stokesRectanglePressureFluctuation M)
    (stokesRectanglePressureFluctuation M)

/-- The pressure projection form pairs the mean-zero fluctuations of $p$ and $q$ in $L^2$. -/
theorem stokesRectanglePressureProjectionForm_apply (p q : P) :
    stokesRectanglePressureProjectionForm M p q =
      ⟪stokesRectanglePressureFluctuation M p, stokesRectanglePressureFluctuation M q⟫_ℝ := rfl

/-- The projection energy is the squared norm of the pressure fluctuation. -/
theorem stokesRectanglePressureProjectionForm_self (p : P) :
    stokesRectanglePressureProjectionForm M p p =
      ‖p - stokesRectanglePZeroProjection M p‖ ^ 2 := by
  rw [stokesRectanglePressureProjectionForm_apply, real_inner_self_eq_norm_sq]
  rfl

/-- The consistency bound uses only the fluctuation of the first
pressure and the full norm of the second. -/
theorem stokesRectanglePressureProjectionForm_abs_le (p q : P) :
    |stokesRectanglePressureProjectionForm M p q| ≤
      ‖p - stokesRectanglePZeroProjection M p‖ * ‖q‖ := by
  rw [stokesRectanglePressureProjectionForm_apply]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (stokesRectanglePressureFluctuation_norm_le M q) (norm_nonneg _))

/-- The bounded bilinear form agrees with the book's sum of physical
mean-free pressure integrals, including for discontinuous pressures. -/
theorem stokesRectanglePressureProjectionForm_eq_integrals (p q : P) :
    stokesRectanglePressureProjectionForm M p q =
      stokesPressureProjectionStabilization (fun i => μ[(M.cells i).cell]) p q := by
  let f := stokesRectanglePressureFluctuation M p
  let g := stokesRectanglePressureFluctuation M q
  let T (i : I) := (M.cells i).cell
  change ⟪f, g⟫_ℝ = _
  rw [L2.inner_eq_integral_mul, ← setIntegral_congr_set M.ae_union]
  have hI : IntegrableOn (fun x : V => f x * g x) (Ω : Set V) :=
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  change (∫ x in ⋃ j, (T j : Set V), f x * g x) = _
  rw [integral_iUnion_fintype (fun j => (T j).isOpen.measurableSet) M.pairwise_disjoint
    (fun j => hI.mono_set (M.cell_le j))]
  unfold stokesPressureProjectionStabilization
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmean (u : P) : stokesCellPressureMean μ[T j] u = stokesRectanglePressureMean M j u := by
    rw [stokesCellPressureMean, stokesRectanglePressureMean_apply,
      poissonRectangle_measureReal_cell]
  have hae (u : P) :
      (stokesRectanglePressureFluctuation M u : V → ℝ) =ᵐ[μ[T j]]
        (fun x => u x - stokesCellPressureMean μ[T j] u) := by
    have hs := ae_mono (Measure.restrict_mono (M.cell_le j) le_rfl)
      (Lp.coeFn_sub u (stokesRectanglePZeroProjection M u))
    filter_upwards [hs, stokesRectanglePZeroProjection_ae_eq_cell M u j] with x hx h₂
    change (u - stokesRectanglePZeroProjection M u) x = _
    rw [hx, Pi.sub_apply, h₂, hmean]
  exact integral_congr_ae ((hae p).mul (hae q))

end
end ElmanSilvesterWathen.Chapter03
