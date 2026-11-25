/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.BlockDiagonal
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleVertexPaths
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementMassConservation
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section03

/-! # Checkerboard pressure on Cartesian Q₁–P₀ grids -/

namespace ElmanSilvesterWathen.Chapter03

section BlockNormalization

open Matrix
open scoped Matrix

noncomputable section

/-- Equation (3.86) for an assembled grid of four-cell patches. For a
checkerboard vector in the kernel of the unstabilized Schur matrix, the
ideal jump shifts that vector by precisely the block pressure mass. -/
theorem q1p0IdealJumpStabilization_checkerboard_grid
    {J : Type*} [Fintype J] [DecidableEq J] (a c : J → ℝ)
    (S : Matrix (Σ _ : J, Fin 4) (Σ _ : J, Fin 4) ℝ) :
    let p : (Σ _ : J, Fin 4) → ℝ := fun j => c j.1 * q1p0PressureModes 1 j.2
    let C := (1 / 4 : ℝ) • Matrix.blockDiagonal' (fun j => q1p0JumpStabilization (a j))
    let Q := Matrix.diagonal (fun j : Σ _ : J, Fin 4 => a j.1)
    S *ᵥ p = 0 → (S + C) *ᵥ p = Q *ᵥ p := by
  dsimp only
  intro hp
  rw [Matrix.add_mulVec, hp, zero_add, Matrix.smul_mulVec]
  funext j
  rcases j with ⟨j, i⟩
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.blockDiagonal'_mulVec]
  have hloc :
      (q1p0JumpStabilization (a j) *ᵥ (c j • q1p0PressureModes 1)) i =
        c j * (4 * a j * q1p0PressureModes 1 i) := by
    rw [Matrix.mulVec_smul, q1p0JumpStabilization_mulVec_modes]
    rfl
  change (1 / 4 : ℝ) *
      (q1p0JumpStabilization (a j) *ᵥ (c j • q1p0PressureModes 1)) i = _
  rw [hloc, Matrix.mulVec_diagonal]
  ring

/-- The normalized checkerboard Rayleigh quotient in Equation (3.86)
equals one for every nonzero checkerboard vector in the Schur kernel. -/
theorem q1p0IdealJumpStabilization_checkerboard_grid_rayleigh
    {J : Type*} [Fintype J] [DecidableEq J] (a c : J → ℝ) (ha : ∀ j, 0 < a j)
    (S : Matrix (Σ _ : J, Fin 4) (Σ _ : J, Fin 4) ℝ) :
    let p : (Σ _ : J, Fin 4) → ℝ := fun j => c j.1 * q1p0PressureModes 1 j.2
    let C := (1 / 4 : ℝ) • Matrix.blockDiagonal' (fun j => q1p0JumpStabilization (a j))
    let Q := Matrix.diagonal (fun j : Σ _ : J, Fin 4 => a j.1)
    p ≠ 0 → S *ᵥ p = 0 → (p ⬝ᵥ ((S + C) *ᵥ p)) / (p ⬝ᵥ (Q *ᵥ p)) = 1 := by
  intro p C Q hp₀ hp
  have hQ : Q.PosDef := Matrix.posDef_diagonal_iff.2 fun j => ha j.1
  have hden : 0 < p ⬝ᵥ (Q *ᵥ p) := by
    simpa using hQ.dotProduct_mulVec_pos hp₀
  rw [q1p0IdealJumpStabilization_checkerboard_grid a c S hp, div_self hden.ne']

end
end BlockNormalization

section CartesianStencil

/-- The cellwise alternating-sign pressure on a rectangular Cartesian grid. -/
def q1p0CartesianCheckerboard (nx ny : ℕ) :
    Fin (nx + 1) × Fin (ny + 1) → ℝ :=
  fun c => (-1 : ℝ) ^ (c.1.val + c.2.val)

/-- The transpose divergence stencil evaluated at the interior Q₁ velocity
nodes of a constant-width, constant-height Cartesian grid. -/
noncomputable def q1p0CartesianPressureTranspose {nx ny : ℕ} (hx hy : ℝ)
    (p : Fin (nx + 1) × Fin (ny + 1) → ℝ) :
    Fin nx × Fin ny → Fin 2 → ℝ := fun ⟨i, j⟩ =>
  let sw := p (i.castSucc, j.castSucc)
  let se := p (i.succ, j.castSucc)
  let nw := p (i.castSucc, j.succ)
  let ne := p (i.succ, j.succ)
  ![hy / 2 * (sw + nw - se - ne), hx / 2 * (sw + se - nw - ne)]

/-- The horizontal and vertical rows cancel the alternating pressure
at every interior node. Hence it is invisible to the unstabilized
enclosed Cartesian divergence transpose. -/
theorem q1p0CartesianPressureTranspose_checkerboard {nx ny : ℕ} (hx hy : ℝ) :
    q1p0CartesianPressureTranspose hx hy (q1p0CartesianCheckerboard nx ny) = 0 := by
  funext v a
  rcases v with ⟨i, j⟩
  fin_cases a
  all_goals
    simp [q1p0CartesianPressureTranspose, q1p0CartesianCheckerboard, pow_add,
      Fin.val_castSucc, Fin.val_succ]

/-- Within every four-cell block of a Cartesian checkerboard, ordered
counterclockwise from the southwest cell, the pressure is the local
checkerboard mode used by the ideal jump block. -/
theorem q1p0CartesianCheckerboard_block (i j : ℕ) (k : Fin 4) :
    let offsets : Fin 4 → ℕ × ℕ := ![(0, 0), (1, 0), (1, 1), (0, 1)]
    let (dx, dy) := offsets k
    (-1 : ℝ) ^ ((2 * i + dx) + (2 * j + dy)) = q1p0PressureModes 1 k := by
  have hi : (-1 : ℝ) ^ (2 * i) = 1 := by rw [pow_mul]; norm_num [pow_two]
  have hj : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num [pow_two]
  fin_cases k <;> norm_num [q1p0PressureModes, pow_add, hi, hj]

end CartesianStencil

section PhysicalPressure

open Chapter01 EuclideanSpace MeasureTheory Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

private theorem alternating_neighbors_eq_zero {n : ℕ} (f : Fin (n + 2) → ℝ)
    (h0 : f 0 = 0) (hN : f (Fin.last (n + 1)) = 0) :
    (∑ j : Fin (n + 1), (-1 : ℝ) ^ j.val * (f j.castSucc + f j.succ)) = 0 := by
  let g (j : Fin (n + 2)) := (-1 : ℝ) ^ j.val * f j
  have hL : (∑ j : Fin (n + 1), g j.castSucc) = ∑ j : Fin (n + 2), g j := by
    have he := Fin.sum_univ_castSucc g
    have hl : g (Fin.last (n + 1)) = 0 := by simp [g, hN]
    rw [hl, add_zero] at he
    exact he.symm
  have hR : (∑ j : Fin (n + 1), g j.succ) = ∑ j : Fin (n + 2), g j := by
    have he := Fin.sum_univ_succ g
    have hl : g 0 = 0 := by simp [g, h0]
    rw [hl, zero_add] at he
    exact he.symm
  have he (j : Fin (n + 1)) :
      (-1 : ℝ) ^ j.val * (f j.castSucc + f j.succ) = g j.castSucc - g j.succ := by
    simp only [g, Fin.val_castSucc, Fin.val_succ, pow_succ]
    ring
  simp only [he, Finset.sum_sub_distrib, hL, hR, sub_self]

set_option maxHeartbeats 4200000 in
-- The physical cell rows are rearranged over the two Cartesian directions.
/-- The alternating pressure on a fitted constant-width, constant-height
Cartesian grid does no work against any enclosed Q₁ nodal velocity.
The corner hypothesis identifies the four actual physical vertices. -/
theorem stokesQ1P0CartesianCheckerboard_pressureForm_eq_zero
    {D : Opens V} {nx ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (Fin (nx + 1) × Fin (ny + 1)))
    (R : PoissonRectangleSideRefinement M)
    (P : Fin (nx + 2) → Fin (ny + 2) → V)
    {hx hy : ℝ}
    (hw : ∀ i, (M.cells i).width = hx) (hh : ∀ i, (M.cells i).height = hy)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)
    (v : Fin 2 → V → ℝ)
    (hbₓ : ∀ j, v 1 (P 0 j) = 0 ∧ v 1 (P (Fin.last (nx + 1)) j) = 0)
    (hbᵧ : ∀ i, v 0 (P i 0) = 0 ∧ v 0 (P i (Fin.last (ny + 1))) = 0) :
    stokesPressureForm D (stokesRectanglePZeroExpansion M (q1p0CartesianCheckerboard nx ny))
      (WithLp.toLp 2 fun k => M.q1Interp (v k)) = 0 := by
  let U : StokesVelocity D := WithLp.toLp 2 fun k => M.q1Interp (v k)
  let X (i : Fin (nx + 1)) (j : Fin (ny + 2)) := v 0 (P i.succ j) - v 0 (P i.castSucc j)
  let Y (j : Fin (ny + 1)) (i : Fin (nx + 2)) := v 1 (P i j.succ) - v 1 (P i j.castSucc)
  have hX (i : Fin (nx + 1)) :
      (∑ j : Fin (ny + 1), (-1 : ℝ) ^ j.val * (X i j.castSucc + X i j.succ)) = 0 :=
    alternating_neighbors_eq_zero (X i)
      (by simp [X, (hbᵧ i.succ).1, (hbᵧ i.castSucc).1])
      (by simp [X, (hbᵧ i.succ).2, (hbᵧ i.castSucc).2])
  have hY (j : Fin (ny + 1)) :
      (∑ i : Fin (nx + 1), (-1 : ℝ) ^ i.val * (Y j i.castSucc + Y j i.succ)) = 0 :=
    alternating_neighbors_eq_zero (Y j)
      (by simp [Y, (hbₓ j.succ).1, (hbₓ j.castSucc).1])
      (by simp [Y, (hbₓ j.succ).2, (hbₓ j.castSucc).2])
  have hlen (i : Fin (nx + 1) × Fin (ny + 1)) (a : Fin 4) :
      ‖(M.cells i).vertex (PoissonRectangle.edgeEnd a) -
        (M.cells i).vertex (PoissonRectangle.edgeStart a)‖ =
        poissonRectangleSideLength (M.cells i) a := by
    rw [poissonRectangle_side_chord_eq_tangent, norm_smul, Real.norm_eq_abs,
      abs_of_pos (poissonRectangleSideLength_pos _ _)]
    simp [EuclideanSpace.single]
  have hrows (i : Fin (nx + 1)) (j : Fin (ny + 1)) :
      (∫ x in ((M.cells (i, j)).cell : Set V), stokesDivergence D U x) =
        hy / 2 * (X i j.castSucc + X i j.succ) +
        hx / 2 * (Y j i.castSucc + Y j i.succ) := by
    rw [stokesRectangleQ1_integral_divergence_eq_nodalFlux M R (i, j) v]
    simp only [hlen]
    norm_num [Fin.sum_univ_succ, poissonRectangleSideNormalSign, poissonRectangleSideLength,
      poissonRectangleSideTangent, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
      hcorner, hw, hh, X, Y, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    ring
  change stokesPressureForm D
    (stokesRectanglePZeroExpansion M (q1p0CartesianCheckerboard nx ny)) U = _
  rw [stokesRectanglePZeroExpansion_apply]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    stokesRectanglePressureBasis_pressureForm_eq_cellIntegral]
  rw [Fintype.sum_prod_type]
  have hsplit (i : Fin (nx + 1)) (j : Fin (ny + 1)) :=
    mul_add (((-1 : ℝ) ^ i.val) * (-1) ^ j.val)
      (hy / 2 * (X i j.castSucc + X i j.succ)) (hx / 2 * (Y j i.castSucc + Y j i.succ))
  simp only [hrows, q1p0CartesianCheckerboard, pow_add, hsplit, Finset.sum_add_distrib]
  have hfirst (i : Fin (nx + 1)) :
      (∑ j : Fin (ny + 1), ((-1 : ℝ) ^ i.val * (-1) ^ j.val) *
        (hy / 2 * (X i j.castSucc + X i j.succ))) = 0 := by
    calc
      _ = ((-1 : ℝ) ^ i.val * (hy / 2)) *
          (∑ j : Fin (ny + 1), (-1 : ℝ) ^ j.val * (X i j.castSucc + X i j.succ)) := by
        rw [Finset.mul_sum]
        congr 1
        funext j
        ring
      _ = 0 := by rw [hX, mul_zero]
  have hsecond (j : Fin (ny + 1)) :
      (∑ i : Fin (nx + 1), ((-1 : ℝ) ^ i.val * (-1) ^ j.val) *
        (hx / 2 * (Y j i.castSucc + Y j i.succ))) = 0 := by
    calc
      _ = ((-1 : ℝ) ^ j.val * (hx / 2)) *
          (∑ i : Fin (nx + 1), (-1 : ℝ) ^ i.val * (Y j i.castSucc + Y j i.succ)) := by
        rw [Finset.mul_sum]
        congr 1
        funext i
        ring
      _ = 0 := by rw [hY, mul_zero]
  have hYsum : (∑ i : Fin (nx + 1), ∑ j : Fin (ny + 1),
      ((-1 : ℝ) ^ i.val * (-1) ^ j.val) * (hx / 2 * (Y j i.castSucc + Y j i.succ))) = 0 := by
    calc
      _ = ∑ j : Fin (ny + 1), ∑ i : Fin (nx + 1),
          ((-1 : ℝ) ^ i.val * (-1) ^ j.val) * (hx / 2 * (Y j i.castSucc + Y j i.succ)) :=
        Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun j _ => hsecond j
  rw [hYsum, add_zero]
  exact Finset.sum_eq_zero fun i _ => hfirst i

/-- With at least two columns, the physical checkerboard pressure is
independent of the hydrostatic mode represented by constant cell data. -/
theorem stokesQ1P0CartesianCheckerboard_ne_constant
    {D : Opens V} {nx ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (Fin (nx + 2) × Fin (ny + 1))) (c : ℝ) :
    stokesRectanglePZeroExpansion M (q1p0CartesianCheckerboard (nx + 1) ny) ≠
      c • stokesRectanglePZeroExpansion M (fun _ => 1) := by
  intro h
  have h₀ := congrArg (stokesRectanglePressureMean M (0, 0)) h
  have h₁ := congrArg (stokesRectanglePressureMean M (1, 0)) h
  simp only [map_smul, smul_eq_mul, stokesRectanglePZeroExpansion_mean, mul_one] at h₀ h₁
  norm_num [q1p0CartesianCheckerboard] at h₀ h₁
  linarith

end
end PhysicalPressure

end ElmanSilvesterWathen.Chapter03
