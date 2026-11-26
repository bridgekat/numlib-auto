/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCartesianOutletDivergenceLower
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCartesianRectangularOutlet
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesSchurCoefficientBounds

/-! # Lower spectral bounds for a fitted rectangular grid with a free right side -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Matrix TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

private theorem min_sq_mul_aspect {hx hy : ℝ} (hₓ : 0 < hx) (hᵧ : 0 < hy) :
    min hx hy ^ 2 * max (hy / hx) (hx / hy) = hx * hy := by
  rcases le_total hx hy with h | h
  · have hr : hx / hy ≤ hy / hx := (div_le_div_iff₀ hᵧ hₓ).2
      (by simpa only [pow_two] using pow_le_pow_left₀ hₓ.le h 2)
    rw [min_eq_left h, max_eq_left hr]
    field_simp [hₓ.ne']
  · have hr : hy / hx ≤ hx / hy := (div_le_div_iff₀ hₓ hᵧ).2
      (by simpa only [pow_two] using pow_le_pow_left₀ hᵧ.le h 2)
    rw [min_eq_right h, max_eq_right hr]
    field_simp [hᵧ.ne']

variable {D : Opens V} {n ny : ℕ}
  (M : PoissonRectangleQ1Mesh D (CartesianOutletCellIndex n ny))
  (R : PoissonRectangleSideRefinement M)
  (P : Fin (n + 2) → Fin (ny + 2) → V)
  (hP : Function.Injective (fun z : Fin (n + 2) × Fin (ny + 2) => P z.1 z.2))
  {hx hy : ℝ} (hₓ : 0 < hx) (hᵧ : 0 < hy)
  (hw : ∀ i, (M.cells i).width = hx) (hh : ∀ i, (M.cells i).height = hy)
  (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
    ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)

local notation "A" => stokesQ1P0CartesianOutletVelocity M P
local notation "B" => stokesQ1P0CartesianOutletDivergence M P
local notation "S" => stokesPressureSchur A B
local notation "Q" => stokesQ1P0CartesianRectangularMass n ny hx hy

include R hP hₓ hᵧ hw hh hcorner

set_option maxHeartbeats 1600000 in
-- Relate the coefficient estimate to the physical pressure mass on every cell.
/-- The full rectangular Schur form is bounded below by the pressure mass
times the squared inverse column count and squared inverse aspect factor.
The right side is free and the top, bottom and left sides are essential. -/
theorem stokesQ1P0CartesianOutletSchur_quadratic_lower
    (hny : 0 < ny) (p : CartesianOutletCellIndex n ny → ℝ) :
    let ρ := max (hy / hx) (hx / hy)
    (1 / (8 * ρ ^ 2 * ((n : ℝ) + 1) ^ 2)) * (p ⬝ᵥ (Q *ᵥ p)) ≤ p ⬝ᵥ (S *ᵥ p) := by
  intro ρ
  let w := (n : ℝ) + 1
  let α := min hx hy
  let g := Bᵀ *ᵥ p
  have hρ : 0 < ρ := (div_pos hᵧ hₓ).trans_le (le_max_left _ _)
  have hpos : 0 < w := by dsimp only [w]; positivity
  have h₁ := stokesQ1P0CartesianOutletDivergence_transpose_sq_lower
    M R P hP hw hh hcorner hny hₓ hᵧ p
  have h₂ := stokesPressureSchur_ge_transpose_of_velocityUpper
    (stokesQ1P0CartesianOutletVelocity_posDef_rectangular M P hP hcorner) B
    (mul_pos (by norm_num : (0 : ℝ) < 4) hρ)
    (stokesQ1P0CartesianOutletVelocity_coeffBound_rectangular M P hP hₓ hᵧ hw hh hcorner) p
  have hmass : p ⬝ᵥ (Q *ᵥ p) = (hx * hy) * (p ⬝ᵥ p) := by
    rw [stokesQ1P0CartesianRectangularMass, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  calc
    _ = ((α ^ 2 / (2 * w ^ 2)) * (p ⬝ᵥ p)) / (4 * ρ) := by
      rw [hmass, ← min_sq_mul_aspect hₓ hᵧ]
      change 1 / (8 * ρ ^ 2 * w ^ 2) * (α ^ 2 * ρ * (p ⬝ᵥ p)) = _
      field_simp [hρ.ne', hpos.ne']
      ring
    _ ≤ (g ⬝ᵥ g) / (4 * ρ) := div_le_div_of_nonneg_right h₁ (by positivity)
    _ ≤ _ := h₂

/-- Every eigenvalue of the actual congruent rectangular outlet pencil
has the same explicit positive lower bound. -/
theorem stokesQ1P0CartesianOutletSchur_eigenvalue_lower
    (hny : 0 < ny) {t : ℝ} (ht : t ∈ pencilSpectrum S Q) :
    let ρ := max (hy / hx) (hx / hy)
    1 / (8 * ρ ^ 2 * ((n : ℝ) + 1) ^ 2) ≤ t := by
  intro ρ
  obtain ⟨p, hp, he⟩ := (mem_pencilSpectrum_iff_exists S Q t).mp ht
  have hQ : (Q).PosDef := Matrix.PosDef.one.smul (mul_pos hₓ hᵧ)
  have hmass : 0 < p ⬝ᵥ (Q *ᵥ p) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hp
  have h := stokesQ1P0CartesianOutletSchur_quadratic_lower M R P hP hₓ hᵧ hw hh hcorner hny p
  change (1 / (8 * ρ ^ 2 * ((n : ℝ) + 1) ^ 2)) * (p ⬝ᵥ (Q *ᵥ p)) ≤ p ⬝ᵥ (S *ᵥ p) at h
  rw [he, dotProduct_smul, smul_eq_mul] at h
  exact (mul_le_mul_iff_left₀ hmass).mp h

/-- On aligned grids the lowest $k-1$ eigenvalues with a free right side have
two-sided quadratic bounds in the inverse number of columns. -/
theorem remark_3_31_rectangularOutlet_tentEnvelope_quadratic {k r : ℕ}
    (hny : 0 < ny) (hgrid : n + 1 = k * (4 * r)) (hk : 2 ≤ k) (hr : 0 < r) :
    have hn : n ≠ 0 := by
      have hmin : 4 * r ≤ k * (4 * r) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    let hS := stokesQ1P0CartesianOutletSchur_posDef_rectangular hn hny.ne'
      M R P hP hₓ hᵧ hw hh hcorner
    let hQ : (Q).PosDef := Matrix.PosDef.one.smul (mul_pos hₓ hᵧ)
    let ρ := max (hy / hx) (hx / hy)
    let w := (n : ℝ) + 1
    ∃ i : Fin (Fintype.card (CartesianOutletCellIndex n ny)),
      i.val + (k - 1) = Fintype.card (CartesianOutletCellIndex n ny) ∧
        ∀ j, i ≤ j →
          (1 / (8 * ρ ^ 2 * w ^ 2)) ≤ pencilEigenvalues hS.1 hQ j ∧
            pencilEigenvalues hS.1 hQ j ≤ 48 * (k : ℝ) ^ 2 / w ^ 2 := by
  intro hn hS hQ ρ w
  obtain ⟨i, hi, _, hbound⟩ := remark_3_31_rectangularOutlet_tentEnvelope_lowEigenvalue
    hny.ne' hgrid hk hr M R P hP hₓ hᵧ hw hh hcorner
  refine ⟨i, hi, fun j hj => ⟨?_, ?_⟩⟩
  · have he : pencilEigenvalues hS.1 hQ j ∈ pencilSpectrum S Q := by
      rw [pencilSpectrum_eq_range_pencilEigenvalues hS.1 hQ]
      exact ⟨j, rfl⟩
    exact stokesQ1P0CartesianOutletSchur_eigenvalue_lower M R P hP hₓ hᵧ hw hh hcorner hny he
  · refine ((pencilEigenvalues_antitone hS.1 hQ hj).trans hbound).trans_eq ?_
    have hc : (n : ℝ) + 1 = (k : ℝ) * (4 * (r : ℝ)) := by exact_mod_cast hgrid
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    dsimp only [w]
    rw [hc]
    field_simp [hk'.ne', hr'.ne']
    ring

end

end ElmanSilvesterWathen.Chapter03
