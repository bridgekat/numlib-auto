/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.LinearAlgebra.Stationary.RegularSplitting
import Numlib.NumericalAnalysis.LinearAlgebra.Stationary.BlockConsistentlyOrdered
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareLineJacobi

/-!
# Elman, Silvester and Wathen, Chapter 7: The fine-grid sign pattern and regular square line splitting

This module accompanies Chapter 7 of [elman2014finite]. The square-grid constant-wind Galerkin
matrix with direct diffusion and no streamline term.
-/

open Filter Matrix Set
open scoped ENNReal Kronecker Topology

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 Chapter06

noncomputable section

local notation "V" => FlowSpace 2

/-- The square-grid constant-wind Galerkin matrix with direct diffusion and no streamline term. -/
def squareQ1LineMatrix (n : ℕ) (h ε : ℝ) (w : V) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  ε • poissonSquareQ1Stencil n + squareQ1TransportStencil n h w 0

private theorem tridiagonal_zero_of_square_offset_far {n : ℕ} {i j : Fin n}
    (hf : ¬ ((i : ℕ) ≤ (j : ℕ) + 1 ∧ (j : ℕ) ≤ (i : ℕ) + 1)) (a b c : ℝ) :
    tridiagonalToeplitz n a b c i j = 0 := by
  rw [tridiagonalToeplitz_apply]
  split_ifs <;> first | rfl | omega

/-- The physical streamline stencil has no entries beyond neighboring
grid coordinates, including when the stabilization is active. -/
theorem squareStreamlineStencil_zero_of_far {n : ℕ} (h ε : ℝ) (w : V) (δ : ℝ)
    {i j : Fin n × Fin n}
    (hfar : ¬ (((i.1 : ℕ) ≤ (j.1 : ℕ) + 1 ∧ (j.1 : ℕ) ≤ (i.1 : ℕ) + 1) ∧
      ((i.2 : ℕ) ≤ (j.2 : ℕ) + 1 ∧ (j.2 : ℕ) ≤ (i.2 : ℕ) + 1))) :
    (ε • poissonSquareQ1Stencil n + squareQ1TransportStencil n h w δ) i j = 0 := by
  have hij : i ≠ j := by rintro rfl; exact hfar (by omega)
  have hstiff : poissonSquareQ1Stencil n i j = 0 := by
    simp only [poissonSquareQ1Stencil_apply, hij, ite_false, hfar]
  have htrans : squareQ1TransportStencil n h w δ i j = 0 := by
    simp only [squareQ1TransportStencil, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    rcases not_and_or.mp hfar with hx | hy
    · have hxr : ¬ ((j.1 : ℕ) ≤ (i.1 : ℕ) + 1 ∧ (i.1 : ℕ) ≤ (j.1 : ℕ) + 1) :=
        fun h => hx h.symm
      simp only [tridiagonal_zero_of_square_offset_far hx,
        tridiagonal_zero_of_square_offset_far hxr, zero_mul, mul_zero, add_zero]
    · have hyr : ¬ ((j.2 : ℕ) ≤ (i.2 : ℕ) + 1 ∧ (i.2 : ℕ) ≤ (j.2 : ℕ) + 1) :=
        fun h => hy h.symm
      simp only [tridiagonal_zero_of_square_offset_far hy,
        tridiagonal_zero_of_square_offset_far hyr, mul_zero, add_zero]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hstiff, htrans, mul_zero, add_zero]

/-- The assembled Galerkin operator has no entries beyond neighboring grid coordinates. -/
theorem squareQ1LineMatrix_zero_of_far {n : ℕ} (h ε : ℝ) (w : V)
    {i j : Fin n × Fin n}
    (hfar : ¬ (((i.1 : ℕ) ≤ (j.1 : ℕ) + 1 ∧ (j.1 : ℕ) ≤ (i.1 : ℕ) + 1) ∧
      ((i.2 : ℕ) ≤ (j.2 : ℕ) + 1 ∧ (j.2 : ℕ) ≤ (i.2 : ℕ) + 1))) :
    squareQ1LineMatrix n h ε w i j = 0 :=
  squareStreamlineStencil_zero_of_far h ε w 0 hfar

/-- Every noncentral coefficient of the constant-wind (Q_1) stencil is
negative on sufficiently fine grids with positive diffusivity. -/
theorem squareQ1LineMatrix_eventually_isZMatrix (n : ℕ → ℕ) {h : ℕ → ℝ}
    (hpos : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) (w : V) :
    ∀ᶠ j in atTop, (squareQ1LineMatrix (n j) (h j) ε w).IsZMatrix := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := !![-1, -1, -1; -1, 8, -1; -1, -1, -1]
  let W : Matrix (Fin 3) (Fin 3) ℝ :=
    !![-w 0 - w 1, -4 * w 1, w 0 - w 1; -4 * w 0, 0, 4 * w 0;
      -w 0 + w 1, 4 * w 1, w 0 + w 1]
  let f (t : ℝ) (x y : Fin 3) := (ε / 3) * S y x + (t / 12) * W y x
  have h₀ (x y : Fin 3) (hxy : x ≠ 1 ∨ y ≠ 1) : f 0 x y < 0 := by
    fin_cases x <;> fin_cases y <;> norm_num at hxy
    all_goals norm_num [f, S]
    all_goals linarith
  have hF (x y : Fin 3) :
      ∀ᶠ j in atTop, x ≠ 1 ∨ y ≠ 1 → f (h j) x y < 0 := by
    by_cases hxy : x ≠ 1 ∨ y ≠ 1
    · have hf : Continuous (fun t => f t x y) := by dsimp only [f]; fun_prop
      have hEv : ∀ᶠ j in atTop, f (h j) x y < 0 :=
        (hf.continuousAt.tendsto.comp ht).eventually (Iio_mem_nhds (h₀ x y hxy))
      exact hEv.mono fun _ hj _ => hj
    · exact Eventually.of_forall fun _ ha => (hxy ha).elim
  filter_upwards [eventually_all.mpr fun x => eventually_all.mpr (hF x)] with j hj
  intro i k hne
  by_cases hclose : (((i.1 : ℕ) ≤ (k.1 : ℕ) + 1 ∧ (k.1 : ℕ) ≤ (i.1 : ℕ) + 1) ∧
      ((i.2 : ℕ) ≤ (k.2 : ℕ) + 1 ∧ (k.2 : ℕ) ≤ (i.2 : ℕ) + 1))
  · let x : Fin 3 := ⟨(k.1 : ℕ) + 1 - (i.1 : ℕ), by omega⟩
    let y : Fin 3 := ⟨(k.2 : ℕ) + 1 - (i.2 : ℕ), by omega⟩
    have hx : (i.1 : ℕ) + (x : ℕ) = (k.1 : ℕ) + 1 := by dsimp only [x]; omega
    have hy : (i.2 : ℕ) + (y : ℕ) = (k.2 : ℕ) + 1 := by dsimp only [y]; omega
    have hxy : x ≠ 1 ∨ y ≠ 1 := by
      by_contra! he
      rw [he.1] at hx
      rw [he.2] at hy
      exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    unfold squareQ1LineMatrix
    rw [squareQ1TransportStencil_offset (hpos j).ne' ε 0 w hx hy,
      diffusionConvectionTensorStencil (hpos j).ne']
    change f (h j) x y + 0 * _ ≤ 0
    rw [zero_mul, add_zero]
    exact (hj x y hxy).le
  · rw [squareQ1LineMatrix_zero_of_far (h j) ε w hclose]

/-- Block Jacobi applied to the physical square stiffness and transport
matrix is a regular convergent splitting whenever that matrix is an M-matrix. -/
theorem squareQ1LineJacobi_regular_of_isMMatrix {n : ℕ} {h ε : ℝ} {w : V}
    (hF : (squareQ1LineMatrix n h ε w).IsMMatrix) :
    ∃ hD : IsUnit (blockDiagPart Prod.snd (squareQ1LineMatrix n h ε w)),
      let s := blockJacobiSplitting Prod.snd (squareQ1LineMatrix n h ε w) hD
      s.n = squareQ1LineJacobiRemainder n h ε w ∧ s.IsRegular ∧
        s.iterationOperator.complexSpectralRadius < 1 := by
  let A := squareQ1LineMatrix n h ε w
  let D := blockDiagPart Prod.snd A
  have hAD : A ≤ₑ D := by
    intro i j
    by_cases he : i.2 = j.2
    · simp only [D, blockDiagPart_apply, ite_eq_left he, le_refl]
    · rw [show D i j = 0 by simp [D, blockDiagPart_apply, he]]
      exact hF.isZMatrix i j (fun h => he (congrArg Prod.snd h))
  have hDZ : D.IsZMatrix := by
    intro i j hij
    by_cases he : i.2 = j.2
    · simpa only [D, blockDiagPart_apply, ite_eq_left he] using hF.isZMatrix i j hij
    · simp [D, blockDiagPart_apply, he]
  have hDM := hF.of_entrywiseLE hAD hDZ
  let s := blockJacobiSplitting Prod.snd A hDM.isUnit
  have hreg : s.IsRegular := by
    refine ⟨?_, fun i j => sub_nonneg.mpr (hAD i j)⟩
    change (Ring.inverse D).EntrywiseNonneg
    rw [← nonsing_inv_eq_ringInverse]
    exact hDM.inv_entrywiseNonneg
  exact ⟨hDM.isUnit, rfl, hreg, hreg.complexSpectralRadius_lt_one_of_isMMatrix hF⟩

end
end ElmanSilvesterWathen.Chapter07
