/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.PerronNonnegative
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareLinePencil

/-! # The horizontal Q₁ line-splitting asymptotics on the square -/

open Asymptotics Filter Matrix Set
open scoped ENNReal Topology

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 Chapter06 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "D[" n "," h "]" => poissonUniformSquareDomain n h
local notation "F[" n "," h "," ε "," w "]" => squareQ1LineMatrix n h ε w

private theorem squareQ1LineGaussSeidel_radius_sq {n : ℕ} {h ε : ℝ} {w : V}
    (hD : IsUnit (blockDiagPart Prod.snd F[n,h,ε,w])) :
    (blockGaussSeidelSplitting Prod.snd F[n,h,ε,w] hD).iterationOperator.complexSpectralRadius =
      (blockJacobiSplitting Prod.snd F[n,h,ε,w] hD).iterationOperator.complexSpectralRadius
        ^ 2 := by
  let A := F[n,h,ε,w]
  let π := (Prod.snd : Fin n × Fin n → Fin n)
  have hdiag : complexify (blockDiagPart π A) = blockDiagPart π A.complexify := by
    ext i j
    by_cases he : π i = π j <;> simp [blockDiagPart_apply, he]
  have hlower : complexify (blockStrictLower π A) = blockStrictLower π A.complexify := by
    ext i j
    by_cases he : π j < π i <;> simp [blockStrictLower_apply, he]
  have hd : IsUnit (blockDiagPart π A.complexify) := by
    rw [← hdiag]
    exact (isUnit_complexify_iff _).2 hD
  have hJ : (blockJacobiSplitting π A hD).complexify =
      blockJacobiSplitting π A.complexify hd := by
    apply Stationary.Splitting.ext
    exact hdiag
  have hS : (blockGaussSeidelSplitting π A hD).complexify =
      blockGaussSeidelSplitting π A.complexify hd := by
    apply Stationary.Splitting.ext
    change complexify (blockDiagPart π A + blockStrictLower π A) =
      blockDiagPart π A.complexify + blockStrictLower π A.complexify
    rw [complexify_add, hdiag, hlower]
  have hnear (i j : Fin n × Fin n) (hij : A.complexify i j ≠ 0) :
      (i.2 : ℕ) ≤ (j.2 : ℕ) + 1 ∧ (j.2 : ℕ) ≤ (i.2 : ℕ) + 1 := by
    by_contra hf
    have hfar : ¬ (((i.1 : ℕ) ≤ (j.1 : ℕ) + 1 ∧ (j.1 : ℕ) ≤ (i.1 : ℕ) + 1) ∧
        ((i.2 : ℕ) ≤ (j.2 : ℕ) + 1 ∧ (j.2 : ℕ) ≤ (i.2 : ℕ) + 1)) := fun he => hf he.2
    exact hij (by simp [A, squareQ1LineMatrix_zero_of_far h ε w hfar])
  have hsq := blockGaussSeidel_spectralRadius_eq_sq_of_labelling π A.complexify hd
    (fun i => (i : ℕ))
    (fun i j hlt hn => by
      have := hnear i j hn
      change (i.2 : ℕ) = (j.2 : ℕ) + 1
      change (j.2 : ℕ) < (i.2 : ℕ) at hlt
      omega)
    (fun i j hlt hn => by
      have := hnear i j hn
      change (j.2 : ℕ) = (i.2 : ℕ) + 1
      change (i.2 : ℕ) < (j.2 : ℕ) at hlt
      omega)
  rw [← hS, ← hJ, Stationary.Splitting.complexify_iterationOperator,
    Stationary.Splitting.complexify_iterationOperator] at hsq
  exact hsq

private theorem squareQ1Line_asymptotic_square {h ρ : ℕ → ℝ} {μ : ℝ}
    (hpos : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0))
    (he : (fun j => ρ j - (1 - μ * h j ^ 2)) =o[atTop] fun j => h j ^ 2) :
    (fun j => ρ j ^ 2 - (1 - 2 * μ * h j ^ 2)) =o[atTop] fun j => h j ^ 2 := by
  have hne : ∀ j, h j ^ 2 ≠ 0 := fun j => pow_ne_zero _ (hpos j).ne'
  let e (j : ℕ) := (ρ j - (1 - μ * h j ^ 2)) / h j ^ 2
  have he0 : Tendsto e atTop (𝓝 0) :=
    (isLittleO_iff_tendsto (fun j hj => (hne j hj).elim)).1 he
  have ht₂ : Tendsto (fun j => h j ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using ht.pow 2
  have hb : Tendsto (fun j => 1 - μ * h j ^ 2) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (ht₂.const_mul μ)
  have hρ : Tendsto ρ atTop (𝓝 1) := by
    refine (by simpa only [zero_mul, zero_add] using (he0.mul ht₂).add hb :
      Tendsto (fun j => e j * h j ^ 2 + (1 - μ * h j ^ 2)) atTop (𝓝 1)).congr fun j => ?_
    dsimp only [e]
    rw [div_mul_cancel₀ _ (hne j)]
    ring
  apply (isLittleO_iff_tendsto (fun j hj => (hne j hj).elim)).2
  have hlim := (he0.mul (hρ.add hb)).add (ht₂.const_mul (μ ^ 2))
  simp only [mul_zero, zero_mul, add_zero] at hlim
  refine hlim.congr fun j => ?_
  dsimp only [e]
  field_simp [hne j]
  ring

set_option maxHeartbeats 2000000 in
-- Combine the physical least positive pencil branch with regular splitting and the block order.
/-- **Theorem 7.7** of [elman2014finite] for the fitted uniform (Q_1)
square grid with constant wind. The horizontal block Jacobi and
Gauss–Seidel radii have the two explicit second-order expansions. -/
theorem theorem_7_7_squareQ1 (n : ℕ → ℕ) (h : ℕ → ℝ)
    (hn : ∀ j, 0 < n j) (hpos : ∀ j, 0 < h j) (hsize : ∀ j, h j ≤ 1)
    (ht : Tendsto h atTop (𝓝 0)) (d : ∀ j, D[n j,h j] = G)
    (M : ∀ j, PoissonUniformSquareMesh (n j) (hpos j))
    {ε : ℝ} (hε : 0 < ε) (w : V) :
    let C := 2 * Real.pi ^ 2 + (w 0 / (2 * ε)) ^ 2 + (w 1 / (2 * ε)) ^ 2
    let A (j : ℕ) := F[n j,h j,ε,w]
    let hd (j : ℕ) := squareQ1UnitSquareLineDiagonal_isUnit (M j) (d j) hε w
    let ρJ (j : ℕ) :=
      (blockJacobiSplitting Prod.snd (A j) (hd j)).iterationOperator.complexSpectralRadius.toReal
    let ρG (j : ℕ) :=
      (blockGaussSeidelSplitting Prod.snd (A j) (hd j)).iterationOperator.complexSpectralRadius
        |>.toReal
    ((fun j => ρJ j - (1 - (C / 2) * h j ^ 2)) =o[atTop] fun j => h j ^ 2) ∧
      ((fun j => ρG j - (1 - C * h j ^ 2)) =o[atTop] fun j => h j ^ 2) := by
  intro C A hd ρJ ρG
  let s (j : ℕ) := blockJacobiSplitting Prod.snd (A j) (hd j)
  let μ₀ := weightedSquareSineEigenvalue ε (2 * ε) w 0 0
  have hμ₀ : 0 < μ₀ := weightedSquareSineEigenvalue_first_pos hε (by positivity) w
  have hC : μ₀ = C / 2 := by
    simp only [μ₀, C, weightedSquareSineEigenvalue, Nat.cast_zero, zero_add, one_pow, one_mul]
    field_simp [hε.ne']
    ring
  obtain ⟨μ, hμ, hleast⟩ := squareQ1LineJacobi_pencil_converges n h hpos hsize ht d M hε w
  have hleast' : ∀ᶠ j in atTop,
      IsLeast {p : ℝ | 0 < p ∧ p ∈ pencilSpectrum (A j) (h j ^ 2 • (s j).n)} (μ j) :=
    hleast
  have hmax : ∀ᶠ j in atTop, 0 < ρJ j ∧ ρJ j < 1 ∧ ρJ j ∈ spectrum ℝ (s j).iterationOperator := by
    filter_upwards [squareQ1LineMatrix_eventually_isZMatrix n hpos ht hε w, hleast']
      with j hZ hj
    let : Nonempty (Fin (n j) × Fin (n j)) := ⟨(⟨0, hn j⟩, ⟨0, hn j⟩)⟩
    have hM := isMMatrix_of_forall_dotProduct_mulVec_pos
      (squareQ1UnitSquareMatrix_dotProduct_pos (M j) (d j) hε w) hZ
    obtain ⟨_, _, hreg, hlt⟩ := squareQ1LineJacobi_regular_of_isMMatrix hM
    have hreg' : (s j).IsRegular := hreg
    have hreal := hreg'.entrywiseNonneg_iterationOperator.complexSpectralRadius_mem_spectrum
    have hlt' : ρJ j < 1 := by
      have hlt' := (ENNReal.toReal_lt_toReal (complexSpectralRadius_ne_top (s j).iterationOperator)
        ENNReal.one_ne_top).2 hlt
      simpa only [ENNReal.toReal_one] using hlt'
    obtain ⟨x, hx⟩ := (mem_pencilSpectrum_iff_exists ..).1 hj.1.2
    have hγ : 0 < 1 + μ j * h j ^ 2 := by have := hj.1.1; positivity
    have hγR : (1 + μ j * h j ^ 2)⁻¹ ∈ spectrum ℝ (s j).iterationOperator := by
      rw [← pencilSpectrum_one, mem_pencilSpectrum_iff_exists]
      exact ⟨x, (splittingEigenvalueTransform_inverse (s j) (hpos j).ne' hγ.ne' x).mp hx⟩
    have hγC := (ofReal_mem_spectrum_complexify_iff (s j).iterationOperator _).2 hγR
    have hlow : (1 + μ j * h j ^ 2)⁻¹ ≤ ρJ j := by
      have he := ENNReal.toReal_mono (complexSpectralRadius_ne_top (s j).iterationOperator)
        (nnnorm_le_complexSpectralRadius hγC)
      simpa only [ENNReal.coe_toReal, coe_nnnorm, Complex.norm_real,
        Real.norm_of_nonneg (inv_pos.mpr hγ).le] using he
    exact ⟨(inv_pos.mpr hγ).trans_le hlow, hlt', hreal⟩
  have hJ := theorem_7_5_leastPositive s hμ₀ ht (Eventually.of_forall fun j => (hpos j).ne')
    hμ hleast' hmax
  have hG := squareQ1Line_asymptotic_square hpos ht hJ
  have hsq (j : ℕ) : ρG j = ρJ j ^ 2 := by
    have he := congrArg ENNReal.toReal (squareQ1LineGaussSeidel_radius_sq (hd j))
    simpa only [ENNReal.toReal_pow] using he
  constructor
  · simpa only [hC] using hJ
  · have hB : 2 * μ₀ = C := by rw [hC]; ring
    simpa only [hsq, hB] using hG

end
end ElmanSilvesterWathen.Chapter07
