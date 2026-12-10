/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Spectrum.PerronNonnegative
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.SquareLinePencil

/-!
# Elman, Silvester and Wathen, Chapter 7: The horizontal line-splitting asymptotics on the square

This module accompanies Chapter 7 of [elman2014finite]. The horizontal block Gauss--Seidel spectral
radius is the square of the block Jacobi radius for any square-grid operator supported on adjacent
lines.
-/

open Asymptotics Filter Matrix Set
open scoped ENNReal Kronecker Topology

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 Chapter06 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "D[" n "," h "]" => poissonUniformSquareDomain n h
local notation "F[" n "," h "," ε "," w "]" => squareQ1LineMatrix n h ε w

/-- The horizontal block Gauss--Seidel spectral radius is the square of the
block Jacobi radius for any square-grid operator supported on adjacent lines. -/
theorem squareLine_blockGaussSeidel_radius_sq {n : ℕ}
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (hnear : ∀ i j, A i j ≠ 0 →
      (i.2 : ℕ) ≤ (j.2 : ℕ) + 1 ∧ (j.2 : ℕ) ≤ (i.2 : ℕ) + 1)
    (hD : IsUnit (blockDiagPart Prod.snd A)) :
    (blockGaussSeidelSplitting Prod.snd A hD).iterationOperator.complexSpectralRadius =
      (blockJacobiSplitting Prod.snd A hD).iterationOperator.complexSpectralRadius ^ 2 := by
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
  have hne (i j : Fin n × Fin n) (hij : A.complexify i j ≠ 0) :
      (i.2 : ℕ) ≤ (j.2 : ℕ) + 1 ∧ (j.2 : ℕ) ≤ (i.2 : ℕ) + 1 :=
    hnear i j fun he => hij (by simp [he])
  have hsq := blockGaussSeidel_spectralRadius_eq_sq_of_labelling π A.complexify hd
    (fun i => (i : ℕ))
    (fun i j hlt hn => by
      have := hne i j hn
      change (i.2 : ℕ) = (j.2 : ℕ) + 1
      change (j.2 : ℕ) < (i.2 : ℕ) at hlt
      omega)
    (fun i j hlt hn => by
      have := hne i j hn
      change (j.2 : ℕ) = (i.2 : ℕ) + 1
      change (i.2 : ℕ) < (j.2 : ℕ) at hlt
      omega)
  rw [← hS, ← hJ, Stationary.Splitting.complexify_iterationOperator,
    Stationary.Splitting.complexify_iterationOperator] at hsq
  exact hsq

/-- Squaring a second-order Jacobi expansion doubles its leading coefficient. -/
theorem squareLine_asymptotic_square {h ρ : ℕ → ℝ} {μ : ℝ}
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

private theorem squareQ1LineGaussSeidel_radius_sq {n : ℕ} {h ε : ℝ} {w : V}
    (hD : IsUnit (blockDiagPart Prod.snd F[n,h,ε,w])) :
    (blockGaussSeidelSplitting Prod.snd F[n,h,ε,w] hD).iterationOperator.complexSpectralRadius =
      (blockJacobiSplitting Prod.snd F[n,h,ε,w] hD).iterationOperator.complexSpectralRadius
        ^ 2 := by
  refine squareLine_blockGaussSeidel_radius_sq _ ?_ hD
  intro i j hij
  by_contra hf
  have hfar : ¬ (((i.1 : ℕ) ≤ (j.1 : ℕ) + 1 ∧ (j.1 : ℕ) ≤ (i.1 : ℕ) + 1) ∧
      ((i.2 : ℕ) ≤ (j.2 : ℕ) + 1 ∧ (j.2 : ℕ) ≤ (i.2 : ℕ) + 1)) := fun he => hf he.2
  exact hij (squareQ1LineMatrix_zero_of_far h ε w hfar)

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
  have hmax : ∀ᶠ j in atTop,
      0 < ρJ j ∧ ρJ j < 1 ∧ ρJ j ∈ spectrum ℝ (s j).iterationOperator := by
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
  have hG := squareLine_asymptotic_square hpos ht hJ
  have hsq (j : ℕ) : ρG j = ρJ j ^ 2 := by
    have he := congrArg ENNReal.toReal (squareQ1LineGaussSeidel_radius_sq (hd j))
    simpa only [ENNReal.toReal_pow] using he
  constructor
  · simpa only [hC] using hJ
  · have hB : 2 * μ₀ = C := by rw [hC]; ring
    simpa only [hsq, hB] using hG

private theorem inverse_mul_signed_lineShift_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {D X Y : Matrix I I ℝ} {d a b r c : ℝ}
    (hD : D = d • (1 : Matrix I I ℝ) - a • X - b • Y)
    (hDM : D.IsMMatrix) (hX : X.EntrywiseNonneg) (hY : Y.EntrywiseNonneg)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : d * |c| ≤ r * a) :
    (D⁻¹ * (r • (1 : Matrix I I ℝ) + c • X)).EntrywiseNonneg := by
  let P := D⁻¹
  have hP : P.EntrywiseNonneg := hDM.inv_entrywiseNonneg
  have hPX := hP.mul hX
  have hPY := hP.mul hY
  have hPD : P * D = 1 := Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp hDM.isUnit)
  rw [hD] at hPD
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at hPD
  intro i j
  let p := P i j
  let q := (P * X) i j
  have hp : 0 ≤ p := hP.apply i j
  have hq : 0 ≤ q := hPX.apply i j
  have hbounded : a * q ≤ d * p := by
    have he := congrArg (fun M : Matrix I I ℝ => M i j) hPD
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at he
    exact (show a * (P * X) i j ≤ d * P i j by
      have hu : 0 ≤ (1 : Matrix I I ℝ) i j := entrywiseNonneg_one.apply i j
      have hv := mul_nonneg hb (hPY.apply i j)
      linarith only [he, hu, hv])
  have hcqp : -c * q ≤ r * p := by
    refine (mul_le_mul_of_nonneg_right (neg_le_abs c) hq).trans ?_
    apply le_of_mul_le_mul_left _ ha
    calc
      a * (|c| * q) = |c| * (a * q) := by ring
      _ ≤ |c| * (d * p) := mul_le_mul_of_nonneg_left hbounded (abs_nonneg _)
      _ = (d * |c|) * p := by ring
      _ ≤ (r * a) * p := mul_le_mul_of_nonneg_right hc hp
      _ = a * (r * p) := by ring
  change 0 ≤ (P * (r • 1 + c • X)) i j
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  change 0 ≤ r * p + c * q
  linarith only [hcqp]

private theorem blockDiagPart_positive_quadratic {I J : Type*}
    [Fintype I] [Finite J] [DecidableEq J] (f : I → J) {A : Matrix I I ℝ}
    (hA : ∀ x : I → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) (x : I → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (blockDiagPart f A *ᵥ x) := by
  let : Fintype J := Fintype.ofFinite J
  let v (c : J) (i : I) := if f i = c then x i else 0
  have hmask (i j : I) :
      (∑ c, v c i * (A i j * v c j)) = x i * (blockDiagPart f A i j * x j) := by
    rw [Finset.sum_eq_single (f i)]
    · by_cases h : f i = f j
      · simp [v, h, blockDiagPart_apply]
      · exact by simp [v, h, Ne.symm h, blockDiagPart_apply]
    · intro c _ hc
      simp [v, Ne.symm hc]
    · simp
  have he : x ⬝ᵥ (blockDiagPart f A *ᵥ x) = ∑ c, v c ⬝ᵥ (A *ᵥ v c) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (hmask i j).symm
  have hn (c : J) : 0 ≤ v c ⬝ᵥ (A *ᵥ v c) := by
    by_cases hz : v c = 0
    · simp [hz]
    · exact (hA (v c) hz).le
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hall
    exact hx (funext hall)
  have hv : v (f i) ≠ 0 := by
    intro hz
    apply hi
    simpa only [v, ite_true, Pi.zero_apply] using congrFun hz i
  rw [he]
  exact (hA _ hv).trans_le (Finset.single_le_sum (fun c _ => hn c) (Finset.mem_univ (f i)))

private def squareLineAxisDisplacement (n : ℕ) (a : Fin 3) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (i : ℕ) + (a : ℕ) = (j : ℕ) + 1 then 1 else 0

private theorem squareLineAxisDisplacement_one (n : ℕ) :
    squareLineAxisDisplacement n 1 = 1 := by
  ext i j
  simp only [squareLineAxisDisplacement, Matrix.of_apply, Fin.val_one, Nat.add_left_inj,
    Matrix.one_apply, Fin.ext_iff]

private theorem squareLineOffset_factor (n : ℕ) (a b : Fin 3) :
    squareQ1OffsetShift n a b =
      squareLineAxisDisplacement n a ⊗ₖ squareLineAxisDisplacement n b := by
  ext i j
  simp only [squareQ1OffsetShift_apply, Matrix.kroneckerMap_apply,
    squareLineAxisDisplacement, Matrix.of_apply]
  split_ifs <;> simp_all

private theorem squareLineOffset_product (n : ℕ) (a b : Fin 3) :
    squareQ1OffsetShift n a 1 * squareQ1OffsetShift n 1 b = squareQ1OffsetShift n a b := by
  simp only [squareLineOffset_factor, squareLineAxisDisplacement_one,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

private theorem squareLineOffset_center (n : ℕ) : squareQ1OffsetShift n 1 1 = 1 := by
  rw [squareLineOffset_factor, squareLineAxisDisplacement_one, Matrix.one_kronecker_one]

private theorem squareLineOffset_nonneg (n : ℕ) (x y : Fin 3) :
    (squareQ1OffsetShift n x y).EntrywiseNonneg := by
  intro i j
  rw [squareQ1OffsetShift_apply]
  split_ifs <;> norm_num

private theorem squareLineOffset_sum_le_one (n : ℕ) (x y : Fin 3) (i : Fin n × Fin n) :
    (∑ j, squareQ1OffsetShift n x y i j) ≤ 1 := by
  let ok (j : Fin n × Fin n) : Prop :=
    (i.1 : ℕ) + (x : ℕ) = (j.1 : ℕ) + 1 ∧ (i.2 : ℕ) + (y : ℕ) = (j.2 : ℕ) + 1
  have huniq {j k} (hj : ok j) (hk : ok k) : j = k := by
    apply Prod.ext <;> apply Fin.ext
    · have he := hj.1.symm.trans hk.1
      omega
    · have he := hj.2.symm.trans hk.2
      omega
  have he (j) : squareQ1OffsetShift n x y i j = if ok j then 1 else 0 :=
    squareQ1OffsetShift_apply x y i j
  by_cases h : ∃ j, ok j
  · obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · simp only [he, hj, ite_true, le_rfl]
    · intro k _ hk
      simp only [he, ite_eq_right (fun h => hk (huniq h hj))]
    · simp
  · push Not at h
    simp only [he, h, ite_false, Finset.sum_const_zero, zero_le_one]

/-- Horizontal line blocks of the physical triangular matrix have diagonal
(4\epsilon) and the two convective horizontal off-diagonals. -/
theorem squareP1LineDiagonal_eq_shifts {n : ℕ} {h : ℝ} (hh : 0 < h) (ε : ℝ) (w : V) :
    let c := (h / 6) * (2 * w 0 + w 1)
    blockDiagPart Prod.snd (squareP1TransportMatrix (n := n) hh ε w) =
      (4 * ε) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) -
        (ε + c) • squareQ1OffsetShift n 0 1 - (ε - c) • squareQ1OffsetShift n 2 1 := by
  intro c
  have hD : blockDiagPart Prod.snd (squareP1TransportMatrix (n := n) hh ε w) =
      squareP1LineJacobiRemainder hh ε w + squareP1TransportMatrix hh ε w := by
    rw [squareP1LineJacobiRemainder, sub_add_cancel]
  rw [hD, squareP1LineJacobiRemainder_eq_molecule, squareP1TransportMatrix_eq_molecule]
  norm_num [squareP1LineJacobiMolecule, p1ConvectionDiffusionMolecule_eq,
    Fintype.sum_prod_type, Fin.sum_univ_three, squareLineOffset_center, c]
  module

/-- The off-line couplings consist of an axial shift and one signed
horizontal correction for each of the two neighboring lines. -/
theorem squareP1LineRemainder_eq_shiftProducts {n : ℕ} {h : ℝ} (hh : 0 < h)
    (ε : ℝ) (w : V) :
    let a := (h / 6) * (w 0 + 2 * w 1)
    let c := (h / 6) * (w 0 - w 1)
    let I : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ := 1
    squareP1LineJacobiRemainder (n := n) hh ε w =
      ((ε + a) • I - c • squareQ1OffsetShift n 2 1) * squareQ1OffsetShift n 1 0 +
        ((ε - a) • I + c • squareQ1OffsetShift n 0 1) * squareQ1OffsetShift n 1 2 := by
  intro a c I
  rw [squareP1LineJacobiRemainder_eq_molecule]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, I, Matrix.one_mul,
    squareLineOffset_product]
  norm_num [squareP1LineJacobiMolecule, p1ConvectionDiffusionMolecule_eq,
    Fintype.sum_prod_type, Fin.sum_univ_three, a, c]
  module


set_option maxHeartbeats 1100000 in
-- Compare the inverse line block applied to the signed adjacent-line couplings.
/-- The actual triangular Jacobi operator is entrywise nonnegative
under explicit small-width bounds on the wind contributions. -/
theorem squareP1LineJacobi_entrywiseNonneg {n : ℕ} {h ε : ℝ} (hh : 0 < h)
    (hε : 0 < ε) (w : V)
    (hx : |(h / 6) * (2 * w 0 + w 1)| ≤ ε / 2)
    (hy : |(h / 6) * (w 0 + 2 * w 1)| ≤ ε / 2)
    (hc : |(h / 6) * (w 0 - w 1)| ≤ ε / 16) :
    let D := blockDiagPart Prod.snd (squareP1TransportMatrix (n := n) hh ε w)
    D.IsMMatrix ∧ (D⁻¹ * squareP1LineJacobiRemainder hh ε w).EntrywiseNonneg := by
  intro D
  let I : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ := 1
  let XMinus := squareQ1OffsetShift n 0 1
  let XPlus := squareQ1OffsetShift n 2 1
  let YMinus := squareQ1OffsetShift n 1 0
  let YPlus := squareQ1OffsetShift n 1 2
  let x := (h / 6) * (2 * w 0 + w 1)
  let y := (h / 6) * (w 0 + 2 * w 1)
  let c := (h / 6) * (w 0 - w 1)
  let aMinus := ε + x
  let aPlus := ε - x
  let rMinus := ε + y
  let rPlus := ε - y
  have hx' : - (ε / 2) ≤ x ∧ x ≤ ε / 2 := abs_le.mp hx
  have hy' : - (ε / 2) ≤ y ∧ y ≤ ε / 2 := abs_le.mp hy
  have haMinus : ε / 2 ≤ aMinus := by dsimp [aMinus]; linarith only [hx'.1]
  have haPlus : ε / 2 ≤ aPlus := by dsimp [aPlus]; linarith only [hx'.2]
  have hrMinus : ε / 2 ≤ rMinus := by dsimp [rMinus]; linarith only [hy'.1]
  have hrPlus : ε / 2 ≤ rPlus := by dsimp [rPlus]; linarith only [hy'.2]
  have hpMinus : 0 < aMinus := (half_pos hε).trans_le haMinus
  have hpPlus : 0 < aPlus := (half_pos hε).trans_le haPlus
  have hXMinus : XMinus.EntrywiseNonneg := squareLineOffset_nonneg n 0 1
  have hXPlus : XPlus.EntrywiseNonneg := squareLineOffset_nonneg n 2 1
  have hDf : D = (4 * ε) • I - aMinus • XMinus - aPlus • XPlus :=
    squareP1LineDiagonal_eq_shifts hh ε w
  have hZ : D.IsZMatrix := by
    intro i j hij
    rw [hDf]
    simp only [I, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne hij, mul_zero]
    linarith only [mul_nonneg hpMinus.le (hXMinus i j), mul_nonneg hpPlus.le (hXPlus i j)]
  have hsum (i : Fin n × Fin n) : 0 < ∑ j, D i j := by
    rw [hDf]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    have hI : (∑ j, I i j) = 1 := by simp [I, Matrix.one_apply]
    rw [hI, mul_one]
    have hMinus := mul_le_mul_of_nonneg_left (squareLineOffset_sum_le_one n 0 1 i) hpMinus.le
    have hPlus := mul_le_mul_of_nonneg_left (squareLineOffset_sum_le_one n 2 1 i) hpPlus.le
    have ha : aMinus + aPlus = 2 * ε := by dsimp only [aMinus, aPlus]; ring
    change aMinus * (∑ j, XMinus i j) ≤ aMinus * 1 at hMinus
    change aPlus * (∑ j, XPlus i j) ≤ aPlus * 1 at hPlus
    linarith only [hMinus, hPlus, ha, hε]
  have hDM := isMMatrix_of_forall_sum_pos hZ hsum
  refine ⟨hDM, ?_⟩
  have hswap : D = (4 * ε) • I - aPlus • XPlus - aMinus • XMinus := hDf.trans (by abel)
  have hcoef (r a : ℝ) (hr : ε / 2 ≤ r) (ha : ε / 2 ≤ a) : (4 * ε) * |c| ≤ r * a := by
    calc
      _ ≤ (4 * ε) * (ε / 16) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (ε / 2) * (ε / 2) := by ring
      _ ≤ _ := mul_le_mul hr ha (half_pos hε).le ((half_pos hε).le.trans hr)
  have hnMinus : (D⁻¹ * (rMinus • I - c • XPlus)).EntrywiseNonneg := by
    rw [sub_eq_add_neg, ← neg_smul]
    apply inverse_mul_signed_lineShift_nonneg hswap hDM hXPlus hXMinus hpPlus hpMinus.le
    rw [abs_neg]
    exact hcoef rMinus aPlus hrMinus haPlus
  have hnPlus : (D⁻¹ * (rPlus • I + c • XMinus)).EntrywiseNonneg :=
    inverse_mul_signed_lineShift_nonneg hDf hDM hXMinus hXPlus hpMinus hpPlus.le
      (hcoef rPlus aMinus hrPlus haMinus)
  have hRf : squareP1LineJacobiRemainder hh ε w =
      (rMinus • I - c • XPlus) * YMinus + (rPlus • I + c • XMinus) * YPlus :=
    squareP1LineRemainder_eq_shiftProducts hh ε w
  rw [hRf, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact (hnMinus.mul (squareLineOffset_nonneg n 1 0)).add
    (hnPlus.mul (squareLineOffset_nonneg n 1 2))


/-- The physical triangular line blocks are M-matrices and their
iteration matrix is entrywise nonnegative on sufficiently fine grids. -/
theorem squareP1LineJacobi_eventually_entrywiseNonneg
    (n : ℕ → ℕ) (h : ℕ → ℝ) (hpos : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (w : V) :
    ∀ᶠ j in atTop,
      let A := squareP1TransportMatrix (n := n j) (hpos j) ε w
      let D := blockDiagPart Prod.snd A
      D.IsMMatrix ∧ (D⁻¹ * squareP1LineJacobiRemainder (hpos j) ε w).EntrywiseNonneg := by
  have hsmall (C r : ℝ) (hr : 0 < r) :
      ∀ᶠ j in atTop, |(h j / 6) * C| ≤ r := by
    have ht' : Tendsto (fun j => |(h j / 6) * C|) atTop (𝓝 0) := by
      simpa only [zero_div, zero_mul, abs_zero] using ((ht.div_const (6 : ℝ)).mul_const C).abs
    filter_upwards [ht'.eventually (Iio_mem_nhds hr)] with j hj
    exact hj.le
  filter_upwards [hsmall (2 * w 0 + w 1) (ε / 2) (by positivity),
    hsmall (w 0 + 2 * w 1) (ε / 2) (by positivity),
    hsmall (w 0 - w 1) (ε / 16) (by positivity)] with j hx hy hc
  exact squareP1LineJacobi_entrywiseNonneg (hpos j) hε w hx hy hc

private theorem blockJacobi_radius_lt_one_of_nonnegative {I J : Type*}
    [Fintype I] [Nonempty I] [DecidableEq I] [Finite J] [LinearOrder J]
    (f : I → J) (A : Matrix I I ℝ) (hD : IsUnit (blockDiagPart f A))
    (hA : ∀ x : I → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x))
    (hT : (blockJacobiSplitting f A hD).iterationOperator.EntrywiseNonneg) :
    let T := (blockJacobiSplitting f A hD).iterationOperator
    let ρ := T.complexSpectralRadius.toReal
    ρ < 1 ∧ ρ ∈ spectrum ℝ T := by
  intro T ρ
  have hspec : ρ ∈ spectrum ℝ T := hT.complexSpectralRadius_mem_spectrum
  refine ⟨?_, hspec⟩
  obtain ⟨x, hx, hTx⟩ := (mem_spectrum_iff_exists_mulVec_eq_smul T ρ).1 hspec
  let D := blockDiagPart f A
  let R := D - A
  have hT' : T = D⁻¹ * R := by
    simp only [T, Stationary.Splitting.iterationOperator_eq, ← nonsing_inv_eq_ringInverse,
      Stationary.Splitting.n, blockJacobiSplitting, D, R]
  have hDx : R *ᵥ x = ρ • (D *ᵥ x) := by
    have he := congrArg (fun y : I → ℝ => D *ᵥ y) hTx
    rw [hT', mulVec_mulVec, ← mul_assoc,
      Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD),
      one_mul, mulVec_smul] at he
    exact he
  have hAx : A *ᵥ x = (1 - ρ) • (D *ᵥ x) := by
    have he : A = D - R := by simp only [R, sub_sub_cancel]
    rw [he, sub_mulVec, hDx, sub_smul, one_smul]
  have hp := hA x hx
  have hq : 0 < x ⬝ᵥ (D *ᵥ x) := blockDiagPart_positive_quadratic f hA x hx
  rw [hAx, dotProduct_smul, smul_eq_mul] at hp
  exact sub_pos.mp (pos_of_mul_pos_left hp hq.le)


/-- The fitted triangular stencil only couples equal or adjacent horizontal lines. -/
theorem squareP1TransportMatrix_adjacent_lines {n : ℕ} {h : ℝ} (hh : 0 < h)
    (ε : ℝ) (w : V) (i j : Fin n × Fin n)
    (hij : squareP1TransportMatrix hh ε w i j ≠ 0) :
    (i.2 : ℕ) ≤ (j.2 : ℕ) + 1 ∧ (j.2 : ℕ) ≤ (i.2 : ℕ) + 1 := by
  by_contra hf
  apply hij
  rw [squareP1TransportMatrix_eq_molecule, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  have hd : ¬ ((i.2 : ℕ) + (d.2 : ℕ) = (j.2 : ℕ) + 1) := by
    have := d.2.isLt
    omega
  simp only [Matrix.smul_apply, smul_eq_mul, squareQ1OffsetShift_apply, hd, and_false,
    ite_false, mul_zero]

set_option maxHeartbeats 1800000 in
-- Obtain a real maximal eigenvalue from nonnegative iteration and the physical pencil.
/-- **Remark 7.9** of [elman2014finite] for the fitted triangular square grid.
The horizontal line Jacobi radius is eventually positive, below one, and
itself a real eigenvalue of the iteration. -/
theorem remark_7_9 (n : ℕ → ℕ) (h : ℕ → ℝ)
    (hn : ∀ j, 0 < n j) (hpos : ∀ j, 0 < h j) (hsize : ∀ j, h j ≤ 1)
    (ht : Tendsto h atTop (𝓝 0)) (d : ∀ j, D[n j,h j] = G)
    {ε : ℝ} (hε : 0 < ε) (w : V) :
    let A (j : ℕ) := squareP1TransportMatrix (n := n j) (hpos j) ε w
    let D (j : ℕ) := blockDiagPart Prod.snd (A j)
    let hD (j : ℕ) := squareP1UnitSquareLineDiagonal_isUnit (hpos j) (d j) hε w
    let T (j : ℕ) := (blockJacobiSplitting Prod.snd (A j) (hD j)).iterationOperator
    ∀ᶠ j in atTop, let ρ := (T j).complexSpectralRadius.toReal
      (D j).IsMMatrix ∧ (T j).EntrywiseNonneg ∧
        0 < ρ ∧ ρ < 1 ∧ ρ ∈ spectrum ℝ (T j) := by
  intro A D hD T
  let s (j : ℕ) := blockJacobiSplitting Prod.snd (A j) (hD j)
  obtain ⟨μ, _, hleast⟩ := squareP1LineJacobi_pencil_converges n h hpos hsize ht d hε w
  have hleast' : ∀ᶠ j in atTop,
      IsLeast {p : ℝ | 0 < p ∧ p ∈ pencilSpectrum (A j) (h j ^ 2 • (s j).n)} (μ j) :=
    hleast
  filter_upwards [squareP1LineJacobi_eventually_entrywiseNonneg n h hpos ht hε w, hleast']
    with j hnonneg hj
  intro ρ
  let : Nonempty (Fin (n j) × Fin (n j)) := ⟨(⟨0, hn j⟩, ⟨0, hn j⟩)⟩
  have hT : (T j).EntrywiseNonneg := by
    simpa only [T, Stationary.Splitting.iterationOperator_eq, ← nonsing_inv_eq_ringInverse,
      Stationary.Splitting.n, blockJacobiSplitting, squareP1LineJacobiRemainder, A] using
      hnonneg.2
  have hspec :=
    blockJacobi_radius_lt_one_of_nonnegative Prod.snd (A j) (hD j)
      (squareP1UnitSquareMatrix_dotProduct_pos (hpos j) (d j) hε w) hT
  obtain ⟨x, hx⟩ := (mem_pencilSpectrum_iff_exists ..).1 hj.1.2
  have hγ : 0 < 1 + μ j * h j ^ 2 := by have := hj.1.1; positivity
  have hγR : (1 + μ j * h j ^ 2)⁻¹ ∈ spectrum ℝ (T j) := by
    rw [← pencilSpectrum_one, mem_pencilSpectrum_iff_exists]
    exact ⟨x, (splittingEigenvalueTransform_inverse (s j) (hpos j).ne' hγ.ne' x).mp hx⟩
  have hγC := (ofReal_mem_spectrum_complexify_iff (T j) _).2 hγR
  have hlow : (1 + μ j * h j ^ 2)⁻¹ ≤ ρ := by
    have he := ENNReal.toReal_mono (complexSpectralRadius_ne_top (T j))
      (nnnorm_le_complexSpectralRadius hγC)
    simpa only [ρ, ENNReal.coe_toReal, coe_nnnorm, Complex.norm_real,
      Real.norm_of_nonneg (inv_pos.mpr hγ).le] using he
  exact ⟨hnonneg.1, hT, (inv_pos.mpr hγ).trans_le hlow, hspec.1, hspec.2⟩

set_option maxHeartbeats 1900000 in
-- Combine the first physical pencil eigenvalue and the real maximal splitting eigenvalue.
/-- **Theorem 7.7** of [elman2014finite] for the fitted square (P_1)
triangulation. The block Jacobi and Gauss--Seidel radii have the two
explicit second-order expansions. See `theorem_7_7_squareQ1` for bilinear cells. -/
theorem theorem_7_7 (n : ℕ → ℕ) (h : ℕ → ℝ)
    (hn : ∀ j, 0 < n j) (hpos : ∀ j, 0 < h j) (hsize : ∀ j, h j ≤ 1)
    (ht : Tendsto h atTop (𝓝 0)) (d : ∀ j, D[n j,h j] = G)
    {ε : ℝ} (hε : 0 < ε) (w : V) :
    let C := 2 * Real.pi ^ 2 + (w 0 / (2 * ε)) ^ 2 + (w 1 / (2 * ε)) ^ 2
    let A (j : ℕ) := squareP1TransportMatrix (n := n j) (hpos j) ε w
    let hd (j : ℕ) := squareP1UnitSquareLineDiagonal_isUnit (hpos j) (d j) hε w
    let ρJ (j : ℕ) :=
      (blockJacobiSplitting Prod.snd (A j) (hd j)).iterationOperator.complexSpectralRadius.toReal
    let ρG (j : ℕ) := ENNReal.toReal
      (blockGaussSeidelSplitting Prod.snd (A j) (hd j)).iterationOperator.complexSpectralRadius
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
  obtain ⟨μ, hμ, hleast⟩ := squareP1LineJacobi_pencil_converges n h hpos hsize ht d hε w
  have hleast' : ∀ᶠ j in atTop,
      IsLeast {p : ℝ | 0 < p ∧ p ∈ pencilSpectrum (A j) (h j ^ 2 • (s j).n)} (μ j) :=
    hleast
  have hmax : ∀ᶠ j in atTop,
      0 < ρJ j ∧ ρJ j < 1 ∧ ρJ j ∈ spectrum ℝ (s j).iterationOperator := by
    filter_upwards [remark_7_9 n h hn hpos hsize ht d hε w] with j hj
    exact hj.2.2
  have hJ := theorem_7_5_leastPositive s hμ₀ ht (Eventually.of_forall fun j => (hpos j).ne')
    hμ hleast' hmax
  have hG := squareLine_asymptotic_square hpos ht hJ
  have hsq (j : ℕ) : ρG j = ρJ j ^ 2 := by
    have he := congrArg ENNReal.toReal (squareLine_blockGaussSeidel_radius_sq (A j)
      (squareP1TransportMatrix_adjacent_lines (hpos j) ε w) (hd j))
    simpa only [ENNReal.toReal_pow] using he
  constructor
  · simpa only [hC] using hJ
  · have hB : 2 * μ₀ = C := by rw [hC]; ring
    simpa only [hsq, hB] using hG

end
end ElmanSilvesterWathen.Chapter07
