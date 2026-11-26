/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.MacroelementLeastSquaresCommutator

/-! # Invertibility of the gauged macroelement least-squares commutator -/

open Matrix MeasureTheory TopologicalSpace

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03

noncomputable section

variable {Ω : Opens (FlowSpace 2)} {I J : Type*} [Fintype I] [Fintype J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)

omit [Fintype J] in
private theorem lscMacroelementArea_pos_of_internal {j : J} (e : ↥(A.internal j)) :
    0 < lscMacroelementArea A j := by
  classical
  have he : e.val.1 ∈ stokesRectangleMacroelementCells A j := by
    rw [stokesRectangleMacroelementCells, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, A.owner_left j e.val e.property⟩
  exact (mul_pos (M.cells e.val.1).width_pos (M.cells e.val.1).height_pos).trans_le
    (Finset.single_le_sum (fun i _ => mul_nonneg (M.cells i).width_pos.le
      (M.cells i).height_pos.le) he)

omit [Fintype J] in
private theorem lscMacroelementArea_nonneg (j : J) : 0 ≤ lscMacroelementArea A j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (M.cells i).width_pos.le (M.cells i).height_pos.le

omit [Fintype I] [Fintype J] in
private theorem lscNormalizedJump_self (p : I → ℝ) (j : J) (e : ↥(A.internal j)) :
    (∫ _x, stokesRectanglePZeroJump A p j e * stokesRectanglePZeroJump A p j e
      ∂poissonRectangleSideMeasure M e.val) /
      (poissonRectangleSideMeasure M e.val).real Set.univ =
      stokesRectanglePZeroJump A p j e ^ 2 := by
  rw [integral_const, smul_eq_mul, mul_div_cancel_left₀ _
    (poissonRectangleSideMeasure_real_pos M e.val).ne', pow_two]

omit [Fintype I] in
private theorem lscMacroelement_jumpEnergy_pos {w : J → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hw' : ∀ j, (A.internal j).Nonempty → 0 < w j)
    {p : I → ℝ} (h : ∃ j e, stokesRectanglePZeroJump A p j e ≠ 0) :
    0 < ∑ j, w j * ∑ e : ↥(A.internal j), stokesRectanglePZeroJump A p j e ^ 2 := by
  obtain ⟨j, e, he⟩ := h
  have hsum : 0 < ∑ f : ↥(A.internal j), stokesRectanglePZeroJump A p j f ^ 2 :=
    (sq_pos_of_ne_zero he).trans_le
      (Finset.single_le_sum (fun f _ => sq_nonneg (stokesRectanglePZeroJump A p j f))
        (Finset.mem_univ e))
  apply (mul_pos (hw' j ⟨e.val, e.property⟩) hsum).trans_le
  refine Finset.single_le_sum (s := Finset.univ)
    (f := fun k => w k * ∑ f : ↥(A.internal k), stokesRectanglePZeroJump A p k f ^ 2)
    (fun k _ => mul_nonneg (hw k) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (Finset.mem_univ j)

/-- A compressed velocity form pairs the two transpose-divergence lifts. -/
theorem lscCompression_pair {k l : Type*} [Fintype k] [Fintype l]
    (D : Matrix k l ℝ) (F : Matrix l l ℝ) (x y : k → ℝ) :
    y ⬝ᵥ ((D * F * Dᵀ) *ᵥ x) = (Dᵀ *ᵥ y) ⬝ᵥ (F *ᵥ (Dᵀ *ᵥ x)) := by
  have h : y ᵥ* D = Dᵀ *ᵥ y := by
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, h,
    ← Matrix.mulVec_mulVec]

private theorem lscGauge_energy {k : Type*} [Fintype k]
    (E : Matrix I k ℝ) (C : Matrix I I ℝ) (q : k → ℝ) :
    q ⬝ᵥ ((Eᵀ * C * E) *ᵥ q) = (E *ᵥ q) ⬝ᵥ (C *ᵥ (E *ᵥ q)) := by
  rw [← Matrix.transpose_transpose E]
  exact lscCompression_pair Eᵀ C q q

private theorem lsc_isUnit_of_energy {k : Type*} [Fintype k] [DecidableEq k]
    {F : Matrix k k ℝ} (h : ∀ q, q ≠ 0 → 0 < q ⬝ᵥ (F *ᵥ q)) : IsUnit F := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  by_contra hne
  have he := h (x - y) (sub_ne_zero.mpr hne)
  rw [Matrix.mulVec_sub, hxy, sub_self, dotProduct_zero] at he
  exact (lt_irrefl 0) he

/-- **Equation (9.59)** of [elman2014finite]. On a pressure gauge, the
physical macroelement jump forms make both least-squares commutator factors
invertible if the discrete divergence detects the pressures with vanishing
internal jumps. The velocity mass and diffusion are positive definite and
the velocity convection has a nonnegative quadratic form. -/
theorem leastSquaresCommutator_macroelement_factors_invertible
    {k l : Type*} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    (E : Matrix I k ℝ) (B₀ : Matrix I l ℝ) (T K N : Matrix l l ℝ) {ν : ℝ}
    (hν : 0 < ν) (hT : T.PosDef) (hK : K.PosDef) (hN : ∀ w, 0 ≤ w ⬝ᵥ (N *ᵥ w))
    (hdiv : ∀ q : k → ℝ, q ≠ 0 →
      (∀ j e, stokesRectanglePZeroJump A (E *ᵥ q) j e = 0) →
      B₀ᵀ *ᵥ (E *ᵥ q) ≠ 0) :
    let B := Eᵀ * B₀
    let F := ν • K + N
    let C₁ := Eᵀ * leastSquaresCommutatorMacroelementMatrix (M := M)
      (leastSquaresCommutatorFirstStabilizer A) * E
    let C₂ := Eᵀ * leastSquaresCommutatorMacroelementMatrix (M := M)
      (leastSquaresCommutatorSecondStabilizer A ν) * E
    IsUnit (pressureDivergenceLaplacian T B + C₁) ∧
      IsUnit (pressureCommutatorCompressed T F B + C₂) ∧
      IsUnit (stabilizedLeastSquaresCommutator T F B C₁ C₂) := by
  classical
  intro B F C₁ C₂
  have hweight (j : J) : 0 ≤ ν / (4 * lscMacroelementArea A j) :=
    div_nonneg hν.le (mul_nonneg (by norm_num) (lscMacroelementArea_nonneg A j))
  have hweightpos (j : J) (hj : (A.internal j).Nonempty) :
      0 < ν / (4 * lscMacroelementArea A j) :=
    div_pos hν (mul_pos (by norm_num) (lscMacroelementArea_pos_of_internal A
      (⟨hj.choose, hj.choose_spec⟩ : ↥(A.internal j))))
  have hC (q : k → ℝ) :
      q ⬝ᵥ (C₁ *ᵥ q) =
        ∑ j, (1 / 4) * ∑ e : ↥(A.internal j), stokesRectanglePZeroJump A (E *ᵥ q) j e ^ 2 ∧
      q ⬝ᵥ (C₂ *ᵥ q) =
        ∑ j, (ν / (4 * lscMacroelementArea A j)) *
          ∑ e : ↥(A.internal j), stokesRectanglePZeroJump A (E *ᵥ q) j e ^ 2 := by
    obtain ⟨h₁, h₂⟩ := leastSquaresCommutatorStabilizers_expansion A ν (E *ᵥ q) (E *ᵥ q)
    dsimp only at h₁ h₂
    simp_rw [lscNormalizedJump_self] at h₁ h₂
    constructor
    · dsimp only [C₁]
      rw [lscGauge_energy, leastSquaresCommutatorMacroelementMatrix_bilinear, h₁]
    · dsimp only [C₂]
      rw [lscGauge_energy, leastSquaresCommutatorMacroelementMatrix_bilinear, h₂]
  have hTinv := Matrix.posDef_inv_iff.mpr hT
  have hSym : (T⁻¹)ᵀ = T⁻¹ := by
    have h : Tᵀ = T := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hT.isHermitian
    rw [Matrix.transpose_nonsing_inv, h]
  have hF (w : l → ℝ) (hw : w ≠ 0) : 0 < w ⬝ᵥ (F *ᵥ w) := by
    have hKw : 0 < w ⬝ᵥ (K *ᵥ w) := by simpa using hK.dotProduct_mulVec_pos hw
    dsimp only [F]
    rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos hν hKw) (hN w)
  have hD (q : k → ℝ) : Bᵀ *ᵥ q = B₀ᵀ *ᵥ (E *ᵥ q) := by
    simp [B]
  have hS (q : k → ℝ) :
      q ⬝ᵥ ((pressureDivergenceLaplacian T B) *ᵥ q) =
        (Bᵀ *ᵥ q) ⬝ᵥ (T⁻¹ *ᵥ (Bᵀ *ᵥ q)) :=
    lscCompression_pair B T⁻¹ q q
  have hH (q : k → ℝ) :
      q ⬝ᵥ ((pressureCommutatorCompressed T F B) *ᵥ q) =
        (T⁻¹ *ᵥ (Bᵀ *ᵥ q)) ⬝ᵥ (F *ᵥ (T⁻¹ *ᵥ (Bᵀ *ᵥ q))) := by
    have h := lscCompression_pair (B * T⁻¹) F q q
    simpa only [transpose_mul, hSym, ← mulVec_mulVec, Matrix.mul_assoc,
      pressureCommutatorCompressed] using h
  have hpos (q : k → ℝ) (hq : q ≠ 0) :
      0 < q ⬝ᵥ ((pressureDivergenceLaplacian T B + C₁) *ᵥ q) ∧
        0 < q ⬝ᵥ ((pressureCommutatorCompressed T F B + C₂) *ᵥ q) := by
    obtain ⟨hC₁, hC₂⟩ := hC q
    have hC₁n : 0 ≤ q ⬝ᵥ (C₁ *ᵥ q) := by
      rw [hC₁]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hC₂n : 0 ≤ q ⬝ᵥ (C₂ *ᵥ q) := by
      rw [hC₂]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hweight j)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp only [add_mulVec, dotProduct_add, hS, hH]
    by_cases hz : Bᵀ *ᵥ q = 0
    · have hjump : ∃ j e, stokesRectanglePZeroJump A (E *ᵥ q) j e ≠ 0 := by
        by_contra! h
        exact (hdiv q hq h) ((hD q).symm.trans hz)
      simp only [hz, mulVec_zero, zero_dotProduct, zero_add, hC₁, hC₂]
      exact ⟨lscMacroelement_jumpEnergy_pos A (fun _ => by norm_num) (fun _ _ => by norm_num) hjump,
        lscMacroelement_jumpEnergy_pos A hweight hweightpos hjump⟩
    · have hmass : 0 < (Bᵀ *ᵥ q) ⬝ᵥ (T⁻¹ *ᵥ (Bᵀ *ᵥ q)) := by
        simpa using hTinv.dotProduct_mulVec_pos hz
      have hTv : T⁻¹ *ᵥ (Bᵀ *ᵥ q) ≠ 0 := by
        intro h
        exact hz ((Matrix.mulVec_injective_iff_isUnit.mpr hTinv.isUnit)
          (h.trans (Matrix.mulVec_zero _).symm))
      exact ⟨add_pos_of_pos_of_nonneg hmass hC₁n,
        add_pos_of_pos_of_nonneg (hF _ hTv) hC₂n⟩
  have hG := lsc_isUnit_of_energy (fun q hq => (hpos q hq).1)
  have hL := lsc_isUnit_of_energy (fun q hq => (hpos q hq).2)
  exact ⟨hG, hL, (hG.mul (Matrix.isUnit_nonsing_inv_iff.mpr hL)).mul hG⟩

end
end ElmanSilvesterWathen.Chapter09
