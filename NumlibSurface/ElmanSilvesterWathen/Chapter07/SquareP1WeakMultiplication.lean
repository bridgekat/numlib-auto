/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter07.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareP1Transport

/-!
# Elman, Silvester and Wathen, Chapter 7: Weak multiplication for the fitted triangular horizontal line splitting

This module accompanies Chapter 7 of [elman2014finite]. The part of the fitted P₁ operator coupling
different horizontal lines, with the sign for block Jacobi iteration.
-/

open Filter Matrix MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped Matrix Topology

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 Chapter06

noncomputable section

local notation "V" => FlowSpace 2

/-- The part of the fitted P₁ operator coupling different horizontal lines,
with the sign for block Jacobi iteration. -/
def squareP1LineJacobiRemainder {n : ℕ} {h : ℝ} (hh : 0 < h) (ε : ℝ) (w : V) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  let A := squareP1TransportMatrix hh ε w
  blockDiagPart Prod.snd A - A

/-- The coefficients coupling different horizontal lines of the triangular stencil. -/
def squareP1LineJacobiMolecule (h ε : ℝ) (w : V) (d : Fin 3 × Fin 3) : ℝ :=
  if d.2 = 1 then 0 else -p1ConvectionDiffusionMolecule h ε (w 0) (w 1) 0 d.1 d.2

/-- The actual block Jacobi remainder has the off-line P₁ molecule. -/
theorem squareP1LineJacobiRemainder_eq_molecule {n : ℕ} {h : ℝ} (hh : 0 < h)
    (ε : ℝ) (w : V) :
    squareP1LineJacobiRemainder (n := n) hh ε w =
      ∑ d : Fin 3 × Fin 3, squareP1LineJacobiMolecule h ε w d •
        squareQ1OffsetShift n d.1 d.2 := by
  ext i j
  simp only [squareP1LineJacobiRemainder, Matrix.sub_apply, blockDiagPart_apply,
    squareP1TransportMatrix_eq_molecule, Matrix.sum_apply]
  by_cases hij : i.2 = j.2
  · rw [ite_eq_left hij, sub_self]
    symm
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases h1 : d.2 = 1
    · simp [squareP1LineJacobiMolecule, h1]
    · have hd : ¬ ((i.2 : ℕ) + (d.2 : ℕ) = (j.2 : ℕ) + 1) := by
        rw [hij, Nat.add_right_inj]
        exact fun he => h1 (Fin.ext he)
      simp [squareQ1OffsetShift_apply, hd]
  · rw [ite_eq_right hij, zero_sub, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h1 : d.2 = 1
    · have hd : ¬ ((i.2 : ℕ) + (d.2 : ℕ) = (j.2 : ℕ) + 1) := by
        rw [h1]
        intro hp
        apply hij
        exact Fin.ext (by simpa only [Fin.val_one, Nat.add_left_inj] using hp)
      simp only [Matrix.smul_apply, smul_eq_mul, squareP1LineJacobiMolecule, ite_eq_left h1,
        squareQ1OffsetShift_apply, hd, and_false, ite_false, mul_zero, neg_zero]
    · simp only [Matrix.smul_apply, smul_eq_mul, squareP1LineJacobiMolecule,
        ite_eq_right h1, neg_mul]

/-- The triangular off-line coefficients sum to the limiting weight (2\epsilon). -/
theorem squareP1LineJacobiMolecule_sum (h ε : ℝ) (w : V) :
    ∑ d : Fin 3 × Fin 3, squareP1LineJacobiMolecule h ε w d = 2 * ε := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, squareP1LineJacobiMolecule,
    p1ConvectionDiffusionMolecule_eq]
  ring

private theorem squareP1LineJacobiMolecule_coeff_bound (ε : ℝ) (w : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc (0 : ℝ) 1,
      (∑ d : Fin 3 × Fin 3, |squareP1LineJacobiMolecule h ε w d|) ≤ C := by
  have hc : Continuous fun h : ℝ =>
      ∑ d : Fin 3 × Fin 3, |squareP1LineJacobiMolecule h ε w d| := by
    apply continuous_finsetSum _ fun d _ => Continuous.abs ?_
    obtain ⟨x, y⟩ := d
    fin_cases x <;> fin_cases y <;>
      norm_num [squareP1LineJacobiMolecule, p1ConvectionDiffusionMolecule_eq] <;> fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc.image hc).bddAbove
  refine ⟨max 0 C, le_max_left _ _, fun h hh => ?_⟩
  exact (hC ⟨h, hh, rfl⟩).trans (le_max_right _ _)

local notation "G[" n "," h "]" => poissonUniformSquareDomain n h
local notation "E[" n "]" => EuclideanSpace ℝ (Fin n × Fin n)

private theorem squareP1Coefficient_norm_le {n : ℕ} {h : ℝ} (hh : 0 < h)
    (a : Fin n × Fin n → ℝ) :
    ‖(WithLp.toLp 2 a : E[n])‖ ≤
      (2 / h) * ‖poissonVolumeValue (squareP1NodalMap hh a)‖ := by
  have hs : ‖(WithLp.toLp 2 a : E[n])‖ ^ 2 = a ⬝ᵥ a := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, pow_two]
  have hm := squareP1Mass_lower hh a
  rw [← hs] at hm
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have he := mul_le_mul_of_nonneg_left hm (show 0 ≤ (h ^ 2)⁻¹ from by positivity)
  calc
    _ = (h ^ 2)⁻¹ * (h ^ 2 * ‖(WithLp.toLp 2 a : E[n])‖ ^ 2) := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hh.ne'), one_mul]
    _ ≤ _ := he
    _ = _ := by ring

private theorem squareP1OffsetShift_difference_le {n : ℕ} {h : ℝ} (hh : 0 < h)
    (d : Fin 3 × Fin 3) (a : Fin n × Fin n → ℝ) :
    ‖(WithLp.toLp 2 (squareQ1OffsetShift n d.1 d.2 *ᵥ a - a) : E[n])‖ ≤
      2 * Real.sqrt 3 * gradNorm (squareP1NodalMap hh a) := by
  have hK := (squareP1Stiffness_sub_Q1_posSemidef n).dotProduct_mulVec_nonneg a
  simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg,
    ← squareP1TransportMatrix_stiffness hh, squareP1TransportMatrix_energy] at hK
  calc
    _ ≤ 2 * Real.sqrt (3 * (a ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ a))) :=
      squareQ1OffsetShift_difference_le n d.1 d.2 a
    _ ≤ 2 * Real.sqrt (3 * gradNorm (squareP1NodalMap hh a) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hK (by norm_num)))
        (by norm_num)
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
        Real.sqrt_sq (gradNorm_nonneg _), mul_assoc]

private theorem squareP1Remainder_norm_sub_le {n : ℕ} {h : ℝ} (hh : 0 < h)
    (ε : ℝ) (w : V) (a : Fin n × Fin n → ℝ) (C : ℝ)
    (hC : (∑ d : Fin 3 × Fin 3, |squareP1LineJacobiMolecule h ε w d|) ≤ C) :
    ‖(WithLp.toLp 2 (squareP1LineJacobiRemainder hh ε w *ᵥ a - (2 * ε) • a) : E[n])‖ ≤
      C * (2 * Real.sqrt 3 * gradNorm (squareP1NodalMap hh a)) := by
  let r := squareP1LineJacobiMolecule h ε w
  let u (d : Fin 3 × Fin 3) : E[n] :=
    WithLp.toLp 2 (squareQ1OffsetShift n d.1 d.2 *ᵥ a - a)
  have he :
      (WithLp.toLp 2 (squareP1LineJacobiRemainder hh ε w *ᵥ a - (2 * ε) • a) : E[n]) =
        ∑ d, r d • u d := by
    rw [squareP1LineJacobiRemainder_eq_molecule, Matrix.sum_mulVec]
    ext i
    simp only [Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, u, mul_sub, Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_mul]
    rw [show ∑ d, r d = 2 * ε from squareP1LineJacobiMolecule_sum h ε w]
  rw [he]
  let L : ℝ := 2 * Real.sqrt 3 * gradNorm (squareP1NodalMap hh a)
  calc
    _ ≤ ∑ d, ‖r d • u d‖ := norm_sum_le _ _
    _ ≤ ∑ d, |r d| * L := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (squareP1OffsetShift_difference_le hh d a) (abs_nonneg _)
    _ = (∑ d, |r d|) * L := (Finset.sum_mul _ _ _).symm
    _ ≤ C * L := mul_le_mul_of_nonneg_right hC
      (mul_nonneg (by positivity) (gradNorm_nonneg _))

set_option maxHeartbeats 1700000 in
-- Combine the shifted lattice error and the mass-lumping error in the physical norms.
/-- The horizontal P₁ line-splitting remainder has an (O(h)) defect
as a weak multiplication by the constant (2\epsilon). -/
theorem squareP1LineJacobi_weakMultiplication_estimate (ε : ℝ) (w : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {h : ℝ} (hh : 0 < h), h ≤ 1 →
      ∀ a b : Fin n × Fin n → ℝ,
      let u := squareP1NodalMap hh a
      let v := squareP1NodalMap hh b
      |h ^ 2 * ((squareP1LineJacobiRemainder hh ε w *ᵥ a) ⬝ᵥ b) -
        weakMultiplicationPairing G[n,h] (fun _ => 2 * ε) u v| ≤
        C * h * (‖u‖ * ‖v‖) := by
  obtain ⟨C, hC, hr⟩ := squareP1LineJacobiMolecule_coeff_bound ε w
  refine ⟨4 * Real.sqrt 3 * C + |ε| / 2, by positivity, ?_⟩
  intro n h hh hle a b u v
  let d := squareP1LineJacobiRemainder hh ε w *ᵥ a - (2 * ε) • a
  let W := ∫ p in (G[n,h] : Set V), fn u p * fn v p
  have hDu : ‖(WithLp.toLp 2 d : E[n])‖ ≤ C * (2 * Real.sqrt 3 * ‖u‖) :=
    (squareP1Remainder_norm_sub_le hh ε w a C (hr h ⟨hh.le, hle⟩)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gradNorm_le_norm _)
        (by positivity)) hC)
  have hDv : ‖(WithLp.toLp 2 b : E[n])‖ ≤ (2 / h) * ‖v‖ :=
    (squareP1Coefficient_norm_le hh b).trans
      (mul_le_mul_of_nonneg_left (norm_weakDeriv_le v 0) (by positivity))
  have hDot : |d ⬝ᵥ b| ≤ ‖(WithLp.toLp 2 d : E[n])‖ * ‖(WithLp.toLp 2 b : E[n])‖ := by
    have he := abs_real_inner_le_norm (WithLp.toLp 2 d : E[n]) (WithLp.toLp 2 b : E[n])
    rw [EuclideanSpace.real_inner_eq_sum] at he
    simpa only [dotProduct, WithLp.ofLp_toLp, mul_comm] using he
  have hpair : |h ^ 2 * (d ⬝ᵥ b)| ≤ (4 * Real.sqrt 3 * C) * h * (‖u‖ * ‖v‖) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
    calc
      _ ≤ h ^ 2 * (C * (2 * Real.sqrt 3 * ‖u‖) * ((2 / h) * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (hDot.trans (mul_le_mul hDu hDv (norm_nonneg _) (by positivity)))
          (sq_nonneg h)
      _ = _ := by
        field_simp [hh.ne']
        ring
  have hm : b ⬝ᵥ ((squareP1LumpedMass hh - squareP1Mass hh) *ᵥ a) =
      h ^ 2 * (a ⬝ᵥ b) - W := by
    rw [sub_mulVec, dotProduct_sub, squareP1LumpedMass_eq, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, dotProduct_comm b a, squareP1Mass_bilinear,
      poissonL2_inner]
    rfl
  have hd := squareP1MassDefect_bilinear hh a b
  rw [hm] at hd
  have hmass : |(2 * ε) * (h ^ 2 * (a ⬝ᵥ b) - W)| ≤
      (|ε| / 2) * h * (‖u‖ * ‖v‖) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    have hh2 : h ^ 2 ≤ h := by nlinarith only [mul_nonneg hh.le (sub_nonneg.mpr hle)]
    have hg : (h ^ 2 / 4) * gradNorm u * gradNorm v ≤ (h / 4) * ‖u‖ * ‖v‖ := by
      exact mul_le_mul (mul_le_mul (by linarith) (gradNorm_le_norm u)
        (gradNorm_nonneg _) (by positivity)) (gradNorm_le_norm v)
        (gradNorm_nonneg _) (by positivity)
    calc
      _ ≤ (2 * |ε|) * ((h / 4) * ‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (hd.trans hg) (by positivity)
      _ = _ := by ring
  have hw : weakMultiplicationPairing G[n,h] (fun _ => 2 * ε) u v = (2 * ε) * W := by
    rw [weakMultiplicationPairing]
    dsimp only [W]
    simp only [mul_assoc, integral_const_mul]
  have he : h ^ 2 * ((squareP1LineJacobiRemainder hh ε w *ᵥ a) ⬝ᵥ b) - (2 * ε) * W =
      h ^ 2 * (d ⬝ᵥ b) + (2 * ε) * (h ^ 2 * (a ⬝ᵥ b) - W) := by
    simp only [d, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  rw [hw, he]
  exact (abs_add_le _ _).trans ((add_le_add hpair hmass).trans_eq (by ring))


/-- **Equations (7.32)–(7.36)** of [elman2014finite]. The fitted triangular
horizontal line-split family has weak multiplication by (2\epsilon).
The square bilinear counterpart is `squareQ1LineJacobi_isWeakMultiplication`. -/
theorem lineSplitting_weakMultiplication {Ω : Opens V}
    (n : ℕ → ℕ) (h : ℕ → ℝ) (hpos : ∀ j, 0 < h j) (hsize : ∀ j, h j ≤ 1)
    (hlim : Tendsto h atTop (𝓝 0)) (D : ∀ j, G[n j,h j] = Ω) (ε : ℝ) (w : V) :
    IsWeakMultiplication Ω h (fun j => squareP1LineJacobiRemainder (n := n j) (hpos j) ε w)
      (fun j => D j ▸ squareP1NodalMap (n := n j) (hpos j)) (fun _ => 2 * ε) := by
  obtain ⟨C, hC, hdef⟩ := squareP1LineJacobi_weakMultiplication_estimate ε w
  refine ⟨memLp_top_const _, fun j => C * h j, fun j => mul_nonneg hC (hpos j).le, ?_, ?_⟩
  · simpa only [mul_zero] using hlim.const_mul C
  · intro j a b
    have he (Z : Opens V) (hZ : G[n j,h j] = Z) :
        let U : (Fin (n j) × Fin (n j) → ℝ) →ₗ[ℝ] SobolevEuclidean 2 1 2 Z :=
          hZ ▸ squareP1NodalMap (n := n j) (hpos j)
        |h j ^ 2 * ((squareP1LineJacobiRemainder (hpos j) ε w *ᵥ a) ⬝ᵥ b) -
          weakMultiplicationPairing Z (fun _ => 2 * ε) (U a) (U b)| ≤
          C * h j * (‖U a‖ ^ 2 + ‖U b‖ ^ 2 + ‖U a‖ + ‖U b‖) := by
      subst Z
      dsimp only
      refine (hdef (hpos j) (hsize j) a b).trans
        (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (hpos j).le))
      nlinarith only [norm_nonneg (squareP1NodalMap (hpos j) a),
        norm_nonneg (squareP1NodalMap (hpos j) b),
        sq_nonneg (‖squareP1NodalMap (hpos j) a‖ - ‖squareP1NodalMap (hpos j) b‖)]
    exact he Ω (D j)

end
end ElmanSilvesterWathen.Chapter07
