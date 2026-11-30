/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareCoefficientEstimates
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquareLineJacobi

/-!
# Elman, Silvester and Wathen, Chapter 7: Weak multiplication for the horizontal line split on fitted square meshes

This module accompanies Chapter 7 of [elman2014finite]. The unscaled horizontal line Jacobi
remainder acts as multiplication by $2\epsilon$, with an $O(h)$ error in the physical weak pairing
on the fitted $Q_1$ meshes.
-/

open Matrix
open scoped Matrix

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 Chapter06 MeasureTheory Set SobolevMultiIndex
open scoped RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "G[" n "," h "]" => poissonUniformSquareDomain n h
local notation "H[" n "," h "]" => SobolevEuclidean 2 1 2 (G[n,h])
local notation "E[" n "]" => EuclideanSpace ℝ (Fin n × Fin n)

private theorem squareQ1LineJacobiMolecule_coeff_bound (ε : ℝ) (w : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc (0 : ℝ) 1,
      (∑ x : Fin 3, ∑ y : Fin 3, |squareQ1LineJacobiMolecule h ε w y x|) ≤ C := by
  let f (h : ℝ) := ∑ x : Fin 3, ∑ y : Fin 3, |squareQ1LineJacobiMolecule h ε w y x|
  have hc : Continuous f := by
    apply continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => Continuous.abs ?_
    fin_cases x <;> fin_cases y <;> norm_num [squareQ1LineJacobiMolecule] <;> fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc.image hc).bddAbove
  refine ⟨max 0 C, le_max_left _ _, fun h hh => ?_⟩
  exact (hC ⟨h, hh, rfl⟩).trans (le_max_right _ _)

set_option maxHeartbeats 1200000 in
-- Apply the coefficientwise variation bound to the sum of the six shifts.
private theorem squareQ1LineJacobiRemainder_norm_sub_le {n : ℕ} {h : ℝ} (hh : h ≠ 0)
    (ε : ℝ) (w : V) (a : Fin n × Fin n → ℝ) (L : ℝ)
    (hvar : ∀ x y, ‖(WithLp.toLp 2 (fun i => squareQ1GridOffsetSample a i x y - a i) :
      E[n])‖ ≤ L) :
    ‖(WithLp.toLp 2 (squareQ1LineJacobiRemainder n h ε w *ᵥ a - (2 * ε) • a) :
      E[n])‖ ≤ (∑ x : Fin 3, ∑ y : Fin 3, |squareQ1LineJacobiMolecule h ε w y x|) * L := by
  let d (x y : Fin 3) : E[n] := WithLp.toLp 2 (fun i => squareQ1GridOffsetSample a i x y - a i)
  have he : (WithLp.toLp 2 (squareQ1LineJacobiRemainder n h ε w *ᵥ a - (2 * ε) • a) :
      E[n]) = ∑ x : Fin 3, ∑ y : Fin 3, squareQ1LineJacobiMolecule h ε w y x • d x y := by
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      squareQ1LineJacobiRemainder_mulVec hh, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, d, mul_sub, Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_mul]
    rw [squareQ1LineJacobiMolecule_sum]
  rw [he]
  calc
    _ ≤ ∑ x : Fin 3, ‖∑ y : Fin 3, squareQ1LineJacobiMolecule h ε w y x • d x y‖ :=
      norm_sum_le _ _
    _ ≤ ∑ x : Fin 3, ∑ y : Fin 3, |squareQ1LineJacobiMolecule h ε w y x| * L := by
      refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun y _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hvar x y) (abs_nonneg _)
    _ = _ := by simp only [Finset.sum_mul]

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

private theorem squareQ1Coefficient_norm_le {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh)
    (hmass : poissonMassMatrix (poissonFreeNodalBasis (poissonQ1MassBasis M.mesh)
      M.interiorEmbedding) = poissonSquareQ1AssembledMass n h)
    (a : Fin n × Fin n → ℝ) :
    let φ := poissonFreeNodalBasis (poissonQ1MassBasis M.mesh) M.interiorEmbedding
    let u := ∑ i, a i • (φ i : H[n,h])
    ‖(WithLp.toLp 2 a : E[n])‖ ≤ (3 / h) * ‖poissonVolumeValue u‖ := by
  intro φ u
  have he : a ⬝ᵥ (poissonSquareQ1AssembledMass n h *ᵥ a) =
      ‖poissonVolumeValue u‖ ^ 2 := by
    rw [← hmass]
    exact poissonMassMatrix_quadratic φ a
  have h₀ := poissonSquareQ1AssembledMass_lower n h a
  rw [he] at h₀
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).1
  calc
    _ = (3 / h) ^ 2 * ((1 / 9 : ℝ) * h ^ 2 * ‖(WithLp.toLp 2 a : E[n])‖ ^ 2) := by
      field_simp [hh.ne']
      ring
    _ ≤ (3 / h) ^ 2 * ‖poissonVolumeValue u‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h₀ (sq_nonneg _)
    _ = _ := by ring

end
end ElmanSilvesterWathen.Chapter07


namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 Chapter06 MeasureTheory Set SobolevMultiIndex
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "G[" n "," h "]" => poissonUniformSquareDomain n h
local notation "H[" n "," h "]" => SobolevEuclidean 2 1 2 (G[n,h])
local notation "E[" n "]" => EuclideanSpace ℝ (Fin n × Fin n)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

set_option maxHeartbeats 1800000 in
-- Bound the mass defect and the six shifted differences in their physical norms.
private theorem squareLineJacobi_weak_bound {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) (hle : h ≤ 1)
    (hmass : poissonMassMatrix (poissonFreeNodalBasis (poissonQ1MassBasis M.mesh)
      M.interiorEmbedding) = poissonSquareQ1AssembledMass n h)
    (ε : ℝ) (w : V) (a b : Fin n × Fin n → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hcoeff : (∑ x : Fin 3, ∑ y : Fin 3, |squareQ1LineJacobiMolecule h ε w y x|) ≤ C) :
    let φ := poissonFreeNodalBasis (poissonQ1MassBasis M.mesh) M.interiorEmbedding
    let u := ∑ i, a i • (φ i : H[n,h])
    let v := ∑ i, b i • (φ i : H[n,h])
    |h ^ 2 * (a ⬝ᵥ b) - ∫ x in (G[n,h] : Set V), fn u x * fn v x| ≤
      (h ^ 2 / 4) * (gradNorm u ^ 2 + gradNorm v ^ 2) →
    (∀ x y, ‖(WithLp.toLp 2 (fun i => squareQ1GridOffsetSample a i x y - a i) :
      E[n])‖ ≤ 2 * Real.sqrt 3 * gradNorm u) →
    |h ^ 2 * ((squareQ1LineJacobiRemainder n h ε w *ᵥ a) ⬝ᵥ b) -
      weakMultiplicationPairing G[n,h] (fun _ => 2 * ε) u v| ≤
      h * (|ε| / 2 + 3 * Real.sqrt 3 * C) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  intro φ u v hdefect hvar
  let R := squareQ1LineJacobiRemainder n h ε w
  let d : Fin n × Fin n → ℝ := R *ᵥ a - (2 * ε) • a
  let W := ∫ x in (G[n,h] : Set V), fn u x * fn v x
  let S := ‖u‖ ^ 2 + ‖v‖ ^ 2
  let μ := Real.sqrt 3
  have hμ : 0 ≤ μ := Real.sqrt_nonneg _
  have hu := gradNorm_le_norm u
  have hv := gradNorm_le_norm v
  have hvL : ‖poissonVolumeValue v‖ ≤ ‖v‖ := norm_weakDeriv_le v 0
  have hD : ‖(WithLp.toLp 2 d : E[n])‖ ≤ C * (2 * μ * ‖u‖) := by
    calc
      _ ≤ (∑ x : Fin 3, ∑ y : Fin 3, |squareQ1LineJacobiMolecule h ε w y x|) *
          (2 * μ * gradNorm u) := squareQ1LineJacobiRemainder_norm_sub_le hh.ne' ε w a _ hvar
      _ ≤ _ := mul_le_mul hcoeff (mul_le_mul_of_nonneg_left hu (by positivity))
        (mul_nonneg (by positivity) (gradNorm_nonneg _)) hC
  have hB : ‖(WithLp.toLp 2 b : E[n])‖ ≤ (3 / h) * ‖v‖ :=
    (squareQ1Coefficient_norm_le M hmass b).trans
      (mul_le_mul_of_nonneg_left hvL (by positivity))
  have hDot : |d ⬝ᵥ b| ≤ ‖(WithLp.toLp 2 d : E[n])‖ * ‖(WithLp.toLp 2 b : E[n])‖ := by
    have h := abs_real_inner_le_norm (WithLp.toLp 2 d : E[n]) (WithLp.toLp 2 b : E[n])
    rw [EuclideanSpace.real_inner_eq_sum] at h
    simpa only [dotProduct, WithLp.ofLp_toLp, mul_comm] using h
  have hprod : 2 * (‖u‖ * ‖v‖) ≤ S := by
    dsimp only [S]
    nlinarith only [sq_nonneg (‖u‖ - ‖v‖)]
  have hpair : |h ^ 2 * (d ⬝ᵥ b)| ≤ h * (3 * μ * C) * S := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
    calc
      _ ≤ h ^ 2 * ((C * (2 * μ * ‖u‖)) * ((3 / h) * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (hDot.trans (mul_le_mul hD hB (norm_nonneg _) (by positivity)))
          (sq_nonneg h)
      _ = (h * (3 * μ * C)) * (2 * (‖u‖ * ‖v‖)) := by
        field_simp [hh.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
  have hgrad : gradNorm u ^ 2 + gradNorm v ^ 2 ≤ S :=
    add_le_add (pow_le_pow_left₀ (gradNorm_nonneg _) hu 2)
      (pow_le_pow_left₀ (gradNorm_nonneg _) hv 2)
  have hh2 : h ^ 2 ≤ h := by nlinarith only [mul_nonneg hh.le (sub_nonneg.mpr hle)]
  have hmass' : |(2 * ε) * (h ^ 2 * (a ⬝ᵥ b) - W)| ≤ h * (|ε| / 2) * S := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    calc
      _ ≤ (2 * |ε|) * ((h ^ 2 / 4) * (gradNorm u ^ 2 + gradNorm v ^ 2)) :=
        mul_le_mul_of_nonneg_left hdefect (by positivity)
      _ ≤ (2 * |ε|) * ((h / 4) * S) := by
        gcongr
      _ = _ := by ring
  have hw : weakMultiplicationPairing G[n,h] (fun _ => 2 * ε) u v = (2 * ε) * W := by
    rw [weakMultiplicationPairing]
    dsimp only [W]
    simp only [mul_assoc, integral_const_mul]
  rw [hw]
  have he : h ^ 2 * ((R *ᵥ a) ⬝ᵥ b) - (2 * ε) * W =
      h ^ 2 * (d ⬝ᵥ b) + (2 * ε) * (h ^ 2 * (a ⬝ᵥ b) - W) := by
    simp only [d, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  change |h ^ 2 * ((R *ᵥ a) ⬝ᵥ b) - (2 * ε) * W| ≤ h * (|ε| / 2 + 3 * μ * C) * S
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hpair hmass').trans_eq (by ring))

end
end ElmanSilvesterWathen.Chapter07


namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02 MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "G[" n "," h "]" => poissonUniformSquareDomain n h
local notation "H[" n "," h "]" => SobolevEuclidean 2 1 2 (G[n,h])

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

private theorem squareQ1OffsetShift_mulVec_eq_sample (n : ℕ) (x y : Fin 3)
    (a : Fin n × Fin n → ℝ) :
    squareQ1OffsetShift n x y *ᵥ a = fun i => squareQ1GridOffsetSample a i x y := by
  funext i
  simp only [Matrix.mulVec, dotProduct, squareQ1OffsetShift_apply, squareQ1GridOffsetSample,
    ite_mul, one_mul, zero_mul]

/-- **Equations (7.33)–(7.36)** of [elman2014finite]. The unscaled horizontal
line Jacobi remainder acts as multiplication by $2\epsilon$, with an
$O(h)$ error in the physical weak pairing on the fitted $Q_1$ meshes. -/
theorem squareQ1LineJacobi_weakMultiplication_estimate (ε : ℝ) (w : FlowSpace 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {h : ℝ} {hh : 0 < h}
      (M : PoissonUniformSquareMesh n hh), h ≤ 1 → ∀ a b : Fin n × Fin n → ℝ,
      let φ := poissonFreeNodalBasis (poissonQ1MassBasis M.mesh) M.interiorEmbedding
      let u := ∑ i, a i • (φ i : H[n,h])
      let v := ∑ i, b i • (φ i : H[n,h])
      |h ^ 2 * ((squareQ1LineJacobiRemainder n h ε w *ᵥ a) ⬝ᵥ b) -
        weakMultiplicationPairing G[n,h] (fun _ => 2 * ε) u v| ≤
        C * h * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  obtain ⟨C, hC, hcoeff⟩ := squareQ1LineJacobiMolecule_coeff_bound ε w
  refine ⟨|ε| / 2 + 3 * Real.sqrt 3 * C, by positivity, ?_⟩
  intro n h hh M hle a b φ u v
  have hstiff : poissonStiffness φ = poissonSquareQ1Stencil n :=
    M.poissonSquarePhysicalStiffness_eq
  have he : a ⬝ᵥ (poissonSquareQ1Stencil n *ᵥ a) = gradNorm u ^ 2 := by
    rw [← hstiff]
    exact poissonStiffness_quadratic φ a
  have hvar (x y : Fin 3) :
      ‖(WithLp.toLp 2 (fun i => squareQ1GridOffsetSample a i x y - a i) :
        EuclideanSpace ℝ (Fin n × Fin n))‖ ≤ 2 * Real.sqrt 3 * gradNorm u := by
    have h := squareQ1OffsetShift_difference_le n x y a
    rw [squareQ1OffsetShift_mulVec_eq_sample, he, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_sq (gradNorm_nonneg u)] at h
    rw [mul_assoc]
    exact h
  have h' := squareLineJacobi_weak_bound M hle M.poissonSquarePhysicalMass_eq ε w a b
    hC (hcoeff h ⟨hh.le, hle⟩) (M.poissonSquarePhysicalMass_lumped_error a b) hvar
  simpa only [mul_comm h] using h'

/-- Reconstruct a free coefficient vector as a physical conforming
$Q_1$ function on the fitted square mesh. -/
def squareQ1LineNodalMap {n : ℕ} {h : ℝ} {hh : 0 < h} (M : PoissonUniformSquareMesh n hh) :
    (Fin n × Fin n → ℝ) →ₗ[ℝ] H[n,h] :=
  let φ := poissonFreeNodalBasis (poissonQ1MassBasis M.mesh) M.interiorEmbedding
  ∑ i, (LinearMap.proj i).smulRight (φ i : H[n,h])

private theorem squareQ1LineNodalMap_apply {n : ℕ} {h : ℝ} {hh : 0 < h}
    (M : PoissonUniformSquareMesh n hh) (a : Fin n × Fin n → ℝ) :
    squareQ1LineNodalMap M a =
      ∑ i, a i •
        (poissonFreeNodalBasis (poissonQ1MassBasis M.mesh) M.interiorEmbedding i : H[n,h]) := by
  simp only [squareQ1LineNodalMap, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]

open Filter in
/-- The horizontal line splitting on a family of physical conforming square
$Q_1$ meshes satisfies the weak multiplication property of (7.27). -/
theorem squareQ1LineJacobi_isWeakMultiplication {Ω : Opens (FlowSpace 2)}
    (n : ℕ → ℕ) (h : ℕ → ℝ) (hpos : ∀ j, 0 < h j) (hsize : ∀ j, h j ≤ 1)
    (hlim : Tendsto h atTop (nhds 0))
    (D : ∀ j, G[n j,h j] = Ω) (M : ∀ j, PoissonUniformSquareMesh (n j) (hpos j))
    (ε : ℝ) (w : FlowSpace 2) :
    IsWeakMultiplication Ω h (fun j => squareQ1LineJacobiRemainder (n j) (h j) ε w)
      (fun j => D j ▸ squareQ1LineNodalMap (M j)) (fun _ => 2 * ε) := by
  obtain ⟨C, hC, hdef⟩ := squareQ1LineJacobi_weakMultiplication_estimate ε w
  refine ⟨memLp_top_const _, fun j => C * h j, fun j => mul_nonneg hC (hpos j).le, ?_, ?_⟩
  · simpa only [mul_zero] using tendsto_const_nhds.mul hlim
  · intro j a b
    have he (Z : Opens (FlowSpace 2)) (hZ : G[n j,h j] = Z) :
        let U : (Fin (n j) × Fin (n j) → ℝ) →ₗ[ℝ] SobolevEuclidean 2 1 2 Z :=
          hZ ▸ squareQ1LineNodalMap (M j)
        |h j ^ 2 * ((squareQ1LineJacobiRemainder (n j) (h j) ε w *ᵥ a) ⬝ᵥ b) -
          weakMultiplicationPairing Z (fun _ => 2 * ε) (U a) (U b)| ≤
          C * h j * (‖U a‖ ^ 2 + ‖U b‖ ^ 2 + ‖U a‖ + ‖U b‖) := by
      subst Z
      dsimp only
      simp_rw [squareQ1LineNodalMap_apply]
      refine (hdef (M j) (hsize j) a b).trans ?_
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (hpos j).le)
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans
        (le_add_of_nonneg_right (norm_nonneg _))
    exact he Ω (D j)

end
end ElmanSilvesterWathen.Chapter07
