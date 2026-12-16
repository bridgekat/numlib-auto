/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
import Numlib.Analysis.Analytic.Division.Banach
import Numlib.Analysis.Analytic.Division.CoefficientTail

/-!
# Cauchy multiplication of absolutely summable coefficients
-/

open Function Set
open scoped BigOperators

namespace lp

open DiscreteConvolution

variable {ι 𝕜 : Type*} [AddMonoid ι] [NontriviallyNormedField 𝕜]

omit [AddMonoid ι] in
private theorem summable_coeff_norm (f : lp (fun _ : ι ↦ 𝕜) 1) :
    Summable fun i ↦ ‖f i‖ := by
  simpa using (lp.memℓp f).summable (by simp : 0 < (1 : ENNReal).toReal)

private theorem fiber_eq_add_preimage (x : ι) :
    addFiber x = (fun ij : ι × ι ↦ ij.1 + ij.2) ⁻¹' {x} := by
  ext ij
  simp [mem_addFiber]

private theorem hasSum_convolution_majorant (f g : lp (fun _ : ι ↦ 𝕜) 1) :
    HasSum (fun x ↦ ∑' ij : addFiber x, ‖f ij.1.1‖ * ‖g ij.1.2‖) (‖f‖ * ‖g‖) := by
  have hf := summable_coeff_norm f
  have hg := summable_coeff_norm g
  have hf' : Summable fun i ↦ ‖‖f i‖‖ := by simpa using hf
  have hg' : Summable fun i ↦ ‖‖g i‖‖ := by simpa using hg
  have h :=
    (summable_mul_of_summable_norm hf' hg').hasSum.tsum_fiberwise (fun ij : ι × ι ↦ ij.1 + ij.2)
  rw [← tsum_mul_tsum_of_summable_norm hf' hg', ← norm_eq_tsum_norm_one,
    ← norm_eq_tsum_norm_one] at h
  convert h using 1
  funext x
  exact (Set.equivOfEq (fiber_eq_add_preimage x)).tsum_eq
    (fun ij ↦ ‖f ij.1.1‖ * ‖g ij.1.2‖)

private theorem norm_addRingConvolution_le_majorant (f g : lp (fun _ : ι ↦ 𝕜) 1)
    (x : ι) :
    ‖addRingConvolution f g x‖ ≤ ∑' ij : addFiber x, ‖f ij.1.1‖ * ‖g ij.1.2‖ := by
  have hf : Summable fun i ↦ ‖‖f i‖‖ := by simpa using summable_coeff_norm f
  have hg : Summable fun i ↦ ‖‖g i‖‖ := by simpa using summable_coeff_norm g
  rw [addRingConvolution_apply]
  exact tsum_of_norm_bounded ((summable_mul_of_summable_norm hf hg).subtype _).hasSum
    (fun _ ↦ norm_mul_le _ _)

private noncomputable def convolutionCoeffs (f g : lp (fun _ : ι ↦ 𝕜) 1) :
    lp (fun _ : ι ↦ 𝕜) 1 :=
  ⟨addRingConvolution f g, by
    have h := (hasSum_convolution_majorant f g).summable.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (norm_addRingConvolution_le_majorant f g)
    exact (memℓp_gen_iff (p := 1) (by simp)).mpr (by simpa using h)⟩

private theorem norm_convolutionCoeffs_le (f g : lp (fun _ : ι ↦ 𝕜) 1) :
    ‖convolutionCoeffs f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [norm_eq_tsum_norm_one]
  have h := hasSum_convolution_majorant f g
  have hle := norm_addRingConvolution_le_majorant f g
  have hs := h.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  exact (hs.tsum_le_tsum hle h.summable).trans_eq h.tsum_eq

variable [Finset.HasAntidiagonal ι]

private theorem convolutionCoeffs_apply (f g : lp (fun _ : ι ↦ 𝕜) 1) (x : ι) :
    convolutionCoeffs f g x = ∑ ij ∈ Finset.antidiagonal x, f ij.1 * g ij.2 :=
  addRingConvolution_eq_sum_antidiagonal _ _ _

private noncomputable def convolutionLinear : lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜]
    lp (fun _ : ι ↦ 𝕜) 1 →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 1 :=
  LinearMap.mk₂ 𝕜 convolutionCoeffs
    (by
      intro f g h
      apply lp.ext
      funext x
      change convolutionCoeffs (f + g) h x = convolutionCoeffs f h x + convolutionCoeffs g h x
      simp only [convolutionCoeffs_apply, FunLike.coe_add, Pi.add_apply, add_mul,
        Finset.sum_add_distrib])
    (by
      intro c f g
      apply lp.ext
      funext x
      change convolutionCoeffs (c • f) g x = c * convolutionCoeffs f g x
      simp only [convolutionCoeffs_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
        Finset.mul_sum])
    (by
      intro f g h
      apply lp.ext
      funext x
      change convolutionCoeffs f (g + h) x = convolutionCoeffs f g x + convolutionCoeffs f h x
      simp only [convolutionCoeffs_apply, FunLike.coe_add, Pi.add_apply, mul_add,
        Finset.sum_add_distrib])
    (by
      intro c f g
      apply lp.ext
      funext x
      change convolutionCoeffs f (c • g) x = c * convolutionCoeffs f g x
      simp only [convolutionCoeffs_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        mul_left_comm _ c, Finset.mul_sum])

/-- The Cauchy product is a bounded bilinear map on absolutely summable coefficients. -/
noncomputable def coefficientConvolution : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜]
    lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ι ↦ 𝕜) 1 :=
  convolutionLinear.mkContinuous₂ 1 (fun f g ↦ by
    change ‖convolutionCoeffs f g‖ ≤ 1 * ‖f‖ * ‖g‖
    rw [one_mul]
    exact norm_convolutionCoeffs_le f g)

/-- The coefficients of the bounded bilinear Cauchy product. -/
theorem coefficientConvolution_apply (f g : lp (fun _ : ι ↦ 𝕜) 1) (x : ι) :
    coefficientConvolution f g x = ∑ ij ∈ Finset.antidiagonal x, f ij.1 * g ij.2 :=
  convolutionCoeffs_apply f g x

/-- The product norm is bounded by the product of the two coefficient norms. -/
theorem norm_coefficientConvolution_apply_le (f : lp (fun _ : ι ↦ 𝕜) 1) :
    ‖coefficientConvolution f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  exact norm_convolutionCoeffs_le f

private abbrev VerticalCoefficients (H 𝕜 : Type*) [NormedAddCommGroup 𝕜] :=
  lp (fun _ : H × ℕ ↦ 𝕜) 1

variable {H : Type*} [AddMonoid H] [Finset.HasAntidiagonal H] [DecidableEq H]

/-- Convolution with the distinguished monomial of degree d is the degree shift. -/
theorem coefficientConvolution_single_degree_eq_degreeShift_indexed (d : ℕ) :
    coefficientConvolution (lp.single 1 ((0 : H), d) (1 : 𝕜)) =
      (degreeShift d : VerticalCoefficients H 𝕜 →L[𝕜] VerticalCoefficients H 𝕜) := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext ⟨i, n⟩
  change coefficientConvolution (lp.single 1 ((0 : H), d) (1 : 𝕜)) f (i, n) = degreeShift d f (i, n)
  rw [coefficientConvolution_apply, degreeShift_apply]
  classical
  by_cases h : d ≤ n
  · rw [ite_eq_left h]
    have hmem : ((0, d), (i, n - d)) ∈ Finset.antidiagonal (i, n) := by
      simp [Finset.mem_antidiagonal, Nat.add_sub_of_le h]
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · simp
    · intro p hp hne
      have he : p.1 ≠ (0, d) := by
        intro he
        apply hne
        have hs := Finset.mem_antidiagonal.mp hp
        refine Prod.ext he ?_
        rw [he] at hs
        have h₁ : p.2.1 = i := by simpa using congrArg Prod.fst hs
        have h₂ : d + p.2.2 = n := congrArg Prod.snd hs
        exact Prod.ext h₁ (by change p.2.2 = n - d; omega)
      simp [he]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro p hp
    have he : p.1 ≠ (0, d) := by
      intro he
      have hs := Finset.mem_antidiagonal.mp hp
      rw [he] at hs
      have h₂ : d + p.2.2 = n := congrArg Prod.snd hs
      omega
    simp [he]

/-- A norm-small perturbation of a monomial admits unique Cauchy division with
remainder supported below the monomial degree. Coefficients may already include
different positive radius weights for the two variables. -/
theorem existsUnique_coefficient_division_of_norm_sub_monomial_lt_one_indexed [CompleteSpace 𝕜]
    (d : ℕ) (g f : VerticalCoefficients H 𝕜)
    (hg : ‖g - lp.single 1 ((0 : H), d) (1 : 𝕜)‖ < 1) :
    ∃! qr : VerticalCoefficients H 𝕜 × VerticalCoefficients H 𝕜,
      f = coefficientConvolution g qr.1 + qr.2 ∧
      ∀ i n, d ≤ n → qr.2 (i, n) = 0 := by
  let m : VerticalCoefficients H 𝕜 := lp.single 1 ((0 : H), d) 1
  let P : VerticalCoefficients H 𝕜 →L[𝕜] VerticalCoefficients H 𝕜 := degreeTail d
  let B := coefficientConvolution (g - m)
  have hB : ‖P.comp B‖ < 1 :=
    calc
      _ ≤ ‖P‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖B‖ := mul_le_of_le_one_left (norm_nonneg _) (norm_degreeTail_le_one d)
      _ ≤ ‖g - m‖ := norm_coefficientConvolution_apply_le _
      _ < 1 := hg
  have hSol := ContinuousLinearMap.existsUnique_quotient_remainder_of_norm_comp_lt_one
    P (degreeShift d) B (degreeTail_comp_degreeShift d) hB f
  convert hSol using 1
  ext qr
  have hG : degreeShift d + B = coefficientConvolution g := by
    rw [← coefficientConvolution_single_degree_eq_degreeShift_indexed, show B =
      coefficientConvolution (g - m) from rfl, ← map_add]
    congr 1
    change m + (g - m) = g
    abel
  have hQ := congrArg (fun L : VerticalCoefficients H 𝕜 →L[𝕜] VerticalCoefficients H 𝕜 ↦ L qr.1) hG
  change degreeShift d qr.1 + B qr.1 = coefficientConvolution g qr.1 at hQ
  rw [hQ, degreeTail_eq_zero_iff]

/-- On bivariate coefficients, convolution by the distinguished monomial is the degree shift. -/
theorem coefficientConvolution_single_degree_eq_degreeShift (d : ℕ) :
    coefficientConvolution (lp.single 1 (0, d) (1 : 𝕜)) =
      (degreeShift d : VerticalCoefficients ℕ 𝕜 →L[𝕜] VerticalCoefficients ℕ 𝕜) :=
  coefficientConvolution_single_degree_eq_degreeShift_indexed d

/-- A norm-small perturbation of a monomial admits unique bivariate coefficient division. -/
theorem existsUnique_coefficient_division_of_norm_sub_monomial_lt_one [CompleteSpace 𝕜]
    (d : ℕ) (g f : VerticalCoefficients ℕ 𝕜)
    (hg : ‖g - lp.single 1 (0, d) (1 : 𝕜)‖ < 1) :
    ∃! qr : VerticalCoefficients ℕ 𝕜 × VerticalCoefficients ℕ 𝕜,
      f = coefficientConvolution g qr.1 + qr.2 ∧
      ∀ i n, d ≤ n → qr.2 (i, n) = 0 :=
  existsUnique_coefficient_division_of_norm_sub_monomial_lt_one_indexed d g f hg

end lp
