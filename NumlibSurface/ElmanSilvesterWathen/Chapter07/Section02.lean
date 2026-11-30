/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Eigenspace.Pencil
import Numlib.NumericalAnalysis.LinearAlgebra.Multigrid.ResidualCycle
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Subspace
import Numlib.NumericalAnalysis.LinearAlgebra.Stationary.Block
import NumlibSurface.ElmanSilvesterWathen.Chapter07.Section01
import Mathlib.Analysis.Asymptotics.Lemmas
import Numlib.Analysis.Sobolev.WeakDeriv.MultiIndex

/-!
# Elman, Silvester and Wathen, Section 7.2: Preconditioning and splittings

Left and right preconditioning give similar coefficient matrices. The original residual
is the residual in the right-preconditioned system. For a stationary splitting, the
left-oriented iteration matrix propagates the error, and the right-oriented iteration
matrix propagates the residual [elman2014finite].

## Main results

* Equations (7.15)–(7.18) give the system transformations, the stationary step, and
  the spectral radius criterion for convergence from every starting error.
* Equations (7.23)–(7.25) relate a nonzero iteration eigenvalue to the mesh-scaled pencil.
* Theorem 7.5 derives the spectral-radius expansion from convergence of the least
  real pencil eigenvalue.

## Deviations from the source

* **Equations (7.33)–(7.34)** (correction). The weak multiplication defect is bounded
  in absolute value by the stated expression. In particular, the defect vanishes when
  either discrete function is zero.

* The vertical Galerkin spectrum and Theorem 7.4 are in `VerticalQ1Jacobi` and
  `VerticalJacobiBounds`. The block Gauss–Seidel identity (7.19) is in `BlockLineGaussSeidel`.

## Not formalized

* The continuum spectral limits and multidirectional sweep estimates remain pending.
-/

namespace ElmanSilvesterWathen.Chapter07

open Matrix Polynomial MeasureTheory TopologicalSpace
open scoped Asymptotics Matrix.Norms.L2Operator Topology

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]

/-- The left and right coefficient matrices in (7.15) of [elman2014finite]. -/
noncomputable def leftRightPreconditionedSystems (F M : Matrix ι ι 𝕜) :
    Matrix ι ι 𝕜 × Matrix ι ι 𝕜 :=
  (M⁻¹ * F, F * M⁻¹)

/-- **Equation (7.15)** of [elman2014finite]. The transformed equations are equivalent
to $Fu=f$. The two coefficient matrices are similar via $M$, and the right-oriented
residual at $y=Mu$ is the original residual. -/
theorem equation_7_15 (F M : Matrix ι ι 𝕜) (hM : IsUnit M) (f u : ι → 𝕜) :
    let L := (leftRightPreconditionedSystems F M).1
    let R := (leftRightPreconditionedSystems F M).2
    (L *ᵥ u = M⁻¹ *ᵥ f ↔ F *ᵥ u = f) ∧
      (R *ᵥ (M *ᵥ u) = f ↔ F *ᵥ u = f) ∧ R = M * L * M⁻¹ ∧
      M⁻¹ *ᵥ f - L *ᵥ u = M⁻¹ *ᵥ (f - F *ᵥ u) ∧
      f - R *ᵥ (M *ᵥ u) = f - F *ᵥ u := by
  have hd := (isUnit_iff_isUnit_det _).mp hM
  have hright : (F * M⁻¹) *ᵥ (M *ᵥ u) = F *ᵥ u := by
    rw [mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ hd]
  dsimp [leftRightPreconditionedSystems]
  refine ⟨?_, by rw [hright], ?_, ?_, by rw [hright]⟩
  · rw [← mulVec_mulVec]
    exact (mulVec_injective_of_isUnit (isUnit_nonsing_inv_iff.mpr hM)).eq_iff
  · rw [mul_nonsing_inv_cancel_left _ _ hd]
  · rw [mulVec_sub, mulVec_mulVec]

/-- **Equations (7.16)–(7.17)** of [elman2014finite]. The stationary update is the
preconditioned residual correction $u+M^{-1}(f-Fu)$. -/
noncomputable def stationarySplittingStep {F : Matrix ι ι 𝕜}
    (s : Stationary.Splitting F) (f u : ι → 𝕜) : ι → 𝕜 :=
  u + s.m⁻¹ *ᵥ (f - F *ᵥ u)

/-- The correction in (7.17) is the splitting solve in (7.16). -/
theorem stationarySplittingStep_eq {F : Matrix ι ι 𝕜} (s : Stationary.Splitting F)
    (f u : ι → 𝕜) : stationarySplittingStep s f u = s.m⁻¹ *ᵥ (s.n *ᵥ u + f) := by
  have hd := (isUnit_iff_isUnit_det _).mp s.isUnit
  rw [stationarySplittingStep, Stationary.Splitting.n, sub_mulVec, mulVec_add]
  simp only [mulVec_sub, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
  abel

/-- In (7.16), the error propagates by $M^{-1}R$ and the residual by $I-FM^{-1}$. -/
theorem stationarySplitting_propagation {F : Matrix ι ι 𝕜} (s : Stationary.Splitting F)
    {f v : ι → 𝕜} (hv : F *ᵥ v = f) (u : ι → 𝕜) :
    v - stationarySplittingStep s f u = s.iterationOperator *ᵥ (v - u) ∧
      f - F *ᵥ stationarySplittingStep s f u = (1 - F * s.m⁻¹) *ᵥ (f - F *ᵥ u) := by
  constructor
  · rw [stationarySplittingStep, Stationary.Splitting.iterationOperator,
      ← nonsing_inv_eq_ringInverse, sub_mulVec, one_mulVec, ← mulVec_mulVec,
      mulVec_sub F, hv, sub_sub]
  · rw [stationarySplittingStep, mulVec_add, mulVec_mulVec, sub_mulVec, one_mulVec, sub_sub]

/-- The residual after $k$ stationary steps is obtained by evaluating the normalized
polynomial $(1-X)^k$ at the right-preconditioned operator. -/
theorem stationarySplitting_residualPolynomial {F : Matrix ι ι 𝕜} (s : Stationary.Splitting F)
    (f u₀ : ι → 𝕜) (k : ℕ) :
    f - F *ᵥ ((stationarySplittingStep s f)^[k] u₀) =
      (aeval (F * s.m⁻¹) ((1 - X : 𝕜[X]) ^ k)) *ᵥ (f - F *ᵥ u₀) := by
  simp only [map_pow, map_sub, map_one, aeval_X]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← mulVec_mulVec, ← ih,
      stationarySplittingStep, mulVec_add, mulVec_mulVec, sub_mulVec, one_mulVec, sub_sub]

/-- **Problem 7.6** of [elman2014finite]. Both left and right residuals are obtained
using the same polynomial $(1-X)^k$ at their respective preconditioned matrices. -/
theorem stationaryResidualPolynomials {F : Matrix ι ι 𝕜} (s : Stationary.Splitting F)
    (f u₀ : ι → 𝕜) (k : ℕ) :
    let r := f - F *ᵥ ((stationarySplittingStep s f)^[k] u₀)
    let r₀ := f - F *ᵥ u₀
    let p := (1 - X : 𝕜[X]) ^ k
    p.eval 0 = 1 ∧
      r = (aeval (F * s.m⁻¹) p) *ᵥ r₀ ∧
      s.m⁻¹ *ᵥ r = (aeval (s.m⁻¹ * F) p) *ᵥ (s.m⁻¹ *ᵥ r₀) := by
  intro r r₀ p
  have hr : r = (aeval (F * s.m⁻¹) p) *ᵥ r₀ := stationarySplitting_residualPolynomial s f u₀ k
  refine ⟨by simp [p], hr, ?_⟩
  have hsim : F * s.m⁻¹ = s.m * (s.m⁻¹ * F) * s.m⁻¹ :=
    (equation_7_15 F s.m s.isUnit f u₀).2.2.1
  let e := (similarityAlgEquiv s.m s.isUnit).symm
  have he : F * s.m⁻¹ = e (s.m⁻¹ * F) := hsim.trans (similarityAlgEquiv_symm_apply _ _ _).symm
  rw [hr, he, aeval_algHom_apply e, similarityAlgEquiv_symm_apply,
    mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc s.m, nonsing_inv_mul_cancel_left]
  exact (isUnit_iff_isUnit_det _).mp s.isUnit

/-- The block Jacobi, block Gauss–Seidel and block SOR splittings of §7.2.1.
The label map groups the unknowns into blocks and orders the blocks. For line
splittings, the labels are the line indices. -/
noncomputable def blockSplittings {β : Type*} [LinearOrder β]
    (π : ι → β) (F : Matrix ι ι 𝕜) (hD : IsUnit (blockDiagPart π F))
    {ω : 𝕜} (hω : ω ≠ 0) :
    Stationary.Splitting F × Stationary.Splitting F × Stationary.Splitting F :=
  (blockJacobiSplitting π F hD, blockGaussSeidelSplitting π F hD, blockSORSplitting π F hD hω)

/-- With $L$ the negative of the strict block-lower part, the three choices in
Figure 7.1 use $D$, $D-L$, and $D/\omega-L$. -/
theorem blockSplittings_m {β : Type*} [LinearOrder β]
    (π : ι → β) (F : Matrix ι ι 𝕜) (hD : IsUnit (blockDiagPart π F))
    {ω : 𝕜} (hω : ω ≠ 0) :
    let split := blockSplittings π F hD hω
    let D := blockDiagPart π F
    let L := -blockStrictLower π F
    split.1.m = D ∧ split.2.1.m = D - L ∧ split.2.2.m = ω⁻¹ • D - L := by
  simp [blockSplittings, blockJacobiSplitting, blockGaussSeidelSplitting, blockSORSplitting]

/-- Place even-indexed lines before odd-indexed lines, preserving their order within
each color. The first line has index zero. -/
noncomputable def lineRedBlackPermutation (n : ℕ) : Equiv.Perm (Fin n) := by
  let p : Fin n → Fin n := fun i =>
    ⟨if i.val % 2 = 0 then i.val / 2 else (n + 1) / 2 + i.val / 2, by
      have hi := i.isLt
      split <;> omega⟩
  have hinj : Function.Injective p := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have h := congrArg Fin.val hij
    dsimp only [p] at h
    apply Fin.ext
    split_ifs at h <;> omega
  exact Equiv.ofBijective p ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- The grid numberings of Figures 7.1 and 7.3, with horizontal line index first.
Each numbering applies to both matrix indices. Within a line the horizontal
ordering is the same in all three cases. -/
noncomputable def lineGridOrderings (n m : ℕ) :
    (Fin n × Fin m ≃ Fin (n * m)) × (Fin n × Fin m ≃ Fin (n * m)) ×
      (Fin n × Fin m ≃ Fin (n * m)) :=
  (finProdFinEquiv,
    (Equiv.prodCongr Fin.revPerm (Equiv.refl _)).trans finProdFinEquiv,
    (Equiv.prodCongr (lineRedBlackPermutation n) (Equiv.refl _)).trans finProdFinEquiv)

/-- **Equation (7.18)** of [elman2014finite]. The stationary error tends to zero
from every starting error exactly when the spectral radius is below one. The
operator norm of the error propagation gives the asymptotic rate over all errors. -/
theorem stationarySpectralRadius (T : Matrix ι ι ℝ) :
    ((∀ e : ι → ℝ, Filter.Tendsto (fun k : ℕ => (T ^ k) *ᵥ e) Filter.atTop (𝓝 0)) ↔
      T.complexSpectralRadius < 1) ∧
    Filter.Tendsto (fun k : ℕ => ‖T ^ k‖ ^ (1 / (k : ℝ))) Filter.atTop
      (𝓝 T.complexSpectralRadius.toReal) := by
  exact ⟨by rw [← tendsto_pow_zero_iff_forall_mulVec, tendsto_pow_iff_complexSpectralRadius_lt_one],
    tendsto_pow_rpow_complexSpectralRadius T⟩

/-- In §7.2.2 of [elman2014finite], the right-preconditioned spectrum is the image of
the stationary spectrum by $z\mapsto 1-z$. The stationary radius bounds the
distance to $1$ and the associated GMRES spectral minimax factor. -/
theorem preconditionedSpectrum_disk {F : Matrix ι ι ℝ} (s : Stationary.Splitting F) :
    let T := s.iterationOperator
    let E := spectrum ℂ (complexify (F * s.m⁻¹))
    let ρ := T.complexSpectralRadius.toReal
    E = (fun z : ℂ => 1 - z) '' spectrum ℂ (complexify T) ∧
      (∀ z ∈ E, ‖1 - z‖ ≤ ρ) ∧
      (∀ k : ℕ, gmresSpectralMinimax E k ≤ ρ ^ k) ∧ gmresAsymptoticFactor E ≤ ρ := by
  intro T E ρ
  have hsim : F * s.m⁻¹ = s.m * (s.m⁻¹ * F) * s.m⁻¹ :=
    (equation_7_15 F s.m s.isUnit 0 0).2.2.1
  have hM := (isUnit_complexify_iff _).mpr s.isUnit
  have hsimC : complexify (F * s.m⁻¹) =
      (similarityAlgEquiv (complexify s.m) hM).symm (complexify (s.m⁻¹ * F)) := by
    rw [similarityAlgEquiv_symm_apply, ← complexify_inv,
      ← complexify_mul, ← complexify_mul, hsim]
  have hT : s.m⁻¹ * F = (1 : ℝ) • 1 + (-1 : ℝ) • T := by
    simpa [T, nonsing_inv_eq_ringInverse, sub_eq_add_neg] using s.one_sub_iterationOperator.symm
  have hE : E = (fun z : ℂ => 1 - z) '' spectrum ℂ (complexify T) := by
    dsimp only [E]
    rw [hsimC, AlgEquiv.spectrum_eq, hT,
      spectrum_complexify_affine T (by norm_num : (-1 : ℝ) ≠ 0)]
    simp [sub_eq_add_neg]
  have hρ : ∀ z ∈ E, ‖1 - z‖ ≤ ρ := by
    rw [hE]
    rintro _ ⟨z, hz, rfl⟩
    have hn := ENNReal.toReal_mono (complexSpectralRadius_ne_top T)
      (nnnorm_le_complexSpectralRadius hz)
    simpa [ρ] using hn
  have hb (k : ℕ) : gmresSpectralMinimax E k ≤ ρ ^ k := by
    have hp : (1 - X : ℂ[X]).natDegree ≤ 1 := by compute_degree
    have hp' : ((1 - X : ℂ[X]) ^ k).natDegree ≤ k := by
      simpa only [mul_one] using natDegree_pow_le_of_le k hp
    refine Krylov.residualMinimax_le (pow_nonneg ENNReal.toReal_nonneg k)
      (degree_le_of_natDegree_le hp') (by simp) ?_
    intro z hz
    simpa only [eval_pow, eval_sub, eval_one, eval_X, norm_pow] using
      pow_le_pow_left₀ (norm_nonneg (1 - z)) (hρ z hz) k
  refine ⟨hE, hρ, hb, ?_⟩
  have h₁ := (Krylov.submultiplicative_residualMinimax E).lim_le_rpow
    (Krylov.residualMinimax_nonneg E) (n := 1) one_ne_zero
  exact (by simpa [gmresAsymptoticFactor, Krylov.asymptoticResidualFactor, Real.rpow_one] using h₁ :
    gmresAsymptoticFactor E ≤ gmresSpectralMinimax E 1).trans (by simpa using hb 1)

/-- **Equations (7.23)–(7.25)** of [elman2014finite]. A nonzero eigenvalue
$z$ of the left iteration matrix corresponds to the indicated eigenvalue of
the mesh-scaled pencil, with the same eigenvector. -/
theorem splittingEigenvalueTransform {F : Matrix ι ι 𝕜} (s : Stationary.Splitting F)
    {h z : 𝕜} (hh : h ≠ 0) (hz : z ≠ 0) (u : ι → 𝕜) :
    HasPencilEigenvector s.iterationOperator 1 z u ↔
      HasPencilEigenvector F (h ^ 2 • s.n) ((1 - z) / (z * h ^ 2)) u := by
  have hd := (isUnit_iff_isUnit_det _).mp s.isUnit
  have hm : s.m = s.n + F := by simp [Stationary.Splitting.n]
  rw [HasPencilEigenvector, HasPencilEigenvector, one_mulVec, s.iterationOperator_eq,
    ← nonsing_inv_eq_ringInverse, ← mulVec_mulVec]
  refine and_congr_right fun _ => ?_
  have htrans : s.m⁻¹ *ᵥ (s.n *ᵥ u) = z • u ↔ s.n *ᵥ u = z • (s.m *ᵥ u) := by
    rw [← (mulVec_injective_of_isUnit s.isUnit).eq_iff, mulVec_mulVec,
      mul_nonsing_inv _ hd, one_mulVec, mulVec_smul]
  rw [htrans, hm, add_mulVec, smul_mulVec, smul_smul,
    show (1 - z) / (z * h ^ 2) * h ^ 2 = z⁻¹ * (1 - z) by field_simp]
  constructor
  · intro he
    have he' : (1 - z) • (s.n *ᵥ u) = z • (F *ᵥ u) := by
      rw [sub_smul, one_smul, sub_eq_iff_eq_add]
      simpa only [smul_add, add_comm] using he
    rw [mul_smul, he', inv_smul_smul₀ hz]
  · intro he
    rw [smul_add, he, smul_smul, ← mul_assoc, mul_inv_cancel₀ hz, one_mul, ← add_smul,
      add_sub_cancel, one_smul]

/-- The inverse eigenvalue transformation in (7.25), with $h$ nonzero and a finite,
nonzero inverse denominator. -/
theorem splittingEigenvalueTransform_inverse {F : Matrix ι ι 𝕜} (s : Stationary.Splitting F)
    {h μ : 𝕜} (hh : h ≠ 0) (hμ : 1 + μ * h ^ 2 ≠ 0) (u : ι → 𝕜) :
    HasPencilEigenvector F (h ^ 2 • s.n) μ u ↔
      HasPencilEigenvector s.iterationOperator 1 (1 + μ * h ^ 2)⁻¹ u := by
  rw [splittingEigenvalueTransform s hh (inv_ne_zero hμ)]
  have he : (1 - (1 + μ * h ^ 2)⁻¹) / ((1 + μ * h ^ 2)⁻¹ * h ^ 2) = μ := by
    field_simp
    ring
  rw [he]

private theorem splittingRadius_transform_mem_pencilSpectrum {F : Matrix ι ι ℝ}
    (s : Stationary.Splitting F) {h : ℝ} (hh : h ≠ 0)
    (hρ : 0 < s.iterationOperator.complexSpectralRadius.toReal)
    (hρmem : s.iterationOperator.complexSpectralRadius.toReal ∈ spectrum ℝ s.iterationOperator) :
    let ρ := s.iterationOperator.complexSpectralRadius.toReal
    (1 - ρ) / (ρ * h ^ 2) ∈ pencilSpectrum F (h ^ 2 • s.n) := by
  rw [← pencilSpectrum_one, mem_pencilSpectrum_iff_exists] at hρmem
  obtain ⟨u, hu⟩ := hρmem
  exact (mem_pencilSpectrum_iff_exists ..).mpr
    ⟨u, (splittingEigenvalueTransform s hh hρ.ne' u).mp hu⟩

private theorem splittingRadius_eq_of_pencilEigenvalue_le {F : Matrix ι ι ℝ}
    (s : Stationary.Splitting F) {h μ : ℝ} (hh : h ≠ 0) (hμ : 0 ≤ μ)
    (hmem : μ ∈ pencilSpectrum F (h ^ 2 • s.n))
    (hρ : 0 < s.iterationOperator.complexSpectralRadius.toReal)
    (hle : let ρ := s.iterationOperator.complexSpectralRadius.toReal
      μ ≤ (1 - ρ) / (ρ * h ^ 2)) :
    s.iterationOperator.complexSpectralRadius.toReal = (1 + μ * h ^ 2)⁻¹ := by
  let T := s.iterationOperator
  let ρ := T.complexSpectralRadius.toReal
  have hd : 0 < 1 + μ * h ^ 2 := by positivity
  have hupper : ρ ≤ (1 + μ * h ^ 2)⁻¹ := by
    have hm := (le_div_iff₀ (mul_pos hρ (sq_pos_of_ne_zero hh))).mp hle
    rw [← one_div, le_div_iff₀ hd]
    nlinarith only [hm]
  obtain ⟨v, hv⟩ := (mem_pencilSpectrum_iff_exists ..).mp hmem
  have hs := (splittingEigenvalueTransform_inverse s hh hd.ne' v).mp hv
  have hsR : (1 + μ * h ^ 2)⁻¹ ∈ spectrum ℝ T := by
    rw [← pencilSpectrum_one, mem_pencilSpectrum_iff_exists]
    exact ⟨v, hs⟩
  have hsC := (ofReal_mem_spectrum_complexify_iff T _).mpr hsR
  have hb := ENNReal.toReal_mono (complexSpectralRadius_ne_top T)
    (nnnorm_le_complexSpectralRadius hsC)
  have hlower : (1 + μ * h ^ 2)⁻¹ ≤ ρ := by
    simpa only [ENNReal.coe_toReal, coe_nnnorm, Complex.norm_real,
      Real.norm_of_nonneg (inv_pos.mpr hd).le] using hb
  exact le_antisymm hupper hlower

/-- If the spectral radius is a positive real eigenvalue, it corresponds under
(7.25) to the least real eigenvalue of the scaled pencil, provided the latter
is nonnegative. -/
theorem splittingRadius_eq_of_leastPencilEigenvalue {F : Matrix ι ι ℝ}
    (s : Stationary.Splitting F) {h μ : ℝ} (hh : h ≠ 0) (hμ : 0 ≤ μ)
    (hmin : IsLeast (pencilSpectrum F (h ^ 2 • s.n)) μ)
    (hρ : 0 < s.iterationOperator.complexSpectralRadius.toReal)
    (hρmem : s.iterationOperator.complexSpectralRadius.toReal ∈ spectrum ℝ s.iterationOperator) :
    s.iterationOperator.complexSpectralRadius.toReal = (1 + μ * h ^ 2)⁻¹ := by
  exact splittingRadius_eq_of_pencilEigenvalue_le s hh hμ hmin.1 hρ
    (hmin.2 (splittingRadius_transform_mem_pencilSpectrum s hh hρ hρmem))

/-- For a convergent splitting with positive real spectral radius, the
largest iteration eigenvalue corresponds to the least positive real
eigenvalue of the mesh-scaled pencil. -/
theorem splittingRadius_eq_of_leastPositivePencilEigenvalue {F : Matrix ι ι ℝ}
    (s : Stationary.Splitting F) {h μ : ℝ} (hh : h ≠ 0)
    (hmin : IsLeast {p : ℝ | 0 < p ∧ p ∈ pencilSpectrum F (h ^ 2 • s.n)} μ)
    (hρ : 0 < s.iterationOperator.complexSpectralRadius.toReal)
    (hρlt : s.iterationOperator.complexSpectralRadius.toReal < 1)
    (hρmem : s.iterationOperator.complexSpectralRadius.toReal ∈ spectrum ℝ s.iterationOperator) :
    s.iterationOperator.complexSpectralRadius.toReal = (1 + μ * h ^ 2)⁻¹ := by
  have hpos : 0 < (1 - s.iterationOperator.complexSpectralRadius.toReal) /
      (s.iterationOperator.complexSpectralRadius.toReal * h ^ 2) :=
    div_pos (sub_pos.mpr hρlt) (mul_pos hρ (sq_pos_of_ne_zero hh))
  exact splittingRadius_eq_of_pencilEigenvalue_le s hh hmin.1.1.le hmin.1.2 hρ
    (hmin.2 ⟨hpos, splittingRadius_transform_mem_pencilSpectrum s hh hρ hρmem⟩)

/-- The weighted $L^2$ pairing in (7.27)–(7.28) of [elman2014finite], viewed on $H^1$. -/
noncomputable def weakMultiplicationPairing {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (r : EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : SobolevEuclidean n 1 2 Ω) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
    r x * SobolevMultiIndex.fn u x * SobolevMultiIndex.fn v x

/-- The weak multiplication property (7.27) and (7.33)–(7.34). The assembly map
$U_j$ sends nodal coefficients to discrete $H^1$ functions. The scaled matrix pairing
agrees with weighted volume multiplication up to a defect vanishing uniformly
on bounded sets in the Sobolev norm. -/
def IsWeakMultiplication {n : ℕ} {ind : ℕ → Type*} [∀ j, Fintype (ind j)]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (h : ℕ → ℝ)
    (R : ∀ j, Matrix (ind j) (ind j) ℝ) (U : ∀ j, (ind j → ℝ) →ₗ[ℝ] SobolevEuclidean n 1 2 Ω)
    (r : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLp r ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
    ∃ η : ℕ → ℝ, (∀ j, 0 ≤ η j) ∧ Filter.Tendsto η Filter.atTop (𝓝 0) ∧
      ∀ j (x y : ind j → ℝ),
        |h j ^ 2 * ((R j *ᵥ x) ⬝ᵥ y) - weakMultiplicationPairing Ω r (U j x) (U j y)| ≤
          η j * (‖U j x‖ ^ 2 + ‖U j y‖ ^ 2 + ‖U j x‖ + ‖U j y‖)

/-- In (7.28), the homogeneous weak eigenproblem pairs the convection–diffusion
form with weighted volume multiplication. The eigenfunction and tests belong to
the homogeneous essential-boundary subspace. -/
def IsWeakConvectionDiffusionEigenpair {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {V : Submodule ℝ (SobolevEuclidean n 1 2 Ω)}
    (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (r : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ) (u : V) : Prop :=
  u ≠ 0 ∧ ∀ v : V, a u v = μ * weakMultiplicationPairing Ω r u v

private theorem splittingRadius_asymptotic_of_eventually_eq {h μ ρ : ℕ → ℝ} {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀)
    (hmesh : Filter.Tendsto h Filter.atTop (𝓝 0)) (hh : ∀ᶠ j in Filter.atTop, h j ≠ 0)
    (hμ : Filter.Tendsto μ Filter.atTop (𝓝 μ₀))
    (hρ : ∀ᶠ j in Filter.atTop, ρ j = (1 + μ j * h j ^ 2)⁻¹) :
    (fun j => ρ j - (1 - μ₀ * h j ^ 2)) =o[Filter.atTop] fun j => h j ^ 2 := by
  have hμpos : ∀ᶠ j in Filter.atTop, 0 < μ j := hμ.eventually (lt_mem_nhds hμ₀)
  have hden : Filter.Tendsto (fun j => 1 + μ j * h j ^ 2) Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hμ.mul (hmesh.pow 2))
  have hlim : Filter.Tendsto (fun j => μ₀ - μ j / (1 + μ j * h j ^ 2))
      Filter.atTop (𝓝 0) := by
    have hc : Filter.Tendsto (fun _ : ℕ => μ₀) Filter.atTop (𝓝 μ₀) := tendsto_const_nhds
    simpa using hc.sub (hμ.div hden one_ne_zero)
  apply Asymptotics.isLittleO_of_tendsto' (hh.mono fun j hj hz => (pow_ne_zero 2 hj hz).elim)
  refine hlim.congr' ?_
  filter_upwards [hρ, hh, hμpos] with j hρj hj hμj
  rw [hρj]
  have hd : 1 + μ j * h j ^ 2 ≠ 0 := (show 0 < 1 + μ j * h j ^ 2 by positivity).ne'
  field_simp
  ring

/-- **Theorem 7.5** of [elman2014finite]. Suppose the least real eigenvalue of the
mesh-scaled pencil converges to the positive value $\mu_0$ in (7.29), and the stationary
spectral radius is eventually a positive real eigenvalue. Then (7.30) holds along the
sequence of nonzero mesh sizes tending to zero. The convergence in (7.29) is assumed here
and is the spectral approximation step connecting the discrete and continuous problems. -/
theorem theorem_7_5 {ind : ℕ → Type*} [∀ j, Fintype (ind j)] [∀ j, DecidableEq (ind j)]
    {F : ∀ j, Matrix (ind j) (ind j) ℝ} (s : ∀ j, Stationary.Splitting (F j))
    {h μ : ℕ → ℝ} {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hmesh : Filter.Tendsto h Filter.atTop (𝓝 0)) (hh : ∀ᶠ j in Filter.atTop, h j ≠ 0)
    (hμ : Filter.Tendsto μ Filter.atTop (𝓝 μ₀))
    (hleast : ∀ᶠ j in Filter.atTop, IsLeast (pencilSpectrum (F j) (h j ^ 2 • (s j).n)) (μ j))
    (hmax : ∀ᶠ j in Filter.atTop,
      let T := (s j).iterationOperator
      let ρ := T.complexSpectralRadius.toReal
      0 < ρ ∧ ρ ∈ spectrum ℝ T) :
    (fun j => (s j).iterationOperator.complexSpectralRadius.toReal - (1 - μ₀ * h j ^ 2))
      =o[Filter.atTop] fun j => h j ^ 2 := by
  let ρ := fun j => (s j).iterationOperator.complexSpectralRadius.toReal
  have hμpos : ∀ᶠ j in Filter.atTop, 0 < μ j := hμ.eventually (lt_mem_nhds hμ₀)
  have hρ : ∀ᶠ j in Filter.atTop, ρ j = (1 + μ j * h j ^ 2)⁻¹ := by
    filter_upwards [hh, hμpos, hleast, hmax] with j hj hjμ hle hmaxj
    exact splittingRadius_eq_of_leastPencilEigenvalue (s j) hj hjμ.le hle hmaxj.1 hmaxj.2
  exact splittingRadius_asymptotic_of_eventually_eq hμ₀ hmesh hh hμ hρ

/-- **Theorem 7.5** of [elman2014finite] for the least positive real pencil
eigenvalue, which is the branch arising from a convergent line splitting. -/
theorem theorem_7_5_leastPositive {ind : ℕ → Type*} [∀ j, Fintype (ind j)]
    [∀ j, DecidableEq (ind j)] {F : ∀ j, Matrix (ind j) (ind j) ℝ}
    (s : ∀ j, Stationary.Splitting (F j))
    {h μ : ℕ → ℝ} {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hmesh : Filter.Tendsto h Filter.atTop (𝓝 0)) (hh : ∀ᶠ j in Filter.atTop, h j ≠ 0)
    (hμ : Filter.Tendsto μ Filter.atTop (𝓝 μ₀))
    (hleast : ∀ᶠ j in Filter.atTop,
      IsLeast {p : ℝ | 0 < p ∧ p ∈ pencilSpectrum (F j) (h j ^ 2 • (s j).n)} (μ j))
    (hmax : ∀ᶠ j in Filter.atTop,
      let T := (s j).iterationOperator
      let ρ := T.complexSpectralRadius.toReal
      0 < ρ ∧ ρ < 1 ∧ ρ ∈ spectrum ℝ T) :
    (fun j => (s j).iterationOperator.complexSpectralRadius.toReal - (1 - μ₀ * h j ^ 2))
      =o[Filter.atTop] fun j => h j ^ 2 := by
  apply splittingRadius_asymptotic_of_eventually_eq hμ₀ hmesh hh hμ
  filter_upwards [hh, hleast, hmax] with j hj hm hρ
  exact splittingRadius_eq_of_leastPositivePencilEigenvalue (s j) hj hm hρ.1 hρ.2.1 hρ.2.2

section DirectionalSweeps

/-- A line Gauss–Seidel response on a reordered grid, expressed in the
original coordinates. The equivalence maps original indices to new indices. -/
noncomputable def reindexedLineGaussSeidelResponse {ι' β : Type*}
    [Fintype ι'] [DecidableEq ι'] [LinearOrder β]
    (F : Matrix ι ι 𝕜) (e : ι ≃ ι') (line : ι' → β)
    (h : IsUnit (blockDiagPart line (reindex e e F))) : Module.End 𝕜 (ι → 𝕜) :=
  (reindex e.symm e.symm (blockGaussSeidelSplitting line (reindex e e F) h).m⁻¹).mulVecLin

omit [DecidableEq ι] in
/-- The response sends the residual into the new ordering, solves there,
and sends the resulting correction back. -/
theorem reindexedLineGaussSeidelResponse_apply {ι' β : Type*}
    [Fintype ι'] [DecidableEq ι'] [LinearOrder β]
    (F : Matrix ι ι 𝕜) (e : ι ≃ ι') (line : ι' → β)
    (h : IsUnit (blockDiagPart line (reindex e e F))) (r : ι → 𝕜) :
    reindexedLineGaussSeidelResponse F e line h r =
      ((blockGaussSeidelSplitting line (reindex e e F) h).m⁻¹ *ᵥ (r ∘ e.symm)) ∘ e := by
  rw [reindexedLineGaussSeidelResponse, mulVecLin_reindex]
  rfl

/-- The ILU response on one reordered grid. Its two triangular solves
are expressed as an operator on vectors in the original coordinates. -/
noncomputable def reindexedILU0Response {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (e : ι ≃ ι') (L U : Matrix ι' ι' 𝕜) : Module.End 𝕜 (ι → 𝕜) :=
  (reindex e.symm e.symm (U⁻¹ * L⁻¹)).mulVecLin

omit [DecidableEq ι] in
/-- With invertible factors the ILU response solves both triangular systems
in the reordered coordinates. Use factors satisfying `Matrix.IsILU0` for the
permuted coefficient matrix in (7.38). -/
theorem reindexedILU0Response_solves {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (e : ι ≃ ι') (L U : Matrix ι' ι' 𝕜) (hL : IsUnit L) (hU : IsUnit U) (r : ι → 𝕜) :
    (L * U) *ᵥ (reindexedILU0Response e L U r ∘ e.symm) = r ∘ e.symm := by
  have hperm : reindexedILU0Response e L U r ∘ e.symm = (U⁻¹ * L⁻¹) *ᵥ (r ∘ e.symm) := by
    rw [reindexedILU0Response, mulVecLin_reindex]
    funext i
    change ((U⁻¹ * L⁻¹) *ᵥ (r ∘ e.symm)) (e (e.symm i)) = _
    rw [e.apply_symm_apply]
  rw [hperm]
  simp only [mulVec_mulVec]
  have hmat : L * U * (U⁻¹ * L⁻¹) = 1 := by
    rw [Matrix.mul_assoc L, ← Matrix.mul_assoc U,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hU), Matrix.one_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hL)]
  rw [hmat, one_mulVec]

variable {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- **Equation (7.37)** of [elman2014finite]. The response of a full
four-directional line sweep, with all subsidiary responses expressed in the
original ordering. Each correction uses the residual left by the preceding one. -/
def fourDirectionalBlockSweep (F up right down left : Module.End 𝕜 V) : Module.End 𝕜 V :=
  Multigrid.combineResponses F (Multigrid.combineResponses F up right)
    (Multigrid.combineResponses F down left)

/-- Applying the combined response is equivalent to the four updates of
(7.37), in their prescribed order. -/
theorem fourDirectionalBlockSweep_step (F up right down left : Module.End 𝕜 V) (b x : V) :
    Multigrid.residualCorrection F (fourDirectionalBlockSweep F up right down left) b x =
      Multigrid.residualCorrection F left b
        (Multigrid.residualCorrection F down b
          (Multigrid.residualCorrection F right b (Multigrid.residualCorrection F up b x))) := by
  simp only [fourDirectionalBlockSweep, Multigrid.residualCorrection_combineResponses]

/-- Errors are propagated by the ordered product of the four error maps. -/
theorem fourDirectionalBlockSweep_error (F up right down left : Module.End 𝕜 V)
    {b solution : V} (h : F solution = b) (x : V) :
    solution - Multigrid.residualCorrection F (fourDirectionalBlockSweep F up right down left)
        b x =
      (Multigrid.residualError F left * Multigrid.residualError F down *
        Multigrid.residualError F right * Multigrid.residualError F up) (solution - x) := by
  rw [fourDirectionalBlockSweep_step]
  simp only [Multigrid.residualCorrection_error F _ h, Module.End.mul_apply]

/-- **Equation (7.38)** of [elman2014finite]. For two ordered ILU solves
expressed in the original coordinates, apply the second to the residual
remaining after the first. -/
def twoDirectionalILUSweep (F up right : Module.End 𝕜 V) : Module.End 𝕜 V :=
  Multigrid.combineResponses F up right

/-- One correction with the combined response runs the subsidiary solves
from the first and then the second ordering. -/
theorem twoDirectionalILUSweep_step (F up right : Module.End 𝕜 V) (b x : V) :
    Multigrid.residualCorrection F (twoDirectionalILUSweep F up right) b x =
      Multigrid.residualCorrection F right b (Multigrid.residualCorrection F up b x) :=
  Multigrid.residualCorrection_combineResponses F up right b x

end DirectionalSweeps

end ElmanSilvesterWathen.Chapter07
