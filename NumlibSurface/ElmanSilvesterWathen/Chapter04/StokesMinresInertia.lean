/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Singular
import NumlibSurface.ElmanSilvesterWathen.Chapter04.Section02

/-!
# Elman, Silvester and Wathen, Chapter 4: Stokes inertia and MINRES on a consistent system

The congruence (4.2) gives the exact inertia in terms of the pressure Schur rank and nullity. For a
consistent right-hand side, (4.7) can omit zero from the spectrum used in its polynomial bound. The
MINRES correction lies in the range of the self-adjoint preconditioned operator in energy
coordinates. This material accompanies Chapter 4 of [elman2014finite].

## Deviations from the source

Both signs occur in the Stokes spectrum precisely when the velocity space has positive dimension and
the pressure Schur operator has positive rank. The enclosed count requires the hydrostatic line to
be the full Schur kernel.

## Not formalized

The matrix arguments do not establish the physical mesh hypotheses for the Schur kernel or
mesh-independent eigenvalue intervals. The equal-length two-interval upper bound is Theorem 4.14.
The minimax optimality of the specific two-interval polynomial is a separate open claim.
-/

namespace ElmanSilvesterWathen.Chapter04

open Matrix Polynomial Krylov
open scoped Matrix

section StokesInertia

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
variable {A : Matrix n n ℝ} {C : Matrix m m ℝ}

omit [Fintype m] [DecidableEq m] in
/-- The Schur operator in (4.2) is positive semidefinite for positive
velocity energy and nonnegative stabilization. -/
theorem stokesStabilizedPressureSchur_posSemidef [Finite m] (hA : A.PosDef) (B : Matrix m n ℝ)
    (hC : C.PosSemidef) : (stokesPressureSchur A B C).PosSemidef := by
  let := Fintype.ofFinite m
  classical
  simpa only [stokesPressureSchur, add_zero] using
    (stokesPressureSchur_posSemidef hA B).add hC

/-- **Equation (4.2)** of [elman2014finite]. The negative, zero and positive
eigenvalue counts, with multiplicities, are the pressure Schur rank, its
nullity, and the velocity dimension, respectively. -/
theorem stokesMatrix_inertia (hA : A.PosDef) (B : Matrix m n ℝ) (hC : C.PosSemidef) :
    (discreteStokesMatrix_isHermitian hA.1 B hC.1).inertia =
      ((stokesPressureSchur A B C).rank,
        Module.finrank ℝ (stokesPressureSchur A B C).mulVecLin.ker, Fintype.card n) := by
  let S := C + B * A⁻¹ * Bᵀ
  have hS : S.PosSemidef := by
    simpa [S, stokesPressureSchur, add_comm] using
      stokesStabilizedPressureSchur_posSemidef hA B hC
  rw [stokesMatrix_inertia_congr hA.1 hA.isUnit B hC.1,
    Matrix.IsHermitian.inertia_fromBlocks_zero hA.1 hS.1.neg,
    Matrix.IsHermitian.inertia_of_posDef hA, Matrix.IsHermitian.inertia_neg hS.1,
    Matrix.IsHermitian.inertia_of_posSemidef hS]
  have he : S = stokesPressureSchur A B C := add_comm _ _
  rw [he, zero_add, zero_add, add_zero]

/-- In enclosed flow a nonzero hydrostatic pressure spanning the full Schur
kernel leaves one zero and one fewer negative eigenvalue than pressure unknowns. -/
theorem stokesMatrix_inertia_enclosed (hA : A.PosDef) (B : Matrix m n ℝ) (hC : C.PosSemidef)
    {c : m → ℝ} (hc : c ≠ 0)
    (hker : (stokesPressureSchur A B C).mulVecLin.ker = ℝ ∙ c) :
    (discreteStokesMatrix_isHermitian hA.1 B hC.1).inertia =
      (Fintype.card m - 1, 1, Fintype.card n) := by
  have hn : Module.finrank ℝ (stokesPressureSchur A B C).mulVecLin.ker = 1 := by
    rw [hker, finrank_span_singleton hc]
  have hr := rank_add_finrank_ker_mulVecLin (stokesPressureSchur A B C)
  rw [hn] at hr
  rw [stokesMatrix_inertia hA B hC, hn, show (stokesPressureSchur A B C).rank =
    Fintype.card m - 1 by omega]

/-- If the pressure Schur operator is positive definite, every pressure
degree of freedom gives a negative eigenvalue and there is no zero eigenvalue. -/
theorem stokesMatrix_inertia_nonenclosed (hA : A.PosDef) (B : Matrix m n ℝ)
    (hC : C.PosSemidef) (hS : (stokesPressureSchur A B C).PosDef) :
    (discreteStokesMatrix_isHermitian hA.1 B hC.1).inertia =
      (Fintype.card m, 0, Fintype.card n) := by
  have hr := rank_of_isUnit _ hS.isUnit
  have hn := rank_add_finrank_ker_mulVecLin (stokesPressureSchur A B C)
  rw [hr] at hn
  rw [stokesMatrix_inertia hA B hC, hr, show
    Module.finrank ℝ (stokesPressureSchur A B C).mulVecLin.ker = 0 by omega]

omit [DecidableEq m] in
/-- The stabilized Schur kernel requires both zero discrete pressure gradient
and zero stabilization. Positive semidefiniteness rules out cancellation. -/
theorem stokesStabilizedPressureSchur_mulVec_eq_zero_iff
    (hA : A.PosDef) (B : Matrix m n ℝ) (hC : C.PosSemidef) (q : m → ℝ) :
    stokesPressureSchur A B C *ᵥ q = 0 ↔ Bᵀ *ᵥ q = 0 ∧ C *ᵥ q = 0 := by
  constructor
  · intro hz
    have h := stokesPressureSchur_form A B C q
    change q ⬝ᵥ (stokesPressureSchur A B C *ᵥ q) =
      (Bᵀ *ᵥ q) ⬝ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ q)) + q ⬝ᵥ (C *ᵥ q) at h
    rw [hz, dotProduct_zero] at h
    have hA₀ : 0 ≤ (Bᵀ *ᵥ q) ⬝ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ q)) := by
      simpa only [star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg (Bᵀ *ᵥ q)
    have hC₀ : 0 ≤ q ⬝ᵥ (C *ᵥ q) := by
      simpa only [star_trivial] using hC.dotProduct_mulVec_nonneg q
    have hB : Bᵀ *ᵥ q = 0 := by
      by_contra hne
      have hp : 0 < (Bᵀ *ᵥ q) ⬝ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ q)) := by
        simpa only [star_trivial] using hA.inv.dotProduct_mulVec_pos hne
      linarith
    exact ⟨hB, hC.dotProduct_mulVec_zero_iff.mp (by
      rw [star_trivial]
      linarith)⟩
  · rintro ⟨hB, hC₀⟩
    simp [stokesPressureSchur, add_mulVec, ← mulVec_mulVec, hB, hC₀]

omit [DecidableEq m] in
/-- A null vector of the Stokes matrix has zero velocity and pressure in
the Schur kernel. This includes the stabilized case. -/
theorem stokesMatrix_mulVec_eq_zero_iff (hA : A.PosDef) (B : Matrix m n ℝ)
    (hC : C.PosSemidef) (u : n → ℝ) (q : m → ℝ) :
    discreteStokesMatrix A B C *ᵥ Sum.elim u q = 0 ↔
      u = 0 ∧ stokesPressureSchur A B C *ᵥ q = 0 := by
  rw [discreteStokesMatrix, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    neg_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
  constructor
  · rintro ⟨hu, hq⟩
    have he := congrArg (fun v : n → ℝ => A⁻¹ *ᵥ v) hu
    rw [mulVec_add, nonsing_inv_mulVec_mulVec hA.isUnit, mulVec_zero] at he
    have hu₀ : u = -(A⁻¹ *ᵥ (Bᵀ *ᵥ q)) := eq_neg_of_add_eq_zero_left he
    rw [hu₀, mulVec_neg] at hq
    have hSq : stokesPressureSchur A B C *ᵥ q = 0 := by
      apply neg_eq_zero.mp
      simpa only [stokesPressureSchur, add_mulVec, ← mulVec_mulVec, neg_add] using hq
    exact ⟨by simp [hu₀, (stokesStabilizedPressureSchur_mulVec_eq_zero_iff hA B hC q).mp hSq],
      hSq⟩
  · rintro ⟨rfl, hq⟩
    rcases (stokesStabilizedPressureSchur_mulVec_eq_zero_iff hA B hC q).mp hq with ⟨hB, hC₀⟩
    simp [hB, hC₀]

/-- When the pressure Schur kernel is the hydrostatic line, the Stokes kernel
in Euclidean coordinates is exactly the velocity-zero hydrostatic line. -/
theorem stokesMatrix_ker_enclosed (hA : A.PosDef) (B : Matrix m n ℝ) (hC : C.PosSemidef)
    {c : m → ℝ} (hker : (stokesPressureSchur A B C).mulVecLin.ker = ℝ ∙ c) :
    (discreteStokesMatrix A B C).toEuclideanLin.ker =
      ℝ ∙ WithLp.toLp 2 (Sum.elim (0 : n → ℝ) c) := by
  ext x
  let u := WithLp.ofLp x ∘ Sum.inl
  let q := WithLp.ofLp x ∘ Sum.inr
  have hx : Sum.elim u q = WithLp.ofLp x := by
    funext i
    cases i <;> rfl
  rw [LinearMap.mem_ker, toEuclideanLin_apply, WithLp.toLp_eq_zero, ← hx,
    stokesMatrix_mulVec_eq_zero_iff hA B hC,
    ← mulVecLin_apply, ← LinearMap.mem_ker, hker, Submodule.mem_span_singleton,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hu, a, hq⟩
    refine ⟨a, (WithLp.ofLp_injective 2) ?_⟩
    rw [← hx]
    funext i
    cases i with
    | inl i => simp [hu]
    | inr i => exact congrFun hq i
  · rintro ⟨a, rfl⟩
    refine ⟨?_, a, rfl⟩
    funext i
    change a * 0 = 0
    exact mul_zero a

/-- A load is compatible with an enclosed Stokes matrix exactly when its
pairing with the hydrostatic pressure vanishes. -/
theorem stokesMatrix_consistent_enclosed_iff (hA : A.PosDef) (B : Matrix m n ℝ)
    (hC : C.PosSemidef) {c : m → ℝ}
    (hker : (stokesPressureSchur A B C).mulVecLin.ker = ℝ ∙ c)
    (b : EuclideanSpace ℝ (n ⊕ m)) :
    b ∈ (discreteStokesMatrix A B C).toEuclideanLin.range ↔
      inner ℝ b (WithLp.toLp 2 (Sum.elim (0 : n → ℝ) c)) = 0 := by
  let T := (discreteStokesMatrix A B C).toEuclideanLin
  have hs := isSymmetric_toEuclideanLin_iff.mpr (discreteStokesMatrix_isHermitian hA.1 B hC.1)
  have he : T.kerᗮ = T.range := by rw [LinearMap.orthogonal_ker, hs.adjoint_eq]
  change b ∈ T.range ↔ _
  rw [← he, show T.ker = _ from stokesMatrix_ker_enclosed hA B hC hker,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
  rw [real_inner_comm b _]

/-- **Section 3.3** of [elman2014finite]. When the pressure coefficient vector
of one is all ones, the components of the pressure load must sum to zero. -/
theorem stokesMatrix_consistent_enclosed_iff_sum (hA : A.PosDef) (B : Matrix m n ℝ)
    (hC : C.PosSemidef)
    (hker : (stokesPressureSchur A B C).mulVecLin.ker = ℝ ∙ (1 : m → ℝ))
    (f : n → ℝ) (g : m → ℝ) :
    WithLp.toLp 2 (Sum.elim f g) ∈ (discreteStokesMatrix A B C).toEuclideanLin.range ↔
      ∑ j, g j = 0 := by
  rw [stokesMatrix_consistent_enclosed_iff hA B hC hker, EuclideanSpace.real_inner_eq_sum,
    Fintype.sum_sum_type]
  simp

end StokesInertia

section ProjectedMinres

variable {i : Type*} [Fintype i] [DecidableEq i]
local notation "V" => EuclideanSpace ℝ i
local notation "L" => Matrix.toEuclideanLin

private theorem stokesEnergy_isSymmetric {K M : Matrix i i ℝ}
    (hK : K.IsHermitian) (hM : M.PosDef) :
    (hM.isPreconditioner_toEuclideanLin.energyEnd (L M⁻¹ ∘ₗ L K)).IsSymmetric := by
  let P := hM.isPreconditioner_toEuclideanLin
  have hK' := isSymmetric_toEuclideanLin_iff.mpr hK
  intro v w
  obtain ⟨v, rfl⟩ := P.toEnergy.surjective v
  obtain ⟨w, rfl⟩ := P.toEnergy.surjective w
  rw [P.inner_energyEnd_left, P.inner_energyEnd_right, hK']

private theorem stokesEnergy_hasEigenvalue {K M : Matrix i i ℝ} (hM : M.PosDef) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue
      (hM.isPreconditioner_toEuclideanLin.energyEnd (L M⁻¹ ∘ₗ L K)) μ) :
    Module.End.HasEigenvalue (L M⁻¹ ∘ₗ L K) μ := by
  let P := hM.isPreconditioner_toEuclideanLin
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  obtain ⟨w, rfl⟩ := P.toEnergy.surjective v
  have hw : (L M⁻¹ ∘ₗ L K) w = μ • w := P.toEnergy.injective (by
    rw [map_smul, ← P.energyEnd_apply]
    exact Module.End.mem_eigenspace_iff.mp hv.1)
  have hw₀ : w ≠ 0 := fun h => hv.2 (by rw [h, map_zero])
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hw, hw₀⟩

private theorem stokesEnergy_residual_mem_range {K M : Matrix i i ℝ}
    (hM : M.PosDef) {b x₀ : V} (hb : b ∈ LinearMap.range (L K)) :
    let P := hM.isPreconditioner_toEuclideanLin
    P.toEnergy (L M⁻¹ b) - P.energyEnd (L M⁻¹ ∘ₗ L K) (P.toEnergy x₀) ∈
      LinearMap.range (P.energyEnd (L M⁻¹ ∘ₗ L K)) := by
  intro P
  obtain ⟨y, hy⟩ := hb
  refine ⟨P.toEnergy y - P.toEnergy x₀, ?_⟩
  rw [map_sub, P.energyEnd_apply, LinearMap.comp_apply, hy]

/-- **Equation (4.7)** and **Remark 4.13** of [elman2014finite]. For a consistent
system the polynomial bound for preconditioned MINRES uses only the
nonzero eigenvalues. The norm inequality includes zero initial residual. -/
theorem preconditionedStokesMinRes_spectralBound_nonzero {K M : Matrix i i ℝ}
    (hK : K.IsHermitian) (hM : M.PosDef) {b x₀ x : V} {k : ℕ}
    (hb : b ∈ LinearMap.range (L K)) (hx : preconditionedStokesMinRes K hM b x₀ k x)
    (p : ℝ[X]) (hp : p.degree ≤ k) (hp₀ : p.eval 0 = 1) {c : ℝ} (hc : 0 ≤ c)
    (hspec : ∀ μ : ℝ, Module.End.HasEigenvalue (L M⁻¹ ∘ₗ L K) μ → μ ≠ 0 →
      |p.eval μ| ≤ c) :
    energyNorm (L M) (L M⁻¹ (b - L K x)) ≤
      c * energyNorm (L M) (L M⁻¹ (b - L K x₀)) := by
  let P := hM.isPreconditioner_toEuclideanLin
  let T := P.energyEnd (L M⁻¹ ∘ₗ L K)
  change IsMinResidualIterate T (P.toEnergy (L M⁻¹ b)) (P.toEnergy x₀) k (P.toEnergy x) at hx
  have h := (hx.norm_residual_le_norm_aeval p hp hp₀).trans
    ((stokesEnergy_isSymmetric hK hM).norm_aeval_apply_le_of_mem_range p hc
      (fun μ hμ hn => (Real.norm_eq_abs _).trans_le
        (hspec μ (stokesEnergy_hasEigenvalue hM hμ) hn))
      (stokesEnergy_residual_mem_range hM hb (x₀ := x₀)))
  have hres (y : V) : P.toEnergy (L M⁻¹ b) - T (P.toEnergy y) =
      P.toEnergy (L M⁻¹ (b - L K y)) := by
    rw [P.energyEnd_apply, LinearMap.comp_apply, map_sub, map_sub]
  change ‖P.toEnergy (L M⁻¹ b) - T (P.toEnergy x)‖ ≤
    c * ‖P.toEnergy (L M⁻¹ b) - T (P.toEnergy x₀)‖ at h
  rw [hres x, hres x₀] at h
  simpa only [WithEnergy.norm_equiv] using h

/-- The relative residual bound (4.7) on the nonzero spectrum for a
consistent system. It applies when the initial weighted residual is nonzero. -/
theorem preconditionedStokesMinRes_minimax_nonzero {K M : Matrix i i ℝ}
    (hK : K.IsHermitian) (hM : M.PosDef) {b x₀ x : V} {k : ℕ}
    (hb : b ∈ LinearMap.range (L K)) (hx : preconditionedStokesMinRes K hM b x₀ k x)
    (hr : 0 < energyNorm (L M) (L M⁻¹ (b - L K x₀))) :
    energyNorm (L M) (L M⁻¹ (b - L K x)) / energyNorm (L M) (L M⁻¹ (b - L K x₀)) ≤
      ⨅ p : {p : ℝ[X] // p.degree ≤ k ∧ p.eval 0 = 1},
        ⨆ μ : {μ : ℝ // Module.End.HasEigenvalue (L M⁻¹ ∘ₗ L K) μ ∧ μ ≠ 0}, |p.1.eval μ.1| := by
  classical
  let S := {μ : ℝ // Module.End.HasEigenvalue (L M⁻¹ ∘ₗ L K) μ ∧ μ ≠ 0}
  have hS : Set.Finite {μ : ℝ | Module.End.HasEigenvalue (L M⁻¹ ∘ₗ L K) μ ∧ μ ≠ 0} :=
    (Module.End.finite_hasEigenvalue (L M⁻¹ ∘ₗ L K)).subset fun _ h => h.1
  let : Finite S := Set.finite_coe_iff.mpr hS
  have : Nonempty {p : ℝ[X] // p.degree ≤ (k : WithBot ℕ) ∧ p.eval 0 = 1} :=
    ⟨⟨1, by simp, by simp⟩⟩
  refine le_ciInf fun p => (div_le_iff₀ hr).2 ?_
  let f : S → ℝ := fun μ => |p.1.eval μ.1|
  have hbd := (Set.finite_range f).bddAbove
  have hnonneg : 0 ≤ ⨆ μ, f μ := by
    cases isEmpty_or_nonempty S with
    | inl h => simp [iSup, Set.range_eq_empty f]
    | inr h =>
      obtain ⟨μ⟩ := h
      exact (abs_nonneg _).trans (le_ciSup hbd μ)
  exact preconditionedStokesMinRes_spectralBound_nonzero hK hM hb hx p.1 p.2.1 p.2.2 hnonneg
    (fun μ hμ hn => le_ciSup hbd (⟨μ, hμ, hn⟩ : S))

/-- The MINRES correction lies in the orthogonal complement of the kernel in
the preconditioner inner product. Consequently the transformed hydrostatic
component of the iterate is the one selected by the initial guess. -/
theorem preconditionedStokesMinRes_kernelProjection_eq {K M : Matrix i i ℝ}
    (hK : K.IsHermitian) (hM : M.PosDef) {b x₀ x : V} {k : ℕ}
    (hb : b ∈ LinearMap.range (L K)) (hx : preconditionedStokesMinRes K hM b x₀ k x) :
    let P := hM.isPreconditioner_toEuclideanLin
    let T := P.energyEnd (L M⁻¹ ∘ₗ L K)
    T.ker.orthogonalProjectionOnto (P.toEnergy x) =
      T.ker.orthogonalProjectionOnto (P.toEnergy x₀) := by
  intro P T
  change IsMinResidualIterate T (P.toEnergy (L M⁻¹ b)) (P.toEnergy x₀) k (P.toEnergy x) at hx
  have hd := fullSubspace_le_range T (stokesEnergy_residual_mem_range hM hb (x₀ := x₀))
    (subspace_le_fullSubspace _ _ _ hx.1)
  have hsym := stokesEnergy_isSymmetric hK hM
  have he : T.kerᗮ = T.range := by rw [LinearMap.orthogonal_ker, hsym.adjoint_eq]
  rw [← sub_eq_zero, ← map_sub]
  exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (he.symm ▸ hd)

/-- Exact-arithmetic MINRES solves a consistent system by the number of
distinct nonzero preconditioned eigenvalues. A finite set containing
those eigenvalues is enough for the iteration budget. -/
theorem preconditionedStokesMinRes_exact_of_nonzeroSpectrum {K M : Matrix i i ℝ}
    (hK : K.IsHermitian) (hM : M.PosDef) {b x₀ x : V} {k : ℕ}
    (hb : b ∈ LinearMap.range (L K)) (hx : preconditionedStokesMinRes K hM b x₀ k x)
    (S : Finset ℝ) (hS : ∀ μ, Module.End.HasEigenvalue (L M⁻¹ ∘ₗ L K) μ → μ ≠ 0 → μ ∈ S)
    (hk : S.card ≤ k) : L K x = b := by
  let P := hM.isPreconditioner_toEuclideanLin
  let T := P.energyEnd (L M⁻¹ ∘ₗ L K)
  change IsMinResidualIterate T (P.toEnergy (L M⁻¹ b)) (P.toEnergy x₀) k (P.toEnergy x) at hx
  have hsym := stokesEnergy_isSymmetric hK hM
  have hr := stokesEnergy_residual_mem_range hM hb (x₀ := x₀)
  have hg := Lanczos.grade_le_card_eigenvalues_of_mem_range hsym
    (fun μ hn hμ => hS μ (stokesEnergy_hasEigenvalue hM hμ) hn) hr
  have he := hx.apply_eq_of_grade_le (hg.trans hk)
    (Krylov.injOn_subspace_of_mem_range hsym hr _)
  change T (P.toEnergy x) = P.toEnergy (L M⁻¹ b) at he
  rw [P.energyEnd_apply, LinearMap.comp_apply] at he
  exact Function.LeftInverse.injective (toEuclideanLin_mul_nonsing_inv_apply hM.isUnit)
    (P.toEnergy.injective he)

/-- The symmetric transformation in (4.6) preserves the counts of all
three signs and the rank, including the hydrostatic zero in enclosed flow. -/
theorem stokesMinRes_factored_inertia_rank {K H : Matrix i i ℝ}
    (hK : K.IsHermitian) (hH : IsUnit H) :
    ∃ hT : (H⁻¹ * K * Hᵀ⁻¹).IsHermitian,
      hT.inertia = hK.inertia ∧ (H⁻¹ * K * Hᵀ⁻¹).rank = K.rank := by
  let X := Hᵀ⁻¹
  have hX : IsUnit X := isUnit_nonsing_inv_iff.mpr ((isUnit_transpose H).mpr hH)
  have hXH : Xᴴ = H⁻¹ := by
    simp only [X, conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, transpose_transpose]
  have he : H⁻¹ * K * Hᵀ⁻¹ = Xᴴ * K * X := by rw [hXH]
  let hT := he ▸ isHermitian_conjTranspose_mul_mul X hK
  refine ⟨hT, (Matrix.IsHermitian.inertia_congr he hT _).trans (hK.inertia_conj hX), ?_⟩
  have hHi : IsUnit H⁻¹ := isUnit_nonsing_inv_iff.mpr hH
  rw [rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hX),
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hHi)]

/-- The kernel of (4.6) is the image of the original kernel under the
coordinate change $H^T$. -/
theorem stokesMinRes_factored_ker_map (K H : Matrix i i ℝ) (hH : IsUnit H) :
    (L (H⁻¹ * K * Hᵀ⁻¹)).ker = (L K).ker.map (L Hᵀ) := by
  have hHt := (isUnit_transpose H).2 hH
  ext y
  rw [LinearMap.mem_ker, Submodule.mem_map]
  constructor
  · intro hy
    let z := L Hᵀ⁻¹ y
    have hz : L Hᵀ z = y := toEuclideanLin_mul_nonsing_inv_apply hHt _
    refine ⟨z, LinearMap.mem_ker.mpr ?_, hz⟩
    apply (stokesMinRes_factored_system K H hH 0 z).mp
    rw [hz, map_zero]
    exact hy
  · rintro ⟨z, hz, rfl⟩
    exact ((stokesMinRes_factored_system K H hH 0 z).mpr (LinearMap.mem_ker.mp hz)).trans
      (map_zero _)

/-- The exact-arithmetic Algorithm 4.1 solves the compatible system within
any finite spectral budget covering the nonzero eigenvalues. -/
theorem algorithm_4_1_exact_of_nonzeroSpectrum {K M : Matrix i i ℝ}
    (hK : K.IsHermitian) (hM : M.PosDef) {b x₀ : V} {k : ℕ}
    (hb : b ∈ LinearMap.range (L K)) (S : Finset ℝ)
    (hS : ∀ μ, Module.End.HasEigenvalue (L M⁻¹ ∘ₗ L K) μ → μ ≠ 0 → μ ∈ S)
    (hk : S.card ≤ k) : L K (algorithm_4_1 K M b x₀ k).x = b :=
  preconditionedStokesMinRes_exact_of_nonzeroSpectrum hK hM hb
    (preconditionedStokesMinRes_correct hK hM b x₀ k).1 S hS hk

end ProjectedMinres

section EnclosedIteration

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
variable {A : Matrix n n ℝ} {C : Matrix m m ℝ}
local notation "L" => Matrix.toEuclideanLin
local notation "V" => EuclideanSpace ℝ (n ⊕ m)

/-- **Remark 4.13** of [elman2014finite]. With a compatible enclosed load,
Algorithm 4.1 preserves the transformed hydrostatic component and solves
the original system once the nonzero spectral budget is reached. -/
theorem remark_4_13 (hA : A.PosDef) (B : Matrix m n ℝ) (hC : C.PosSemidef)
    {c : m → ℝ} (hker : (stokesPressureSchur A B C).mulVecLin.ker = ℝ ∙ c)
    {M : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hM : M.PosDef) {b x₀ : V}
    (hb : inner ℝ b (WithLp.toLp 2 (Sum.elim (0 : n → ℝ) c)) = 0)
    (S : Finset ℝ) (k : ℕ)
    (hS : ∀ μ, Module.End.HasEigenvalue (L M⁻¹ ∘ₗ L (discreteStokesMatrix A B C)) μ →
      μ ≠ 0 → μ ∈ S) :
    let K := discreteStokesMatrix A B C
    let P := hM.isPreconditioner_toEuclideanLin
    let T := P.energyEnd (L M⁻¹ ∘ₗ L K)
    let x := (algorithm_4_1 K M b x₀ k).x
    T.ker.orthogonalProjectionOnto (P.toEnergy x) =
      T.ker.orthogonalProjectionOnto (P.toEnergy x₀) ∧
      (S.card ≤ k → L K x = b) := by
  intro K P T x
  have h := (stokesMatrix_consistent_enclosed_iff hA B hC hker b).mpr hb
  have hK := discreteStokesMatrix_isHermitian hA.1 B hC.1
  exact ⟨preconditionedStokesMinRes_kernelProjection_eq hK hM h
    (preconditionedStokesMinRes_correct hK hM b x₀ k).1,
    fun hk => algorithm_4_1_exact_of_nonzeroSpectrum hK hM h S hS hk⟩

end EnclosedIteration

end ElmanSilvesterWathen.Chapter04
