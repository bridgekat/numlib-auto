/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section02
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Singular
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Convergence.CG

/-!
# Elman, Silvester and Wathen, Section 2.3: Singular systems are not a problem

Section 2.3 of [elman2014finite]. We treat symmetric real systems and the pure Neumann case with the
constant vector as the sole null mode. CG on a compatible semidefinite system acts on the range,
where the operator is positive definite. Orthogonal projection of an incompatible load removes the
component that every residual must retain.

The PCG argument uses a positive definite preconditioner. The stationary argument uses a stable
invariant complement, which excludes a Jordan chain at the eigenvalue one. The physical
mean uses the finite-element mass pairing with the constant function.
-/

open Krylov
open scoped RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter02

section Symmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite-dimensional symmetric operator has range equal to the orthogonal complement
of its kernel. -/
theorem singularSymmetric_range_eq_orthogonalKer (A : Module.End ℝ E) (hA : A.IsSymmetric) :
    LinearMap.range A = (LinearMap.ker A)ᗮ := by
  rw [← hA.orthogonal_range, Submodule.orthogonal_orthogonal]

/-- A symmetric system is compatible exactly when its load is orthogonal to its null space. -/
theorem singularSymmetric_compatible_iff (A : Module.End ℝ E) (hA : A.IsSymmetric) (b : E) :
    (∃ x, A x = b) ↔ b ∈ (LinearMap.ker A)ᗮ := by
  rw [← singularSymmetric_range_eq_orthogonalKer A hA]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Two vectors have the same image exactly when they differ by a null vector. -/
theorem singularSymmetric_apply_eq_iff (A : Module.End ℝ E) (x y : E) :
    A x = A y ↔ x - y ∈ LinearMap.ker A := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]

omit [FiniteDimensional ℝ E] in
private theorem eq_zero_of_mem_range_and_ker (A : Module.End ℝ E) (hA : A.IsSymmetric)
    {x : E} (hr : x ∈ LinearMap.range A) (hk : x ∈ LinearMap.ker A) : x = 0 := by
  rw [← hA.orthogonal_range] at hk
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hk x hr)

/-- A compatible symmetric system has a unique solution in the orthogonal complement of
the kernel. -/
theorem singularSymmetric_existsUnique_range (A : Module.End ℝ E) (hA : A.IsSymmetric)
    {b : E} (hb : b ∈ LinearMap.range A) :
    ∃! x, A x = b ∧ x ∈ LinearMap.range A := by
  obtain ⟨x, hx⟩ := hb
  let xR := (LinearMap.range A).starProjection x
  have hz : x - xR ∈ LinearMap.ker A := by
    rw [← hA.orthogonal_range]
    exact (LinearMap.range A).sub_starProjection_mem_orthogonal x
  have hsol : A xR = b := ((singularSymmetric_apply_eq_iff A x xR).mpr hz).symm.trans hx
  have hxR : xR ∈ LinearMap.range A := (LinearMap.range A).starProjection_apply_mem x
  refine ⟨xR, ⟨hsol, hxR⟩, ?_⟩
  intro y ⟨hy, hyR⟩
  apply sub_eq_zero.mp
  exact eq_zero_of_mem_range_and_ker A hA (Submodule.sub_mem _ hyR hxR)
    ((singularSymmetric_apply_eq_iff A y xR).mp (hy.trans hsol.symm))

/-- The kernel component of the load persists in every residual. The squared residual norm
splits into this unavoidable part and the squared residual for the projected system. -/
theorem singularSymmetric_residual_decomposition (A : Module.End ℝ E) (hA : A.IsSymmetric)
    (b x : E) :
    let bR := (LinearMap.range A).starProjection b
    b - bR ∈ LinearMap.ker A ∧
      ‖b - A x‖ ^ 2 = ‖b - bR‖ ^ 2 + ‖bR - A x‖ ^ 2 := by
  dsimp only
  let R := LinearMap.range A
  have hb : b - R.starProjection b ∈ Rᗮ := R.sub_starProjection_mem_orthogonal b
  have hx : R.starProjection b - A x ∈ R := R.sub_mem (R.starProjection_apply_mem b) ⟨x, rfl⟩
  refine ⟨by rwa [← hA.orthogonal_range], ?_⟩
  have hi : ⟪b - R.starProjection b, R.starProjection b - A x⟫ = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hb _ hx)
  have he : (b - R.starProjection b) + (R.starProjection b - A x) = b - A x := by abel
  simpa only [he, pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hi

/-- The residual norm is minimized exactly by solutions to the projected system. There is
a unique such solution in the range, and the minimal residual is nonzero for an
incompatible load. -/
theorem singularSymmetric_projected_leastSquares (A : Module.End ℝ E) (hA : A.IsSymmetric)
    (b : E) :
    let bR := (LinearMap.range A).starProjection b
    (∃! x, A x = bR ∧ x ∈ LinearMap.range A) ∧
      (∀ x, ‖b - bR‖ ≤ ‖b - A x‖ ∧ (‖b - A x‖ = ‖b - bR‖ ↔ A x = bR)) ∧
      (b ∉ LinearMap.range A → 0 < ‖b - bR‖) := by
  let R := LinearMap.range A
  let bR := R.starProjection b
  have hbR : bR ∈ R := R.starProjection_apply_mem b
  refine ⟨singularSymmetric_existsUnique_range A hA hbR, ?_, ?_⟩
  · intro x
    have h := (singularSymmetric_residual_decomposition A hA b x).2
    change ‖b - A x‖ ^ 2 = ‖b - bR‖ ^ 2 + ‖bR - A x‖ ^ 2 at h
    refine ⟨?_, ?_⟩
    · nlinarith [norm_nonneg (b - bR), norm_nonneg (b - A x), sq_nonneg ‖bR - A x‖]
    · constructor
      · intro he
        have hz : ‖bR - A x‖ = 0 := by rw [he] at h; nlinarith
        exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
      · intro hx
        rw [hx]
  · intro hb
    exact norm_pos_iff.mpr fun hz => hb ((sub_eq_zero.mp hz).symm ▸ hbR)

/-- The restriction of a linear system to its range. -/
def singularRangeOperator (A : Module.End ℝ E) : Module.End ℝ (LinearMap.range A) :=
  (A.comp (LinearMap.range A).subtype).codRestrict (LinearMap.range A) fun x => ⟨x, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- On an element of the range of $A$, the singular-range operator agrees with $A$. -/
@[simp]
theorem coe_singularRangeOperator (A : Module.End ℝ E) (x : LinearMap.range A) :
    (singularRangeOperator A x : E) = A x := rfl

/-- A symmetric positive semidefinite operator is symmetric and coercive on its range. -/
theorem singularRangeOperator_isSymmetric_isCoercive (A : Module.End ℝ E) (hA : A.IsPositive) :
    (singularRangeOperator A).IsSymmetric ∧ (singularRangeOperator A).IsCoercive := by
  refine ⟨fun x y => hA.isSymmetric (x : E) (y : E), ?_⟩
  apply (LinearMap.isCoercive_iff_forall_pos (singularRangeOperator A)).mpr
  intro x hx
  change 0 < ⟪A (x : E), (x : E)⟫
  apply lt_of_le_of_ne (hA.inner_nonneg_left (x : E))
  intro he
  have hz := hA.apply_eq_zero_of_inner_eq_zero he.symm
  exact hx (Subtype.ext (eq_zero_of_mem_range_and_ker A hA.isSymmetric x.property
    (LinearMap.mem_ker.mpr hz)))

omit [FiniteDimensional ℝ E] in
/-- For a compatible initial residual, ordinary CG is exactly zero-start CG on the range,
with the original initial iterate added back to the iterates. All three state fields are
transported by the range inclusion. -/
theorem singularCG_iterate_restrict (A : Module.End ℝ E) (b x₀ : E)
    (hr₀ : b - A x₀ ∈ LinearMap.range A) (k : ℕ) :
    let r₀ : LinearMap.range A := ⟨b - A x₀, hr₀⟩
    let s := CG.iterate A b x₀ k
    let t := CG.iterate (singularRangeOperator A) r₀ 0 k
    s.x = x₀ + (t.x : E) ∧ s.r = (t.r : E) ∧ s.p = (t.p : E) := by
  let R := singularRangeOperator A
  let r₀ : LinearMap.range A := ⟨b - A x₀, hr₀⟩
  change (CG.iterate A b x₀ k).x = x₀ + ((CG.iterate R r₀ 0 k).x : E) ∧
    (CG.iterate A b x₀ k).r = ((CG.iterate R r₀ 0 k).r : E) ∧
    (CG.iterate A b x₀ k).p = ((CG.iterate R r₀ 0 k).p : E)
  induction k with
  | zero => simp [CG.iterate_zero, CG.init, r₀]
  | succ k ih =>
      obtain ⟨hx, hr, hp⟩ := ih
      have ha : CG.alpha A (CG.iterate A b x₀ k) = CG.alpha R (CG.iterate R r₀ 0 k) := by
        rw [CG.alpha, CG.alpha, hr, hp]
        rfl
      have hr' : (CG.iterate A b x₀ (k + 1)).r = ((CG.iterate R r₀ 0 (k + 1)).r : E) := by
        rw [CG.iterate_succ_r, CG.iterate_succ_r, hr, hp, ha]
        rfl
      have hb : CG.beta A (CG.iterate A b x₀ k) = CG.beta R (CG.iterate R r₀ 0 k) := by
        rw [CG.beta_iterate, CG.beta_iterate, hr, hr']
        rfl
      refine ⟨?_, hr', ?_⟩
      · rw [CG.iterate_succ_x, CG.iterate_succ_x, hx, hp, ha]
        simp only [Submodule.coe_add, Submodule.coe_smul]
        abel
      · rw [CG.iterate_succ_p, CG.iterate_succ_p, hr', hp, hb]
        rfl

/-- Compatible CG attains an exact solution by the rank bound, with its correction in
the range. The latter condition retains the initial null-space component. -/
theorem singularCG_terminates (A : Module.End ℝ E) (hA : A.IsPositive) {b x₀ : E}
    (hb : b ∈ LinearMap.range A) {k : ℕ} (hk : Module.finrank ℝ (LinearMap.range A) ≤ k) :
    A (CG.iterate A b x₀ k).x = b ∧ (CG.iterate A b x₀ k).x - x₀ ∈ LinearMap.range A := by
  have hr₀ := (LinearMap.range A).sub_mem hb (show A x₀ ∈ LinearMap.range A from ⟨x₀, rfl⟩)
  let r₀ : LinearMap.range A := ⟨b - A x₀, hr₀⟩
  let R := singularRangeOperator A
  obtain ⟨hs, hc⟩ := singularRangeOperator_isSymmetric_isCoercive A hA
  have hgrade : Krylov.grade R (r₀ - R 0) ≤ k := (Krylov.grade_le_finrank _ _).trans hk
  have hz := CG.residual_eq_zero_of_grade_le r₀ 0 ⟨hs, hc⟩ hgrade
  obtain ⟨hx, hr, _⟩ := singularCG_iterate_restrict A b x₀ hr₀ k
  refine ⟨?_, ?_⟩
  · rw [hz, Submodule.coe_zero, CG.residual_eq, sub_eq_zero] at hr
    exact hr.symm
  · rw [hx, add_sub_cancel_left]
    exact (CG.iterate R r₀ 0 k).x.property

/-- Running CG on the projected load reaches a least-squares solution even for incompatible
data. Its residual for the original load is precisely the removed kernel component. -/
theorem singularCG_projected_residual (A : Module.End ℝ E) (hA : A.IsPositive) (b x₀ : E)
    {k : ℕ} (hk : Module.finrank ℝ (LinearMap.range A) ≤ k) :
    let bR := (LinearMap.range A).starProjection b
    b - A (CG.iterate A bR x₀ k).x = b - bR := by
  dsimp only
  rw [(singularCG_terminates A hA ((LinearMap.range A).starProjection_apply_mem b) hk).1]

end Symmetric

section Rate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Restricting to the range removes exactly the zero eigenvalue, when it is present. -/
theorem singularRangeOperator_hasEigenvalue_iff (A : Module.End ℝ E) (hA : A.IsPositive)
    (μ : ℝ) :
    (singularRangeOperator A).HasEigenvalue μ ↔ μ ≠ 0 ∧ A.HasEigenvalue μ := by
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    obtain ⟨hmem, hne⟩ := Module.End.hasEigenvector_iff.mp hv
    have he := Module.End.mem_eigenspace_iff.mp hmem
    refine ⟨?_, ?_⟩
    · rintro rfl
      have h := (singularRangeOperator_isSymmetric_isCoercive A hA).2.injective
      exact hne (h (by simpa using he))
    · have hv' : A.HasEigenvector μ (v : E) := Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val he),
          fun h => hne (Subtype.ext h)⟩
      exact Module.End.hasEigenvalue_of_hasEigenvector hv'
  · rintro ⟨hμ, h⟩
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    obtain ⟨hmem, hne⟩ := Module.End.hasEigenvector_iff.mp hv
    have he := Module.End.mem_eigenspace_iff.mp hmem
    have hvR : v ∈ LinearMap.range A := by
      refine ⟨μ⁻¹ • v, ?_⟩
      rw [map_smul, he, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    let w : LinearMap.range A := ⟨v, hvR⟩
    have hw : (singularRangeOperator A).HasEigenvector μ w := Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr (Subtype.ext he), fun h => hne (congrArg Subtype.val h)⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector hw

/-- The compatible singular CG energy bound uses only the nonzero spectrum. The energy
seminorm ignores the kernel, so this form permits any exact solution as the reference. -/
theorem singularCG_energy_error_le (A : Module.End ℝ E) (hA : A.IsPositive)
    {lmin lmax : ℝ} (hl : 0 < lmin) (hll : lmin ≤ lmax)
    (heig : ∀ μ : ℝ, μ ≠ 0 → A.HasEigenvalue μ → μ ∈ Set.Icc lmin lmax)
    {b x₀ u : E} (hu : A u = b) (k : ℕ) :
    energyNorm A (u - (CG.iterate A b x₀ k).x) ≤
      2 * ((Real.sqrt (lmax / lmin) - 1) / (Real.sqrt (lmax / lmin) + 1)) ^ k *
        energyNorm A (u - x₀) := by
  let Q := LinearMap.range A
  let R := singularRangeOperator A
  have hr₀ : b - A x₀ ∈ Q := ⟨u - x₀, by rw [map_sub, hu]⟩
  let r₀ : Q := ⟨b - A x₀, hr₀⟩
  obtain ⟨uR, ⟨huR, huRm⟩, _⟩ := singularSymmetric_existsUnique_range A hA.isSymmetric hr₀
  let u' : Q := ⟨uR, huRm⟩
  have hu' : R u' = r₀ := Subtype.ext huR
  obtain ⟨hs, hc⟩ := singularRangeOperator_isSymmetric_isCoercive A hA
  have hbnd : R.IsSymmetricBoundedBy lmin lmax :=
    (hs.isSymmetricBoundedBy_iff_forall_hasEigenvalue lmin lmax).mpr fun μ hμ =>
      let ⟨hn, he⟩ := (singularRangeOperator_hasEigenvalue_iff A hA μ).mp hμ
      heig μ hn he
  have hb := IsGalerkinIterate.energyNorm_error_le hl hll hbnd
    (CG.isGalerkinIterate r₀ 0 ⟨hs, hc⟩ k) hu'
  rw [sub_zero] at hb
  have hx := (singularCG_iterate_restrict A b x₀ hr₀ k).1
  have hz : A (u - x₀ - uR) = 0 := by rw [map_sub, map_sub, hu, huR, sub_self]
  have hnorm (w : Q) : energyNorm A (u - x₀ - (w : E)) = energyNorm R (u' - w) := by
    have hid : u - x₀ - (w : E) = (uR - (w : E)) + (u - x₀ - uR) := by abel
    have hperp : u - x₀ - uR ∈ Qᗮ := by
      rw [hA.isSymmetric.orthogonal_range]
      exact LinearMap.mem_ker.mpr hz
    have horth : ⟪A (uR - (w : E)), u - x₀ - uR⟫ = 0 :=
      (Submodule.mem_orthogonal Q _).mp hperp _ ⟨_, rfl⟩
    unfold energyNorm
    rw [hid, map_add, hz, add_zero, inner_add_right, horth, add_zero]
    rfl
  rw [hx, ← sub_sub, hnorm]
  have hbase := hnorm 0
  simp only [Submodule.coe_zero, sub_zero] at hbase
  rw [hbase]
  exact hb

/-- With one null mode and at least two dimensions, the nonzero spectrum is bounded by
the second-smallest and largest eigenvalues. Mathlib indexes eigenvalues in decreasing
order, so these are the penultimate and first entries. Both bounds are attained. -/
theorem singularSymmetric_positive_spectral_extrema (A : Module.End ℝ E)
    (hA : A.IsPositive) {m : ℕ} (hd : Module.finrank ℝ E = m + 2)
    (hker : Module.finrank ℝ (LinearMap.ker A) = 1) :
    let lmin := hA.isSymmetric.eigenvalues hd (Fin.last m).castSucc
    let lmax := hA.isSymmetric.eigenvalues hd 0
    0 < lmin ∧ lmin ≤ lmax ∧ A.HasEigenvalue lmin ∧ A.HasEigenvalue lmax ∧
      (∀ μ : ℝ, μ ≠ 0 → A.HasEigenvalue μ → μ ∈ Set.Icc lmin lmax) := by
  let ev := hA.isSymmetric.eigenvalues hd
  have hev (i : Fin (m + 2)) : A.HasEigenvalue (ev i) :=
    hA.isSymmetric.hasEigenvalue_eigenvalues hd i
  have hnn (i : Fin (m + 2)) : 0 ≤ ev i :=
    eigenvalue_nonneg_of_nonneg (hev i) hA.inner_nonneg_right
  have hmono : Antitone ev := hA.isSymmetric.eigenvalues_antitone hd
  have hcard : (Finset.univ.filter fun i => ev i = 0).card = 1 := by
    rw [show (Finset.univ.filter fun i => ev i = 0).card =
      Module.finrank ℝ (A.eigenspace 0) from hA.isSymmetric.card_filter_eigenvalues_eq hd 0,
      Module.End.eigenspace_zero, hker]
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  have hi₀ : ev i = 0 := (Finset.mem_filter.mp
    (show i ∈ Finset.univ.filter (fun j => ev j = 0) by rw [hi]; simp)).2
  have hlast : ev (Fin.last (m + 1)) = 0 :=
    le_antisymm ((hmono (Fin.le_last i)).trans_eq hi₀) (hnn _)
  have hzero (j : Fin (m + 2)) (hj : ev j = 0) : j = Fin.last (m + 1) := by
    have hj' : j ∈ Finset.univ.filter (fun l => ev l = 0) := by simp [hj]
    have hl' : Fin.last (m + 1) ∈ Finset.univ.filter (fun l => ev l = 0) := by simp [hlast]
    rw [hi, Finset.mem_singleton] at hj' hl'
    exact hj'.trans hl'.symm
  have hmin : 0 < ev (Fin.last m).castSucc := by
    refine (hnn _).lt_of_ne fun hz => ?_
    have hv := congrArg Fin.val (hzero _ hz.symm)
    simp at hv
  refine ⟨hmin, hmono (Fin.zero_le _), hev _, hev _, ?_⟩
  intro μ hμ he
  obtain ⟨j, rfl⟩ := hA.isSymmetric.exists_eigenvalues_eq hd he
  have hj : j ≤ (Fin.last m).castSucc := by
    have hn : j ≠ Fin.last (m + 1) := fun h => hμ (h.symm ▸ hlast)
    have hj' : j < Fin.last (m + 1) := lt_of_le_of_ne (Fin.le_last _) hn
    change j.val < m + 1 at hj'
    change j.val ≤ m
    omega
  exact ⟨hmono hj, hmono (Fin.zero_le _)⟩

omit [FiniteDimensional ℝ E] in
/-- A positive definite preconditioner preserves positive semidefiniteness when the left
preconditioned operator is viewed in the preconditioner inner product. -/
theorem singularPCG_energyEnd_isPositive (A : Module.End ℝ E) (hA : A.IsPositive)
    {M Minv : Module.End ℝ E} (P : IsPreconditioner M Minv) :
    (P.energyEnd (Minv ∘ₗ A)).IsPositive := by
  constructor
  · intro u v
    obtain ⟨x, rfl⟩ := P.toEnergy.surjective u
    obtain ⟨y, rfl⟩ := P.toEnergy.surjective v
    rw [P.inner_energyEnd_left, P.inner_energyEnd_right, hA.isSymmetric]
  · intro u
    obtain ⟨x, rfl⟩ := P.toEnergy.surjective u
    rw [P.inner_energyEnd_left]
    exact hA.2 x

/-- The compatible PCG error bound uses the nonzero eigenvalues of the left preconditioned
operator. The energy seminorm in the bound is that of the original system. -/
theorem singularPCG_energy_error_le (A : Module.End ℝ E) (hA : A.IsPositive)
    {M Minv : Module.End ℝ E} (P : IsPreconditioner M Minv)
    {lmin lmax : ℝ} (hl : 0 < lmin) (hll : lmin ≤ lmax)
    (heig : ∀ μ : ℝ, μ ≠ 0 → Module.End.HasEigenvalue (Minv ∘ₗ A) μ → μ ∈ Set.Icc lmin lmax)
    {b x₀ u : E} (hu : A u = b) (k : ℕ) :
    energyNorm A (u - (PCG.iterate A Minv b x₀ k).x) ≤
      2 * ((Real.sqrt (lmax / lmin) - 1) / (Real.sqrt (lmax / lmin) + 1)) ^ k *
        energyNorm A (u - x₀) := by
  let T := P.energyEnd (Minv ∘ₗ A)
  let : FiniteDimensional ℝ P.EnergySpace :=
    FiniteDimensional.of_injective P.toEnergy.symm.toLinearMap P.toEnergy.symm.injective
  have he (μ : ℝ) (hn : μ ≠ 0) (hμ : Module.End.HasEigenvalue T μ) : μ ∈ Set.Icc lmin lmax := by
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    obtain ⟨x, rfl⟩ := P.toEnergy.surjective v
    obtain ⟨hmem, hne⟩ := Module.End.hasEigenvector_iff.mp hv
    have hx := Module.End.mem_eigenspace_iff.mp hmem
    rw [IsPreconditioner.energyEnd_apply, ← map_smul] at hx
    have hv' : Module.End.HasEigenvector (Minv ∘ₗ A) μ x := Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr (P.toEnergy.injective hx),
        fun h => hne (by rw [h, map_zero])⟩
    exact heig μ hn (Module.End.hasEigenvalue_of_hasEigenvector hv')
  have hu' : T (P.toEnergy u) = P.toEnergy (Minv b) := by
    rw [IsPreconditioner.energyEnd_apply, LinearMap.comp_apply, hu]
  have hb := singularCG_energy_error_le T (singularPCG_energyEnd_isPositive A hA P)
    hl hll he hu' k (x₀ := P.toEnergy x₀)
  rw [← PCG.toEnergy_iterate_x A Minv b x₀ P, ← map_sub, ← map_sub] at hb
  simpa only [T, P.energyNorm_energyEnd] using hb

end Rate

section Neumann

open Matrix
open scoped Matrix

variable {n : ℕ}

local notation "Vec" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "L" => Matrix.toEuclideanLin
local notation "𝟙" => WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))

/-- **Section 2.3** of [elman2014finite]. If the constants form the full null space,
compatibility is orthogonality to the constant vector; solutions differ by constants.
The unique zero-coefficient-mean solution is obtained by subtracting the constant
component of any solution. -/
theorem neumannPoisson_compatible_normalization {A : Mat} (hA : (L A).IsSymmetric)
    (hker : LinearMap.ker (L A) = ℝ ∙ 𝟙) (f : Vec) :
    ((∃ u, L A u = f) ↔ ⟪𝟙, f⟫ = 0) ∧
      (∀ u v, L A u = L A v ↔ ∃ t : ℝ, t • 𝟙 = u - v) ∧
      (∀ u, L A u = f → ∃! v, L A v = f ∧ ⟪𝟙, v⟫ = 0) ∧
      (∀ u, L A u = f →
        let v := u - (⟪𝟙, u⟫ / ‖𝟙‖ ^ 2) • 𝟙
        L A v = f ∧ ⟪𝟙, v⟫ = 0) := by
  have hrange (v : Vec) : v ∈ LinearMap.range (L A) ↔ ⟪𝟙, v⟫ = 0 := by
    rw [singularSymmetric_range_eq_orthogonalKer (L A) hA, hker,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
  refine ⟨hrange f, ?_, ?_, ?_⟩
  · intro u v
    rw [singularSymmetric_apply_eq_iff, hker, Submodule.mem_span_singleton]
  · intro u hu
    simpa only [hrange] using singularSymmetric_existsUnique_range (L A) hA ⟨u, hu⟩
  · intro u hu
    dsimp only
    have hp := Submodule.starProjection_singleton (𝕜 := ℝ) (v := (𝟙 : Vec)) u
    have hpart : u - (LinearMap.ker (L A)).starProjection u ∈ LinearMap.range (L A) := by
      rw [singularSymmetric_range_eq_orthogonalKer (L A) hA]
      exact (LinearMap.ker (L A)).sub_starProjection_mem_orthogonal u
    have hzero : L A ((LinearMap.ker (L A)).starProjection u) = 0 :=
      LinearMap.mem_ker.mp ((LinearMap.ker (L A)).starProjection_apply_mem u)
    rw [hker] at hzero hpart
    change (ℝ ∙ 𝟙).starProjection u = (⟪𝟙, u⟫ / ‖𝟙‖ ^ 2) • 𝟙 at hp
    rw [hp] at hzero hpart
    exact ⟨by rw [map_sub, hzero, sub_zero, hu], (hrange _).mp hpart⟩

/-- With a symmetric positive semidefinite system and a positive definite preconditioner,
Algorithm 2.2 terminates for compatible data. Its correction lies in the range of the
preconditioned operator in the preconditioner inner product. From zero, the algorithm
therefore selects the solution orthogonal to the transformed kernel. -/
theorem neumannPCG_converges {A M : Mat} (hA : A.PosSemidef) (hM : M.PosDef)
    {f u₀ : Vec} (hf : ∃ u, L A u = f) {k : ℕ} :
    let P := hM.isPreconditioner_toEuclideanLin
    let T := P.energyEnd (L M⁻¹ ∘ₗ L A)
    Module.finrank ℝ (LinearMap.range T) ≤ k →
      L A (algorithm_2_2 A M f u₀ k).x = f ∧
        P.toEnergy ((algorithm_2_2 A M f u₀ k).x - u₀) ∈ (LinearMap.ker T)ᗮ := by
  let P := hM.isPreconditioner_toEuclideanLin
  let T := P.energyEnd (L M⁻¹ ∘ₗ L A)
  let : FiniteDimensional ℝ P.EnergySpace :=
    FiniteDimensional.of_injective P.toEnergy.symm.toLinearMap P.toEnergy.symm.injective
  have hpos := singularPCG_energyEnd_isPositive (L A)
    (Matrix.isPositive_toEuclideanLin_iff.mpr hA) P
  obtain ⟨u, hu⟩ := hf
  have hf' : P.toEnergy (L M⁻¹ f) ∈ LinearMap.range T := by
    refine ⟨P.toEnergy u, ?_⟩
    rw [IsPreconditioner.energyEnd_apply, LinearMap.comp_apply, hu]
  dsimp only
  intro hk
  obtain ⟨he, hr⟩ := singularCG_terminates T hpos (x₀ := P.toEnergy u₀) hf' hk
  have hx := PCG.toEnergy_iterate_x (L A) (L M⁻¹) f u₀ P k
  rw [← hx, IsPreconditioner.energyEnd_apply, LinearMap.comp_apply] at he
  rw [← hx, ← map_sub, singularSymmetric_range_eq_orthogonalKer T hpos.isSymmetric] at hr
  have hsol := congrArg (L M) (P.toEnergy.injective he)
  rw [P.apply_inv, P.apply_inv] at hsol
  exact ⟨hsol, hr⟩

/-- The factor subtracted in the coefficient normalization is the arithmetic average. -/
theorem neumannPoisson_coefficient_average (u : Vec) :
    ⟪𝟙, u⟫ / ‖𝟙‖ ^ 2 = (∑ i, u i) / (n : ℝ) := by
  have hi : ⟪𝟙, u⟫ = ∑ i, u i := by simp [PiLp.inner_apply]
  have hn : ‖𝟙‖ ^ 2 = (n : ℝ) := by simp [EuclideanSpace.real_norm_sq_eq]
  rw [hi, hn]

/-- If a linear functional models the integral of the reconstructed finite-element function,
the physical mean is set to zero by subtracting its value divided by its value on the
constant vector. A mass-weighted mean is a special case of this formula. -/
theorem neumannPoisson_weighted_normalization {A : Mat} (hc : L A 𝟙 = 0)
    (mean : Vec →ₗ[ℝ] ℝ) (hm : mean 𝟙 ≠ 0) {u f : Vec} (hu : L A u = f) :
    let v := u - (mean u / mean 𝟙) • 𝟙
    L A v = f ∧ mean v = 0 := by
  dsimp only
  constructor
  · rw [map_sub, map_smul, hc, smul_zero, sub_zero, hu]
  · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hm, sub_self]

open Chapter01 MeasureTheory TopologicalSpace in
/-- With partition of unity, pairing the coefficient expansion with the constant
vector in the mass matrix gives its volume integral. The divisor for the mean
is the volume of the domain. -/
theorem neumannPoisson_mass_mean_eq_integral {d : ℕ} {Ω : Opens (FlowSpace d)}
    {S : Submodule ℝ (SobolevEuclidean d 1 2 Ω)} (φ : Module.Basis (Fin n) ℝ S)
    (hOne : ∀ᵐ x ∂volume.restrict (Ω : Set (FlowSpace d)),
      poissonVolumeValue (∑ i, (φ i : SobolevEuclidean d 1 2 Ω)) x = 1) :
    (∀ a : Fin n → ℝ, (fun _ => 1) ⬝ᵥ (poissonMassMatrix φ *ᵥ a) =
      ∫ x in (Ω : Set (FlowSpace d)),
        poissonVolumeValue (∑ i, a i • (φ i : SobolevEuclidean d 1 2 Ω)) x) ∧
    (fun _ => 1) ⬝ᵥ (poissonMassMatrix φ *ᵥ (fun _ => 1)) = volume.real (Ω : Set (FlowSpace d)) := by
  have hpair (a : Fin n → ℝ) : (fun _ => 1) ⬝ᵥ (poissonMassMatrix φ *ᵥ a) =
      ∫ x in (Ω : Set (FlowSpace d)),
        poissonVolumeValue (∑ i, a i • (φ i : SobolevEuclidean d 1 2 Ω)) x := by
    rw [poissonMassMatrix_bilinear, poissonL2_inner]
    simp only [one_smul]
    refine integral_congr_ae ?_
    filter_upwards [hOne] with x hx
    rw [hx, mul_one]
  refine ⟨hpair, ?_⟩
  rw [hpair]
  simp only [one_smul]
  rw [integral_congr_ae hOne, setIntegral_const, smul_eq_mul, mul_one]

/-- Every vector in the null space is fixed by the stationary iteration matrix. -/
theorem neumannStationary_kernel_fixed {A : Mat} (s : Stationary.Splitting A)
    {z : Fin n → ℝ} (hz : A *ᵥ z = 0) : s.iterationOperator *ᵥ z = z := by
  rw [Stationary.Splitting.iterationOperator, ← Matrix.nonsing_inv_eq_ringInverse,
    sub_mulVec, one_mulVec, ← mulVec_mulVec, hz, Matrix.mulVec_zero, sub_zero]

/-- **Section 2.3** of [elman2014finite]. Suppose the initial error is the sum of a null
vector $z$ and a vector $Jy$ in a stable invariant complement. Here $GJ=JT$ represents
the action of the iteration matrix on that complement, and $\rho(T)<1$.
The limit is the particular solution $u-z$. This uses a stable splitting of the initial error and
allows a nonsymmetric splitting matrix. -/
theorem neumannStationary_converges {A : Mat} (s : Stationary.Splitting A)
    {f u : Fin n → ℝ} (hu : A *ᵥ u = f) (u₀ z : Fin n → ℝ)
    (hz : A *ᵥ z = 0) {m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ)
    (T : Matrix (Fin m) (Fin m) ℝ) (hJ : s.iterationOperator * J = J * T)
    (hρ : Matrix.complexSpectralRadius T < 1) (y : Fin m → ℝ)
    (hinit : u - u₀ = z + J *ᵥ y) :
    Filter.Tendsto (fun k => poissonStationaryIteration s f u₀ k) Filter.atTop (nhds (u - z)) ∧
      A *ᵥ (u - z) = f := by
  have hpz (k : ℕ) : (s.iterationOperator ^ k) *ᵥ z = z := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, neumannStationary_kernel_fixed s hz]
  have hpow (k : ℕ) : s.iterationOperator ^ k * J = J * T ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hJ, Matrix.mul_assoc,
          ← pow_succ']
  have hdecay : Filter.Tendsto (fun k : ℕ => (T ^ k) *ᵥ y) Filter.atTop (nhds 0) :=
    (Matrix.tendsto_pow_zero_iff_forall_mulVec T).mp
      ((Matrix.tendsto_pow_iff_complexSpectralRadius_lt_one T).mpr hρ) y
  have hcont : Continuous (fun v : Fin m → ℝ => J *ᵥ v) :=
    Continuous.matrix_mulVec continuous_const continuous_id
  have hdecay' : Filter.Tendsto (fun k : ℕ => J *ᵥ ((T ^ k) *ᵥ y)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Matrix.mulVec_zero] using hcont.continuousAt.tendsto.comp hdecay
  have herror (k : ℕ) :
      poissonStationaryIteration s f u₀ k = (u - z) - J *ᵥ ((T ^ k) *ᵥ y) := by
    have he := poissonStationary_error s hu u₀ k
    rw [hinit, mulVec_add, hpz, mulVec_mulVec, hpow, ← mulVec_mulVec] at he
    rw [← sub_add_eq_sub_sub, ← he, sub_sub_cancel]
  refine ⟨?_, by rw [mulVec_sub, hu, hz, sub_zero]⟩
  simp only [herror]
  simpa only [sub_zero] using hdecay'.const_sub (u - z)

/-- A stable invariant complement that represents every initial error gives convergence
from every starting vector. -/
theorem neumannStationary_converges_of_stable_complement {A : Mat}
    (s : Stationary.Splitting A) {f : Fin n → ℝ} (hf : ∃ u, A *ᵥ u = f)
    {m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
    (hJ : s.iterationOperator * J = J * T) (hρ : Matrix.complexSpectralRadius T < 1)
    (hcover : ∀ e : Fin n → ℝ, ∃ z : Fin n → ℝ, ∃ y : Fin m → ℝ,
      A *ᵥ z = 0 ∧ e = z + J *ᵥ y) (u₀ : Fin n → ℝ) :
    ∃ u, A *ᵥ u = f ∧
      Filter.Tendsto (fun k => poissonStationaryIteration s f u₀ k) Filter.atTop (nhds u) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨z, y, hz, he⟩ := hcover (u - u₀)
  obtain ⟨hlim, hsol⟩ := neumannStationary_converges s hu u₀ z hz J T hJ hρ y he
  exact ⟨u - z, hsol, hlim⟩

end Neumann

/-- **Section 2.3** of [elman2014finite]. For a Neumann system with one constant
null mode, the effective condition number of ordinary CG is the largest eigenvalue
divided by the second-smallest. -/
theorem neumannCG_energy_error_le {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hA : A.PosSemidef)
    (hker : LinearMap.ker (Matrix.toEuclideanLin A) =
      ℝ ∙ WithLp.toLp 2 (fun _ : Fin (m + 2) => (1 : ℝ)))
    {b x₀ u : EuclideanSpace ℝ (Fin (m + 2))} (hu : Matrix.toEuclideanLin A u = b) (k : ℕ) :
    let B := Matrix.toEuclideanLin A
    let hp := Matrix.isPositive_toEuclideanLin_iff.mpr hA
    let hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2 := by simp
    let κ := hp.isSymmetric.eigenvalues hd 0 / hp.isSymmetric.eigenvalues hd (Fin.last m).castSucc
    energyNorm B (u - (CG.iterate B b x₀ k).x) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * energyNorm B (u - x₀) := by
  let hp := Matrix.isPositive_toEuclideanLin_iff.mpr hA
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2 := by simp
  have hk : Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin A)) = 1 := by
    rw [hker]
    apply finrank_span_singleton
    intro h
    have hz := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 2)) => v 0) h
    norm_num at hz
  obtain ⟨hl, hll, _, _, hs⟩ :=
    singularSymmetric_positive_spectral_extrema (Matrix.toEuclideanLin A) hp hd hk
  exact singularCG_energy_error_le (Matrix.toEuclideanLin A) hp hl hll hs hu k

end ElmanSilvesterWathen.Chapter02
