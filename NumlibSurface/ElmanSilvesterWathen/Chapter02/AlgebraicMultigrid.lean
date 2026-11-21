/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section05

/-!
# Algebraic multigrid with verified coarsening

Section 2.5.3 of [elman2014finite] describes smoother-dependent spectral
coarse spaces and recursive Galerkin problems. The spectral cutoff
specifies the smooth-error space. Promoting uncovered fine indices makes
direct interpolation admissible. Strict dimension reduction supplies
a stopping rule even when no further coverage-preserving coarsening is
available.
-/

namespace ElmanSilvesterWathen.Chapter02

open Matrix

noncomputable section

/-- The span of the error eigenmodes retained by a chosen smoother at
a prescribed threshold. The eigenvalues are those of the error operator. -/
def amgAlgebraicallySmoothError {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Module.End ℝ E) (ρ : ℝ) : Submodule ℝ E :=
  Submodule.span ℝ {v | ∃ t : ℝ, ρ ≤ |t| ∧ T v = t • v}

/-- An error eigenmode belongs to the smooth space whenever its retained
amplitude meets the prescribed threshold. -/
theorem amgAlgebraicallySmoothError_mem_of_eigenmode {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Module.End ℝ E) {ρ t : ℝ} {v : E} (hρ : ρ ≤ |t|) (hv : T v = t • v) :
    v ∈ amgAlgebraicallySmoothError T ρ :=
  Submodule.subset_span ⟨t, hρ, hv⟩

/-- Increasing the retained-amplitude threshold can only shrink the space. -/
theorem amgAlgebraicallySmoothError_antitone {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Module.End ℝ E) : Antitone (amgAlgebraicallySmoothError T) := by
  intro a b hab
  apply Submodule.span_mono
  rintro v ⟨t, ht, hv⟩
  exact ⟨t, hab.trans ht, hv⟩

open scoped InnerProductSpace

/-- For a symmetric smoother error map, every vector in the smooth-error
subspace retains at least the prescribed fraction of its norm. -/
theorem amgAlgebraicallySmoothError_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : Module.End ℝ E) (hT : T.IsSymmetric) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {v : E} (hv : v ∈ amgAlgebraicallySmoothError T ρ) : ρ * ‖v‖ ≤ ‖T v‖ := by
  let n := Module.finrank ℝ E
  let b := hT.eigenvectorBasis (n := n) rfl
  let lam := hT.eigenvalues (n := n) rfl
  have hmode (i : Fin n) (x : E) : ⟪b i, T x⟫_ℝ = lam i * ⟪b i, x⟫_ℝ := by
    rw [← hT]
    have he : T (b i) = lam i • b i := hT.apply_eigenvectorBasis rfl i
    rw [he, real_inner_smul_left]
  have hzero (i : Fin n) (hi : |lam i| < ρ) : ⟪b i, v⟫_ℝ = 0 := by
    let F : E →ₗ[ℝ] ℝ := (innerSL ℝ (b i)).toLinearMap
    have hs : amgAlgebraicallySmoothError T ρ ≤ LinearMap.ker F := by
      apply Submodule.span_le.2
      rintro x ⟨t, ht, hx⟩
      change x ∈ LinearMap.ker F
      rw [LinearMap.mem_ker]
      change ⟪b i, x⟫_ℝ = 0
      have htne : t ≠ lam i := fun he => (not_le_of_gt hi) (he ▸ ht)
      have he := hmode i x
      rw [hx, real_inner_smul_right] at he
      have hz : (t - lam i) * ⟪b i, x⟫_ℝ = 0 := by linarith only [he]
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr htne)
    exact LinearMap.mem_ker.1 (hs hv)
  have hnorm (x : E) : ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm x (b i), pow_two]
  apply (sq_le_sq₀ (mul_nonneg hρ (norm_nonneg _)) (norm_nonneg _)).1
  rw [mul_pow, hnorm v, hnorm (T v), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : ρ ≤ |lam i|
  · rw [hmode, mul_pow]
    have hsq : ρ ^ 2 ≤ lam i ^ 2 := (pow_le_pow_left₀ hρ hi 2).trans_eq (sq_abs _)
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  · rw [hzero i (lt_of_not_ge hi), zero_pow (by decide), mul_zero]
    exact sq_nonneg _

section Coarsening

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Promote each fine index with no strong neighbor in the original
coarse set. A covered fine row retains at least one original dependency. -/
def amgPromoteUncovered (strong : ι → Finset ι) (C : Finset ι) : Finset ι :=
  C ∪ Finset.univ.filter (fun i => C ∩ strong i = ∅)

/-- The repaired AMG splitting contains the original coarse vertices and
covers every vertex that remains fine. -/
theorem amgCoarsening_repairCoverage (strong : ι → Finset ι) (C : Finset ι) :
    let D := amgPromoteUncovered strong C
    C ⊆ D ∧ ∀ i ∉ D, (D ∩ strong i).Nonempty := by
  intro D
  have hC : C ⊆ D := Finset.subset_union_left
  refine ⟨hC, fun i hi => ?_⟩
  have hn : C ∩ strong i ≠ ∅ := fun h =>
    hi (Finset.mem_union_right C (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
  have hne := Finset.nonempty_iff_ne_empty.mpr hn
  refine hne.mono ?_
  intro j hj
  exact Finset.mem_inter.mpr ⟨hC (Finset.mem_inter.mp hj).1, (Finset.mem_inter.mp hj).2⟩

/-- The repaired diagonal and denominator preconditions hold for every
positive definite matrix. Matrix strength already selects negative entries. -/
theorem amgPromoteUncovered_admissible (A : Matrix ι ι ℝ)
    (hA : A.PosDef) (θ : ℝ) (C : Finset ι) :
    amgDirectInterpolationAdmissible A (amgStrongConnections A θ)
      (amgPromoteUncovered (amgStrongConnections A θ) C) := by
  let D := amgPromoteUncovered (amgStrongConnections A θ) C
  intro i hi
  refine ⟨(hA.diag_pos (i := i)).ne', ?_⟩
  have hcov := (amgCoarsening_repairCoverage (amgStrongConnections A θ) C).2 i hi
  change (∑ j ∈ D ∩ amgStrongConnections A θ i, A i j) ≠ 0
  exact (Finset.sum_neg (fun j hj =>
    ((amgStrongConnections_mem A θ i j).mp (Finset.mem_inter.mp hj).2).2.1) hcov).ne

end Coarsening

universe u

/-- A hierarchy whose transfers produce the exact Galerkin matrices and
whose nonterminal levels reduce the number of degrees of freedom. -/
inductive AMGGalerkinHierarchy : (ι : Type u) → [Fintype ι] →
    Matrix ι ι ℝ → Type (u + 1) where
  | terminal {ι : Type u} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
      AMGGalerkinHierarchy ι A
  | level {ι κ : Type u} [Fintype ι] [Fintype κ]
      {A : Matrix ι ι ℝ} (hA : A.PosDef) (P : Matrix ι κ ℝ)
      (hcard : Fintype.card κ < Fintype.card ι)
      (next : AMGGalerkinHierarchy κ (poissonCoarseMatrix A P)) :
      AMGGalerkinHierarchy ι A

/-- Count the nonterminal levels of a Galerkin hierarchy. -/
def AMGGalerkinHierarchy.depth {ι : Type u} [Fintype ι] {A : Matrix ι ι ℝ}
    (H : AMGGalerkinHierarchy ι A) : ℕ := by
  induction H with
  | terminal _ => exact 0
  | level _ _ _ _ depth => exact depth + 1

/-- Strict dimension reduction bounds the number of transfers. -/
theorem AMGGalerkinHierarchy.depth_le_card {ι : Type u} [Fintype ι]
    {A : Matrix ι ι ℝ} (H : AMGGalerkinHierarchy ι A) : H.depth ≤ Fintype.card ι := by
  induction H with
  | terminal hA => exact Nat.zero_le _
  | level hA P hcard next ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hcard)

private def amgRepairedCoarse {ι : Type u} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) (θ : ℝ) : Finset ι :=
  let strong := amgStrongConnections A θ
  amgPromoteUncovered strong (amgCoarsening strong).coarse

private noncomputable def amgHierarchyAux (minSize : ℕ) (θ : ℝ) (fuel : ℕ)
    {ι : Type u} [Fintype ι] [LinearOrder ι] (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    AMGGalerkinHierarchy ι A :=
  match fuel with
  | 0 => .terminal hA
  | k + 1 =>
      let C := amgRepairedCoarse A θ
      if hc : minSize < Fintype.card ι ∧ C.card < Fintype.card ι then
        let strong := amgStrongConnections A θ
        let P := amgDirectInterpolation A strong C
        let Ac := poissonCoarseMatrix A P
        let hAc : Ac.PosDef := amgDirectInterpolation_coarse_posDef A strong C hA
        .level hA P (by simpa using hc.2) (amgHierarchyAux minSize θ k Ac hAc)
      else .terminal hA

/-- Build the hierarchy by repeating coverage repair, direct interpolation,
and exact Galerkin assembly. Stop at the requested coarse size or when
the repaired coarse set no longer reduces the dimension. -/
noncomputable def amgRecursiveHierarchy {ι : Type u} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (θ : ℝ) (minSize : ℕ) : AMGGalerkinHierarchy ι A :=
  amgHierarchyAux minSize θ (Fintype.card ι) A hA

end
end ElmanSilvesterWathen.Chapter02
