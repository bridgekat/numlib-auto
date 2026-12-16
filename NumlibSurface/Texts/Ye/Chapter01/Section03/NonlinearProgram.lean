import Numlib.Optimization.Constrained

/-!
# Ye, §1.3.9: Nonlinear programming

The constraints use nonnegative inequality values, and the KKT theorem
uses linear independence of equality and active inequality derivatives.
-/

namespace Ye

open Set

/-- **§1.3.9** of [ye1997interior]. A nonlinear program minimizes an objective
subject to equality constraints and nonnegative inequality constraint values. -/
structure NonlinearProgram (E ι κ : Type*) where
  /-- Objective function. -/
  f : E → ℝ
  /-- Equality constraint functions. -/
  h : ι → E → ℝ
  /-- Equality right-hand side. -/
  b : ι → ℝ
  /-- Inequality constraint functions, required to be nonnegative. -/
  g : κ → E → ℝ

namespace NonlinearProgram

variable {E ι κ : Type*} (P : NonlinearProgram E ι κ)

/-- The feasible set of the nonlinear program. -/
def feasible : Set E := {x | (∀ i, P.h i x = P.b i) ∧ ∀ j, 0 ≤ P.g j x}

@[simp]
theorem mem_feasible {x : E} :
    x ∈ P.feasible ↔ (∀ i, P.h i x = P.b i) ∧ ∀ j, 0 ≤ P.g j x :=
  Iff.rfl

/-- The active inequality indices are the ones with zero constraint value. -/
def active (x : E) : Set κ := Constrained.activeSet (fun j z ↦ -P.g j z) x

@[simp]
theorem mem_active {x : E} {j : κ} : j ∈ P.active x ↔ P.g j x = 0 := by
  simp [active]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **§1.3.9** of [ye1997interior]. The regularity condition is linear independence
of the derivatives of all equalities and the active inequalities at a feasible point. -/
def IsRegular (x : E) : Prop :=
  x ∈ P.feasible ∧ LinearIndependent ℝ
    (Sum.elim (fun i ↦ fderiv ℝ (P.h i) x) (fun j : P.active x ↦ fderiv ℝ (P.g j) x))

variable [Fintype ι] [Fintype κ]

/-- **§1.3.9** of [ye1997interior]. The KKT conditions use unrestricted
equality multipliers and nonnegative multipliers for $g(x)\ge0$. -/
def IsKKT (x : E) (y : ι → ℝ) (s : κ → ℝ) : Prop :=
  x ∈ P.feasible ∧ 0 ≤ s ∧
    fderiv ℝ P.f x = (∑ i, y i • fderiv ℝ (P.h i) x) +
      ∑ j, s j • fderiv ℝ (P.g j) x ∧
    ∀ j, s j * P.g j x = 0

end NonlinearProgram

/-- **Theorem 1.21** of [ye1997interior]. A regular local minimizer of the
nonlinear program satisfies the KKT conditions. -/
theorem kkt_theorem_1_21 {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ] {P : NonlinearProgram E ι κ} {x : E}
    (hx : P.IsRegular x) (hmin : IsLocalMinOn P.f P.feasible x)
    (hf : DifferentiableAt ℝ P.f x) (hh : ∀ i, ContDiffAt ℝ 1 (P.h i) x)
    (hg : ∀ j, ContDiffAt ℝ 1 (P.g j) x) :
    ∃ y s, P.IsKKT x y s := by
  let h (i : ι) (z : E) := P.b i - P.h i z
  let g (j : κ) (z : E) := -P.g j z
  let h' (i : ι) (z : E) := -fderiv ℝ (P.h i) z
  let g' (j : κ) (z : E) := -fderiv ℝ (P.g j) z
  have hset : Constrained.feasible h g = P.feasible := by
    ext z
    simp only [Constrained.mem_feasible, NonlinearProgram.mem_feasible, h, g, sub_eq_zero,
      neg_nonpos]
    exact and_congr (forall_congr' fun _ ↦ eq_comm) Iff.rfl
  have hreg : Constrained.IsRegularPointIneq h h' g g' x := by
    have H := (P.mem_feasible.mp hx.1)
    refine ⟨fun i ↦ sub_eq_zero.mpr (H.1 i).symm, fun j ↦ neg_nonpos.mpr (H.2 j), ?_⟩
    change LinearIndependent ℝ (Sum.elim (fun i ↦ h' i x) (fun j : P.active x ↦ g' j x))
    have heq : Sum.elim (fun i ↦ h' i x) (fun j : P.active x ↦ g' j x) =
        -Sum.elim (fun i ↦ fderiv ℝ (P.h i) x) (fun j : P.active x ↦ fderiv ℝ (P.g j) x) := by
      funext i
      cases i <;> rfl
    rw [heq]
    exact hx.2.neg
  have hh' (i : ι) : HasStrictFDerivAt (h i) (h' i x) x :=
    ((hh i).hasStrictFDerivAt_fderiv (by norm_num)).const_sub _
  have hg' (j : κ) : HasStrictFDerivAt (g j) (g' j x) x :=
    ((hg j).hasStrictFDerivAt_fderiv (by norm_num)).neg
  obtain ⟨y, s, hs⟩ := Constrained.exists_kkt_of_isLocalMinOn
    hreg (hset ▸ hmin) hf.hasFDerivAt hh' hg'
  refine ⟨y, s, hx.1, hs.nonneg, ?_, fun j ↦ ?_⟩
  · have ht := hs.stationary
    simp only [h', g', smul_neg, Finset.sum_neg_distrib] at ht
    rw [← sub_eq_zero]
    convert ht using 1
    abel
  · simpa only [g, mul_neg, neg_eq_zero] using hs.complementary j

/-- **§1.3.9** of [ye1997interior]. For a convex objective, affine equalities and
concave nonnegative constraints, every KKT point is a global minimizer. -/
theorem isMinOn_of_isKKT_of_convex {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ] {P : NonlinearProgram E ι κ}
    {x : E} {y : ι → ℝ} {s : κ → ℝ} (hx : P.IsKKT x y s)
    (hf : ConvexOn ℝ univ P.f) (hfd : DifferentiableAt ℝ P.f x)
    (a : ι → E →ᵃ[ℝ] ℝ) (ha : ∀ i, P.h i = a i)
    (hg : ∀ j, ConcaveOn ℝ univ (P.g j)) (hgd : ∀ j, DifferentiableAt ℝ (P.g j) x) :
    IsMinOn P.f P.feasible x := by
  rcases hx with ⟨hx, hs, hstationary, hcomp⟩
  intro z hz
  have hxe := (P.mem_feasible.mp hx).1
  have hze := (P.mem_feasible.mp hz).1
  have hzg := (P.mem_feasible.mp hz).2
  have heq (i : ι) : fderiv ℝ (P.h i) x (z - x) = 0 := by
    rw [ha i, ((a i).hasFDerivAt_of_finiteDimensional x).fderiv]
    change (a i).linear (z - x) = 0
    rw [← vsub_eq_sub, (a i).linear_apply_vsub, vsub_eq_sub,
      ← congrFun (ha i) z, ← congrFun (ha i) x, hze i, hxe i, sub_self]
  have hineq (j : κ) : 0 ≤ s j * fderiv ℝ (P.g j) x (z - x) := by
    have htan := (hg j).neg.add_lineDeriv_le (mem_univ x) (mem_univ z)
      (fun d ↦ (hgd j).hasFDerivAt.neg.hasLineDerivAt d)
    simp only [Pi.neg_apply, neg_apply] at htan
    have hbound : P.g j z ≤ P.g j x + fderiv ℝ (P.g j) x (z - x) := by linarith
    have hw := mul_le_mul_of_nonneg_left hbound (hs j)
    rw [mul_add, hcomp j, zero_add] at hw
    exact (mul_nonneg (hs j) (hzg j)).trans hw
  have hsum : 0 ≤ ∑ j, s j * fderiv ℝ (P.g j) x (z - x) :=
    Finset.sum_nonneg fun j _ ↦ hineq j
  have hstat := congrArg (fun D : E →L[ℝ] ℝ ↦ D (z - x)) hstationary
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, heq, mul_zero,
    Finset.sum_const_zero, zero_add] at hstat
  have hder : 0 ≤ fderiv ℝ P.f x (z - x) := by
    rw [hstat]
    exact hsum
  have ht := hf.add_lineDeriv_le (mem_univ x) (mem_univ z) hfd.hasFDerivAt.hasLineDerivAt
  exact le_trans (le_add_of_nonneg_right hder) ht

end Ye
