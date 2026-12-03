/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.AffineRecession

/-!
# Sharpness and affine VI solution rays

Sharpness is a positivity property of the reverse pairing at minimizers of
linear functionals supplied by homogeneous kernel directions. When the shift
is strictly positive on nonzero kernel directions, sharpness excludes
nonzero solution rays.
-/

open ConvexAnalysis Set

namespace AffineVI

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {K : Set V} {A : V →ₗ[ℝ] V} {q d : V}

/-- An affine VI pair is sharp if every feasible minimizer of the linear functional
represented by $Ad$, for a direction $d$ in the kernel, satisfies $\langle Ax,d\rangle\ge0$. -/
def IsSharp (K : Set V) (A : V →ₗ[ℝ] V) : Prop :=
  ∀ d ∈ kernel K A, ∀ x ∈ K, IsMinOn (fun y => inner ℝ (A d) y) K x → 0 ≤ inner ℝ (A x) d

/-- A pair with trivial kernel is sharp. -/
theorem IsRZero.isSharp (h : IsRZero K A) : IsSharp K A := by
  intro d hd x _ _
  have hd0 : d = 0 := mem_singleton_iff.mp (show d ∈ ({0} : Set V) from h ▸ hd)
  simp [hd0]

private theorem recession_and_inner_eq_zero_of_mem_kernel (hK : Convex ℝ K) (hcl : IsClosed K)
    (hne : K.Nonempty) (hd : d ∈ kernel K A) :
    d ∈ recessionCone K ∧ inner ℝ (A d) d = 0 := by
  change IsVariationalInequalitySolution A 0 0 (rayDirections K) d at hd
  rw [rayDirections_eq_recessionCone hK hcl hne] at hd
  obtain ⟨hdK, _, hdz⟩ := Complementarity.isSolution_iff.mp
    ((Complementarity.isVariationalInequalitySolution_iff
      (isCone_coe_pointedCone (recessionPointedCone K)) (zero_mem_recessionCone K)).mp hd)
  exact ⟨hdK, (real_inner_comm d (A d)).trans hdz⟩

variable [FiniteDimensional ℝ V]

/-- A positive semidefinite linear map is sharp if each kernel direction has at least one
feasible point with a nonnegative reverse pairing. -/
theorem isSharp_of_forall_inner_nonneg (hK : Convex ℝ K) (hcl : IsClosed K)
    (hA : ∀ z, 0 ≤ inner ℝ (A z) z)
    (h : ∀ d ∈ kernel K A, ∃ y ∈ K, 0 ≤ inner ℝ (A y) d) :
    IsSharp K A := by
  intro d hd x hx hmin
  obtain ⟨y, hy, hypos⟩ := h d hd
  have hquad := (recession_and_inner_eq_zero_of_mem_kernel hK hcl ⟨x, hx⟩ hd).2
  have hsym := (LinearMap.isCopositivePlusOn_of_forall_inner_nonneg (C := univ) hA).2 d
    (mem_univ d) hquad
  have hsum (z : V) : inner ℝ (A d) z + inner ℝ (A z) d = 0 := by
    have hz := congrArg (inner ℝ z) hsym
    simpa only [LinearMap.add_apply, inner_add_right, A.adjoint_inner_right, inner_zero_right,
      real_inner_comm (A d) z] using hz
  have hxy : inner ℝ (A d) x ≤ inner ℝ (A d) y := hmin hy
  linarith only [hsum x, hsum y, hxy, hypos]

/-- If zero is feasible and the symmetric part sends kernel directions into the dual of
the conical hull of the feasible set, the affine VI pair is sharp. -/
theorem isSharp_of_add_adjoint_mem_dual_hull (h₀ : 0 ∈ K)
    (h : ∀ d ∈ kernel K A,
      (A + A.adjoint) d ∈ PointedCone.dual (innerₗ V) (PointedCone.hull ℝ K : Set V)) :
    IsSharp K A := by
  intro d hd x hx hmin
  have hnonneg := PointedCone.mem_dual.mp (h d hd) (PointedCone.subset_hull hx)
  rw [innerₗ_apply_apply, LinearMap.add_apply, inner_add_right, A.adjoint_inner_right,
    real_inner_comm (A d) x] at hnonneg
  have hnonpos : inner ℝ (A d) x ≤ inner ℝ (A d) 0 := hmin h₀
  simp only [inner_zero_right] at hnonpos
  linarith only [hnonneg, hnonpos]

/-- If zero is feasible, copositivity on the conical hull of a closed convex feasible
set implies sharpness. -/
theorem isSharp_of_isCopositiveOn_hull (hK : Convex ℝ K) (hcl : IsClosed K) (h₀ : 0 ∈ K)
    (hA : A.IsCopositiveOn (PointedCone.hull ℝ K : Set V)) : IsSharp K A := by
  apply isSharp_of_add_adjoint_mem_dual_hull h₀
  intro d hd
  obtain ⟨hdrec, hdquad⟩ := recession_and_inner_eq_zero_of_mem_kernel hK hcl ⟨0, h₀⟩ hd
  have hdK : d ∈ K := by simpa only [zero_add] using add_mem_of_mem_recessionCone hdrec h₀
  exact hA.add_adjoint_mem_dual_of_inner_eq_zero (PointedCone.hull ℝ K)
    (PointedCone.subset_hull hdK) hdquad

omit [FiniteDimensional ℝ V] in
/-- A symmetric linear map on a convex cone gives a sharp pair. -/
theorem isSharp_of_isSymmetric (K : PointedCone ℝ V) (hA : A.IsSymmetric) :
    IsSharp (K : Set V) A := by
  intro d _ x hx hmin
  have hpos : inner ℝ (A d) x ≤ inner ℝ (A d) ((2 : ℝ) • x) :=
    hmin (K.smul_mem (show (0 : ℝ) ≤ 2 by norm_num) hx)
  simp only [real_inner_smul_right] at hpos
  rw [real_inner_comm d (A x), ← hA d x]
  linarith only [hpos]

omit [FiniteDimensional ℝ V] in
/-- An interior point of the dual cone pairs strictly positively with each nonzero
element of the original set. -/
theorem inner_pos_of_mem_interior_dual {C : Set V}
    (hq : q ∈ interior (PointedCone.dual (innerₗ V) C : Set V)) (hd : d ∈ C) (hn : d ≠ 0) :
    0 < inner ℝ q d := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  have hnorm := norm_pos_iff.mpr hn
  let t : ℝ := (ε / 2) / ‖d‖
  have ht : 0 < t := by dsimp only [t]; positivity
  have hqt : q - t • d ∈ Metric.ball q ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
    change (ε / 2) / ‖d‖ * ‖d‖ < ε
    rw [div_mul_cancel₀ _ hnorm.ne']
    linarith
  have hdual := PointedCone.mem_dual.mp (hball hqt) hd
  rw [innerₗ_apply_apply, inner_sub_right, real_inner_smul_right, real_inner_comm q d] at hdual
  exact (mul_pos ht (real_inner_self_pos.mpr hn)).trans_le (sub_nonneg.mp hdual)

/-- If the shift lies in the interior of the dual of the kernel, a sharp affine pair
has no nonzero solution-ray directions. -/
theorem IsSharp.eq_zero_of_mem_rayDirections_solutions (h : IsSharp K A)
    (hK : Convex ℝ K) (hcl : IsClosed K)
    (hq : q ∈ interior (PointedCone.dual (innerₗ V) (kernel K A) : Set V))
    (hd : d ∈ rayDirections {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x}) :
    d = 0 := by
  obtain ⟨x, hx, hdK, hortho, hmin⟩ := (mem_rayDirections_solutions_iff hK hcl).mp hd
  have hxK := (isVariationalInequalitySolution_zero_zero_iff.mp hx).1
  by_contra hn
  have hpos := inner_pos_of_mem_interior_dual hq hdK hn
  have hnonneg := h d hdK x hxK hmin
  rw [inner_add_left] at hortho
  linarith only [hpos, hnonneg, hortho]

end AffineVI
