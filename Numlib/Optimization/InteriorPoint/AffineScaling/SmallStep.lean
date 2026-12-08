/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.InteriorPoint.AffineScaling

/-!
# The Dikin ellipsoid and the small affine-scaling step

The ellipsoid of relative displacements at a positive point remains inside the
nonnegative orthant for radii at most one. The ball-constrained linear objective
over the feasible displacements is minimized by the small affine-scaling step.

## Main definitions

* `InteriorPoint.dikinEllipsoid` is the Euclidean ball in scaled coordinates.
* `InteriorPoint.affineScalingSmallStep` is the small affine-scaling update.

## Main results

* `InteriorPoint.dikinEllipsoid_subset_positiveOrthant` establishes positivity.
* `InteriorPoint.dikinEllipsoid_exists_zero_coordinate` gives boundary contact at radius one.
* `InteriorPoint.affineScalingSmallStep_minimizes` proves the constrained minimization formula.
-/

open Matrix Set

namespace InteriorPoint

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Dikin ellipsoid of radius $\alpha$ centered at $x$ consists of points
whose displacement, after dividing coordinates by $x_i$, is at most $\alpha$. -/
def dikinEllipsoid (x : n → ℝ) (α : ℝ) : Set (n → ℝ) :=
  {u | ‖WithLp.toLp 2 (fun i => (u i - x i) / x i)‖ ≤ α}

/-- Membership in the Dikin ellipsoid is the Euclidean bound on relative displacements. -/
@[simp]
theorem mem_dikinEllipsoid {x u : n → ℝ} {α : ℝ} :
    u ∈ dikinEllipsoid x α ↔ ‖WithLp.toLp 2 (fun i => (u i - x i) / x i)‖ ≤ α :=
  Iff.rfl

/-- A point in the Dikin ellipsoid has each relative coordinate displacement
bounded in absolute value by the radius. -/
theorem abs_relDisplacement_le_of_mem_dikinEllipsoid {x u : n → ℝ} {α : ℝ}
    (hu : u ∈ dikinEllipsoid x α) (i : n) : |(u i - x i) / x i| ≤ α := by
  have h := PiLp.norm_apply_le (WithLp.toLp 2 (fun j => (u j - x j) / x j)) i
  rw [Real.norm_eq_abs] at h
  exact h.trans (mem_dikinEllipsoid.mp hu)

/-- The Dikin ellipsoid of radius at most one lies in the closed nonnegative orthant
and lies in its interior when the radius is strictly below one. -/
theorem dikinEllipsoid_subset_positiveOrthant {x : n → ℝ} {α : ℝ}
    (hx : ∀ i, 0 < x i) (hα : α ≤ 1) :
    dikinEllipsoid x α ⊆ {u | 0 ≤ u} ∧
      (α < 1 → dikinEllipsoid x α ⊆ {u | ∀ i, 0 < u i}) := by
  have hcoord (u : n → ℝ) (hu : u ∈ dikinEllipsoid x α) (i : n) :
      (1 - α) * x i ≤ u i := by
    have habs := abs_relDisplacement_le_of_mem_dikinEllipsoid hu i
    have h := (le_div_iff₀ (hx i)).mp (abs_le.mp habs).1
    linarith
  refine ⟨fun u hu i => ?_, fun hlt u hu i => ?_⟩
  · exact (mul_nonneg (sub_nonneg.mpr hα) (hx i).le).trans (hcoord u hu i)
  · exact (mul_pos (sub_pos.mpr hlt) (hx i)).trans_le (hcoord u hu i)

/-- At radius one, the Dikin ellipsoid meets the boundary at a point with any one
prescribed coordinate equal to zero. -/
theorem dikinEllipsoid_exists_zero_coordinate {x : n → ℝ}
    (hx : ∀ i, 0 < x i) (i : n) :
    ∃ u ∈ dikinEllipsoid x 1, u i = 0 := by
  classical
  let u := Function.update x i 0
  have hi : u i = 0 := Function.update_self i 0 x
  refine ⟨u, ?_, hi⟩
  change ‖WithLp.toLp 2 (fun j => (u j - x j) / x j)‖ ≤ 1
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).1
  rw [PiLp.norm_sq_eq_of_L2, one_pow]
  simp only [Real.norm_eq_abs, sq_abs]
  have hsum : ∑ j, ((u j - x j) / x j) ^ 2 = ((u i - x i) / x i) ^ 2 :=
    Fintype.sum_eq_single i fun j hj => by
      simp only [u, Function.update_of_ne hj, sub_self, zero_div,
        zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [hsum, hi, zero_sub, neg_div, div_self (hx i).ne']
  norm_num

variable [DecidableEq m] [DecidableEq n]

/-- The ball-constrained primal affine-scaling update moves by
$-\alpha Xp/\|p\|_2$, where $p$ is the scaled least-squares residual. -/
noncomputable def affineScalingSmallStep (A : Matrix m n ℝ) (c : n → ℝ) (α : ℝ)
    (x : n → ℝ) : n → ℝ :=
  x - (α / ‖WithLp.toLp 2 (affineScalingResidual A c x)‖) • affineScalingDirection A c x

/-- The small affine-scaling step minimizes the linear objective over the intersection
of the Dikin ellipsoid with the affine space of feasible displacements. Its objective
decrease is $\alpha\|p\|_2$. -/
theorem affineScalingSmallStep_minimizes (A : Matrix m n ℝ) (c x : n → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (hx : ∀ i, 0 < x i) :
    let S := dikinEllipsoid x α ∩ {u | A *ᵥ (u - x) = 0}
    let u := affineScalingSmallStep A c α x
    u ∈ S ∧ IsMinOn (fun v => c ⬝ᵥ (v - x)) S u ∧
      c ⬝ᵥ (u - x) = -α * ‖WithLp.toLp 2 (affineScalingResidual A c x)‖ := by
  let S := dikinEllipsoid x α ∩ {u | A *ᵥ (u - x) = 0}
  let u := affineScalingSmallStep A c α x
  let p := affineScalingResidual A c x
  let d := affineScalingDirection A c x
  let q := ‖WithLp.toLp 2 p‖
  let y := affineScalingDual A c x
  let s := c - Aᵀ *ᵥ y
  let t := α / q
  have hu : u - x = (-t) • d := by
    change x - t • d - x = _
    rw [neg_smul]
    abel
  have hsc : (fun i => (u i - x i) / x i) = (-t) • p := by
    ext i
    have hi := congrFun hu i
    change u i - x i = (-t) * d i at hi
    rw [hi]
    change (-t) * (diagonal x *ᵥ p) i / x i = (-t) * p i
    rw [mulVec_diagonal]
    field_simp [(hx i).ne']
  have hnormu : ‖WithLp.toLp 2 (fun i => (u i - x i) / x i)‖ ≤ α := by
    rw [hsc, WithLp.toLp_smul, norm_smul, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hα (norm_nonneg _))]
    change α / q * q ≤ α
    by_cases hq : q = 0
    · simp [hq, hα]
    · rw [div_mul_cancel₀ _ hq]
  have hd : A *ᵥ d = 0 := affineScalingDirection_mulVec_eq_zero A c x
  have hS : u ∈ S := ⟨hnormu, by
    change A *ᵥ (u - x) = 0
    rw [hu, mulVec_smul, hd, smul_zero]⟩
  have hvalue : c ⬝ᵥ (u - x) = -α * q := by
    rw [hu, dotProduct_smul, smul_eq_mul, dotProduct_affineScalingDirection]
    change -(α / q) * q ^ 2 = -α * q
    by_cases hq : q = 0
    · simp [hq]
    · field_simp [hq]
  refine ⟨hS, ?_, hvalue⟩
  intro v hv
  change c ⬝ᵥ (u - x) ≤ c ⬝ᵥ (v - x)
  rw [hvalue]
  let w : n → ℝ := fun i => (v i - x i) / x i
  have hvA : A *ᵥ (v - x) = 0 := hv.2
  have hdiag : diagonal x *ᵥ w = v - x := by
    ext i
    simp only [mulVec_diagonal, Pi.sub_apply, w]
    field_simp [(hx i).ne']
  have hcost : c ⬝ᵥ (v - x) = p ⬝ᵥ w := by
    calc
      c ⬝ᵥ (v - x) = s ⬝ᵥ (v - x) := by
        dsimp [s]
        rw [sub_dotProduct, dotProduct_comm (Aᵀ *ᵥ y), dotProduct_transpose_mulVec,
          hvA, dotProduct_zero, sub_zero]
      _ = p ⬝ᵥ w := by
        rw [← hdiag]
        change s ⬝ᵥ (diagonal x *ᵥ w) = (diagonal x *ᵥ s) ⬝ᵥ w
        simp only [dotProduct, mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ => by ring
  have hvNorm : ‖WithLp.toLp 2 w‖ ≤ α := hv.1
  have hCS : -(q * ‖WithLp.toLp 2 w‖) ≤ p ⬝ᵥ w := by
    have hinner := (abs_le.mp (abs_real_inner_le_norm (WithLp.toLp 2 w) (WithLp.toLp 2 p))).1
    simpa only [EuclideanSpace.inner_toLp_toLp, star_trivial, mul_comm] using hinner
  calc
    -α * q = -(q * α) := by ring
    _ ≤ -(q * ‖WithLp.toLp 2 w‖) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hvNorm (norm_nonneg _))
    _ ≤ c ⬝ᵥ (v - x) := hcost ▸ hCS

end InteriorPoint
