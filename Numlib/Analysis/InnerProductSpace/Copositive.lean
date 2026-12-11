/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Numlib.Analysis.Convex.Duality.Polar

/-!
# Copositive linear maps

A linear map is copositive on a set when its quadratic form is nonnegative there.
On a convex cone, a zero of the form yields a dual-cone inequality for the
symmetric part of the map. Copositive-star and copositive-plus conditions give
further information at such points.
-/

namespace LinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {A : V →ₗ[ℝ] V} {C : Set V}

/-- A linear map is copositive on a set if its quadratic form is nonnegative there. -/
def IsCopositiveOn (A : V →ₗ[ℝ] V) (C : Set V) : Prop :=
  ∀ x ∈ C, 0 ≤ inner ℝ (A x) x

/-- Strict copositivity requires a positive quadratic form at every nonzero point of the set. -/
def IsStrictlyCopositiveOn (A : V →ₗ[ℝ] V) (C : Set V) : Prop :=
  ∀ x ∈ C, x ≠ 0 → 0 < inner ℝ (A x) x

/-- Strict copositivity implies copositivity. -/
theorem IsStrictlyCopositiveOn.isCopositiveOn (hA : A.IsStrictlyCopositiveOn C) :
    A.IsCopositiveOn C := by
  intro x hx
  by_cases h : x = 0
  · simp [h]
  · exact (hA x hx h).le

/-- Copositivity is antitone in the set: if the quadratic form $\langle A x, x\rangle$ is
nonnegative on $D$ and $C \subseteq D$, then it is nonnegative on $C$. -/
theorem IsCopositiveOn.mono {D : Set V} (hA : A.IsCopositiveOn D) (hCD : C ⊆ D) :
    A.IsCopositiveOn C :=
  fun x hx => hA x (hCD hx)

/-- Strict copositivity is antitone in the set: if $A$ is strictly copositive on $D$ and
$C \subseteq D$, then it is strictly copositive on $C$. On a linear subspace $W$, strict
copositivity says that the form $\langle A z, z\rangle$ is positive definite on $W$; Newton-MR
([liu2023newton]) uses it on the Krylov subspaces. -/
theorem IsStrictlyCopositiveOn.mono {D : Set V} (hA : A.IsStrictlyCopositiveOn D) (hCD : C ⊆ D) :
    A.IsStrictlyCopositiveOn C :=
  fun x hx => hA x (hCD hx)

variable [FiniteDimensional ℝ V]

/-- Copositive star means copositivity together with dual-cone membership of the
negative adjoint at every homogeneous complementarity solution. -/
def IsCopositiveStarOn (A : V →ₗ[ℝ] V) (C : Set V) : Prop :=
  A.IsCopositiveOn C ∧
    ∀ x ∈ C, A x ∈ PointedCone.dual (innerₗ V) C → inner ℝ (A x) x = 0 →
      -A.adjoint x ∈ PointedCone.dual (innerₗ V) C

/-- Copositive plus means copositivity together with vanishing of the symmetric
part at every zero of the quadratic form. -/
def IsCopositivePlusOn (A : V →ₗ[ℝ] V) (C : Set V) : Prop :=
  A.IsCopositiveOn C ∧ ∀ x ∈ C, inner ℝ (A x) x = 0 → (A + A.adjoint) x = 0

/-- Copositive plus implies copositive star. -/
theorem IsCopositivePlusOn.isCopositiveStarOn (hA : A.IsCopositivePlusOn C) :
    A.IsCopositiveStarOn C := by
  refine ⟨hA.1, fun x hx hd hz => ?_⟩
  rw [← eq_neg_of_add_eq_zero_left (hA.2 x hx hz)]
  exact hd

/-- Strict copositivity implies copositive plus. -/
theorem IsStrictlyCopositiveOn.isCopositivePlusOn (hA : A.IsStrictlyCopositiveOn C) :
    A.IsCopositivePlusOn C := by
  refine ⟨hA.isCopositiveOn, fun x hx hz => ?_⟩
  have : x = 0 := by
    by_contra h
    exact (hA x hx h).ne' hz
  rw [this, map_zero]

/-- At a zero of a copositive quadratic form on a convex cone, the symmetric part
of its linear map takes a value in the dual cone. -/
theorem IsCopositiveOn.add_adjoint_mem_dual_of_inner_eq_zero (K : PointedCone ℝ V)
    (hA : A.IsCopositiveOn (K : Set V)) {x : V} (hx : x ∈ K) (hz : inner ℝ (A x) x = 0) :
    (A + A.adjoint) x ∈ PointedCone.dual (innerₗ V) (K : Set V) := by
  rw [PointedCone.mem_dual]
  intro y hy
  let b := inner ℝ ((A + A.adjoint) x) y
  let c := inner ℝ (A y) y
  have hc : 0 ≤ c := hA y hy
  have hpoly (t : ℝ) (ht : 0 ≤ t) : 0 ≤ t * (b + t * c) := by
    have h := hA _ (K.add_mem hx (K.smul_mem ht hy))
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hz, zero_add] at h
    dsimp only [b, c]
    rw [LinearMap.add_apply, inner_add_left, A.adjoint_inner_left]
    rw [real_inner_smul_left, real_inner_comm x (A y)] at h
    convert h using 1
    ring
  rw [innerₗ_apply_apply, real_inner_comm ((A + A.adjoint) x) y]
  change 0 ≤ b
  by_contra! hb
  let t := -b / (c + 1)
  have hden : 0 < c + 1 := by linarith
  have ht : 0 < t := div_pos (neg_pos.mpr hb) hden
  have heq : t * (c + 1) = -b := div_mul_cancel₀ _ hden.ne'
  have hnonneg : 0 ≤ b + t * c := nonneg_of_mul_nonneg_right (hpoly t ht.le) ht
  linarith

/-- A linear map with nonnegative quadratic form everywhere is copositive plus on every set. -/
theorem isCopositivePlusOn_of_forall_inner_nonneg (hA : ∀ x, 0 ≤ inner ℝ (A x) x) :
    A.IsCopositivePlusOn C := by
  refine ⟨fun x _ => hA x, fun x _ hx => ?_⟩
  let K : PointedCone ℝ V := ⊤
  let v := (A + A.adjoint) x
  have h := IsCopositiveOn.add_adjoint_mem_dual_of_inner_eq_zero K
    (fun y _ => hA y) (show x ∈ K from Submodule.mem_top) hx
  have hn := PointedCone.mem_dual.mp h (show -v ∈ K from Submodule.mem_top)
  change 0 ≤ inner ℝ (-v) v at hn
  rw [inner_neg_left, neg_nonneg, real_inner_self_eq_norm_sq] at hn
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg v, sq_nonneg ‖v‖])

end LinearMap
