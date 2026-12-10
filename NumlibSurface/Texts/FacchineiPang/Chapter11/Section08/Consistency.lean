/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Smoothing.Stationarity

/-!
# Smoothing models and Clarke stationarity
-/

open Filter Set
open scoped Topology

namespace FacchineiPang.Chapter11

variable {m n : ℕ}
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Definition 11.8.1** of [facchinei2003finite]. The original map is
locally Lipschitz and agrees with the zero-parameter member. Continuous
differentiability applies to the nonzero parameter members. -/
def definition_11_8_1 (G : E → E) (S : P → E → E) (P₀ : Set P) (D : Set E) : Prop :=
  LocallyLipschitzOn D G ∧ IsSmoothingOn S G P₀ D

/-- **Definition 11.8.2** of [facchinei2003finite], superlinear approximation.
The model error uses the original residual and the Jacobian of a nonzero slice. -/
def definition_11_8_2 (G : E → E) (S : P → E → E) (P₀ : Set P) (D : Set E) (a : E) : Prop :=
  definition_11_8_1 G S P₀ D ∧ HasSuperlinearSmoothingModelAt S G P₀ D a

/-- The quadratic approximation of **Definition 11.8.2** of [facchinei2003finite]. -/
def definition_11_8_2_quadratic (G : E → E) (S : P → E → E)
    (P₀ : Set P) (D : Set E) (a : E) : Prop :=
  definition_11_8_1 G S P₀ D ∧ HasQuadraticSmoothingModelAt S G P₀ D a

/-- **Definition 11.8.3** of [facchinei2003finite], Jacobian consistency.
Every limit of classical Jacobians of nonzero-parameter slices lies
in the Clarke generalized Jacobian, and a limit exists along a subsequence. -/
def definition_11_8_3 (G : E → E) (S : P → E → E) (P₀ : Set P) (D : Set E) (a : E) : Prop :=
  definition_11_8_1 G S P₀ D ∧
    HasSmoothingJacobianLimitsIn S P₀ D a (clarkeJacobianWithin G D a)

/-- Weak Jacobian consistency in **Definition 11.8.3** of [facchinei2003finite]
uses the componentwise Clarke generalized Jacobian. -/
def definition_11_8_3_weak (G : E → E) (S : P → E → E)
    (P₀ : Set P) (D : Set E) (a : E) : Prop :=
  definition_11_8_1 G S P₀ D ∧
    HasSmoothingJacobianLimitsIn S P₀ D a (componentwiseClarkeJacobianWithin G D a)

/-- **Proposition 11.8.4(a)** of [facchinei2003finite]. A weakly Jacobian
consistent smoothing with vanishing smooth merit derivatives yields a
componentwise Clarke Jacobian whose merit differential is zero. -/
theorem proposition_11_8_4_a {G : E → E} {S : P → E → E}
    {P₀ : Set P} {D : Set E} {a : E} (h : definition_11_8_3_weak G S P₀ D a)
    (hD : IsOpen D) (ha : a ∈ D)
    {p : ℕ → P} {x : ℕ → E} (hpx : ∀ k, p k ∈ P₀ ∧ p k ≠ 0 ∧ x k ∈ D)
    (hp : Tendsto p atTop (𝓝 0)) (hx : Tendsto x atTop (𝓝 a))
    (hmerit : Tendsto (fun k ↦ fderiv ℝ (squaredResidualMerit (S (p k))) (x k))
      atTop (𝓝 0)) :
    ∃ A ∈ componentwiseClarkeJacobianWithin G D a,
      squaredResidualMeritDifferential A (G a) = 0 :=
  h.1.2.exists_squaredResidualMeritDifferential_eq_zero hD ha h.2 hpx hp hx hmerit

/-- **Proposition 11.8.4(b)** of [facchinei2003finite]. With Jacobian
consistency, the limit is Clarke stationary for the squared-residual merit. -/
theorem proposition_11_8_4_b {G : E → E} {S : P → E → E}
    {P₀ : Set P} {D : Set E} {a : E} (h : definition_11_8_3 G S P₀ D a)
    (hD : IsOpen D) (ha : a ∈ D)
    {p : ℕ → P} {x : ℕ → E} (hpx : ∀ k, p k ∈ P₀ ∧ p k ≠ 0 ∧ x k ∈ D)
    (hp : Tendsto p atTop (𝓝 0)) (hx : Tendsto x atTop (𝓝 a))
    (hmerit : Tendsto (fun k ↦ fderiv ℝ (squaredResidualMerit (S (p k))) (x k))
      atTop (𝓝 0)) :
    0 ∈ clarkeJacobianWithin (squaredResidualMerit G) D a := by
  obtain ⟨A, hA, hz⟩ :=
    h.1.2.exists_squaredResidualMeritDifferential_eq_zero hD ha h.2 hpx hp hx hmerit
  have hG := (h.1.1.continuousOn a ha).continuousAt (hD.mem_nhds ha)
  rw [← hz]
  exact squaredResidualMeritDifferential_mem_clarkeJacobianWithin hG hA

end FacchineiPang.Chapter11
