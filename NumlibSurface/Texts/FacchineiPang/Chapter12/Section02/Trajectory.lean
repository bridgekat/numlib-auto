/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.Tikhonov
import Numlib.Analysis.Variational.Inequality.Regularization.Monotone
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section05.Coercivity

/-!
# Tikhonov regularization and nonlinear selection

For trajectory existence the feasible set is assumed nonempty. When a
trajectory is already supplied, feasibility of its elements entails this
condition. Continuity of the fields is required only on the feasible set.
-/

open Bornology Filter Set Topology
open FacchineiPang.Chapter03

namespace FacchineiPang.Chapter12

section Product

variable {N : ℕ} {d : Fin N → ℕ}

local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

/-- The Cartesian feasible set **(12.2.1)** of [facchinei2003finite]. -/
abbrev equation_12_2_1 (K : ∀ i, Set (Blocks i)) : Set Profile :=
  equation_3_5_1 K

/-- The set of positive-parameter solutions in the Tikhonov trajectory
**(12.2.2)** of [facchinei2003finite]. -/
def equation_12_2_2 (u : ℝ → Profile) : Set Profile :=
  u '' Ioi 0

/-- **Proposition 12.2.1** of [facchinei2003finite]. The Tikhonov trajectory
of a continuous P₀ field on a closed convex product is bounded on every
positive closed parameter interval and is continuous at all positive parameters. -/
theorem proposition_12_2_1 {K : ∀ i, Set (Blocks i)} {F : Profile → Profile}
    {u : ℝ → Profile} (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (equation_12_2_1 K)) (hP : ProductVI.IsPZeroOn F (equation_12_2_1 K))
    (hu : IsVariationalInequalityRegularizationTrajectory (equation_12_2_1 K) F id u) :
    (∀ l r : ℝ, 0 < l → l < r → IsBounded (u '' Icc l r)) ∧ ContinuousOn u (Ioi 0) := by
  have hne : (equation_12_2_1 K).Nonempty := ⟨u 1, hu.mem one_pos⟩
  refine ⟨fun l r hl _ => ?_, hP.continuousOn_tikhonovTrajectory hne hcl hc hF hu⟩
  exact (hP.isBounded_tikhonovTrajectory_image_Ici hl hne hcl hc hF hu).subset
    (image_mono Icc_subset_Ici_self)

/-- **Theorem 12.2.6** of [facchinei2003finite]. For a continuous P* field,
a Tikhonov trajectory is bounded as the positive parameter tends to zero
exactly when the original VI has a solution. -/
theorem theorem_12_2_6 {K : ∀ i, Set (Blocks i)} {F : Profile → Profile}
    {u : ℝ → Profile} {σ : ℝ} (hcl : ∀ i, IsClosed (K i)) (_hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (equation_12_2_1 K))
    (hP : ProductVI.IsPStarOnWith F (equation_12_2_1 K) σ)
    (hu : IsVariationalInequalityRegularizationTrajectory (equation_12_2_1 K) F id u) :
    limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤ ↔
      {a | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) a}.Nonempty :=
  hP.isBoundedAtZero_tikhonovTrajectory_iff hcl hF hu

/-- **Theorem 12.2.7** of [facchinei2003finite]. A continuous P₀ field
with a nonempty bounded solution set has a Tikhonov trajectory bounded
near parameter zero. -/
theorem theorem_12_2_7 {K : ∀ i, Set (Blocks i)} {F : Profile → Profile}
    {u : ℝ → Profile} (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (equation_12_2_1 K)) (hP : ProductVI.IsPZeroOn F (equation_12_2_1 K))
    (hu : IsVariationalInequalityRegularizationTrajectory (equation_12_2_1 K) F id u)
    (hne : {a | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) a}.Nonempty)
    (hb : IsBounded {a | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) a}) :
    limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤ :=
  hP.isBoundedAtZero_tikhonovTrajectory_of_isBounded hcl hc hF hu hne hb

end Product

section Monotone

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 12.2.5** of [facchinei2003finite]. For the trajectory of
a monotone VI with a strongly monotone regularizer, convergence at zero,
boundedness near zero, and solvability of the original VI are equivalent.
The limiting point solves the VI for the regularizer over the original
solution set. -/
theorem theorem_12_2_5 {K : Set E} {F G : E → E} {u : ℝ → E}
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K) (hG : ContinuousOn G K)
    (hm : IsMonotoneOperatorOn F K) (hs : IsStronglyMonotoneOn G K)
    (hu : IsVariationalInequalityRegularizationTrajectory K F G u) :
    let S := {a | IsVariationalInequalitySolution F 0 0 K a}
    let A := ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)
    let B := limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤
    (A ↔ B) ∧ (B ↔ S.Nonempty) ∧
      (∀ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z) ↔ IsVariationalInequalitySolution G 0 0 S z) :=
  hu.convergence_iff_of_monotone hcl hK hF hG hm hs

/-- **Theorem 12.2.3** of [facchinei2003finite]. For the Tikhonov
trajectory of a monotone VI, convergence, boundedness near zero, and
solvability of the original VI are equivalent. Its limit is the
least-norm solution. -/
theorem theorem_12_2_3 {K : Set E} {F : E → E} {u : ℝ → E}
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hm : IsMonotoneOperatorOn F K)
    (hu : IsVariationalInequalityRegularizationTrajectory K F id u) :
    let S := {a | IsVariationalInequalitySolution F 0 0 K a}
    let A := ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)
    let B := limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤
    (A ↔ B) ∧ (B ↔ S.Nonempty) ∧
      (∀ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z) ↔ IsBestApprox S 0 z) := by
  obtain ⟨hAB, hBS, hsel⟩ :=
    theorem_12_2_5 hcl hK hF continuousOn_id hm (isStronglyMonotoneOn_id K) hu
  have hconv := convex_setOf_isVariationalInequalitySolution_of_pseudoMonotone
    hK hF hm.isPseudoMonotoneOn
  exact ⟨hAB, hBS, fun z => (hsel z).trans
    (isVariationalInequalitySolution_id_iff_isLeastNorm hconv)⟩

end Monotone

end FacchineiPang.Chapter12
