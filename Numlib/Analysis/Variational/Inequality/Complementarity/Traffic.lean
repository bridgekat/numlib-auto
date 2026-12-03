/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Complementarity

/-!
# Traffic complementarity by path flows

Each path serves one origin–destination pair. The incidence matrix aggregates path flows
and its transpose assigns a cost to each path from the corresponding pair's travel cost.
Wardrop's conditions are equivalent to the path complementarity problem when each pair
with positive flow has positive total system cost.

## Main definitions

* `Traffic.incidence` is the origin–destination by path matrix.
* `Traffic.aggregateFlow` is the total flow for each origin–destination pair.
* `Traffic.pathCostPullback` assigns an origin–destination cost to each path.
* `Traffic.residual` is the path and demand field of the complementarity problem.
* `Traffic.IsUserEquilibrium` specifies the Wardrop conditions.
* `Traffic.PositiveSystemCost` ensures that zero total cost forces zero flow in a path class.

## Main results

* `Traffic.isUserEquilibrium_iff_isNonlinearSolution` gives the equivalence with the path NCP.
-/

open Complementarity Matrix Set

namespace Traffic

variable {P W : Type*}

local notation "Vec" => EuclideanSpace ℝ

/-- Assemble a path-flow vector and an origin–destination cost vector in a single
Euclidean space indexed by the disjoint union. -/
def pack (h : Vec P) (u : Vec W) : Vec (P ⊕ W) :=
  WithLp.toLp 2 (Sum.elim (WithLp.ofLp h) (WithLp.ofLp u))

/-- The path-flow block of the traffic variables. -/
def flowBlock (x : Vec (P ⊕ W)) : Vec P :=
  WithLp.toLp 2 fun p => x (Sum.inl p)

/-- The origin–destination cost block of the traffic variables. -/
def costBlock (x : Vec (P ⊕ W)) : Vec W :=
  WithLp.toLp 2 fun w => x (Sum.inr w)

/-- The flow block of a packed traffic vector is its original flow. -/
@[simp] theorem flowBlock_pack (h : Vec P) (u : Vec W) : flowBlock (pack h u) = h := rfl

/-- The cost block of a packed traffic vector is its original pair cost. -/
@[simp] theorem costBlock_pack (h : Vec P) (u : Vec W) : costBlock (pack h u) = u := rfl

variable [Fintype P] [DecidableEq W]

/-- The origin–destination by path incidence matrix has entry one when the path serves
the given origin–destination pair, and zero otherwise. -/
def incidence (od : P → W) : Matrix W P ℝ :=
  Matrix.of fun w p => if od p = w then 1 else 0

/-- Aggregate flow of each origin–destination pair is the sum of flows on its paths. -/
noncomputable def aggregateFlow (od : P → W) (h : Vec P) : Vec W :=
  WithLp.toLp 2 fun w => ∑ p with od p = w, h p

/-- Assign each path the cost of its origin–destination pair. -/
def pathCostPullback (od : P → W) (u : Vec W) : Vec P :=
  WithLp.toLp 2 fun p => u (od p)

/-- The incidence matrix acts by summing flows in each path class. -/
theorem incidence_toEuclideanLin_apply [DecidableEq P] (od : P → W) (h : Vec P) :
    (incidence od).toEuclideanLin h = aggregateFlow od h := by
  ext w
  simp only [Matrix.toEuclideanLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, incidence,
    Matrix.of_apply, aggregateFlow, ite_mul, one_mul, zero_mul, Finset.sum_filter]

omit [Fintype P] in
/-- The transpose of the incidence matrix pulls back the cost of each origin–destination
pair to each of its paths. -/
theorem incidence_transpose_toEuclideanLin_apply [Fintype W] (od : P → W) (u : Vec W) :
    (incidence od)ᵀ.toEuclideanLin u = pathCostPullback od u := by
  ext p
  simp only [Matrix.toEuclideanLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, incidence, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    pathCostPullback]
  rw [Finset.sum_eq_single (od p)]
  · rw [ite_eq_left rfl]
  · intro w _ hw
    rw [ite_eq_right (Ne.symm hw)]
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

/-- If a path has nonnegative flow and belongs to a given pair, its flow is at most
the total flow for that pair, provided all path flows are nonnegative. -/
theorem le_aggregateFlow {od : P → W} {h : Vec P}
    (hh : h ∈ nonnegOrthant P) (p : P) : h p ≤ aggregateFlow od h (od p) := by
  classical
  change h p ≤ ∑ j with od j = od p, h j
  exact Finset.single_le_sum (fun j _ => mem_nonnegOrthant_iff.mp hh j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

/-- Given path cost $C$, demand $d$, flow $h$ and pair cost $u$, the traffic field has
path block $C(h)-\Omega^\mathsf{T}u$ and pair block $\Omega h-d(u)$. -/
noncomputable def residual (od : P → W) (C : Vec P → Vec P) (d : Vec W → Vec W)
    (x : Vec (P ⊕ W)) : Vec (P ⊕ W) :=
  pack ((C (flowBlock x)) - pathCostPullback od (costBlock x))
    (aggregateFlow od (flowBlock x) - d (costBlock x))

/-- The path component of the residual is the excess of its cost over the pair cost. -/
@[simp] theorem residual_apply_inl (od : P → W) (C : Vec P → Vec P) (d : Vec W → Vec W)
    (x : Vec (P ⊕ W)) (p : P) :
    residual od C d x (Sum.inl p) = C (flowBlock x) p - costBlock x (od p) := rfl

/-- The pair component of the residual is the excess of flow over demand. -/
@[simp] theorem residual_apply_inr (od : P → W) (C : Vec P → Vec P) (d : Vec W → Vec W)
    (x : Vec (P ⊕ W)) (w : W) :
    residual od C d x (Sum.inr w) = aggregateFlow od (flowBlock x) w - d (costBlock x) w := rfl

variable [Fintype W]

/-- A **traffic user equilibrium** satisfies the Wardrop path complementarity condition,
nonnegative origin–destination costs, and exact demand balance $\Omega h=d(u)$. -/
noncomputable def IsUserEquilibrium (od : P → W) (C : Vec P → Vec P) (d : Vec W → Vec W)
    (h : Vec P) (u : Vec W) : Prop :=
  IsNonlinearSolution (fun x => C x - pathCostPullback od u) h ∧
    u ∈ nonnegOrthant W ∧ aggregateFlow od h = d u

/-- The **positive system-cost condition** requires zero flow in a path class whenever
its total travel cost is zero at a nonnegative flow. -/
def PositiveSystemCost (od : P → W) (C : Vec P → Vec P) : Prop :=
  ∀ h ∈ nonnegOrthant P, ∀ w, (∑ p with od p = w, h p * C h p) = 0 →
    ∀ p, od p = w → h p = 0

/-- The traffic nonlinear complementarity problem consists of the path slack condition and
the complementary origin–destination demand slack condition. -/
theorem isNonlinearSolution_residual_iff {od : P → W} {C : Vec P → Vec P}
    {d : Vec W → Vec W} {h : Vec P} {u : Vec W} :
    IsNonlinearSolution (residual od C d) (pack h u) ↔
      IsNonlinearSolution (fun x => C x - pathCostPullback od u) h ∧
        IsNonlinearSolution (fun v => aggregateFlow od h - d v) u := by
  simp only [isNonlinearSolution_iff, Sum.forall, residual_apply_inl, residual_apply_inr,
    flowBlock_pack, costBlock_pack]
  rfl

/-- If demand is nonnegative on the orthant and positive system cost holds, the traffic user
equilibrium and the path NCP are equivalent. When a demand gap is strict, its cost is zero.
Path complementarity then gives zero total system cost for that pair, forcing all its
flows to vanish and contradicting the strict gap. -/
theorem isUserEquilibrium_iff_isNonlinearSolution {od : P → W} {C : Vec P → Vec P}
    {d : Vec W → Vec W} {h : Vec P} {u : Vec W}
    (hd : MapsTo d (nonnegOrthant W) (nonnegOrthant W))
    (hpos : PositiveSystemCost od C) :
    IsUserEquilibrium od C d h u ↔ IsNonlinearSolution (residual od C d) (pack h u) := by
  rw [IsUserEquilibrium, isNonlinearSolution_residual_iff]
  refine and_congr_right fun hp => ?_
  rw [isNonlinearSolution_iff]
  constructor
  · rintro ⟨hu, heq⟩ w
    simp only [heq, sub_self, PiLp.zero_apply, mul_zero, le_refl, and_true]
    exact mem_nonnegOrthant_iff.mp hu w
  · intro hu
    have hu₀ : u ∈ nonnegOrthant W := mem_nonnegOrthant_iff.mpr fun w => (hu w).1
    refine ⟨hu₀, ?_⟩
    ext w
    have hslack : 0 ≤ aggregateFlow od h w - d u w := (hu w).2.1
    apply le_antisymm _ (sub_nonneg.mp hslack)
    by_contra! hbad
    have huEq : u w = 0 := (mul_eq_zero.mp (hu w).2.2).resolve_right
      (ne_of_gt (sub_pos.mpr hbad))
    have hcost : (∑ p with od p = w, h p * C h p) = 0 := by
      apply Finset.sum_eq_zero
      intro p hpw
      have hwp := (Finset.mem_filter.mp hpw).2
      have hcp := ((isNonlinearSolution_iff.mp hp) p).2.2
      simpa only [PiLp.sub_apply, pathCostPullback, PiLp.toLp_apply, hwp, huEq, sub_zero]
        using hcp
    have hh : h ∈ nonnegOrthant P :=
      mem_nonnegOrthant_iff.mpr fun p => ((isNonlinearSolution_iff.mp hp) p).1
    have hf₀ : aggregateFlow od h w = 0 := by
      change (∑ p with od p = w, h p) = 0
      exact Finset.sum_eq_zero fun p hpw => hpos h hh w hcost p (Finset.mem_filter.mp hpw).2
    rw [hf₀] at hbad
    exact hbad.not_ge (mem_nonnegOrthant_iff.mp (hd hu₀) w)

end Traffic
