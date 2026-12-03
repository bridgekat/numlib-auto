/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Traffic.ArcFlow
import Numlib.Analysis.Variational.Inequality.Polyhedral

/-!
# The arc-flow formulation with fixed traffic demand

The path polyhedron imposes nonnegative flows and exact fixed demand. Its arc-flow image
is the feasible set for the variational inequality with arc costs. Under positive demand
and nonnegative additive costs, this inequality characterizes arc flows that induce
a traffic user equilibrium.

## Main definitions

* `Traffic.arcPathIncidence` records whether each arc occurs in each path.
* `Traffic.fixedPathFeasibleSet` and `Traffic.fixedArcFeasibleSet` give the path and arc sets.
* `Traffic.InducesFixedDemandEquilibrium` specifies the Wardrop condition on an arc realization.

## Main results

* `Traffic.isVariationalInequalitySolution_fixedArc_iff` pulls back the arc-flow VI to path flows.
* `Traffic.inducesFixedDemandEquilibrium_iff_isVariationalInequalitySolution` characterizes arc
  flows having a Wardrop realization.
-/

open Complementarity Matrix Set

namespace Traffic

local notation "Vec" => EuclideanSpace ℝ

variable {P W I : Type*}

/-- The **arc-path incidence matrix** has entry one if a path traverses the arc and zero
otherwise. -/
noncomputable def arcPathIncidence (uses : I → P → Prop) : Matrix I P ℝ := by
  classical
  exact Matrix.of fun i p => if uses i p then 1 else 0

/-- Every entry of the arc-path incidence matrix is nonnegative. -/
theorem arcPathIncidence_nonneg (uses : I → P → Prop) (i : I) (p : P) :
    0 ≤ arcPathIncidence uses i p := by
  classical
  simp only [arcPathIncidence, Matrix.of_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

variable [Fintype P] [Fintype W] [Fintype I] [DecidableEq P] [DecidableEq W] [DecidableEq I]

/-- Path flows meeting fixed demand $b$ are the vectors $h\ge 0$ with $\Omega h=b$. -/
def fixedPathFeasibleSet (od : P → W) (b : Vec W) : Set (Vec P) :=
  {h | h ∈ nonnegOrthant P ∧ aggregateFlow od h = b}

/-- Feasible arc flows for fixed demand $b$ are the realizations $\Delta h$ of
nonnegative path flows $h$ with $\Omega h=b$. -/
noncomputable def fixedArcFeasibleSet (od : P → W) (Δ : Matrix I P ℝ) (b : Vec W) :
    Set (Vec I) :=
  Δ.toEuclideanLin '' fixedPathFeasibleSet od b

/-- An arc flow $f$ **induces a fixed-demand user equilibrium** if $f=\Delta h$ for
a path flow $h$ which forms a Wardrop user equilibrium with some cost vector $u$
when demand is fixed to $b$. -/
noncomputable def InducesFixedDemandEquilibrium (od : P → W) (Δ : Matrix I P ℝ)
    (C : Vec P → Vec P) (b : Vec W) (f : Vec I) : Prop :=
  ∃ h u, Δ.toEuclideanLin h = f ∧ IsUserEquilibrium od C (fun _ => b) h u

omit [Fintype W] in
/-- If $h$ is a feasible fixed-demand path flow, the arc VI at $\Delta h$ is equivalent
to the path VI at $h$ for the additive cost $\Delta^\mathsf{T}c(\Delta h)$. -/
theorem isVariationalInequalitySolution_fixedArc_iff (od : P → W) (Δ : Matrix I P ℝ)
    (c : Vec I → Vec I) {h : Vec P} {b : Vec W} (hh : h ∈ fixedPathFeasibleSet od b) :
    IsVariationalInequalitySolution c 0 0 (fixedArcFeasibleSet od Δ b) (Δ.toEuclideanLin h) ↔
      IsVariationalInequalitySolution (additivePathCost Δ c) 0 0 (fixedPathFeasibleSet od b) h := by
  rw [isVariationalInequalitySolution_zero_zero_iff, isVariationalInequalitySolution_zero_zero_iff]
  have hinner (k : Vec P) :
      inner ℝ (c (Δ.toEuclideanLin h)) (Δ.toEuclideanLin k - Δ.toEuclideanLin h) =
        inner ℝ (additivePathCost Δ c h) (k - h) := by
    rw [← map_sub, additivePathCost, Matrix.toEuclideanLin_transpose_inner_left]
  constructor
  · rintro ⟨_, hf⟩
    refine ⟨hh, fun k hk => ?_⟩
    rw [← hinner]
    exact hf _ ⟨k, hk, rfl⟩
  · rintro ⟨_, hp⟩
    refine ⟨⟨h, hh, rfl⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    rw [hinner]
    exact hp k hk

omit [DecidableEq I] [DecidableEq P] [Fintype I] [Fintype W] in
private theorem inner_row_incidence (od : P → W) (x : Vec P) (w : W) :
    inner ℝ x (WithLp.toLp 2 (incidence od w) : Vec P) = aggregateFlow od x w := by
  classical
  rw [← incidence_toEuclideanLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    WithLp.ofLp_toLp, star_trivial, Matrix.toEuclideanLin_apply]
  rfl

omit [DecidableEq I] [Fintype I] [Fintype W] [DecidableEq W] in
private theorem sum_smul_neg_single (l : P → ℝ) :
    (∑ i, l i • (-EuclideanSpace.single i 1 : Vec P)) = -(WithLp.toLp 2 l : Vec P) := by
  ext p
  change (WithLp.ofLp (∑ i, l i • (-EuclideanSpace.single i 1 : Vec P))) p = -l p
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single p]
  · simp only [WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.smul_apply, Pi.neg_apply, PiLp.ofLp_single,
      Pi.single_eq_same, smul_eq_mul, mul_neg, mul_one]
  · intro i _ hi
    simp only [WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.smul_apply, Pi.neg_apply, PiLp.ofLp_single,
      Pi.single_eq_of_ne (Ne.symm hi), neg_zero, smul_zero]
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

omit [DecidableEq I] [DecidableEq P] [Fintype I] [Fintype W] in
private theorem exists_pathCostSlack_of_isVariationalInequalitySolution [Finite W]
    {od : P → W} {C : Vec P → Vec P} {h : Vec P} {b : Vec W}
    (hVI : IsVariationalInequalitySolution C 0 0 (fixedPathFeasibleSet od b) h) :
    ∃ u : Vec W, IsNonlinearSolution (fun y => C y - pathCostPullback od u) h := by
  classical
  let _ := Fintype.ofFinite W
  have hset :
      {y : Vec P | (∀ i, inner ℝ y (-EuclideanSpace.single i 1) ≤ 0) ∧
        ∀ w, inner ℝ y (WithLp.toLp 2 (incidence od w) : Vec P) = b w} =
        fixedPathFeasibleSet od b := by
    ext y
    simp only [mem_ofPred_eq, inner_neg_right, EuclideanSpace.inner_single_right,
      starRingEnd_apply, star_trivial, one_mul, neg_nonpos, inner_row_incidence,
      fixedPathFeasibleSet, mem_nonnegOrthant_iff]
    exact and_congr_right fun _ =>
      ⟨fun hh => PiLp.ext hh, fun hh w => congrArg (fun v : Vec W => v w) hh⟩
  have hpoly := isVariationalInequalitySolution_zero_zero_iff_exists_polyhedral_multipliers
    (F := C) (x := h) (fun i => -EuclideanSpace.single i 1) (fun _ => 0)
    (fun w => WithLp.toLp 2 (incidence od w)) (fun w => b w)
  rw [hset] at hpoly
  obtain ⟨_, _, l, μ, hnonneg, hstat, hcomp⟩ := hpoly.mp hVI
  have hsum : (∑ w, μ w • (WithLp.toLp 2 (incidence od w) : Vec P)) =
      pathCostPullback od (WithLp.toLp 2 μ) := by
    rw [← incidence_transpose_toEuclideanLin_apply, Matrix.toEuclideanLin_apply_eq_sum,
      Matrix.transpose_transpose]
  rw [hsum, sum_smul_neg_single] at hstat
  let u : Vec W := WithLp.toLp 2 (-μ)
  refine ⟨u, isNonlinearSolution_iff.mpr fun i => ?_⟩
  have hslack : (C h - pathCostPullback od u) i = l i := by
    have hi := congrArg (fun v : Vec P => v i) hstat
    change 0 = C h i + μ (od i) + -(l i) at hi
    change C h i - -(μ (od i)) = l i
    linarith
  have hzero : l i * h i = 0 := by
    simpa only [inner_neg_right, EuclideanSpace.inner_single_right, starRingEnd_apply,
      star_trivial, one_mul, zero_sub, neg_neg] using hcomp i
  have hh := (isVariationalInequalitySolution_zero_zero_iff.mp hVI).1
  exact ⟨mem_nonnegOrthant_iff.mp hh.1 i, hslack.symm ▸ hnonneg i, by
    rw [hslack, mul_comm, hzero]⟩

omit [DecidableEq I] [DecidableEq P] [Fintype I] in
private theorem isVariationalInequalitySolution_fixedPath_of_equilibrium
    {od : P → W} {C : Vec P → Vec P} {h : Vec P} {b u : Vec W}
    (hEq : IsUserEquilibrium od C (fun _ => b) h u) :
    IsVariationalInequalitySolution C 0 0 (fixedPathFeasibleSet od b) h := by
  classical
  obtain ⟨hpath, -, hbal⟩ := hEq
  have hp := (isVariationalInequalitySolution_zero_zero_iff.mp
    (isVariationalInequalitySolution_iff_isNonlinearSolution.mpr hpath))
  rw [isVariationalInequalitySolution_zero_zero_iff]
  refine ⟨⟨hp.1, hbal⟩, fun k hk => ?_⟩
  have hh := hp.2 k hk.1
  have hzero : inner ℝ (pathCostPullback od u) (k - h) = 0 := by
    rw [← incidence_transpose_toEuclideanLin_apply, Matrix.toEuclideanLin_transpose_inner_left,
      map_sub, incidence_toEuclideanLin_apply, incidence_toEuclideanLin_apply, hk.2, hbal,
      sub_self, inner_zero_right]
  change 0 ≤ inner ℝ (C h - pathCostPullback od u) (k - h) at hh
  rwa [inner_sub_left, hzero, sub_zero] at hh

omit [DecidableEq I] in
private theorem toEuclideanLin_mem_nonnegOrthant
    {Δ : Matrix I P ℝ} (hΔ : ∀ i p, 0 ≤ Δ i p) {h : Vec P} (hh : h ∈ nonnegOrthant P) :
    Δ.toEuclideanLin h ∈ nonnegOrthant I := by
  intro i
  change 0 ≤ ∑ p, Δ i p * h p
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hΔ i p) (mem_nonnegOrthant_iff.mp hh p)

/-- Suppose that arc-path incidence and the arc cost on nonnegative arc flows are
nonnegative, and that every origin–destination pair has strictly positive fixed demand.
An arc flow has a Wardrop realization for the additive path cost exactly when it
solves the arc variational inequality over the fixed-demand feasible arc flows. -/
theorem inducesFixedDemandEquilibrium_iff_isVariationalInequalitySolution
    {od : P → W} {Δ : Matrix I P ℝ} {c : Vec I → Vec I} {b : Vec W} {f : Vec I}
    (hΔ : ∀ i p, 0 ≤ Δ i p) (hc : MapsTo c (nonnegOrthant I) (nonnegOrthant I))
    (hb : ∀ w, 0 < b w) :
    InducesFixedDemandEquilibrium od Δ (additivePathCost Δ c) b f ↔
      IsVariationalInequalitySolution c 0 0 (fixedArcFeasibleSet od Δ b) f := by
  constructor
  · rintro ⟨h, u, rfl, hEq⟩
    have hp := isVariationalInequalitySolution_fixedPath_of_equilibrium hEq
    exact (isVariationalInequalitySolution_fixedArc_iff od Δ c
      (isVariationalInequalitySolution_zero_zero_iff.mp hp).1).mpr hp
  · intro hf
    have ⟨h, hh, hhf⟩ := (isVariationalInequalitySolution_zero_zero_iff.mp hf).1
    have hf' : IsVariationalInequalitySolution c 0 0 (fixedArcFeasibleSet od Δ b)
        (Δ.toEuclideanLin h) := hhf.symm ▸ hf
    have hh' : h ∈ nonnegOrthant P ∧ aggregateFlow od h = b := hh
    have hp := (isVariationalInequalitySolution_fixedArc_iff od Δ c hh).mp hf'
    obtain ⟨u, hNCP⟩ := exists_pathCostSlack_of_isVariationalInequalitySolution hp
    have hC : additivePathCost Δ c h ∈ nonnegOrthant P :=
      toEuclideanLin_mem_nonnegOrthant (Δ := Δᵀ) (fun p i => hΔ i p)
        (hc (toEuclideanLin_mem_nonnegOrthant hΔ hh'.1))
    refine ⟨h, u, hhf, hNCP, ?_, hh'.2⟩
    refine mem_nonnegOrthant_iff.mpr fun w => ?_
    obtain ⟨p, hwp, hp⟩ : ∃ p, od p = w ∧ 0 < h p := by
      by_contra! hbad
      have hsum : aggregateFlow od h w ≤ 0 := by
        classical
        change (∑ p with od p = w, h p) ≤ 0
        exact Finset.sum_nonpos fun p hpw => hbad p (Finset.mem_filter.mp hpw).2
      rw [hh'.2] at hsum
      exact (hb w).not_ge hsum
    have hpc := ((isNonlinearSolution_iff.mp hNCP) p).2.2
    have heq := (mul_eq_zero.mp hpc).resolve_left hp.ne'
    change additivePathCost Δ c h p - u (od p) = 0 at heq
    rw [hwp] at heq
    rw [← sub_eq_zero.mp heq]
    exact mem_nonnegOrthant_iff.mp hC p

end Traffic
