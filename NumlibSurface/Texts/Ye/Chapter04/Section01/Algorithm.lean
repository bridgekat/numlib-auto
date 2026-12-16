/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section01.ProjectedStep

/-!
# Ye, Section 4.1: The Karmarkar ratio test and trajectory

Algorithm 4.1 of [ye1997interior] solves a one-dimensional dual search and then
takes a normalized projected step in the canonical simplex.

## Main definitions

* `Ye.IsKarmarkarRatioCut` implements the objective-level comparison in the dual search.
* `Ye.IsKarmarkarIteration` gives the ratio cut, tolerance exits, and projected update.
* `Ye.karmarkarRun` is the sequence of iterates with the stated guard.

## Main results

* Equation (4.3), `Ye.exists_lpKarmarkarRatioMax`. The ratio search attains its maximum
  whenever its domain is nonempty.
* `Ye.IsKarmarkarRatioCut.direction_ge_mean` gives the projected norm bound after the cut.
* `Ye.IsKarmarkarIteration.decrease` gives fixed potential progress for active successors.

## Deviations from the source

* **Algorithm 4.1, Step 2** (typo). The source tests $\bar z>z^k$ for the maximizing
  parameter $\bar z$; the cut is accepted when its dual objective $b^Ty(\bar z)$ exceeds the
  old one. See `Ye.IsKarmarkarRatioCut`.
* **Algorithm 4.1, Step 3** (reading). A cut that meets the tolerance is accepted without a
  projected step, including at zero gap. See `Ye.IsKarmarkarIteration`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Parameters of the affine multiplier line whose dual slacks are nonnegative. -/
def lpKarmarkarRatioDomain (P : LinearProgram m n) (x : n → ℝ) : Set ℝ :=
  {t | lpKarmarkarDualLine P x t ∈ analyticPolytope P.A P.c}

/-- Associate the original dual slack to a multiplier on the affine line. -/
noncomputable def lpKarmarkarRatioPair (P : LinearProgram m n) (x : n → ℝ) (t : ℝ) :
    (m → ℝ) × (n → ℝ) :=
  (lpKarmarkarDualLine P x t, polytopeSlack P.A P.c (lpKarmarkarDualLine P x t))

/-- A parameter in the ratio search represents a dual feasible pair. -/
theorem lpKarmarkarRatioPair_mem (P : LinearProgram m n) {x : n → ℝ} {t : ℝ}
    (ht : t ∈ lpKarmarkarRatioDomain P x) : lpKarmarkarRatioPair P x t ∈ P.dualFeasible := by
  refine P.mem_dualFeasible.mpr ⟨?_, ht⟩
  simp [lpKarmarkarRatioPair, polytopeSlack]

/-- The slope of the affine dual objective is positive if $b\ne 0$. -/
theorem lpKarmarkarDualSlope_pos (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    (hb : P.b ≠ 0) {x : n → ℝ} (hx : ∀ i, 0 < x i) :
    0 < P.b ⬝ᵥ lpKarmarkarDualSlope P x := by
  have hG : (lpKarmarkarGram P x).PosDef := by
    have hp := Matrix.PosDef.mul_conjTranspose_self (lpKarmarkarMatrix P x)
      (Matrix.vecMul_injective_of_linearIndependent (linearIndependent_lpKarmarkarMatrix P hA hx))
    simpa [lpKarmarkarGram, conjTranspose_eq_transpose_of_trivial] using hp
  exact hG.inv.dotProduct_mulVec_pos hb

/-- The objective on the ratio search line is affine in the line parameter. -/
theorem lpKarmarkarRatioPair_objective (P : LinearProgram m n) (x : n → ℝ) (t : ℝ) :
    P.dualObjective (lpKarmarkarRatioPair P x t) =
      P.b ⬝ᵥ lpKarmarkarDualIntercept P x + t * (P.b ⬝ᵥ lpKarmarkarDualSlope P x) := by
  simp [lpKarmarkarRatioPair, LinearProgram.dualObjective, lpKarmarkarDualLine, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

/-- **Equation (4.3)** of [ye1997interior]. Whenever the ratio domain is nonempty, its
largest parameter exists and maximizes the dual objective on the line. -/
theorem exists_lpKarmarkarRatioMax (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    (hb : P.b ≠ 0) {x : n → ℝ} (hx : x ∈ P.primalInterior)
    (hd : (lpKarmarkarRatioDomain P x).Nonempty) :
    ∃ t, IsGreatest (lpKarmarkarRatioDomain P x) t ∧
      IsMaxOn (fun s ↦ P.dualObjective (lpKarmarkarRatioPair P x s))
        (lpKarmarkarRatioDomain P x) t := by
  let S := lpKarmarkarRatioDomain P x
  have hc : IsClosed S := by
    have hline : Continuous (lpKarmarkarDualLine P x) := by
      unfold lpKarmarkarDualLine
      fun_prop
    change IsClosed {t : ℝ | ∀ j, 0 ≤ polytopeSlack P.A P.c (lpKarmarkarDualLine P x t) j}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_le continuous_const
      ((continuous_apply j).comp ((continuous_polytopeSlack P.A P.c).comp hline))
  let v := P.b ⬝ᵥ lpKarmarkarDualSlope P x
  let a := P.b ⬝ᵥ lpKarmarkarDualIntercept P x
  have hv : 0 < v := lpKarmarkarDualSlope_pos P hA hb (P.mem_primalInterior.mp hx).2
  have hbounded : BddAbove S := by
    refine ⟨(P.primalObjective x - a) / v, fun t ht ↦ ?_⟩
    have h := P.weak_duality_theorem_1_11 hx.1 (lpKarmarkarRatioPair_mem P ht)
    rw [lpKarmarkarRatioPair_objective] at h
    exact (le_div_iff₀ hv).2 (by linarith only [h])
  have hsup : IsGreatest S (sSup S) :=
    ⟨hc.csSup_mem hd hbounded, fun _ ht ↦ le_csSup hbounded ht⟩
  refine ⟨sSup S, hsup, isMaxOn_iff.mpr fun t ht ↦ ?_⟩
  simp only [lpKarmarkarRatioPair_objective]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (hsup.2 ht) hv.le) _

/-- **Algorithm 4.1** of [ye1997interior], Step 2 (the ratio test). The ratio test retains
the old dual pair unless a maximizing parameter $\bar t$ of the affine line $y(t)$ of
Equation (4.3) yields a strictly larger dual objective $b^Ty(\bar t)$, in which case the
new pair is $(y(\bar t), c-A^Ty(\bar t))$.

**Typo.** Step 2 prints the test $\bar z>z^k$, which compares the maximizing parameter
itself with the old objective level. The preceding text derives the new lower bound
$b^Ty(\bar z)\ge b^Ty(z^k)>z^k$, so the intended test is on the objective value
$b^Ty(\bar z)$. The two tests differ: for $x=(1,1,1)$, $b=(1,1)$, $c=(5,5,2)$ and $A$ with
columns $(0,-1),(-1,2),(2,0)$, the maximizing parameter is $36/7$ while its objective is
$20/7$, below the value $24/7$ of the feasible multiplier $(6/7,18/7)$. -/
def IsKarmarkarRatioCut (P : LinearProgram m n) (x : n → ℝ)
    (ys next : (m → ℝ) × (n → ℝ)) : Prop :=
  ((∀ t ∈ lpKarmarkarRatioDomain P x, P.dualObjective (lpKarmarkarRatioPair P x t) ≤
      P.dualObjective ys) ∧ next = ys) ∨
    ∃ t, IsGreatest (lpKarmarkarRatioDomain P x) t ∧
      IsMaxOn (fun s ↦ P.dualObjective (lpKarmarkarRatioPair P x s))
        (lpKarmarkarRatioDomain P x) t ∧
      P.dualObjective ys < P.dualObjective (lpKarmarkarRatioPair P x t) ∧
      next = lpKarmarkarRatioPair P x t

/-- The objective comparison in the ratio test defines a cut even if the affine line
has no feasible parameter. -/
theorem exists_karmarkarRatioCut (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    (hb : P.b ≠ 0) {x : n → ℝ} (hx : x ∈ P.primalInterior)
    (ys : (m → ℝ) × (n → ℝ)) :
    ∃ next, IsKarmarkarRatioCut P x ys next := by
  by_cases hd : (lpKarmarkarRatioDomain P x).Nonempty
  · obtain ⟨t, ht, hmax⟩ := exists_lpKarmarkarRatioMax P hA hb hx hd
    by_cases himprove : P.dualObjective ys < P.dualObjective (lpKarmarkarRatioPair P x t)
    · exact ⟨_, Or.inr ⟨t, ht, hmax, himprove, rfl⟩⟩
    · exact ⟨ys, Or.inl
        ⟨fun s hs ↦ (isMaxOn_iff.mp hmax s hs).trans (le_of_not_gt himprove), rfl⟩⟩
  · exact ⟨ys, Or.inl ⟨fun t ht ↦ (hd ⟨t, ht⟩).elim, rfl⟩⟩

/-- The selected pair is dual feasible, improves the old level weakly,
and dominates the value of every feasible point on the ratio line. -/
theorem IsKarmarkarRatioCut.spec {P : LinearProgram m n} {x : n → ℝ}
    {ys next : (m → ℝ) × (n → ℝ)} (h : IsKarmarkarRatioCut P x ys next)
    (hys : ys ∈ P.dualFeasible) :
    next ∈ P.dualFeasible ∧ P.dualObjective ys ≤ P.dualObjective next ∧
      ∀ t ∈ lpKarmarkarRatioDomain P x, P.dualObjective (lpKarmarkarRatioPair P x t) ≤
        P.dualObjective next := by
  rcases h with ⟨hmax, rfl⟩ | ⟨t, ht, hmax, hlt, rfl⟩
  · exact ⟨hys, le_rfl, hmax⟩
  · exact ⟨lpKarmarkarRatioPair_mem P ht.1, hlt.le, isMaxOn_iff.mp hmax⟩

/-- The ratio cut leaves projected norm at least the mean, as used in Lemma 4.1. -/
theorem IsKarmarkarRatioCut.direction_ge_mean {P : LinearProgram m n} {x : n → ℝ}
    {ys next : (m → ℝ) × (n → ℝ)} (h : IsKarmarkarRatioCut P x ys next)
    (hys : ys ∈ P.dualFeasible) (hx : ∀ i, 0 < x i) :
    let z := P.dualObjective next
    (P.primalObjective x - z) / (Fintype.card n + 1) ≤
      ‖(WithLp.toLp 2 (lpKarmarkarDirection P x z) : EuclideanSpace ℝ (n ⊕ Unit))‖ := by
  intro z
  by_contra! hp
  have hstrict := lpKarmarkarDualLine_strict_of_small P hx hp
  obtain ⟨hslack, hlevel⟩ := (mem_strictAnalyticPolytope_lpObjectiveLevel P).mp hstrict
  have ht : z ∈ lpKarmarkarRatioDomain P x := fun j ↦ (hslack j).le
  exact (not_lt_of_ge ((h.spec hys).2.2 z ht)) hlevel

/-- Algorithm 4.1 keeps a strictly feasible primal point and a feasible dual pair. -/
structure KarmarkarState (P : LinearProgram m n) where
  x : n → ℝ
  ys : (m → ℝ) × (n → ℝ)
  primalInterior : x ∈ P.primalInterior
  dualFeasible : ys ∈ P.dualFeasible

/-- The gap in the while guard of Algorithm 4.1. Its threshold is the selected dual objective. -/
def KarmarkarState.gap {P : LinearProgram m n} (q : KarmarkarState P) : ℝ :=
  P.dualityGap q.x q.ys

/-- The primal potential with the current dual objective as its threshold. -/
noncomputable def KarmarkarState.potential {P : LinearProgram m n} (q : KarmarkarState P) : ℝ :=
  lpPrimalPotential P 1 (P.dualObjective q.ys) q.x

/-- **Algorithm 4.1** of [ye1997interior], one iteration with gap tolerance $\epsilon$.
A state whose gap is at most $\epsilon$ is kept. Otherwise the dual pair is updated by the
ratio cut, and the primal point takes the projected step of radius $2/5$, unless the gap at
the cut is already at most $\epsilon$, in which case the primal point is kept.

**Reading.** The source always takes the projected step of Step 3. When the cut already
meets the tolerance, possibly with zero gap, the step would evaluate a logarithm of zero or
normalize a zero direction; the iteration then accepts the cut without moving. -/
def IsKarmarkarIteration {P : LinearProgram m n} (ε : ℝ) (q next : KarmarkarState P) : Prop :=
  (q.gap ≤ ε ∧ next = q) ∨
    (ε < q.gap ∧ IsKarmarkarRatioCut P q.x q.ys next.ys ∧
      ((P.dualityGap q.x next.ys ≤ ε ∧ next.x = q.x) ∨
        (ε < P.dualityGap q.x next.ys ∧
          next.x = lpKarmarkarPrimalStep P q.x (P.dualObjective next.ys) (2 / 5))))

/-- Every certified state admits one iteration of the tolerance-guarded algorithm. -/
theorem exists_karmarkarIteration {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A)
    (hb : P.b ≠ 0) {ε : ℝ} (hε : 0 < ε) (q : KarmarkarState P) :
    ∃ next, IsKarmarkarIteration ε q next := by
  by_cases hstop : q.gap ≤ ε
  · exact ⟨q, Or.inl ⟨hstop, rfl⟩⟩
  have hbefore : ε < q.gap := lt_of_not_ge hstop
  obtain ⟨ys, hcut⟩ := exists_karmarkarRatioCut P hA hb q.primalInterior q.ys
  have ⟨hys, hmono, _⟩ := hcut.spec q.dualFeasible
  by_cases hcutStop : P.dualityGap q.x ys ≤ ε
  · exact ⟨⟨q.x, ys, q.primalInterior, hys⟩,
      Or.inr ⟨hbefore, hcut, Or.inl ⟨hcutStop, rfl⟩⟩⟩
  have hactive := lt_of_not_ge hcutStop
  have hg : P.dualObjective ys < P.primalObjective q.x := sub_pos.mp (hε.trans hactive)
  have hp := hcut.direction_ge_mean q.dualFeasible (P.mem_primalInterior.mp q.primalInterior).2
  have h := lemma_4_1 P hA q.primalInterior hys hmono le_rfl hg hp
  exact ⟨⟨_, ys, h.1, hys⟩, Or.inr ⟨hbefore, hcut, Or.inr ⟨hactive, rfl⟩⟩⟩

/-- **Algorithm 4.1** of [ye1997interior]. Successors use the ratio test and projected move
until the tolerance is met. -/
noncomputable def karmarkarRun {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A)
    (hb : P.b ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (q₀ : KarmarkarState P) : ℕ → KarmarkarState P :=
  fun k ↦ Nat.rec q₀ (fun _ q ↦ Classical.choose (exists_karmarkarIteration hA hb hε q)) k

/-- The run starts at the given feasible pair. -/
@[simp] theorem karmarkarRun_zero {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A)
    (hb : P.b ≠ 0) {ε : ℝ} (hε : 0 < ε) (q₀ : KarmarkarState P) :
    karmarkarRun hA hb hε q₀ 0 = q₀ := rfl

/-- A successor of the certified run obeys the ratio search and tolerance rules. -/
theorem karmarkarRun_succ_iteration {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A)
    (hb : P.b ≠ 0) {ε : ℝ} (hε : 0 < ε) (q₀ : KarmarkarState P) (k : ℕ) :
    IsKarmarkarIteration ε (karmarkarRun hA hb hε q₀ k) (karmarkarRun hA hb hε q₀ (k + 1)) :=
  Classical.choose_spec (exists_karmarkarIteration hA hb hε _)

/-- Every iteration that still exceeds the tolerance at its successor decreases the
potential by at least $4/15$. -/
theorem IsKarmarkarIteration.decrease {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A)
    {ε : ℝ} (hε : 0 < ε) {q next : KarmarkarState P} (h : IsKarmarkarIteration ε q next)
    (hn : ε < next.gap) :
    next.potential ≤ q.potential - 4 / 15 := by
  rcases h with ⟨hstop, rfl⟩ | ⟨_, hcut, hstop | hstep⟩
  · exact (not_lt_of_ge hstop hn).elim
  · have hg : next.gap = P.dualityGap q.x next.ys := by rw [KarmarkarState.gap, hstop.2]
    exact (not_lt_of_ge hstop.1 (hg ▸ hn)).elim
  · have hmean := hcut.direction_ge_mean q.dualFeasible
      (P.mem_primalInterior.mp q.primalInterior).2
    have hg : P.dualObjective next.ys < P.primalObjective q.x :=
      sub_pos.mp (hε.trans hstep.1)
    have hmono := (hcut.spec q.dualFeasible).2.1
    unfold KarmarkarState.potential
    rw [hstep.2]
    exact (lemma_4_1 P hA q.primalInterior next.dualFeasible hmono le_rfl hg hmean).2.2

end Ye
