/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.BoundedOuterConvergence

/-!
# Bounded-set D-gap iterations

The infinite-update run starts with a positive lower weight, as required by the
positive lower-weight update in Step 3. The new weights are those chosen to
satisfy the normalized comparison in Step 3.
-/

open Bornology Filter Set Topology

namespace FacchineiPang.Chapter10

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Algorithm 10.4.19** of [facchinei2003finite], infinite outer run.
The positive weights selected at each inner termination become the next weights. -/
abbrev algorithm_10_4_19_outer (K : Set E) (F : E → E) (c : ℝ)
    (a b η : ℕ → ℝ) (x : ℕ → E) (inner : ℕ → ℕ → E) (stop : ℕ → ℕ) : Prop :=
  DGap.BoundedGapOuterRun K F c a b η x inner stop

/-- **Algorithm 10.4.19** of [facchinei2003finite], infinite terminal inner run.
The last fixed weights satisfy the strict continuation condition along the run. -/
abbrev algorithm_10_4_19_terminal (K : Set E) (F : E → E) (a b c : ℝ) (x : ℕ → E) : Prop :=
  DGap.BoundedGapTerminalRun K F a b c x

/-- **Theorem 10.4.22(a)** of [facchinei2003finite].
A terminal run is bounded and its accumulation points solve the VI. -/
theorem theorem_10_4_22_a {K : Set E} {F : E → E} {a b c : ℝ} {x : ℕ → E}
    (hne : K.Nonempty) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (hF : ContDiff ℝ 1 F) (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hrun : algorithm_10_4_19_terminal K F a b c x)
    (hstat : ∀ (η : ℕ → ℕ), StrictMono η → ∀ y, Tendsto (x ∘ η) atTop (𝓝 y) →
      gradient (DGap.value K LinearMap.id F a b) y = 0) :
    IsBounded (range x) ∧
      ∀ (η : ℕ → ℕ), StrictMono η → ∀ y, Tendsto (x ∘ η) atTop (𝓝 y) →
        IsVariationalInequalitySolution F 0 0 K y :=
  hrun.bounded_and_isSolution_of_subseq hne hcomp.isClosed hconv hcomp.isBounded hF ha hab hc hstat

/-- **Theorem 10.4.22(b), boundedness conclusion**, of [facchinei2003finite].
The infinitely updated outer sequence is bounded. -/
theorem theorem_10_4_22_b_bounded {K : Set E} {F : E → E} {c : ℝ} {a b η : ℕ → ℝ}
    {x : ℕ → E} {inner : ℕ → ℕ → E} {stop : ℕ → ℕ}
    (hne : K.Nonempty) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (hrun : algorithm_10_4_19_outer K F c a b η x inner stop) (hη : Summable η) :
    IsBounded (range x) :=
  hrun.isBounded_range hne hcomp.isClosed hconv hcomp.isBounded hη

/-- **Theorem 10.4.22(b)** of [facchinei2003finite].
The infinitely updated outer sequence is bounded. Its accumulation points with
positive semidefinite Jacobian solve the VI. The limiting projection normal
gives the conclusion with the semidefinite hypothesis in the statement. -/
theorem theorem_10_4_22_b {K : Set E} {F : E → E} {c : ℝ} {a b η : ℕ → ℝ}
    {x : ℕ → E} {trials : ℕ → ℕ → E} {stop : ℕ → ℕ}
    (hne : K.Nonempty) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (hF : ContDiff ℝ 1 F) (hc : 0 < c) (hη : Summable η)
    (hrun : algorithm_10_4_19_outer K F c a b η x trials stop) :
    IsBounded (range x) ∧
      ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ y, Tendsto (x ∘ σ) atTop (𝓝 y) →
        (∀ v : E, 0 ≤ inner ℝ (fderiv ℝ F y v) v) →
          IsVariationalInequalitySolution F 0 0 K y :=
  ⟨hrun.isBounded_range hne hcomp.isClosed hconv hcomp.isBounded hη,
    fun _ hσ _ hy hpsd => hrun.isSolution_of_subseq_of_posSemidefinite hne hcomp.isClosed
      hconv hcomp.isBounded hF hc hη hσ hy hpsd⟩

end FacchineiPang.Chapter10
