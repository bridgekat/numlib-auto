/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.ForwardBackwardRate

/-!
# Forward–backward splitting

The R-linear conclusion of Corollary 12.4.8 is stated for exact steps.
Summability of the errors in Theorem 12.4.6 alone does not imply a
geometric rate.
-/

open ConvexAnalysis Filter Set
open scoped InnerProductSpace Topology

namespace FacchineiPang.Chapter12

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The exact forward–backward step **(12.4.2)** of [facchinei2003finite]. -/
noncomputable def equation_12_4_2 {A : SetRel E E}
    (hA : IsMaximalMonotoneRel (innerₗ E) A) (B : E → E) {c : ℝ} (hc : 0 < c) (x : E) : E :=
  hA.resolvent hc (x - c • B x)

private theorem isRun_of_resolvent {A : SetRel E E} {B : E → E}
    {c ε : ℕ → ℝ} {x : ℕ → E} (hA : IsMaximalMonotoneRel (innerₗ E) A)
    (hc : ∀ k, 0 < c k) (hx : ∀ k, x k ∈ Prod.fst '' (A : Set (E × E)))
    (herror : ∀ k, ‖x (k + 1) - equation_12_4_2 hA B (hc k) (x k)‖ ≤ ε k) :
    IsInexactForwardBackwardRun A B c ε x (fun k => equation_12_4_2 hA B (hc k) (x k)) := by
  refine ⟨hx, fun k => ?_, herror⟩
  exact (hA.mem_resolventRel_iff (hc k) _ _).mpr rfl

/-- **Theorem 12.4.6** of [facchinei2003finite]. The inexact forward–backward
iteration with summable errors and a cocoercive forward map converges to a
zero of the sum. -/
theorem theorem_12_4_6 {A : SetRel E E} {B : E → E} {c ε : ℕ → ℝ} {x : ℕ → E}
    {σ m M : ℝ} (hA : IsMaximalMonotoneRel (innerₗ E) A)
    (_hcl : IsClosed (Prod.fst '' (A : Set (E × E))))
    (_hcv : Convex ℝ (Prod.fst '' (A : Set (E × E))))
    (hB : IsCocoerciveOnWith B (Prod.fst '' (A : Set (E × E))) σ)
    (hm : 0 < m) (hM : M < 2 * σ) (hc : ∀ k, c k ∈ Icc m M)
    (hε : Summable ε) (hne : {a | (a, 0) ∈ addOperatorRel A B}.Nonempty)
    (hx : ∀ k, x k ∈ Prod.fst '' (A : Set (E × E)))
    (herror : ∀ k,
      ‖x (k + 1) - equation_12_4_2 hA B (hm.trans_le (hc k).1) (x k)‖ ≤ ε k) :
    ∃ a, (a, 0) ∈ addOperatorRel A B ∧ Tendsto x atTop (𝓝 a) :=
  (isRun_of_resolvent hA (fun k => hm.trans_le (hc k).1) hx herror).tendsto_mem_zero
    hA hB hm hM hc hε hne

/-- **Corollary 12.4.8** of [facchinei2003finite] for exact steps. Strong
monotonicity of either component gives an R-linear rate to a zero. -/
theorem corollary_12_4_8 {A : SetRel E E} {B : E → E} {c : ℕ → ℝ} {x : ℕ → E}
    {σ m M : ℝ} (hA : IsMaximalMonotoneRel (innerₗ E) A)
    (_hcl : IsClosed (Prod.fst '' (A : Set (E × E))))
    (_hcv : Convex ℝ (Prod.fst '' (A : Set (E × E))))
    (hB : IsCocoerciveOnWith B (Prod.fst '' (A : Set (E × E))) σ)
    (hm : 0 < m) (hM : M < 2 * σ) (hc : ∀ k, c k ∈ Icc m M)
    (hne : {a | (a, 0) ∈ addOperatorRel A B}.Nonempty)
    (hs : (∃ μ > 0, IsStronglyMonotoneRelWith A μ) ∨
      IsStronglyMonotoneOn B (Prod.fst '' (A : Set (E × E))))
    (hx : ∀ k, x k ∈ Prod.fst '' (A : Set (E × E)))
    (hstep : ∀ k, x (k + 1) = equation_12_4_2 hA B (hm.trans_le (hc k).1) (x k)) :
    ∃ a, (a, 0) ∈ addOperatorRel A B ∧ Tendsto x atTop (𝓝 a) ∧ IsRLinearConvergence x a := by
  have h := isRun_of_resolvent (ε := 0) (B := B) hA (fun k => hm.trans_le (hc k).1) hx
    (fun k => by simp [hstep k])
  obtain ⟨a, ha, hlim⟩ := h.tendsto_mem_zero hA hB hm hM hc summable_zero hne
  exact ⟨a, ha, hlim, isRLinearConvergence_forwardBackward h hA.1 hB hm hM hc hs ha⟩

/-- **Corollary 12.4.9** of [facchinei2003finite]. Exact proximal
point iteration converges, with an R-linear rate under strong monotonicity. -/
theorem corollary_12_4_9 {T : SetRel E E} {c : ℕ → ℝ} {x : ℕ → E} {m M : ℝ}
    (hT : IsMaximalMonotoneRel (innerₗ E) T)
    (hm : 0 < m) (hc : ∀ k, c k ∈ Icc m M) (hne : {a | (a, 0) ∈ T}.Nonempty)
    (hstep : ∀ k, x (k + 1) = hT.resolvent (hm.trans_le (hc k).1) (x k)) :
    ∃ a, (a, 0) ∈ T ∧ Tendsto x atTop (𝓝 a) ∧
      ((∃ μ > 0, IsStronglyMonotoneRelWith T μ) → IsRLinearConvergence x a) :=
  tendsto_proximal_and_rate hT hm (fun k => (hc k).1) hne (fun k =>
    (hT.mem_resolventRel_iff (hm.trans_le (hc k).1) _ _).mpr (hstep k).symm)

end FacchineiPang.Chapter12
