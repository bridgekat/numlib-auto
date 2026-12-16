/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section03.SemidefiniteOptimality
import NumlibSurface.Texts.Ye.Chapter02.Section04.PotentialLevelSetClosure
import NumlibSurface.Texts.Ye.Chapter02.Section05.SemidefiniteCentralExistence

/-!
# Ye, Section 2.4: Optimal points in closures of semidefinite potential levels

Corollary 2.15(iii) of [ye1997interior] follows from compactness of the
level-set closure and the arbitrarily small central complementarity gaps.

## Deviations from the source

* **Corollary 2.15(iii)** (reading). The constraint matrices are assumed linearly independent.
  See `Ye.corollary_2_15_iii_closure`.
-/

open Matrix Set
open scoped Matrix Matrix.Norms.Elementwise

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

variable [DecidableEq n] [Nonempty n]

omit [Nonempty n] in
/-- The central equations force the trace gap to be the dimension times
the central parameter. -/
theorem IsPSPCentralPoint.trace_gap {P : SemidefiniteProgram m n} {μ : ℝ}
    {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ} (h : IsPSPCentralPoint P μ X ys) :
    (X * ys.2).trace = Fintype.card n * μ := by
  rw [h.2.2.2, trace_smul, trace_one, smul_eq_mul, mul_comm]

/-- The semidefinite potential at a central point equals the unweighted
lower bound plus the weighted logarithm of the gap. -/
theorem IsPSPCentralPoint.potential_eq {P : SemidefiniteProgram m n} {μ : ℝ}
    {X : Matrix n n ℝ} {ys : (m → ℝ) × Matrix n n ℝ} (h : IsPSPCentralPoint P μ X ys) (ρ : ℝ) :
    pspPrimalDualPotential ρ X ys.2 =
      (Fintype.card n : ℝ) * Real.log (Fintype.card n) +
        ρ * Real.log ((Fintype.card n : ℝ) * μ) := by
  have hN : 0 < (Fintype.card n : ℝ) := by positivity
  have hdet : X.det * ys.2.det = μ ^ Fintype.card n := by
    rw [← Matrix.det_mul, h.2.2.2, Matrix.det_smul, Matrix.det_one, mul_one]
  rw [pspPrimalDualPotential, h.trace_gap, hdet, Real.log_pow,
    Real.log_mul hN.ne' h.2.2.1.ne']
  ring

omit [DecidableEq n] [Nonempty n] [Fintype m] in
/-- The primal feasible set of a semidefinite program is closed. -/
theorem pspPrimalFeasible_closed (P : SemidefiniteProgram m n) :
    IsClosed P.primalFeasible := by
  unfold SemidefiniteProgram.primalFeasible
  rw [Set.ofPred_and, Set.ofPred_forall]
  refine Matrix.posSemidef_is_closed.inter (isClosed_iInter fun i ↦ ?_)
  have hI : Continuous (fun X : Matrix n n ℝ ↦ matrixInner (P.A i) X) := by
    unfold matrixInner Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply]
    fun_prop
  exact isClosed_eq hI continuous_const

omit [DecidableEq n] [Nonempty n] [Fintype n] in
/-- The dual feasible set of a semidefinite program is closed. -/
theorem pspDualFeasible_closed (P : SemidefiniteProgram m n) :
    IsClosed P.dualFeasible := by
  let L : (m → ℝ) →ₗ[ℝ] Matrix n n ℝ := Fintype.linearCombination ℝ P.A
  have hL : Continuous (fun ys : (m → ℝ) × Matrix n n ℝ ↦ L ys.1 + ys.2) :=
    (L.continuous_of_finiteDimensional.comp continuous_fst).add continuous_snd
  exact (Matrix.posSemidef_is_closed.preimage continuous_snd).inter
    (isClosed_eq hL continuous_const)

/-- **Corollary 2.15(iii)** of [ye1997interior], optimal closure. For a
strictly feasible semidefinite program with independent constraints and
positive potential weight, every level-set closure contains an optimal triple.

**Reading.** The statement assumes that the constraint matrices are linearly independent, the
assumption of Theorem 1.17, and that $\rho > 0$. -/
theorem corollary_2_15_iii_closure {P : SemidefiniteProgram m n}
    (hA : LinearIndependent ℝ P.A)
    (hp : P.primalInterior.Nonempty) (hd : P.dualInterior.Nonempty)
    {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) :
    (closure (pspPotentialLevelSet P ρ δ) ∩ (P.primalOptimal ×ˢ P.dualOptimal)).Nonempty := by
  let S := pspPotentialLevelSet P ρ δ
  let g : Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ) → ℝ := fun p ↦ (p.1 * p.2.2).trace
  have hb : Bornology.IsBounded S := corollary_2_15_iii_bounded hA hp hd hρ δ
  have hfeas : closure S ⊆ P.primalFeasible ×ˢ P.dualFeasible := by
    apply (pspPrimalFeasible_closed P).prod (pspDualFeasible_closed P) |>.closure_subset_iff.mpr
    exact fun _ h ↦ ⟨⟨h.1.1.posSemidef, h.1.2⟩, ⟨h.2.1.1.posSemidef, h.2.1.2⟩⟩
  have hg : Continuous g := by
    unfold g Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply]
    fun_prop
  have hnn (p) (h : p ∈ closure S) : 0 ≤ g p :=
    (hfeas h).1.1.trace_mul_nonneg (hfeas h).2.1
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ p ∈ S, g p < ε := by
    obtain ⟨μ, hμ, hgap, hpot⟩ := exists_small_central_product (n := n) (δ := δ) hρ hε
    obtain ⟨X, ys, hc⟩ := exists_isPSPCentralPoint hA hp hd hμ
    have hlevel : pspPrimalDualPotential ρ X ys.2 ≤ δ := by
      rw [hc.potential_eq]
      exact hpot
    refine ⟨(X, ys), ⟨hc.1, hc.2.1, hlevel⟩, ?_⟩
    change (X * ys.2).trace < ε
    rwa [hc.trace_gap]
  obtain ⟨⟨X, ys⟩, hxy, hzero⟩ := exists_zero_gap_in_closure hb hg hnn hsmall
  obtain ⟨hX, hys⟩ := hfeas hxy
  have hgap : matrixInner ys.2 X = 0 := by
    rw [matrixInner, hys.1.1.isSymm.eq, trace_mul_comm]
    exact hzero
  have heq : P.primalObjective X = P.dualObjective ys := sub_eq_zero.mp
    ((SemidefiniteProgram.dualityGap_eq_matrixInner hX hys).trans hgap)
  refine ⟨(X, ys), hxy, ?_⟩
  exact ⟨⟨hX, isMinOn_iff.mpr fun Y hY ↦ heq ▸ sdp_weak_duality_theorem_1_18 hY hys⟩,
    ⟨hys, isMaxOn_iff.mpr fun zs hzs ↦ heq ▸ sdp_weak_duality_theorem_1_18 hX hzs⟩⟩

end Ye
