/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section05.SemidefiniteCentralConvergence

/-!
# Ye, Section 2.5.3: Convergence of semidefinite central pairs with dependent constraints

This module proves Corollary 2.20(iii) of [ye1997interior] as printed, for the pairs
$(X(\mu), S(\mu))$ of the semidefinite central path. The constraint matrices need not be linearly
independent: redundant constraints are dropped before `Ye.corollary_2_20_iii` is applied. As
$\mu \to 0^+$ the pair converges to a primal and dual optimal pair of maximal rank.

## Main results

* Corollary 2.20(iii), `Ye.corollary_2_20_iii_pairs`: the central pairs converge to an optimal
  pair of maximal rank.
-/

open Filter Set Topology Matrix
open scoped Matrix Matrix.Norms.Elementwise

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Corollary 2.20(iii)** of [ye1997interior], in primal and dual slack
coordinates. Redundant equality constraints can be dropped before applying
the convergence theorem, because the reduced program has the same feasible
matrices and the same feasible dual slacks. -/
theorem corollary_2_20_iii_pairs {P : SemidefiniteProgram m n}
    {p : ℝ → Matrix n n ℝ × Matrix n n ℝ} {y : ℝ → m → ℝ}
    (hp : ∀ μ > 0, IsPSPCentralPoint P μ (p μ).1 (y μ, (p μ).2)) :
    ∃ a, Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 a) ∧ a.1 ∈ P.primalOptimal ∧
      (∃ u : m → ℝ, (u, a.2) ∈ P.dualOptimal) ∧
      (∀ Y ∈ P.primalOptimal, Y.rank ≤ a.1.rank) ∧
      ∀ zs ∈ P.dualOptimal, zs.2.rank ≤ a.2.rank := by
  classical
  obtain ⟨k, i, hi, hspan, hAi⟩ := exists_linearIndependent' ℝ P.A
  let : Finite k := Finite.of_injective i hi
  let : Fintype k := Fintype.ofFinite k
  let Q : SemidefiniteProgram k n :=
    ⟨P.A ∘ i, P.b ∘ i, P.C, fun j ↦ P.symm_A (i j), P.symm_C⟩
  have h₁ := hp 1 zero_lt_one
  let X₀ := (p 1).1
  have hX₀ : X₀ ∈ P.primalFeasible := ⟨h₁.1.1.posSemidef, h₁.1.2⟩
  have hprimal (X : Matrix n n ℝ) :
      (∀ j, matrixInner (Q.A j) X = Q.b j) ↔
        ∀ j, matrixInner (P.A j) X = P.b j := by
    refine ⟨fun hX j ↦ ?_, fun hX j ↦ hX (i j)⟩
    have hmem : P.A j ∈ Submodule.span ℝ (range Q.A) :=
      hspan.symm ▸ Submodule.subset_span (mem_range_self j)
    have heq (D : Matrix n n ℝ) (hD : D ∈ Submodule.span ℝ (range Q.A)) :
        matrixInner D X = matrixInner D X₀ := by
      induction hD using Submodule.span_induction with
      | mem D hD =>
        obtain ⟨j, rfl⟩ := hD
        exact (hX j).trans (hX₀.2 (i j)).symm
      | zero => simp [matrixInner]
      | add D E _ _ hD hE =>
        simp only [matrixInner, transpose_add, add_mul, trace_add] at hD hE ⊢
        rw [hD, hE]
      | smul r D _ hD =>
        simp only [matrixInner, transpose_smul, Matrix.smul_mul, trace_smul] at hD ⊢
        rw [hD]
    exact (heq _ hmem).trans (hX₀.2 j)
  have hPrimalFeas (X : Matrix n n ℝ) : X ∈ Q.primalFeasible ↔ X ∈ P.primalFeasible :=
    and_congr_right fun _ ↦ hprimal X
  have hPrimalOpt (X : Matrix n n ℝ) : X ∈ Q.primalOptimal ↔ X ∈ P.primalOptimal := by
    have heq : Q.primalFeasible = P.primalFeasible := Set.ext hPrimalFeas
    unfold SemidefiniteProgram.primalOptimal
    rw [heq]
    rfl
  have hdual (S : Matrix n n ℝ) :
      (∃ u : k → ℝ, (∑ j, u j • Q.A j) + S = Q.C) ↔
        ∃ v : m → ℝ, (∑ j, v j • P.A j) + S = P.C := by
    have heq := hspan
    change Submodule.span ℝ (range Q.A) = Submodule.span ℝ (range P.A) at heq
    rw [← Fintype.range_linearCombination, ← Fintype.range_linearCombination] at heq
    simp_rw [← eq_sub_iff_add_eq]
    exact Set.ext_iff.mp
      (congrArg (fun M : Submodule ℝ (Matrix n n ℝ) ↦ (M : Set _)) heq) (P.C - S)
  have hdualLift (S : Matrix n n ℝ) (hS : S.PosSemidef) :
      (∃ u : k → ℝ, (u, S) ∈ Q.dualFeasible) ↔
        ∃ v : m → ℝ, (v, S) ∈ P.dualFeasible := by
    change (∃ u : k → ℝ, S.PosSemidef ∧ _) ↔ (∃ v : m → ℝ, S.PosSemidef ∧ _)
    simpa only [hS, true_and] using hdual S
  have hDualObj {S : Matrix n n ℝ} {u : k → ℝ} {v : m → ℝ}
      (hu : (u, S) ∈ Q.dualFeasible) (hv : (v, S) ∈ P.dualFeasible) :
      Q.dualObjective (u, S) = P.dualObjective (v, S) := by
    have hq := SemidefiniteProgram.dualityGap_eq_matrixInner ((hPrimalFeas X₀).mpr hX₀) hu
    have hs := SemidefiniteProgram.dualityGap_eq_matrixInner hX₀ hv
    exact sub_right_injective (show Q.primalObjective X₀ - Q.dualObjective (u, S) =
      Q.primalObjective X₀ - P.dualObjective (v, S) from hq.trans hs.symm)
  have hDualOpt (S : Matrix n n ℝ) :
      (∃ u : k → ℝ, (u, S) ∈ Q.dualOptimal) ↔
        ∃ v : m → ℝ, (v, S) ∈ P.dualOptimal := by
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨v, hv⟩ := (hdualLift S hu.1.1).mp ⟨u, hu.1⟩
      refine ⟨v, hv, isMaxOn_iff.mpr ?_⟩
      rintro ⟨w, T⟩ hw
      obtain ⟨u', hu'⟩ := (hdualLift T hw.1).mpr ⟨w, hw⟩
      exact (hDualObj hu' hw).symm.le.trans
        ((isMaxOn_iff.mp hu.2 (u', T) hu').trans (hDualObj hu.1 hv).le)
    · rintro ⟨v, hv⟩
      obtain ⟨u, hu⟩ := (hdualLift S hv.1.1).mpr ⟨v, hv.1⟩
      refine ⟨u, hu, isMaxOn_iff.mpr ?_⟩
      rintro ⟨w, T⟩ hw
      obtain ⟨v', hv'⟩ := (hdualLift T hw.1).mp ⟨w, hw⟩
      exact (hDualObj hw hv').le.trans
        ((isMaxOn_iff.mp hv.2 (v', T) hv').trans (hDualObj hu hv.1).symm.le)
  have hcy (μ : ℝ) (hμ : 0 < μ) :
      ∃ u : k → ℝ, IsPSPCentralPoint Q μ (p μ).1 (u, (p μ).2) := by
    have hc := hp μ hμ
    obtain ⟨u, hu⟩ := (hdual (p μ).2).mpr ⟨y μ, hc.2.1.2⟩
    exact ⟨u, ⟨hc.1.1, (hprimal (p μ).1).mpr hc.1.2⟩,
      ⟨hc.2.1.1, hu⟩, hμ, hc.2.2.2⟩
  let q (μ : ℝ) : Matrix n n ℝ × ((k → ℝ) × Matrix n n ℝ) :=
    ((p μ).1, if hμ : 0 < μ then (hcy μ hμ).choose else 0, (p μ).2)
  have hq (μ : ℝ) (hμ : 0 < μ) : IsPSPCentralPoint Q μ (q μ).1 (q μ).2 := by
    simpa only [q, dite_eq_left hμ] using (hcy μ hμ).choose_spec
  obtain ⟨a, hlim, ha, hs, hXrank, hSrank⟩ := corollary_2_20_iii hAi hq
  have hproj : Continuous
      (fun a : Matrix n n ℝ × ((k → ℝ) × Matrix n n ℝ) ↦ (a.1, a.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  refine ⟨(a.1, a.2.2), hproj.continuousAt.tendsto.comp hlim, (hPrimalOpt a.1).mp ha,
    (hDualOpt a.2.2).mp ⟨a.2.1, by simpa only [Prod.eta] using hs⟩, ?_, ?_⟩
  · exact fun Y hY ↦ hXrank Y ((hPrimalOpt Y).mpr hY)
  · intro zs hzs
    obtain ⟨u, hu⟩ := (hDualOpt zs.2).mpr ⟨zs.1, by simpa only [Prod.eta] using hzs⟩
    exact hSrank (u, zs.2) hu

end Ye
