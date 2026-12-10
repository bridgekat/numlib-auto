/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Variational.Inequality.Sensitivity

/-!
# Sensitivity of an isolated variational inequality solution

Section 5.1 of [facchinei2003finite] studies solutions of the VI when the field varies
and the feasible set is fixed. The convergence and quantitative estimates use a
bounded neighborhood of the base solution.
-/

open ConvexAnalysis Filter Metric Set
open scoped Topology

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Equation (5.1.1)** of [facchinei2003finite]. The closure of the neighborhood lies
in the domain and contains exactly the designated solution of the base VI. -/
def equation_5_1_1 (K Ω N : Set E) (F : E → E) (x : E) : Prop :=
  closure N ⊆ Ω ∧ {y | IsVariationalInequalitySolution F 0 0 K y} ∩ closure N = {x}

/-- **Equation (5.1.4)** of [facchinei2003finite]. The Bouligand derivative $D$ at $x$
is strictly positive when paired with a nonzero critical direction. -/
def equation_5_1_4 (K : Set E) (F D : E → E) (x : E) : Prop :=
  ∀ d ∈ criticalConeAt K x (-F x), d ≠ 0 → 0 < inner ℝ (D d) d

private theorem eq_of_mem_closure_of_isSolution {K Ω N : Set E} {F : E → E} {x y : E}
    (h : equation_5_1_1 K Ω N F x) (hy : y ∈ closure N)
    (hvi : IsVariationalInequalitySolution F 0 0 K y) : y = x := by
  have hm : y ∈ {w | IsVariationalInequalitySolution F 0 0 K w} ∩ closure N := ⟨hvi, hy⟩
  rw [h.2] at hm
  exact mem_singleton_iff.1 hm

/-- **Proposition 5.1.2** of [facchinei2003finite]. When the comparison fields converge
uniformly on a bounded localization of an isolated VI solution, every sequence of
comparison solutions in that localization converges to the isolated solution.

The proof on printed page 421 uses boundedness to extract a convergent subsequence.
Boundedness is explicit here. The section assumes that the feasible set is closed. -/
theorem proposition_5_1_2 {K Ω N : Set E} {F : E → E} {H : ℕ → E → E} {x : E} {z : ℕ → E}
    (hK : IsClosed K) (_hconv : Convex ℝ K) (_hΩ : IsOpen Ω) (_hKΩ : K ⊆ Ω)
    (hF : ContinuousOn F Ω) (_hH : ∀ k, ContinuousOn (H k) Ω)
    (_hN : N ∈ 𝓝 x) (hb : Bornology.IsBounded N) (hloc : equation_5_1_1 K Ω N F x)
    (hlim : TendstoUniformlyOn H F atTop N) (hzN : ∀ k, z k ∈ N)
    (hz : ∀ k, IsVariationalInequalitySolution (H k) 0 0 K (z k)) : Tendsto z atTop (𝓝 x) :=
  tendsto_of_isCompact_of_tendstoUniformlyOn_variationalInequalitySolution hK hb.isCompact_closure
    (hF.mono hloc.1) subset_closure (fun _ ↦ eq_of_mem_closure_of_isSolution hloc)
    (Eventually.of_forall hzN) (Eventually.of_forall hz) hlim

/-- **Lemma 5.1.7** of [facchinei2003finite]. On a bounded localization satisfying
(5.1.1), strict critical-cone positivity gives a uniform linear bound in the norm of a
constant field shift. The bound is stated pointwise on the localized solution set.

Boundedness and continuity on the localization's closure are explicit, as used by the
subsequence argument on printed page 426. -/
theorem lemma_5_1_7 {K Ω N : Set E} {F D : E → E} {x : E}
    (hK : IsClosed K) (_hconv : Convex ℝ K) (_hΩ : IsOpen Ω) (_hKΩ : K ⊆ Ω)
    (hFc : ContinuousOn F Ω) (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hF : HasBouligandDerivativeAt F D x) (hpos : equation_5_1_4 K F D x)
    (_hN : IsOpen N) (_hxN : x ∈ N) (hb : Bornology.IsBounded N)
    (hloc : equation_5_1_1 K Ω N F x) :
    ∃ c > 0, ∀ q y, y ∈ closure N → IsVariationalInequalitySolution (fun w ↦ q + F w) 0 0 K y →
      ‖y - x‖ ≤ c * ‖q‖ :=
  exists_pos_norm_sub_le_mul_norm_shift_of_criticalPos hK hb.isCompact_closure (hFc.mono hloc.1)
    hx hF hpos (fun _ ↦ eq_of_mem_closure_of_isSolution hloc)

/-- The quantitative clause of **Corollary 5.1.8** of [facchinei2003finite]. If the field
error is bounded by $\gamma$ on the feasible part of the localization, each perturbed
solution in the closure is within $c\gamma$ of the unperturbed solution. The error estimate
holds for every comparison field and every such $\gamma$. -/
theorem corollary_5_1_8_error_bound {K Ω N : Set E} {F D : E → E} {x : E}
    (hK : IsClosed K) (hFc : ContinuousOn F Ω) (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hF : HasBouligandDerivativeAt F D x) (hpos : equation_5_1_4 K F D x)
    (hb : Bornology.IsBounded N) (hloc : equation_5_1_1 K Ω N F x) :
    ∃ c > 0, ∀ (G : E → E) (γ : ℝ), (∀ y ∈ K ∩ closure N, ‖G y - F y‖ ≤ γ) →
      ∀ y ∈ closure N, IsVariationalInequalitySolution G 0 0 K y → ‖y - x‖ ≤ c * γ := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_norm_sub_le_mul_norm_fieldError_of_criticalPos hK
    hb.isCompact_closure (hFc.mono hloc.1) hx hF hpos (fun _ ↦ eq_of_mem_closure_of_isSolution hloc)
  refine ⟨c, hc, fun G γ hγ y hy hvi ↦ (hbound G y hy hvi).trans ?_⟩
  have hyK := (isVariationalInequalitySolution_zero_zero_iff.mp hvi).1
  exact mul_le_mul_of_nonneg_left (hγ y ⟨hyK, hy⟩) hc.le

end FacchineiPang.Chapter05
