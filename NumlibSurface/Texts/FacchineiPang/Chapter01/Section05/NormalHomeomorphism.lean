/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Projection
import Numlib.Topology.Order.OpenImage

/-!
# Homeomorphism and unique solvability for normal maps

Proposition 1.5.11 states arbitrary operators in its hypothesis, while its
proof uses continuity on the feasible set. The translation equivalence holds
for bijections without continuity. On the real line, a continuous injection
is open, giving the homeomorphism result once the continuity is included.
-/

open Set Filter
open scoped Topology

namespace FacchineiPang.Chapter01

section NormalMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {K : Set E} {F : E → E}

/-- The forward direction of Proposition 1.5.11. Every translated variational
inequality has a unique solution if its normal map is a homeomorphism. -/
theorem proposition_1_5_11_forward (hK : K.Nonempty) (hcl : IsClosed K) (hc : Convex ℝ K)
    (h : IsHomeomorph (variationalInequalityNormalMap K F)) :
    ∀ q, ∃! x, IsVariationalInequalitySolution (fun y => q + F y) 0 0 K x :=
  (variationalInequalityNormalMap_bijective_iff hK hcl hc).mp h.bijective

/-- The converse of Proposition 1.5.11 with the continuity and open-image
conditions explicit. -/
theorem proposition_1_5_11_of_open_image (hK : K.Nonempty) (hcl : IsClosed K) (hc : Convex ℝ K)
    (hf : ContinuousOn F K)
    (hopen : Continuous (variationalInequalityNormalMap K F) →
      Function.Injective (variationalInequalityNormalMap K F) →
      IsOpenMap (variationalInequalityNormalMap K F)) :
    IsHomeomorph (variationalInequalityNormalMap K F) ↔
      ∀ q, ∃! x, IsVariationalInequalitySolution (fun y => q + F y) 0 0 K x := by
  refine ⟨proposition_1_5_11_forward hK hcl hc, fun h => ?_⟩
  have hp := (lipschitzWith_bestApprox hK hcl hc).continuous
  have hg : Continuous (fun z => F (bestApprox K z)) := by
    rw [← continuousOn_univ]
    exact hf.comp hp.continuousOn (fun z _ => bestApprox_mem hK hcl hc z)
  have hcon : Continuous (variationalInequalityNormalMap K F) := (hg.add continuous_id).sub hp
  have hb := (variationalInequalityNormalMap_bijective_iff hK hcl hc).mpr h
  exact ⟨hcon, hopen hcon hb.1, hb⟩

end NormalMap

/-- Proposition 1.5.11 on the real line with the operator continuity
required by the source proof. -/
theorem proposition_1_5_11_line {K : Set ℝ} {F : ℝ → ℝ}
    (hK : K.Nonempty) (hcl : IsClosed K) (hc : Convex ℝ K) (hf : ContinuousOn F K) :
    IsHomeomorph (variationalInequalityNormalMap K F) ↔
      ∀ q, ∃! x, IsVariationalInequalitySolution (fun y => q + F y) 0 0 K x :=
  proposition_1_5_11_of_open_image hK hcl hc hf
    (fun hF hI _ hU => hF.continuousOn.isOpen_image_of_injOn_order hU hI.injOn)

/-- The printed converse fails for arbitrary operators. Swapping zero
and one leaves every translated variational inequality uniquely solvable
on the whole real line, with a discontinuity of the normal map at zero. -/
theorem proposition_1_5_11_counterexample :
    ∃ F : ℝ → ℝ,
      (∀ q, ∃! x, IsVariationalInequalitySolution (fun y => q + F y) 0 0 univ x) ∧
      ¬ IsHomeomorph (variationalInequalityNormalMap univ F) := by
  classical
  let e := Equiv.swap (0 : ℝ) 1
  have he : variationalInequalityNormalMap univ e = e := by
    funext t
    rw [variationalInequalityNormalMap, bestApprox_eq_self_of_mem convex_univ (mem_univ t),
      add_sub_cancel_right]
  refine ⟨e, (variationalInequalityNormalMap_bijective_iff
    univ_nonempty isClosed_univ convex_univ).mp (he.symm ▸ e.bijective), ?_⟩
  rw [he]
  intro h
  let u (k : ℕ) := -(1 / ((k : ℝ) + 1))
  have hu : Tendsto u atTop (𝓝 0) := by
    have hq : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [u, neg_zero] using hq.neg
  have hu' (k : ℕ) : e (u k) = u k := by
    have hneg : u k < 0 := by dsimp only [u]; exact neg_lt_zero.mpr (by positivity)
    exact Equiv.swap_apply_of_ne_of_ne hneg.ne (hneg.trans zero_lt_one).ne
  have h1 : Tendsto (e ∘ u) atTop (𝓝 1) := by
    simpa only [e, Equiv.swap_apply_left] using h.continuous.continuousAt.tendsto.comp hu
  have h0 : Tendsto (e ∘ u) atTop (𝓝 0) := hu.congr fun k => (hu' k).symm
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

end FacchineiPang.Chapter01
