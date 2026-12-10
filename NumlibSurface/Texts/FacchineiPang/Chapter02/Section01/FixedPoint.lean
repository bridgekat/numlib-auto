/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Convex.KakutaniFixedPoint
import Numlib.Nonlinear.FixedPoint
import Numlib.ThirdParty.FixedPoint.Brouwer

/-!
# Fixed-point theorems and contraction iteration

Sections 2.1.4–2.1.5 of [facchinei2003finite] give fixed-point existence for continuous maps of
compact convex sets and convergence of successive iteration for contractions on closed sets.
-/

namespace FacchineiPang.Chapter02

open Filter Set
open scoped Topology

/-- **Theorem 2.1.18** of [facchinei2003finite]. Every continuous self-map of a nonempty compact
convex Euclidean set has a fixed point. -/
theorem theorem_2_1_18 {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : Convex ℝ C) (hc : IsCompact C) (hne : C.Nonempty) (Φ : C(C, C)) :
    ∃ x : C, Function.IsFixedPt Φ x :=
  Numlib.FixedPoint.brouwer_fixed_point_isFixedPt C hC hc hne Φ

/-- **Theorem 2.1.19** of [facchinei2003finite]. A closed-graph multifunction on a nonempty
compact convex Euclidean set has a fixed point when its values are nonempty closed convex
subsets of the set. -/
theorem theorem_2_1_19 {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : Convex ℝ C) (hc : IsCompact C) (hne : C.Nonempty)
    {Φ : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x) ∧ Φ x ⊆ C)
    (hg : IsClosed {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      p.1 ∈ C ∧ p.2 ∈ Φ p.1}) :
    ∃ x ∈ C, x ∈ Φ x :=
  exists_mem_multifunction_of_isClosed_graph hne hc hC hΦ hg

/-- **Algorithm 2.1.20** of [facchinei2003finite]. The successive iterates start at $x^0$ and
apply $G$ once per step. After reaching a fixed point, the sequence is constant. -/
abbrev algorithm_2_1_20 {E : Type*} (G : E → E) (x₀ : E) (k : ℕ) : E :=
  G^[k] x₀

/-- **Theorem 2.1.21** of [facchinei2003finite]. A contraction on a nonempty closed set has a
unique fixed point. Every successive iteration starting in the set converges to it and obeys
the geometric bound from the initial residual. This statement permits any complete norm. -/
theorem theorem_2_1_21 {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {Ω : Set E} (hne : Ω.Nonempty) (hΩ : IsClosed Ω)
    {G : E → E} (hG : MapsTo G Ω Ω) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hη : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖G x - G y‖ ≤ η * ‖x - y‖) :
    ∃! x, (x ∈ Ω ∧ G x = x) ∧
      ∀ x₀ ∈ Ω, Tendsto (algorithm_2_1_20 G x₀) atTop (𝓝 x) ∧
        ∀ k : ℕ, 1 ≤ k →
          ‖algorithm_2_1_20 G x₀ k - x‖ ≤ η ^ k / (1 - η) * ‖x₀ - G x₀‖ := by
  have hdist : ∀ x ∈ Ω, ∀ y ∈ Ω, dist (G x) (G y) ≤ η * dist x y := by
    simpa only [dist_eq_norm] using hη
  obtain ⟨x, ⟨hx, hGx⟩, huniq⟩ :=
    exists_unique_fixedPoint_of_mapsTo hΩ hne hG hη₀.le hη₁ hdist
  refine ⟨x, ⟨⟨hx, hGx⟩, fun x₀ hx₀ => ?_⟩, fun y hy => huniq y hy.1⟩
  have hbound k : ‖algorithm_2_1_20 G x₀ k - x‖ ≤ η ^ k / (1 - η) * ‖x₀ - G x₀‖ := by
    simpa only [dist_eq_norm, norm_sub_rev (G x₀) x₀] using
      dist_iterate_le_of_mapsTo hΩ hG hη₀.le hη₁ hdist hx hGx hx₀ k
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hbound ?_),
    fun k _ => hbound k⟩
  simpa only [zero_div, zero_mul] using
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hη₀.le hη₁).div_const (1 - η)).mul_const
      ‖x₀ - G x₀‖)

end FacchineiPang.Chapter02
