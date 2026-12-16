/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.ConeExistence
import Numlib.Topology.Degree.Index

/-!
# Indices of homogeneous product complementarity problems

A semicopositive problem with trivial kernel deforms to the identity
without introducing nonzero solutions. The induced homotopies normalize
the natural and normal indices.
-/

open Bornology Metric Set

namespace ProductVI

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

local notation "V" => PiLp 2 E
local notation "D(" K ")" => (feasibleCone K : Set V)

/-- At a semicopositive product cone with trivial homogeneous kernel, both local
indices at the origin equal one for every Brouwer degree assignment. -/
theorem IsSemicopositiveOn.index_eq_one_of_isRZero
    {K : ∀ i, PointedCone ℝ (E i)} {A : V →ₗ[ℝ] V}
    (hA : IsSemicopositiveOn A D(K)) (hcl : ∀ i, IsClosed (K i : Set (E i)))
    (hR : AffineVI.IsRZero D(K) A) (d : BrouwerDegree V) :
    d.index (variationalInequalityNaturalMap D(K) A) 0 = 1 ∧
      d.index (variationalInequalityNormalMap D(K) A) 0 = 1 := by
  let := FiniteDimensional.completeSpace ℝ V
  have hzero : (0 : V) ∈ D(K) := (feasibleCone K).zero_mem
  have hne : D(K).Nonempty := ⟨0, hzero⟩
  have hc : Convex ℝ D(K) := convex_feasible fun i => (K i : ConvexCone ℝ (E i)).convex
  have hDcl : IsClosed D(K) := isClosed_feasible hcl
  let G (t : ℝ) (x : V) := t • A x + (1 - t) • x
  have hG₀ (t : ℝ) : G t 0 = 0 := by simp [G]
  have hG₁ (y : V) : G 1 y = A y := by simp [G]
  have hGstart (y : V) : G 0 y = y := by simp [G]
  have hhom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : V) :
      IsVariationalInequalitySolution (G t) 0 0 D(K) x ↔ x = 0 := by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · by_cases ht1 : t = 1
      · subst t
        have he : x ∈ AffineVI.kernel D(K) A := by
          change IsVariationalInequalitySolution A 0 0 (AffineVI.rayDirections D(K)) x
          rw [AffineVI.rayDirections_coe_pointedCone (feasibleCone K) hDcl]
          simpa only [funext hG₁] using hx
        exact mem_singleton_iff.mp (hR ▸ he)
      · by_contra hx0
        obtain ⟨i, hi, hp⟩ := hA (isVariationalInequalitySolution_zero_zero_iff.mp hx).1 hx0
        have htst := (isVariationalInequalitySolution_zero_zero_pi_iff.mp hx i).2
          0 (by simpa only [PiLp.zero_apply] using hzero i)
        rw [zero_sub, inner_neg_right, neg_nonneg] at htst
        simp only [G, PiLp.add_apply, PiLp.smul_apply, inner_add_left,
          real_inner_smul_left] at htst
        have hp' := mul_nonneg ht.1 hp
        have hpos := mul_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)) (real_inner_self_pos.mpr hi)
        linarith only [htst, hp', hpos]
    · subst x
      exact isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hzero, fun y _ => by simp [hG₀]⟩
  let P := bestApprox D(K)
  have hP₀ : P 0 = 0 := bestApprox_eq_self_of_mem hc hzero
  have hPc : Continuous P := (lipschitzWith_bestApprox hne hDcl hc).continuous
  have hGc (w : ℝ × V → V) (hw : Continuous w) :
      Continuous (fun p : ℝ × V => G p.1 (w p)) :=
    (continuous_fst.smul (A.continuous_of_finiteDimensional.comp hw)).add
      ((continuous_const.sub continuous_fst).smul hw)
  let Hnat (p : ℝ × V) := variationalInequalityNaturalMap D(K) (G p.1) p.2
  let Hnor (p : ℝ × V) := variationalInequalityNormalMap D(K) (G p.1) p.2
  have hnc : Continuous Hnat :=
    continuous_snd.sub (hPc.comp (continuous_snd.sub (hGc Prod.snd continuous_snd)))
  have hoc : Continuous Hnor :=
    ((hGc (P ∘ Prod.snd) (hPc.comp continuous_snd)).add continuous_snd).sub
      (hPc.comp continuous_snd)
  have hnat₀ (x : V) : Hnat (0, x) = x - 0 := by
    change x - P (x - G 0 x) = x - 0
    rw [hGstart, sub_self, hP₀]
  have hnor₀ (x : V) : Hnor (0, x) = x - 0 := by
    change G 0 (P x) + x - P x = x - 0
    rw [hGstart]
    abel
  have hnat (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : V) :
      Hnat (t, x) = 0 ↔ x = 0 :=
    (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hDcl hc).symm.trans (hhom t ht x)
  have hnor (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : V) :
      Hnor (t, x) = 0 ↔ x = 0 := by
    change variationalInequalityNormalMap D(K) (G t) x = 0 ↔ _
    rw [variationalInequalityNormalMap_eq_zero_iff hne hDcl hc, hhom t ht]
    refine ⟨fun ⟨hp, hx⟩ => ?_, fun hx => ?_⟩
    · simpa only [hp, hG₀, sub_zero] using hx
    · subst x
      change P 0 = 0 ∧ (0 : V) = P 0 - G t (P 0)
      simp only [hP₀, hG₀, sub_zero, and_self]
  have hball : (0 : V) ∈ ball 0 1 := mem_ball_self one_pos
  have hn := d.isolatingNeighborhood_and_index_eq_one_of_homotopy isOpen_ball isBounded_ball
    hball hnc.continuousOn (fun t ht x _ => hnat t ht x) hnat₀
  have ho := d.isolatingNeighborhood_and_index_eq_one_of_homotopy isOpen_ball isBounded_ball
    hball hoc.continuousOn (fun t ht x _ => hnor t ht x) hnor₀
  have heG := funext hG₁
  simpa only [Hnat, Hnor, heG] using And.intro hn.2 ho.2

end ProductVI
