/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.KKTGraph
import Numlib.Analysis.Convex.Function
import Numlib.Analysis.Convex.Recession.Function
import Numlib.Analysis.Calculus.VectorField.Gradient
import Numlib.Analysis.Normed.Module.Homogeneous
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Coercivity of the free variables in the KKT graph
-/

open Set Metric Bornology ConvexAnalysis
open scoped Gradient

namespace Complementarity.InteriorPoint

variable {ι X U : Type*} [Fintype ι]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × X × U

/-- The primal constraint set with relaxed inequality and equality bounds. -/
def relaxedKKTFeasible (g : ι → X → ℝ) (A : X →ₗ[ℝ] U) (b : U)
    (c : ι → ℝ) (η : ℝ) : Set X :=
  {x | (∀ i, g i x ≤ c i) ∧ ‖A x + b‖ ≤ η}

omit [Fintype ι] [FiniteDimensional ℝ U] in
/-- If the feasible set is bounded and nonempty, every relaxed primal
level set is bounded. -/
theorem isBounded_relaxedKKTFeasible_of_isBounded [Finite ι] (g : ι → X → ℝ) (A : X →ₗ[ℝ] U)
    (b : U) (hgc : ∀ i, Continuous (g i)) (hgv : ∀ i, ConvexOn ℝ univ (g i))
    (hK : IsBounded (relaxedKKTFeasible g A b 0 0))
    (hne : (relaxedKKTFeasible g A b 0 0).Nonempty) (c : ι → ℝ) (η : ℝ) :
    IsBounded (relaxedKKTFeasible g A b c η) := by
  let := Fintype.ofFinite ι
  let φ (x : X) := ‖A x + b‖ + ∑ i, max (g i x) 0
  have hφc : Continuous φ :=
    (A.continuous_of_finiteDimensional.add continuous_const).norm.add
      (continuous_finsetSum _ fun i _ => (hgc i).max continuous_const)
  have hnorm : ConvexOn ℝ univ (fun x : X => ‖A x + b‖) := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
    have hb' : s • b + t • b = b := by rw [← add_smul, hst, one_smul]
    have he : A (s • x + t • y) + b = s • (A x + b) + t • (A y + b) := by
      simp only [map_add, map_smul, smul_add]
      calc
        _ = s • A x + t • A y + (s • b + t • b) := by rw [hb']
        _ = _ := by abel
    change ‖A (s • x + t • y) + b‖ ≤ s * ‖A x + b‖ + t * ‖A y + b‖
    rw [he]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
  have hφ : ConvexOn ℝ univ φ := hnorm.add
    (ConvexOn.sum convex_univ fun i _ => (hgv i).sup (convexOn_const 0 convex_univ))
  have hzero : {x | ((φ x : ℝ) : EReal) ≤ ((0 : ℝ) : EReal)} = relaxedKKTFeasible g A b 0 0 := by
    ext x
    change ((φ x : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) ↔ _
    rw [EReal.coe_le_coe_iff]
    change _ ↔ (∀ i, g i x ≤ 0) ∧ ‖A x + b‖ ≤ 0
    constructor
    · intro hx
      have hsum : 0 ≤ ∑ i, max (g i x) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      refine ⟨fun i => ?_, by dsimp [φ] at hx; linarith only [hx, hsum]⟩
      have hi := Finset.single_le_sum (fun j _ => le_max_right (g j x) 0) (Finset.mem_univ i)
      dsimp [φ] at hx
      linarith only [hi, hx, norm_nonneg (A x + b), le_max_left (g i x) 0]
    · rintro ⟨h, hn⟩
      simpa only [φ, max_eq_right (h _), Finset.sum_const_zero, add_zero] using hn
  let β : ℝ := η + ∑ i, max (c i) 0
  let S := {x | ((φ x : ℝ) : EReal) ≤ (β : EReal)}
  have hs : relaxedKKTFeasible g A b c η ⊆ S := by
    intro x hx
    exact EReal.coe_le_coe_iff.mpr
      (add_le_add hx.2 (Finset.sum_le_sum fun i _ => max_le_max_right _ (hx.1 i)))
  by_cases hS : S.Nonempty
  · exact (isBounded_setOf_le (α := 0) (β := β) hφ.convexFn_coe
      (lowerSemicontinuous_iff_isClosed_epi.mp
        (continuous_coe_real_ereal.comp hφc).lowerSemicontinuous)
      (by rw [hzero]; exact hne) (by rw [hzero]; exact hK) hS).subset hs
  · rw [not_nonempty_iff_eq_empty] at hS
    exact isBounded_empty.subset (hS ▸ hs)

set_option maxHeartbeats 500000 in
-- Elaborating the free-block bound unfolds nested finite-product norms.
/-- The KKT map is coercive in its free variables when the primal feasible
set is nonempty and bounded and the equality adjoint is injective. -/
theorem isFreeBlockCoerciveOn_kktField {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (b : U) (hF : Continuous F) (hgv : ∀ i, ConvexOn ℝ univ (g i))
    (hgd : ∀ i, ContDiff ℝ 1 (g i)) (hA : Function.Injective A.adjoint)
    (hK : IsBounded (relaxedKKTFeasible g A b 0 0))
    (hne : (relaxedKKTFeasible g A b 0 0).Nonempty) :
    IsFreeBlockCoerciveOn (kktField F g A b) (nonnegPairs ι) := by
  intro R
  obtain ⟨B, hB⟩ := (isBounded_relaxedKKTFeasible_of_isBounded g A b
    (fun i => (hgd i).continuous) hgv hK hne (fun _ => R) R).exists_norm_le
  let T (p : V × X) := F p.2 + ∑ i, p.1 i • ∇ (g i) p.2
  have hgrad (i : ι) : Continuous (gradient (g i)) := by
    change Continuous (fun x => (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ (g i) x))
    exact (InnerProductSpace.toDual ℝ X).symm.continuous.comp
      ((hgd i).continuous_fderiv one_ne_zero)
  have hT : Continuous T := by
    unfold T
    refine (hF.comp continuous_snd).add (continuous_finsetSum _ fun i _ => ?_)
    exact ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp continuous_fst).smul
      ((hgrad i).comp continuous_snd)
  obtain ⟨M, hM⟩ := (((isCompact_closedBall (0 : V) R).prod
    (isCompact_closedBall (0 : X) B)).image hT).isBounded.exists_norm_le
  obtain ⟨δ, hδ, hδA⟩ := exists_pos_mul_norm_le_norm_of_homogeneous
    A.adjoint.continuous_of_finiteDimensional (fun r _ y => map_smul A.adjoint r y)
    (fun y hy hy0 => hy (hA (hy0.trans A.adjoint.map_zero.symm)))
  refine isBounded_iff_forall_norm_le.mpr ⟨max R (max B ((R + M) / δ)), fun p hp => ?_⟩
  let H := kktField F g A b p
  have hs : ‖H.snd‖ ≤ R := (WithLp.norm_snd_le _ H).trans hp.2.2
  have hr : ‖H.fst‖ ≤ R := (WithLp.norm_fst_le _ H).trans hp.2.2
  have hx : p.2.2.1 ∈ relaxedKKTFeasible g A b (fun _ => R) R := by
    refine ⟨fun i => ?_, (WithLp.norm_snd_le _ H.snd).trans hs⟩
    have hi : g i p.2.2.1 ≤ H.fst i := le_add_of_nonneg_left (hp.1.2 i)
    exact hi.trans ((le_abs_self _).trans ((PiLp.norm_apply_le H.fst i).trans hr))
  have hxB : ‖p.2.2.1‖ ≤ B := hB _ hx
  have hLambda : ‖p.1‖ ≤ R := (le_max_left _ _).trans hp.2.1
  have hw : ‖p.2.1‖ ≤ R := (le_max_right _ _).trans hp.2.1
  have ht : ‖T (p.1, p.2.2.1)‖ ≤ M := hM _
    ⟨(p.1, p.2.2.1), ⟨mem_closedBall_zero_iff.mpr hLambda, mem_closedBall_zero_iff.mpr hxB⟩, rfl⟩
  have hstat : ‖T (p.1, p.2.2.1) + A.adjoint p.2.2.2‖ ≤ R :=
    (WithLp.norm_fst_le _ H.snd).trans hs
  have hmu : ‖p.2.2.2‖ ≤ (R + M) / δ := by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_comm]
    refine (hδA _).trans ?_
    have hh := norm_sub_le (T (p.1, p.2.2.1) + A.adjoint p.2.2.2) (T (p.1, p.2.2.1))
    rw [add_sub_cancel_left] at hh
    exact hh.trans (add_le_add hstat ht)
  change max ‖p.1‖ (max ‖p.2.1‖ (max ‖p.2.2.1‖ ‖p.2.2.2‖)) ≤ _
  exact max_le (hLambda.trans (le_max_left _ _))
    (max_le (hw.trans (le_max_left _ _)) ((max_le_max hxB hmu).trans (le_max_right _ _)))

end Complementarity.InteriorPoint
