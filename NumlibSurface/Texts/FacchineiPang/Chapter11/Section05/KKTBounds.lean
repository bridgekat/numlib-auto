/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.KKTCoercivity
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Bounds

/-!
# Bounds in the KKT interior-point convergence theorems
-/

open Set Bornology Metric InnerProductSpace Complementarity Complementarity.InteriorPoint
open scoped Gradient RealInnerProductSpace

namespace FacchineiPang.Chapter11

variable {ι X U : Type*} [Fintype ι]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × X × U

omit [Fintype ι] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
private theorem continuous_inequalityVector {g : ι → X → ℝ} (hg : ∀ i, Continuous (g i)) :
    Continuous (fun x : X => (WithLp.toLp 2 (fun i => g i x) : V)) :=
  (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp (continuous_pi hg)

omit [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] in
private theorem isBounded_primalSlack_level {g : ι → X → ℝ} {h : X → U}
    (hg : ∀ i, Continuous (g i))
    (hBD : ∀ (u : ι → ℝ) (η : ℝ), IsBounded {x | (∀ i, g i x ≤ u i) ∧ ‖h x‖ ≤ η})
    (R : ℝ) :
    IsBounded {p : X × V | p.2 ∈ nonnegOrthant ι ∧
      ‖p.2 + WithLp.toLp 2 (fun i => g i p.1)‖ ≤ R ∧ ‖h p.1‖ ≤ R} := by
  obtain ⟨M, hM⟩ := (hBD (fun _ => R) R).exists_norm_le
  let T (x : X) : V := WithLp.toLp 2 (fun i => g i x)
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall (0 : X) M).image
      (continuous_inequalityVector hg)).isBounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨max M (R + B), fun p hp => ?_⟩
  have hx : ‖p.1‖ ≤ M := by
    apply hM _ ⟨?_, hp.2.2⟩
    intro i
    have hi : g i p.1 ≤ (p.2 + T p.1) i := le_add_of_nonneg_left (hp.1 i)
    exact hi.trans ((le_abs_self _).trans ((PiLp.norm_apply_le _ i).trans hp.2.1))
  have ht : ‖T p.1‖ ≤ B := hB _ ⟨p.1, mem_closedBall_zero_iff.mpr hx, rfl⟩
  have hw : ‖p.2‖ ≤ R + B := by
    have h := norm_sub_le (p.2 + T p.1) (T p.1)
    rw [add_sub_cancel_right] at h
    exact h.trans (add_le_add hp.2.1 ht)
  exact max_le (hx.trans (le_max_left _ _)) (hw.trans (le_max_right _ _))

omit [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] in
/-- The bounded-output implication in Theorem 11.5.11(c) of
[facchinei2003finite]. The bound applies to nonlinear equality functions. -/
theorem theorem_11_5_11_c_of_bounded_residual {g : ι → X → ℝ} {h : X → U}
    (hg : ∀ i, Continuous (g i))
    (hBD : ∀ (u : ι → ℝ) (η : ℝ), IsBounded {x | (∀ i, g i x ≤ u i) ∧ ‖h x‖ ≤ η})
    {x : ℕ → X} {w : ℕ → V} (hw : ∀ k, w k ∈ nonnegOrthant ι)
    (hslack : IsBounded (range (fun k => w k + WithLp.toLp 2 (fun i => g i (x k)))))
    (heq : IsBounded (range (h ∘ x))) :
    IsBounded (range (fun k => (x k, w k))) := by
  obtain ⟨S, hS⟩ := hslack.exists_norm_le
  obtain ⟨T, hT⟩ := heq.exists_norm_le
  apply (isBounded_primalSlack_level hg hBD (max S T)).subset
  rintro _ ⟨k, rfl⟩
  exact ⟨hw k, (hS _ (mem_range_self k)).trans (le_max_left _ _),
    (hT _ (mem_range_self k)).trans (le_max_right _ _)⟩

set_option maxHeartbeats 500000 in
-- Elaborating the KKT residual uses the norms of two nested L² products.
/-- The bounded-output implication in Theorem 11.5.12 of
[facchinei2003finite]. With a strict feasible point, uniform output bounds
control the primal variables, slacks, and both multiplier blocks. -/
theorem theorem_11_5_12_bounded_levels {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (b : U) (hF : Continuous F)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hd : ∀ i, ContDiff ℝ 1 (g i))
    (hA : Function.Injective A.adjoint)
    (hK : IsBounded (relaxedKKTFeasible g A b 0 0))
    (hstrict : ∃ a, A a + b = 0 ∧ ∀ i, g i a < 0) (R : ℝ) :
    IsBounded {p ∈ domain ι (X × U) | A p.2.2.1 + b = 0 ∧
      (∀ i, 0 ≤ p.2.1 i + g i p.2.2.1) ∧ ‖kktField F g A b p‖ ≤ R ∧
      ∀ i, p.1 i * p.2.1 i ≤ R} := by
  obtain ⟨a, hae, hag⟩ := hstrict
  have haK : a ∈ relaxedKKTFeasible g A b 0 0 := by
    refine ⟨fun i => (hag i).le, ?_⟩
    rw [hae, norm_zero]
  let s : V := WithLp.toLp 2 (fun i => -g i a)
  have hs (i : ι) : 0 < s i := neg_pos.mpr (hag i)
  obtain ⟨δ, hδ, hδs⟩ := exists_pos_le_coordinates hs hs
  let h (x : X) := A x + b
  have hBD (u : ι → ℝ) (η : ℝ) :
      IsBounded {x | (∀ i, g i x ≤ u i) ∧ ‖h x‖ ≤ η} :=
    isBounded_relaxedKKTFeasible_of_isBounded g A b (fun i => (hd i).continuous) hg hK ⟨a, haK⟩ u η
  obtain ⟨M, hM⟩ := (isBounded_primalSlack_level (fun i => (hd i).continuous) hBD R).exists_norm_le
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : X) M).image hF).isBounded.exists_norm_le
  let N := ((R + B) * (‖a‖ + M) + Fintype.card ι * R) / δ
  let T := ‖(WithLp.toLp 2 (fun _ : ι => N) : V)‖
  have hc := isFreeBlockCoerciveOn_kktField A b hF hg hd hA hK ⟨a, haK⟩
  apply (hc (max R (max M T))).subset
  rintro p ⟨hp, he, hsR, hr, hprod⟩
  let x := p.2.2.1
  let w := p.2.1
  let l := p.1
  let L := lagrangianField F g A l x p.2.2.2
  have hsr : ‖w + WithLp.toLp 2 (fun i => g i x)‖ ≤ R :=
    (WithLp.norm_fst_le _ (kktField F g A b p)).trans hr
  have hlr : ‖L‖ ≤ R :=
    (WithLp.norm_fst_le _ (kktField F g A b p).snd).trans
      ((WithLp.norm_snd_le _ (kktField F g A b p)).trans hr)
  have hR : 0 ≤ R := (norm_nonneg _).trans hr
  have hM' : ‖(x, w)‖ ≤ M := hM (x, w) ⟨hp.2.1, hsr, by
    change ‖A x + b‖ ≤ R
    rw [he, norm_zero]
    exact hR⟩
  have hxM : ‖x‖ ≤ M := (le_max_left _ _).trans hM'
  have hwM : ‖w‖ ≤ M := (le_max_right _ _).trans hM'
  have hFB : ‖F x‖ ≤ B := hB _ ⟨x, mem_closedBall_zero_iff.mpr hxM, rfl⟩
  have hxA : A (a - x) = 0 := by
    have hAx : A a = A x := add_right_cancel (hae.trans he.symm)
    rw [map_sub, hAx, sub_self]
  have hpair : ⟪L - F x, a - x⟫ = ∑ i, l i * ⟪∇ (g i) x, a - x⟫ := by
    dsimp [L, lagrangianField]
    rw [inner_sub_left, inner_add_left, inner_add_left, LinearMap.adjoint_inner_left,
      hxA, inner_zero_right, add_zero, add_sub_cancel_left, sum_inner]
    exact Finset.sum_congr rfl fun i _ => real_inner_smul_left _ _ _
  have hrow (i : ι) : l i * ⟪∇ (g i) x, a - x⟫ ≤ l i * (w i - δ) := by
    apply mul_le_mul_of_nonneg_left _ (hp.1 i)
    have hcv := LinearizedGap.affine_le_of_convexOn (hg i) (mem_univ x) (mem_univ a)
      ((hd i).differentiable_one x).hasFDerivAt
    rw [← inner_gradient_left] at hcv
    have hδi : δ ≤ -g i a := (hδs i).1
    linarith only [hcv, hδi, hsR i]
  have hsum : ⟪L - F x, a - x⟫ ≤ Fintype.card ι * R - δ * (∑ i, l i) := by
    rw [hpair]
    refine (Finset.sum_le_sum (fun i _ => hrow i)).trans ?_
    simp only [mul_sub, Finset.sum_sub_distrib, mul_comm _ δ, ← Finset.mul_sum]
    have hprod' : ∑ i, l i * w i ≤ Fintype.card ι * R := by
      rw [← inner_eq_sum_coordProduct]
      exact inner_le_card_mul_of_coordProduct_le hprod
    exact sub_le_sub_right hprod' _
  have hlower : -((R + B) * (‖a‖ + M)) ≤ ⟪L - F x, a - x⟫ := by
    have hnorm₁ : ‖L - F x‖ ≤ R + B := (norm_sub_le _ _).trans (add_le_add hlr hFB)
    have hnorm₂ : ‖a - x‖ ≤ ‖a‖ + M := (norm_sub_le _ _).trans (add_le_add_right hxM _)
    have hn := (abs_real_inner_le_norm (L - F x) (a - x)).trans
      (mul_le_mul hnorm₁ hnorm₂ (norm_nonneg _) ((norm_nonneg _).trans hnorm₁))
    exact (abs_le.mp hn).1
  have hsums : ∑ i, l i ≤ N := (le_div_iff₀ hδ).mpr (by
    rw [mul_comm]
    linarith only [hsum, hlower])
  have hlT : ‖l‖ ≤ T := by
    apply norm_le_of_coord_abs_le
    intro i
    change |l i| ≤ |N|
    rw [abs_of_nonneg (hp.1 i)]
    exact ((Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)).trans hsums).trans
      (le_abs_self _)
  exact ⟨⟨hp.1, hp.2.1⟩, (max_le_max hlT hwM).trans
    ((max_comm T M).le.trans (le_max_right _ _)), hr.trans (le_max_left _ _)⟩

end FacchineiPang.Chapter11
