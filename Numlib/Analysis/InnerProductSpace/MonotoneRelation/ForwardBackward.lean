/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.Minty
import Numlib.Analysis.InnerProductSpace.Monotonicity
import Numlib.Topology.MetricSpace.QuasiFejer

/-!
# Inexact forward–backward splitting

Cocoercivity of the forward field and firm nonexpansiveness of the backward
resolvent give two squared descent terms. Summable errors preserve convergence.
-/

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : SetRel E E} {B : E → E}

/-- Add a single-valued operator to the values of a relation at each point. -/
def addOperatorRel (A : SetRel E E) (B : E → E) : SetRel E E :=
  {p | (p.1, p.2 - B p.1) ∈ A}

omit [InnerProductSpace ℝ E] in
/-- The graph inclusion for a zero of a relation plus an operator. -/
@[simp] theorem mem_addOperatorRel_zero_iff {a : E} :
    (a, 0) ∈ addOperatorRel A B ↔ (a, -B a) ∈ A := by
  simp [addOperatorRel]

omit [InnerProductSpace ℝ E] in
/-- The domain of a graph is unchanged by adding a single-valued operator. -/
@[simp] theorem image_fst_addOperatorRel :
    Prod.fst '' (addOperatorRel A B : Set (E × E)) = Prod.fst '' (A : Set (E × E)) := by
  ext a
  constructor
  · rintro ⟨⟨x, y⟩, h, rfl⟩
    exact ⟨(x, y - B x), h, rfl⟩
  · rintro ⟨⟨x, y⟩, h, rfl⟩
    exact ⟨(x, y + B x), by simpa [addOperatorRel] using h, rfl⟩

/-- A forward step for a cocoercive field has a squared-distance decrease. -/
theorem sq_norm_forward_sub_le {D : Set E} {σ c : ℝ} {x z : E}
    (hB : IsCocoerciveOnWith B D σ) (hc : 0 ≤ c) (hx : x ∈ D) (hz : z ∈ D) :
    ‖(x - c • B x) - (z - c • B z)‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - c * (2 * σ - c) * ‖B x - B z‖ ^ 2 := by
  rw [show (x - c • B x) - (z - c • B z) = (x - z) - c • (B x - B z) by
    rw [smul_sub]; abel, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hc, real_inner_comm (B x - B z) (x - z)]
  have hh := mul_le_mul_of_nonneg_left (hB hx hz) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc)
  nlinarith only [hh]

/-- A cocoercivity constant gives a bound on the corresponding operator differences. -/
theorem norm_sub_of_cocoercive_le_div {D : Set E} {σ : ℝ} {x z : E}
    (hB : IsCocoerciveOnWith B D σ) (hσ : 0 < σ) (hx : x ∈ D) (hz : z ∈ D) :
    ‖B x - B z‖ ≤ ‖x - z‖ / σ := by
  have he := (hB hx hz).trans (real_inner_le_norm (B x - B z) (x - z))
  rcases eq_or_lt_of_le (norm_nonneg (B x - B z)) with hzero | hp
  · rw [← hzero]
    exact div_nonneg (norm_nonneg _) hσ.le
  · apply (le_div_iff₀ hσ).mpr
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith only [he]

/-- The exact forward–backward step has squared descent terms for both
the forward field difference and the resolvent displacement. -/
theorem forwardBackward_descent {D : Set E} {σ c : ℝ} {x w a : E}
    (hA : IsMonotoneRel (innerₗ E) A) (hB : IsCocoerciveOnWith B D σ) (hc : 0 < c)
    (hx : x ∈ D) (ha : a ∈ D) (hzero : (a, 0) ∈ addOperatorRel A B)
    (hw : (x - c • B x, w) ∈ resolventRel A c) :
    ‖w - a‖ ^ 2 + ‖(x - w) - c • (B x - B a)‖ ^ 2 +
        c * (2 * σ - c) * ‖B x - B a‖ ^ 2 ≤ ‖x - a‖ ^ 2 := by
  have ha' : (a - c • B a, a) ∈ resolventRel A c :=
    ⟨-B a, mem_addOperatorRel_zero_iff.mp hzero, by rw [smul_neg, sub_eq_add_neg]⟩
  have hfirm := (isMonotoneRel_iff_isFirmlyNonexpansiveRel_resolventRel hc).mp hA _ hw _ ha'
  change ‖w - a‖ ^ 2 ≤ ⟪(x - c • B x) - (a - c • B a), w - a⟫_ℝ at hfirm
  have he : (x - w) - c • (B x - B a) =
      ((x - c • B x) - (a - c • B a)) - (w - a) := by rw [smul_sub]; abel
  rw [he, norm_sub_sq_real _ (w - a)]
  linarith only [hfirm, sq_norm_forward_sub_le hB hc.le hx ha]

/-- A forward–backward run stores the exact resolvent values and allows
norm errors when forming the new iterates. -/
structure IsInexactForwardBackwardRun (A : SetRel E E) (B : E → E) (c ε : ℕ → ℝ)
    (x w : ℕ → E) : Prop where
  feasible : ∀ k, x k ∈ Prod.fst '' (A : Set (E × E))
  resolvent_mem : ∀ k, (x k - c k • B (x k), w k) ∈ resolventRel A (c k)
  error_le : ∀ k, ‖x (k + 1) - w k‖ ≤ ε k

/-- An inexact forward–backward run with summable errors converges to a
zero for a maximal monotone backward graph and cocoercive forward field.
The steps are bounded away from zero and twice the cocoercivity modulus. -/
theorem IsInexactForwardBackwardRun.tendsto_mem_zero [FiniteDimensional ℝ E]
    {c ε : ℕ → ℝ} {x w : ℕ → E} {σ m M : ℝ}
    (h : IsInexactForwardBackwardRun A B c ε x w)
    (hA : IsMaximalMonotoneRel (innerₗ E) A)
    (hB : IsCocoerciveOnWith B (Prod.fst '' (A : Set (E × E))) σ)
    (hm : 0 < m) (hM : M < 2 * σ) (hc : ∀ k, c k ∈ Icc m M)
    (hε : Summable ε) (hne : {a | (a, 0) ∈ addOperatorRel A B}.Nonempty) :
    ∃ a, (a, 0) ∈ addOperatorRel A B ∧ Tendsto x atTop (𝓝 a) := by
  let S : Set E := {a | (a, 0) ∈ addOperatorRel A B}
  have hdom (a : E) (ha : a ∈ S) : a ∈ Prod.fst '' (A : Set (E × E)) :=
    ⟨(a, -B a), mem_addOperatorRel_zero_iff.mp ha, rfl⟩
  have hc0 (k : ℕ) : 0 < c k := hm.trans_le (hc k).1
  have hσ : 0 < σ := by linarith only [hc0 0, (hc 0).2, hM]
  let δ := m * (2 * σ - M)
  have hδ : 0 < δ := mul_pos hm (sub_pos.mpr hM)
  let r (a : E) (k : ℕ) := (x k - w k) - c k • (B (x k) - B a)
  have hsq (a : E) (ha : a ∈ S) (k : ℕ) :
      ‖w k - a‖ ^ 2 + ‖r a k‖ ^ 2 + δ * ‖B (x k) - B a‖ ^ 2 ≤ ‖x k - a‖ ^ 2 := by
    have he := forwardBackward_descent hA.1 hB (hc0 k) (h.feasible k) (hdom a ha) ha
      (h.resolvent_mem k)
    have hm' : δ ≤ c k * (2 * σ - c k) := mul_le_mul (hc k).1
      (sub_le_sub_left (hc k).2 _) (sub_nonneg.mpr hM.le) (hc0 k).le
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm' (sq_nonneg _))).trans he
  have hw (a : E) (ha : a ∈ S) (k : ℕ) : ‖w k - a‖ ≤ ‖x k - a‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [hsq a ha k, sq_nonneg ‖r a k‖,
      mul_nonneg hδ.le (sq_nonneg ‖B (x k) - B a‖)]
  have hεν (k : ℕ) : 0 ≤ ε k := (norm_nonneg _).trans (h.error_le k)
  have hperturb (a : E) (k : ℕ) : ‖x (k + 1) - a‖ ≤ ‖w k - a‖ + ε k := by
    rw [show x (k + 1) - a = (w k - a) + (x (k + 1) - w k) by abel]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (h.error_le k))
  have hdist (a : E) (ha : a ∈ S) (k : ℕ) :
      dist (x (k + 1)) a ≤ dist (x k) a + ε k := by
    simpa only [dist_eq_norm] using (hperturb a k).trans (add_le_add (hw a ha k) le_rfl)
  obtain ⟨a, ha⟩ := hne
  let R := ‖x 0 - a‖ + ∑' j, ε j
  have hR (k : ℕ) : ‖x k - a‖ ≤ R := by
    have hd (k : ℕ) : ‖x (k + 1) - a‖ ≤ ‖x k - a‖ + ε k := by
      simpa only [dist_eq_norm] using hdist a ha k
    exact (bound_and_tendsto_of_succ_le_add_summable hε hεν
      (⟨0, by rintro _ ⟨j, rfl⟩; exact norm_nonneg _⟩ :
        BddBelow (range fun j => ‖x j - a‖)) hd).1 k
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  have hsqi (k : ℕ) :
      ‖x (k + 1) - a‖ ^ 2 + ‖r a k‖ ^ 2 + δ * ‖B (x k) - B a‖ ^ 2 ≤
        ‖x k - a‖ ^ 2 + (2 * R) * ε k := by
    have hdiff : ‖x (k + 1) - a‖ - ‖w k - a‖ ≤ ε k := by
      linarith only [hperturb a k]
    have hsum : ‖x (k + 1) - a‖ + ‖w k - a‖ ≤ 2 * R := by
      linarith only [hR (k + 1), (hw a ha k).trans (hR k)]
    have hprod := (mul_le_mul_of_nonneg_right hdiff
      (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hsum (hεν k))
    linarith only [hprod, hsq a ha k]
  have hD : BddBelow (range fun k => ‖x k - a‖ ^ 2) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
  have hErr : Summable (fun k => (2 * R) * ε k) := hε.mul_left _
  have hErr0 (k : ℕ) : 0 ≤ (2 * R) * ε k := mul_nonneg (by positivity) (hεν k)
  have hr0 : Tendsto (fun k => r a k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_zero_of_succ_le_sub_sq_add_summable one_pos hErr hErr0 hD
      (fun _ => norm_nonneg _) fun k => ?_
    linarith only [hsqi k, mul_nonneg hδ.le (sq_nonneg ‖B (x k) - B a‖)]
  have hB0 : Tendsto (fun k => ‖B (x k) - B a‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_succ_le_sub_sq_add_summable hδ hErr hErr0 hD
      (fun _ => norm_nonneg _) fun k => ?_
    linarith only [hsqi k, sq_nonneg ‖r a k‖]
  have hcb : Tendsto (fun k => c k • (B (x k) - B a)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim : Tendsto (fun k => M * ‖B (x k) - B a‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hB0.const_mul M
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hlim
    rw [norm_smul, Real.norm_of_nonneg (hc0 k).le]
    exact mul_le_mul_of_nonneg_right (hc k).2 (norm_nonneg _)
  have hxw : Tendsto (fun k => x k - w k) atTop (𝓝 0) := by
    simpa only [r, sub_add_cancel, zero_add] using hr0.add hcb
  let v (k : ℕ) := (c k)⁻¹ • r a k
  have hvA (k : ℕ) : (w k, v k - B a) ∈ A := by
    obtain ⟨q, hq, he⟩ := h.resolvent_mem k
    change x k - c k • B (x k) = w k + c k • q at he
    have he' : r a k = c k • (q + B a) := by
      calc
        _ = (x k - c k • B (x k) - w k) + c k • B a := by
          dsimp only [r]
          rw [smul_sub]
          abel
        _ = _ := by rw [he, add_sub_cancel_left, smul_add]
    have hqv : v k - B a = q := by
      dsimp only [v]
      rw [he', smul_smul, inv_mul_cancel₀ (hc0 k).ne', one_smul, add_sub_cancel_right]
    rwa [hqv]
  have hv0 : Tendsto v atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim : Tendsto (fun k => m⁻¹ * ‖r a k‖) atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using hr0.norm.const_mul m⁻¹
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hlim
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hc0 k).le)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hm (hc k).1) (norm_nonneg _)
  have hcluster (z : E) (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (hz : Tendsto (x ∘ φ) atTop (𝓝 z)) : z ∈ S := by
    have hwz : Tendsto (fun k => w (φ k)) atTop (𝓝 z) := by
      simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using
        hz.sub (hxw.comp hφ.tendsto_atTop)
    have hvz : Tendsto (fun k => v (φ k) - B a) atTop (𝓝 (-B a)) := by
      simpa only [zero_sub, Function.comp_apply] using (hv0.comp hφ.tendsto_atTop).sub_const (B a)
    have hzA : (z, -B a) ∈ A :=
      hA.isClosed.mem_of_tendsto (hwz.prodMk_nhds hvz)
        (Eventually.of_forall fun k => hvA (φ k))
    have hzD : z ∈ Prod.fst '' (A : Set (E × E)) := ⟨(z, -B a), hzA, rfl⟩
    have hlim : Tendsto (fun k => ‖x (φ k) - z‖ / σ) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self, norm_zero, zero_div] using
        (hz.sub_const z).norm.div_const σ
    have hBz : Tendsto (fun k => ‖B (x (φ k)) - B z‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _)
        (fun k => norm_sub_of_cocoercive_le_div hB hσ (h.feasible (φ k)) hzD) hlim
    have hlimBz : Tendsto (fun k => B (x (φ k))) atTop (𝓝 (B z)) :=
      tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_eq_norm] using hBz)
    have hlimBa : Tendsto (fun k => B (x (φ k))) atTop (𝓝 (B a)) :=
      tendsto_iff_dist_tendsto_zero.mpr (by
        simpa only [dist_eq_norm, Function.comp_def] using hB0.comp hφ.tendsto_atTop)
    have hEq : B z = B a := tendsto_nhds_unique hlimBz hlimBa
    exact mem_addOperatorRel_zero_iff.mpr (by rwa [hEq])
  exact tendsto_mem_of_dist_succ_le_add_summable_of_subseq_mem ⟨a, ha⟩ hε hεν hdist hcluster

end ConvexAnalysis
