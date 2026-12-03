/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.Minty
import Numlib.Topology.MetricSpace.QuasiFejer

/-!
# Inexact relaxed proximal point iteration

A uniform interval strictly inside `(0, 2)` for the relaxation factors
gives descent in the resolvent displacement. Summable evaluation errors
preserve the convergence of distances to the zeros. A positive lower
bound on the steps passes subsequential limits to the graph.
-/

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : SetRel E E} {x y w : ℕ → E} {c ρ ε : ℕ → ℝ}

/-- A relaxed proximal trajectory with exact resolvent values `y` and
approximations `w` with pointwise errors bounded by `ε`. -/
def IsInexactProximalIteration (T : SetRel E E) (c ρ ε : ℕ → ℝ)
    (x y w : ℕ → E) : Prop :=
  ∀ k, (x k, y k) ∈ resolventRel T (c k) ∧ ‖w k - y k‖ ≤ ε k ∧
    x (k + 1) = (1 - ρ k) • x k + ρ k • w k

private theorem relaxed_proximal_decrease {z a b : E} {c r : ℝ}
    (hT : IsMonotoneRel (innerₗ E) T) (hc : 0 < c) (hr : 0 ≤ r)
    (hza : (z, a) ∈ resolventRel T c) (hb : (b, 0) ∈ T) :
    ‖z - r • (z - a) - b‖ ^ 2 ≤ ‖z - b‖ ^ 2 - r * (2 - r) * ‖z - a‖ ^ 2 := by
  obtain ⟨u, hu, he⟩ := hza
  change z = a + c • u at he
  have hd : z - a = c • u := by rw [he]; abel
  have hm := hT (a, u) hu (b, 0) hb
  change 0 ≤ ⟪a - b, u - 0⟫_ℝ at hm
  rw [sub_zero] at hm
  have hpair : ‖z - a‖ ^ 2 ≤ ⟪z - b, z - a⟫_ℝ := by
    rw [show z - b = (z - a) + (a - b) by abel, inner_add_left (z - a),
      real_inner_self_eq_norm_sq]
    apply le_add_of_nonneg_right
    conv_rhs => rw [hd, real_inner_smul_right]
    exact mul_nonneg hc.le hm
  have heq : ‖z - r • (z - a) - b‖ ^ 2 = ‖z - b‖ ^ 2 -
      2 * r * ⟪z - b, z - a⟫_ℝ + r ^ 2 * ‖z - a‖ ^ 2 := by
    rw [show z - r • (z - a) - b = (z - b) - r • (z - a) by abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
      mul_pow]
    ring
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_left hpair (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hr)
  linarith only [hmul]

/-- Every trajectory of a finite-dimensional maximal monotone relation with
summable errors, uniformly interior relaxation factors and step sizes bounded
away from zero converges to a zero whenever a zero exists. -/
theorem IsInexactProximalIteration.tendsto_mem_zero [FiniteDimensional ℝ E]
    (h : IsInexactProximalIteration T c ρ ε x y w)
    (hT : IsMaximalMonotoneRel (innerₗ E) T)
    {cm rm rM : ℝ} (hcm : 0 < cm) (hrm : 0 < rm) (hrM : rM < 2)
    (hc : ∀ k, cm ≤ c k) (hρ : ∀ k, ρ k ∈ Icc rm rM)
    (hε : Summable ε) (hεν : ∀ k, 0 ≤ ε k)
    (hne : {a : E | (a, 0) ∈ T}.Nonempty) :
    ∃ a, (a, 0) ∈ T ∧ Tendsto x atTop (𝓝 a) := by
  let S : Set E := {a | (a, 0) ∈ T}
  let z (k : ℕ) := x k - ρ k • (x k - y k)
  let e (k : ℕ) := 2 * ε k
  let δ := rm * (2 - rM)
  have hδ : 0 < δ := mul_pos hrm (sub_pos.mpr hrM)
  have hε₂ : Summable e := hε.mul_left 2
  have he (k : ℕ) : 0 ≤ e k := mul_nonneg (by norm_num) (hεν k)
  have herror (k : ℕ) : ‖x (k + 1) - z k‖ ≤ e k := by
    have hr : 0 ≤ ρ k := hrm.le.trans (hρ k).1
    rw [(h k).2.2, show (1 - ρ k) • x k + ρ k • w k - z k =
      ρ k • (w k - y k) by
        dsimp only [z]
        simp only [sub_smul, one_smul, smul_sub]
        abel,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (h k).2.1 hr).trans
      (mul_le_mul_of_nonneg_right ((hρ k).2.trans hrM.le) (hεν k))
  have hsq (a : E) (ha : a ∈ S) (k : ℕ) :
      ‖z k - a‖ ^ 2 ≤ ‖x k - a‖ ^ 2 - δ * ‖x k - y k‖ ^ 2 := by
    refine (relaxed_proximal_decrease hT.1 (hcm.trans_le (hc k))
      (hrm.le.trans (hρ k).1) (h k).1 ha).trans ?_
    have hmul : δ ≤ ρ k * (2 - ρ k) :=
      mul_le_mul (hρ k).1 (sub_le_sub_left (hρ k).2 2) (sub_nonneg.mpr hrM.le)
        (hrm.le.trans (hρ k).1)
    linarith only [mul_le_mul_of_nonneg_right hmul (sq_nonneg ‖x k - y k‖)]
  have hnorm (a : E) (ha : a ∈ S) (k : ℕ) : ‖z k - a‖ ≤ ‖x k - a‖ := by
    have hh := (hsq a ha k).trans (sub_le_self _ (mul_nonneg hδ.le (sq_nonneg _)))
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh
  have hperturb (a : E) (k : ℕ) : ‖x (k + 1) - a‖ ≤ ‖z k - a‖ + e k := by
    conv_lhs => rw [show x (k + 1) - a = (x (k + 1) - z k) + (z k - a) by abel]
    exact (norm_add_le _ _).trans ((add_le_add (herror k) le_rfl).trans_eq (add_comm _ _))
  have hdist (a : E) (ha : a ∈ S) (k : ℕ) :
      dist (x (k + 1)) a ≤ dist (x k) a + e k := by
    simp only [dist_eq_norm]
    exact (hperturb a k).trans (add_le_add (hnorm a ha k) le_rfl)
  obtain ⟨a₀, ha₀⟩ := hne
  let B := ‖x 0 - a₀‖ + ∑' j, e j
  have hbound (k : ℕ) : ‖x k - a₀‖ ≤ B := by
    have hstep (k : ℕ) : ‖x (k + 1) - a₀‖ ≤ ‖x k - a₀‖ + e k := by
      simpa only [dist_eq_norm] using hdist a₀ ha₀ k
    exact (bound_and_tendsto_of_succ_le_add_summable hε₂ he
      (⟨0, by rintro _ ⟨j, rfl⟩; exact norm_nonneg _⟩ :
        BddBelow (range (fun j ↦ ‖x j - a₀‖))) hstep).1 k
  have hzero : Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_succ_le_sub_sq_add_summable
      (D := fun k ↦ ‖x k - a₀‖ ^ 2) (e := fun k ↦ (2 * B) * e k) hδ
      (hε₂.mul_left _)
      (fun k ↦ mul_nonneg (by linarith only [hbound 0, norm_nonneg (x 0 - a₀)]) (he k))
      (⟨0, by rintro _ ⟨j, rfl⟩; exact sq_nonneg _⟩)
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hsum : ‖x (k + 1) - a₀‖ + ‖z k - a₀‖ ≤ 2 * B := by
      linarith only [hbound (k + 1), (hnorm a₀ ha₀ k).trans (hbound k)]
    have hdiff₀ : ‖x (k + 1) - a₀‖ - ‖z k - a₀‖ ≤ e k := by
      linarith only [hperturb a₀ k]
    have hprod := (mul_le_mul_of_nonneg_right hdiff₀
      (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hsum (he k))
    have hdiff : ‖x (k + 1) - a₀‖ ^ 2 - ‖z k - a₀‖ ^ 2 ≤ (2 * B) * e k := by
      linarith only [hprod]
    calc
      ‖x (k + 1) - a₀‖ ^ 2 ≤ ‖z k - a₀‖ ^ 2 + (2 * B) * e k := by
        linarith only [hdiff]
      _ ≤ ‖x k - a₀‖ ^ 2 - δ * ‖x k - y k‖ ^ 2 + (2 * B) * e k :=
        add_le_add (hsq a₀ ha₀ k) le_rfl
  have hcluster (a : E) (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (ha : Tendsto (x ∘ φ) atTop (𝓝 a)) : a ∈ S := by
    let u (k : ℕ) := (c k)⁻¹ • (x k - y k)
    have huk (k : ℕ) : (y k, u k) ∈ T := by
      obtain ⟨v, hv, heq⟩ := (h k).1
      change x k = y k + c k • v at heq
      have hck := hcm.trans_le (hc k)
      have hu : u k = v := by
        change (c k)⁻¹ • (x k - y k) = v
        rw [heq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hck.ne', one_smul]
      rwa [hu]
    have hd : Tendsto (fun k ↦ x k - y k) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hzero
    have hy : Tendsto (y ∘ φ) atTop (𝓝 a) := by
      change Tendsto (fun j ↦ y (φ j)) atTop (𝓝 a)
      have hlim := ha.sub (hd.comp hφ.tendsto_atTop)
      simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using hlim
    have hu : Tendsto u atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hlim : Tendsto (fun k ↦ cm⁻¹ * ‖x k - y k‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using hzero.const_mul cm⁻¹
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
      have hck := hcm.trans_le (hc k)
      rw [show u k = (c k)⁻¹ • (x k - y k) from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hck)]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hcm (hc k)) (norm_nonneg _)
    exact hT.isClosed.mem_of_tendsto (hy.prodMk_nhds (hu.comp hφ.tendsto_atTop))
      (Eventually.of_forall fun k ↦ huk (φ k))
  exact tendsto_mem_of_dist_succ_le_add_summable_of_subseq_mem
    ⟨a₀, ha₀⟩ hε₂ he hdist hcluster

end ConvexAnalysis
