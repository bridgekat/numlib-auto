/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PreparedConnectedness

/-!
# Uniform preconnected fiber covers for prepared sign germs
-/

open Filter Metric Polynomial Set SignType Topology

namespace RealAnalyticGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A common prepared sign description lifts uniform fiber cover bounds
from horizontal sets. The scalar parameter is held fixed in each cover. -/
theorem exists_uniform_preconnected_fiber_covers_of_prepared_signs
    {ι κ : Type*} [Finite ι] (S : κ → Set ((H × ℝ) × ℝ))
    (d : ι → ℕ) (a : ι → ℕ → H × ℝ → ℝ)
    (ha : ∀ i j, j < d i → AnalyticAt ℝ (a i j) (0, 0))
    (P : κ → ℝ → (ι → SignType) → Prop)
    (hrep : ∀ᶠ z : (H × ℝ) × ℝ in 𝓝 0, ∀ i, z ∈ S i ↔
      P i z.1.2 (fun j => sign ((monicWithLowerCoefficients (d j) (a j · z.1)).eval z.2)))
    {V : Set ((H × ℝ) × ℝ)} (hV : V ∈ 𝓝 0)
    (hbase : ∀ C : Finset (Set (H × ℝ)), (∀ V₀ ∈ C, IsSemianalytic V₀) →
      ∀ V₁ ∈ 𝓝 0, ∃ W : Set (H × ℝ), IsOpen W ∧ 0 ∈ W ∧ W ⊆ V₁ ∧ ∃ n : ℕ,
        ∀ t V₀, V₀ ∈ C →
          ((fun x : H => (x, t)) ⁻¹' (V₀ ∩ W)).HasPreconnectedCoverOfCardLE n) :
    ∃ W : Set ((H × ℝ) × ℝ), IsOpen W ∧ 0 ∈ W ∧ W ⊆ V ∧ ∃ n : ℕ,
      ∀ t i,
        ((fun z : H × ℝ => ((z.1, t), z.2)) ⁻¹' (S i ∩ W)).HasPreconnectedCoverOfCardLE n := by
  classical
  have ha' : ∀ᶠ x : H × ℝ in 𝓝 0, ∀ i, ∀ j ∈ Finset.range (d i), AnalyticAt ℝ (a i j) x :=
    eventually_all.mpr fun i => (eventually_all_finset (Finset.range (d i))).mpr
      fun j hj => (ha i j (Finset.mem_range.mp hj)).eventually_analyticAt
  obtain ⟨s₁, hs₁, hB₁⟩ := Metric.mem_nhds_iff.mp (hrep.and hV)
  obtain ⟨s₂, hs₂, hB₂⟩ := Metric.mem_nhds_iff.mp ha'
  let r := min (s₁ / 2) (s₂ / 2)
  have hr : 0 < r := lt_min (half_pos hs₁) (half_pos hs₂)
  have hr₁ : r < s₁ := (min_le_left _ _).trans_lt (half_lt_self hs₁)
  have hr₂ : r < s₂ := (min_le_right _ _).trans_lt (half_lt_self hs₂)
  let T := closedBall (0 : H) r ×ˢ closedBall (0 : ℝ) r
  have hT : IsSemianalytic T := (isSemianalytic_closedBall _ _).prod (isSemianalytic_closedBall _ _)
  have hTc : IsClosed T := isClosed_closedBall.prod isClosed_closedBall
  have hTn : T ∈ 𝓝 (0 : H × ℝ) := by
    change T ∈ 𝓝 ((0, 0) : H × ℝ)
    rw [nhds_prod_eq]
    exact prod_mem_prod (closedBall_mem_nhds _ hr) (closedBall_mem_nhds _ hr)
  have hT₂ : T ⊆ ball (0 : H × ℝ) s₂ := by
    intro x hx
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hx.1.trans_lt hr₂, hx.2.trans_lt hr₂⟩
  have haT (i : ι) (j : ℕ) (hj : j < d i) : AnalyticOnNhd ℝ (a i j) T :=
    fun x hx => hB₂ (hT₂ hx) i j (Finset.mem_range.mpr hj)
  let b (i : ι) (j : ℕ) : analyticOnNhdSubring T :=
    if h : j < d i then ⟨a i j, haT i j h⟩ else 0
  have hpoly (i : ι) (x : H × ℝ) (y : ℝ) :
      (monicWithLowerCoefficients (d i) (fun j => (b i j).val x)).eval y =
        (monicWithLowerCoefficients (d i) (a i · x)).eval y := by
    simp only [eval_monicWithLowerCoefficients]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by simp only [b, dite_eq_left (Finset.mem_range.mp hj)]
  obtain ⟨W, hW, hW₀, hWT, n, hN⟩ :=
    exists_uniform_preconnected_covers_of_bounded_monic_signs hTc hT (-r) r d b
      (fun (t : ℝ) (x : H) => (x, t)) (fun _ => continuous_id.prodMk continuous_const)
      (fun C hC => hbase C hC T hTn)
  let U := W ×ˢ Ioo (-r) r
  have hU₁ : U ⊆ ball (0 : (H × ℝ) × ℝ) s₁ := by
    intro z hz
    change z ∈ ball ((0, 0), 0) s₁
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
    have hzT := hWT hz.1
    exact ⟨⟨hzT.1.trans_lt hr₁, hzT.2.trans_lt hr₁⟩,
      by simpa only [Real.dist_0_eq_abs] using (abs_lt.mpr hz.2).trans hr₁⟩
  have hUV : U ⊆ V := fun _ hz => (hB₁ (hU₁ hz)).2
  refine ⟨U, hW.prod isOpen_Ioo, ⟨hW₀, neg_lt_zero.mpr hr, hr⟩, hUV, n, fun t i => ?_⟩
  have h := hN t (P i t)
  convert h using 1
  ext z
  simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, hpoly]
  constructor
  · rintro ⟨hS, hU⟩
    exact ⟨hU.1, hU.2, ((hB₁ (hU₁ hU)).1 i).mp hS⟩
  · rintro ⟨hW, hI, hP⟩
    have hzU : ((z.1, t), z.2) ∈ U := ⟨hW, hI⟩
    exact ⟨((hB₁ (hU₁ hzU)).1 i).mpr hP, hzU⟩

end RealAnalyticGeometry
