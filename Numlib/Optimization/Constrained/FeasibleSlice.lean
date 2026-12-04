/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Numlib.Optimization.Constrained.FeasibleTransport
import Numlib.Optimization.Constrained.SliceIsolation

/-!
# Eliminating forced constraints on feasible slices
-/

open Filter Metric Set
open scoped Topology

namespace Constrained

variable {U V ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [finiteU : FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [finiteI : Finite ι]

set_option maxHeartbeats 1000000 in
-- Simultaneous transport uses the finite family of scalar derivatives.
include finiteU finiteI in
/-- A direction strictly decreasing the remaining active constraints allows
transport to a common slice while keeping the flat constraints fixed. If
the slice has zero linearized cone in its free coordinates, the flat
constraints are forced equalities. -/
theorem eventually_eq_of_flat_feasible_slices (f : ι → U × V → ℝ)
    (A S T : Set ι) (hST : S ⊆ T) (hTA : T ⊆ A)
    (hf : ∀ i, ContDiffAt ℝ 1 (f i) (0, 0))
    (hA : ∀ i ∉ A, f i (0, 0) < 0) (hbase : ∀ i, f i (0, 0) ≤ 0)
    (hdense : ∀ᶠ w : U × V in 𝓝 (0, 0),
      (∀ i, f i w ≤ 0) → w ∈ closure {p | ∀ i, f i p < 0})
    (hflat : ∀ᶠ w : U × V in 𝓝 (0, 0), (∀ i, f i w ≤ 0) →
      ∀ i ∈ T, ∀ v : V, fderiv ℝ (f i) w (0, v) = 0)
    (d : V) (hder : ∀ i ∈ A, i ∉ T → fderiv ℝ (f i) (0, 0) (0, d) < 0)
    (hzero : ∀ u : U, (∀ i ∈ S, fderiv ℝ (f i) (0, 0) (u, 0) = 0) →
      (∀ i ∈ T, fderiv ℝ (f i) (0, 0) (u, 0) ≤ 0) → u = 0)
    (hT : ∀ i ∈ T, f i (0, 0) = 0) :
    ∀ᶠ w : U × V in 𝓝 (0, 0), (∀ i, f i w ≤ 0) →
      (∀ i ∈ S, f i w = 0) → ∀ i ∈ T, f i w = 0 := by
  classical
  let W := U × V
  let zero : W := (0, 0)
  have hDir : ∀ᶠ p : W × V in 𝓝 (zero, d), ∀ i ∈ A, i ∉ T →
      fderiv ℝ (f i) p.1 (0, p.2) < 0 := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ A
    · by_cases hit : i ∈ T
      · exact Eventually.of_forall fun p _ h => (h hit).elim
      · have hfd : ContinuousAt (fderiv ℝ (f i)) zero := (hf i).continuousAt_fderiv (by decide)
        have hfst : ContinuousAt (Prod.fst : W × V → W) (zero, d) :=
          continuous_fst.continuousAt
        have harg : ContinuousAt (fun p : W × V => ((0 : U), p.2)) (zero, d) :=
          (continuous_const.prodMk continuous_snd).continuousAt
        have hfstT : Tendsto (Prod.fst : W × V → W) (𝓝 (zero, d)) (𝓝 zero) := hfst.tendsto
        have hFDC : ContinuousAt (fun p : W × V => fderiv ℝ (f i) p.1) (zero, d) :=
          hfd.tendsto.comp hfstT
        have hc := hFDC.clm_apply harg
        exact (hc.eventually_lt_const (hder i hi hit)).mono fun _ h _ _ => h
    · exact Eventually.of_forall fun _ h _ => (hi h).elim
  have hInactive : ∀ᶠ p : W in 𝓝 zero, ∀ i ∉ A, f i p < 0 := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ A
    · exact Eventually.of_forall fun _ h => (h hi).elim
    · exact ((hf i).continuousAt.eventually_lt_const (hA i hi)).mono fun _ h _ => h
  have hSmooth : ∀ᶠ p : W in 𝓝 zero, ∀ i, ContDiffAt ℝ 1 (f i) p :=
    eventually_all.mpr fun i => (hf i).eventually (by decide)
  have hIso := eventually_fst_eq_zero_of_compared_values f S T hf hzero
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp
    (hInactive.and (hSmooth.and (hflat.and (hdense.and hIso))))
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hDir
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hsmall {p : W} (hp : p ∈ ball zero r) :
      (∀ i ∉ A, f i p < 0) ∧ (∀ i, ContDiffAt ℝ 1 (f i) p) ∧
      ((∀ i, f i p ≤ 0) → ∀ i ∈ T, ∀ v : V, fderiv ℝ (f i) p (0, v) = 0) ∧
      ((∀ i, f i p ≤ 0) → p ∈ closure {q | ∀ i, f i q < 0}) ∧
      ((∀ i ∈ S, f i p = f i (0, p.2)) →
        (∀ i ∈ T, f i p ≤ f i (0, p.2)) → p.1 = 0) :=
    hball₀ (ball_subset_ball (min_le_left _ _) hp)
  have hnegative {p : W} (hp : p ∈ ball zero r) {v : V} (hv : v ∈ ball d r)
      (i : ι) (hi : i ∈ A) (hit : i ∉ T) : fderiv ℝ (f i) p (0, v) < 0 := by
    refine hball₁ (show (p, v) ∈ ball (zero, d) r₁ from ?_) i hi hit
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hp).trans_le (min_le_right _ _),
      (mem_ball.mp hv).trans_le (min_le_right _ _)⟩
  have ht : Tendsto (fun t : ℝ => t • d) (𝓝[>] 0) (𝓝 (0 : V)) := by
    have hc : ContinuousAt (fun t : ℝ => t • d) 0 := by fun_prop
    simpa only [zero_smul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨ε, hεpos, hεd⟩ := (hpos.and (ht.eventually (ball_mem_nhds 0 hr))).exists
  let v₀ := ε • d
  have hv₀ : v₀ ∈ ball 0 r := hεd
  have hwDir : ∀ᶠ w : W in 𝓝 zero, d - ε⁻¹ • w.2 ∈ ball d r := by
    have hc : ContinuousAt (fun w : W => d - ε⁻¹ • w.2) zero := by fun_prop
    have hc₀ : d - ε⁻¹ • zero.2 = d := by simp [zero]
    exact hc.tendsto.eventually (hc₀.symm ▸ ball_mem_nhds d hr)
  have hnb : ∀ᶠ w in 𝓝 zero, w ∈ ball zero r := ball_mem_nhds zero hr
  obtain ⟨s, hs, hsball⟩ := Metric.mem_nhds_iff.mp (hnb.and hwDir)
  have htrans (w : W) (hw : w ∈ ball zero s) (hstart : ∀ i, f i w < 0) :
      ∀ i ∈ T, f i (w.1, v₀) = f i w := by
    obtain ⟨hw₀, hdir⟩ := hsball hw
    let k : W := (0, v₀ - w.2)
    let γ (t : ℝ) : W := w + t • k
    have hγ₀ : γ 0 = w := by simp [γ]
    have hγ₁ : γ 1 = (w.1, v₀) := by
      simp only [γ, one_smul, k]
      exact Prod.ext (add_zero _) (by change w.2 + (v₀ - w.2) = v₀; abel)
    have he₁ : γ 1 ∈ ball zero r := by
      rw [hγ₁, mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(le_max_left _ _).trans_lt (mem_ball.mp hw₀), mem_ball.mp hv₀⟩
    have hγ (t : ℝ) (ht : t ∈ Icc 0 1) : γ t ∈ ball zero r := by
      have he : γ t = (1 - t) • γ 0 + t • γ 1 := by
        simp only [γ, zero_smul, add_zero, one_smul, smul_add, sub_smul]
        abel
      rw [he]
      exact convex_ball zero r (hγ₀ ▸ hw₀) he₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    let a (i : ι) (t : ℝ) := if i ∈ A then f i (γ t) else -1
    have hfa (i : ι) : ContinuousOn (a i) (Icc 0 1) := by
      by_cases hi : i ∈ A
      · intro t ht
        have hc : ContinuousAt (f i ∘ γ) t :=
          ((hsmall (hγ t ht)).2.1 i).continuousAt.comp (by fun_prop)
        have hc₀ : ContinuousWithinAt (fun t => f i (γ t)) (Icc 0 1) t :=
          hc.continuousWithinAt
        simpa only [a, ite_eq_left hi] using hc₀
      · simpa only [a, ite_eq_right hi] using (continuousOn_const :
          ContinuousOn (fun _ : ℝ => (-1 : ℝ)) (Icc 0 1))
    have hinit (i : ι) : a i 0 < 0 := by
      by_cases hi : i ∈ A <;> simp [a, hi, hγ₀, hstart i]
    have hdiff (t : ℝ) (ht : t ∈ Ioo 0 1) (hfeas : ∀ i, a i t ≤ 0) (i : ι) :
        ∃ D ≤ 0, (i ∈ T → D = 0) ∧ HasDerivAt (a i) D t := by
      have hp := hγ t ⟨ht.1.le, ht.2.le⟩
      by_cases hi : i ∈ A
      · have hg : HasDerivAt γ k t := by
          simpa only [γ, id_eq, one_smul] using ((hasDerivAt_id t).smul_const k).const_add w
        have hD := (((hsmall hp).2.1 i).differentiableAt one_ne_zero).hasFDerivAt
          |>.comp_hasDerivAt t hg
        have hf' (j : ι) : f j (γ t) ≤ 0 := by
          by_cases hj : j ∈ A
          · simpa only [a, ite_eq_left hj] using hfeas j
          · exact ((hsmall hp).1 j hj).le
        refine ⟨fderiv ℝ (f i) (γ t) k, ?_,
          fun hit => (hsmall hp).2.2.1 hf' i hit (v₀ - w.2), ?_⟩
        · by_cases hit : i ∈ T
          · exact ((hsmall hp).2.2.1 hf' i hit (v₀ - w.2)).le
          · have hk : k = ε • ((0 : U), d - ε⁻¹ • w.2) := by
              simp [k, v₀, smul_sub, smul_inv_smul₀ hεpos.ne']
            rw [hk, map_smul, smul_eq_mul]
            exact mul_nonpos_of_nonneg_of_nonpos hεpos.le (hnegative hp hdir i hi hit).le
        · change HasDerivAt (fun t => f i (γ t)) _ t at hD
          simpa only [a, ite_eq_left hi] using hD
      · refine ⟨0, le_rfl, fun _ => rfl, ?_⟩
        simpa only [a, ite_eq_right hi] using hasDerivAt_const t (-1 : ℝ)
    have hv := forall_lt_zero_and_eq_of_hasDerivAt_of_feasible a T zero_le_one hfa hinit hdiff
    intro i hi
    simpa only [a, ite_eq_left (hTA hi), hγ₁, hγ₀] using hv.2 i hi
  have hext (w : W) (hw : w ∈ ball zero s) (hfeas : ∀ i, f i w ≤ 0) :
      ∀ i ∈ T, f i (w.1, v₀) = f i w := by
    have hw₀ := (hsball hw).1
    have hd := (hsmall hw₀).2.2.2.1 hfeas
    have : NeBot (𝓝[{p : W | ∀ i, f i p < 0}] w) := mem_closure_iff_nhdsWithin_neBot.mp hd
    intro i hi
    let π (p : W) : W := (p.1, v₀)
    have hπ : ContinuousAt π w := (continuous_fst.prodMk continuous_const).continuousAt
    have hπw : π w ∈ ball zero r := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(le_max_left _ _).trans_lt (mem_ball.mp hw₀), mem_ball.mp hv₀⟩
    have hc₁ := (((hsmall hπw).2.1 i).continuousAt.comp hπ).tendsto
    have hc₂ := ((hsmall hw₀).2.1 i).continuousAt.tendsto
    have h₁ : Tendsto (f i ∘ π) (𝓝[{p : W | ∀ i, f i p < 0}] w) (𝓝 (f i (π w))) :=
      hc₁.mono_left nhdsWithin_le_nhds
    apply tendsto_nhds_unique_of_eventuallyEq h₁ (hc₂.mono_left nhdsWithin_le_nhds)
    have hmem : ∀ᶠ p : W in 𝓝[{p : W | ∀ i, f i p < 0}] w, ∀ i, f i p < 0 :=
      self_mem_nhdsWithin
    filter_upwards [hmem,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw)] with p hp hps
    exact htrans p hps hp i hi
  have hb := hext zero (mem_ball_self hs) hbase
  filter_upwards [ball_mem_nhds zero hs] with w hw
  intro hwfeas hwS
  have hwT := hext w hw hwfeas
  have hπw : (w.1, v₀) ∈ ball zero r := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(le_max_left _ _).trans_lt (mem_ball.mp (hsball hw).1), mem_ball.mp hv₀⟩
  have hz : w.1 = 0 := (hsmall hπw).2.2.2.2
    (fun i hi => by rw [hwT i (hST hi), hwS i hi, hb i (hST hi), hT i (hST hi)])
    (fun i hi => by rw [hwT i hi, hb i hi, hT i hi]; exact hwfeas i)
  intro i hi
  rw [← hwT i hi, hz, hb i hi, hT i hi]

end Constrained
