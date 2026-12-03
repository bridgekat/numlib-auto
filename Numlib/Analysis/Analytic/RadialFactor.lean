/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.Constructions

/-!
# Analytic radial factors from Taylor series
-/

open Filter Metric Topology

namespace FormalMultilinearSeries

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- With zero constant coefficient, the sum of a power series is the sum
of the shifted series applied to the point. -/
theorem sum_eq_shift_apply_of_zero_coeff (p : FormalMultilinearSeries ℝ E F)
    (hp : 0 < p.radius) (hzero : p 0 = 0) {x : E} (hx : x ∈ eball (0 : E) p.radius) :
    p.sum x = p.shift.sum x x := by
  have hshift : 0 < p.shift.radius := by rwa [radius_shift]
  have he : p.shift.unshift 0 = p := by
    funext n
    cases n with
    | zero =>
        rw [hzero]
        change (continuousMultilinearCurryFin0 ℝ E F).symm 0 = 0
        exact map_zero _
    | succ n =>
        exact (continuousMultilinearCurryRightEquiv' ℝ n E F).symm_apply_apply (p (n + 1))
  have hf := (p.shift.hasFPowerSeriesOnBall hshift).unshift (z := (0 : F))
  rw [he] at hf
  have hx' : x ∈ eball (0 : E) p.shift.radius := by rwa [radius_shift]
  simpa only [zero_add, sub_zero] using (hf.sum hx').symm

/-- A power series with its first `m` coefficients zero has an analytic
factor after substitution along a parameterized direction. The value at
zero radius is exactly the degree-`m` homogeneous term on that direction. -/
theorem exists_analytic_radial_factor (p : FormalMultilinearSeries ℝ E F)
    (hp : 0 < p.radius) (m : ℕ) (horder : ∀ n < m, p n = 0)
    {v : ℝ → E} {s : ℝ} (hv : AnalyticAt ℝ v s) :
    ∃ H : ℝ × ℝ → F, AnalyticAt ℝ H (0, s) ∧
      (∀ᶠ z : ℝ × ℝ in 𝓝 (0, s), p.sum (z.1 • v z.2) = z.1 ^ m • H z) ∧
      ∀ t, H (0, t) = p m (fun _ ↦ v t) := by
  let r (z : ℝ × ℝ) : E := z.1 • v z.2
  have hr : AnalyticAt ℝ r (0, s) := analyticAt_fst.smul (hv.comp analyticAt_snd)
  have hv' : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ v z.2) (0, s) := hv.comp analyticAt_snd
  have hr₀ : r (0, s) = 0 := zero_smul _ _
  induction m generalizing F with
  | zero =>
      let H (z : ℝ × ℝ) := p.sum (r z)
      exact ⟨H, (p.hasFPowerSeriesOnBall hp).analyticAt.fun_comp_of_eq hr hr₀,
        Eventually.of_forall (fun z ↦ by simp [H, r]), fun t ↦ by
          simp only [H, r, zero_smul]
          exact ((p.hasFPowerSeriesOnBall hp).coeff_zero _).symm⟩
  | succ m ih =>
      have hshift : 0 < p.shift.radius := by rwa [radius_shift]
      have horder' (n : ℕ) (hn : n < m) : p.shift n = 0 := by
        change continuousMultilinearCurryRightEquiv' ℝ n E F (p (n + 1)) = 0
        rw [horder (n + 1) (Nat.succ_lt_succ hn), map_zero]
      obtain ⟨Q, hQ, hfactor, hlead⟩ := ih p.shift hshift horder'
      let H (z : ℝ × ℝ) := Q z (v z.2)
      have hPair : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ (v z.2, Q z)) (0, s) := hv'.prod hQ
      let L : E →L[ℝ] (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F
      have hApply : AnalyticAt ℝ (fun w : E × (E →L[ℝ] F) ↦ w.2 w.1) (v s, Q (0, s)) :=
        L.analyticAt_bilinear (v s, Q (0, s))
      have hH : AnalyticAt ℝ H (0, s) := hApply.fun_comp_of_eq hPair rfl
      have hball : ∀ᶠ z in 𝓝 (0, s), r z ∈ eball (0 : E) p.radius :=
        hr.continuousAt.eventually_mem
          (isOpen_eball.mem_nhds (hr₀.symm ▸ mem_eball_self hp))
      refine ⟨H, hH, ?_, ?_⟩
      · filter_upwards [hfactor, hball] with z hz hb
        calc
          p.sum (z.1 • v z.2) = p.shift.sum (z.1 • v z.2) (z.1 • v z.2) :=
            p.sum_eq_shift_apply_of_zero_coeff hp (horder 0 (Nat.zero_lt_succ _)) hb
          _ = (z.1 ^ m • Q z) (z.1 • v z.2) := by rw [hz]
          _ = z.1 ^ (m + 1) • H z := by
            rw [_root_.smul_apply, map_smul, smul_smul, pow_succ]
      · intro t
        change Q (0, t) (v t) = p (m + 1) (fun _ ↦ v t)
        rw [hlead, shift, ContinuousMultilinearMap.curryRight_apply]
        congr 1
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Radial factorization only needs the lower homogeneous terms to be
zero. The chosen multilinear coefficients need not be symmetric. -/
theorem exists_analytic_radial_factor_of_diagonal_zero (p : FormalMultilinearSeries ℝ E F)
    (hp : 0 < p.radius) (m : ℕ) (horder : ∀ n < m, ∀ x : E, p n (fun _ ↦ x) = 0)
    {v : ℝ → E} {s : ℝ} (hv : AnalyticAt ℝ v s) :
    ∃ H : ℝ × ℝ → F, AnalyticAt ℝ H (0, s) ∧
      (∀ᶠ z : ℝ × ℝ in 𝓝 (0, s), p.sum (z.1 • v z.2) = z.1 ^ m • H z) ∧
      ∀ t, H (0, t) = p m (fun _ ↦ v t) := by
  let q : FormalMultilinearSeries ℝ E F := fun n ↦ if n < m then 0 else p n
  have hqRadius : p.radius ≤ q.radius := by
    apply radius_le_of_le
    intro n
    by_cases hn : n < m <;> simp [q, hn]
  have heq (x : E) : p.sum x = q.sum x := by
    unfold FormalMultilinearSeries.sum
    apply tsum_congr
    intro n
    by_cases hn : n < m
    · simp [q, hn, horder n hn x]
    · simp [q, hn]
  obtain ⟨H, hH, hfactor, hlead⟩ := q.exists_analytic_radial_factor (hp.trans_le hqRadius) m
    (fun n hn ↦ by simp [q, hn]) hv
  exact ⟨H, hH, hfactor.mono (fun z hz ↦ (heq (z.1 • v z.2)).trans hz),
    fun t ↦ by simpa only [q, lt_irrefl, ite_false] using hlead t⟩

end FormalMultilinearSeries
