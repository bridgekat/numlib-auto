/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.RegularLineFamily
import Numlib.Analysis.Analytic.TransverseDivision

/-!
# Analytic factorization by a scalar parameter
-/

open Filter Topology

namespace AnalyticAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_scalar_parameter_factor_of_finite_order
    {f : E × ℝ → ℝ} (hf : AnalyticAt ℝ f 0) {v : E × ℝ} {d : ℕ}
    (hord : analyticOrderAt (fun t : ℝ => f (t • v)) 0 = d) :
    ∃ (k : ℕ) (g : E × ℝ → ℝ), AnalyticAt ℝ g 0 ∧
      ¬ (fun x : E => g (x, 0)) =ᶠ[𝓝 0] 0 ∧
      ∀ᶠ z in 𝓝 0, f z = z.2 ^ k * g z := by
  induction d using Nat.strong_induction_on generalizing f with
  | ind d ih =>
    by_cases hzero : (fun x : E => f (x, 0)) =ᶠ[𝓝 0] 0
    · obtain ⟨g, hg, hdiv⟩ := hf.exists_coordinate_divided_difference
      have hprod : ∀ᶠ z : E × ℝ in 𝓝 0, f z = z.2 * g z := by
        have hfst : Tendsto (Prod.fst : E × ℝ → E) (𝓝 0) (𝓝 0) :=
          continuous_fst.continuousAt
        filter_upwards [hfst.eventually hzero, hdiv] with z hz h
        simpa only [show f (z.1, 0) = 0 from hz, sub_zero, smul_eq_mul] using h
      have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
        simpa only [zero_smul] using hc.continuousAt.tendsto (x := (0 : ℝ))
      have hline : (fun t : ℝ => f (t • v)) =ᶠ[𝓝 0]
          (fun t : ℝ => (t * v.2) * g (t • v)) :=
        (ht.eventually hprod).mono fun t h => by simpa only [Prod.smul_snd, smul_eq_mul] using h
      have hv : v.2 ≠ 0 := by
        intro hz
        have ht' : (fun t : ℝ => f (t • v)) =ᶠ[𝓝 0] 0 :=
          hline.mono fun t he => by simpa [hz] using he
        exact ENat.top_ne_natCast (a := d) ((analyticOrderAt_eq_top.mpr ht').symm.trans hord)
      have ht₁ : AnalyticAt ℝ (fun t : ℝ => t * v.2) 0 := analyticAt_id.mul analyticAt_const
      have hgline : AnalyticAt ℝ (fun t : ℝ => g (t • v)) 0 :=
        hg.fun_comp_of_eq (analyticAt_id.smul analyticAt_const) (zero_smul _ _)
      have h₁ : analyticOrderAt (fun t : ℝ => t * v.2) 0 = 1 := by
        change analyticOrderAt (id * fun _ : ℝ => v.2) 0 = 1
        rw [analyticOrderAt_mul analyticAt_id analyticAt_const, analyticOrderAt_id]
        rw [analyticAt_const.analyticOrderAt_eq_zero.mpr hv, add_zero]
      have hsum : 1 + analyticOrderAt (fun t : ℝ => g (t • v)) 0 = d := by
        rw [analyticOrderAt_congr hline] at hord
        change analyticOrderAt ((fun t : ℝ => t * v.2) * fun t => g (t • v)) 0 = d at hord
        rwa [analyticOrderAt_mul ht₁ hgline, h₁] at hord
      have hfinite : analyticOrderAt (fun t : ℝ => g (t • v)) 0 ≠ ⊤ := by
        intro he
        rw [he, add_top] at hsum
        exact ENat.top_ne_natCast d hsum
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfinite
      have hnd : n < d := by
        rw [← hn, ← Nat.cast_one, ← Nat.cast_add] at hsum
        have hnd' : 1 + n ≤ d := by exact_mod_cast hsum.le
        omega
      obtain ⟨k, q, hq, hqn, he⟩ := ih n hnd hg hn.symm
      refine ⟨k + 1, q, hq, hqn, ?_⟩
      filter_upwards [hprod, he] with z hz hez
      rw [hz, hez, pow_succ', mul_assoc]
    · exact ⟨0, f, hf, hzero, Eventually.of_forall fun _ => by simp⟩

/-- A nonzero analytic germ can be divided by a power of the scalar
parameter so that the resulting germ has a nonzero restriction to
the central parameter hyperplane. -/
theorem exists_scalar_parameter_factor
    {f : E × ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hn : ¬ f =ᶠ[𝓝 0] 0) :
    ∃ (k : ℕ) (g : E × ℝ → ℝ), AnalyticAt ℝ g 0 ∧
      ¬ (fun x : E => g (x, 0)) =ᶠ[𝓝 0] 0 ∧
      ∀ᶠ z in 𝓝 0, f z = z.2 ^ k * g z := by
  obtain ⟨v, _, hv⟩ := exists_line_finite_orders (s := ({()} : Finset Unit))
    (f := fun _ => f) (x := 0) (fun _ _ => hf) (fun _ _ => hn)
  have hfin : analyticOrderAt (fun t : ℝ => f (t • v)) 0 ≠ ⊤ := by
    simpa only [zero_add] using hv () (Finset.mem_singleton_self ())
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfin
  exact exists_scalar_parameter_factor_of_finite_order hf hd.symm

end AnalyticAt
