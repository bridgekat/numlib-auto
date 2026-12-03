/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.LineSearch.SafeguardedArmijo

/-!
# A finite-length criterion for safeguarded Armijo runs
-/

open Filter InnerProductSpace Metric Set
open scoped Topology

namespace LineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]

/-- An infinite smooth safeguarded Armijo run with bounded-below merit
cannot keep all its directions uniformly away from zero. -/
theorem SafeguardedArmijoRun.not_uniform_direction_lowerBound
    {f : E → ℝ} {ρ p γ : ℝ} {x d : ℕ → E} {i : ℕ → ℕ}
    (h : SafeguardedArmijoRun f ρ p γ x d i) (hf : ContDiff ℝ 1 f)
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hb : BddBelow (range (f ∘ x))) {a : ℝ} (ha : 0 < a) :
    ¬ ∀ k, a ≤ ‖d k‖ := by
  intro hda
  let c := min a (ρ * a ^ (p - 1))
  have hc : 0 < c := lt_min ha (mul_pos hρ (Real.rpow_pos_of_pos ha _))
  have hforce (k : ℕ) : c * ‖d k‖ ≤ -fderiv ℝ f (x k) (d k) := by
    rcases h.direction k with hgrad | ⟨_, hd⟩
    · have he : -fderiv ℝ f (x k) (d k) = ‖d k‖ ^ 2 := by
        rw [hgrad, norm_neg, ← inner_gradient_left, inner_neg_right, neg_neg,
          real_inner_self_eq_norm_sq]
      rw [he, pow_two]
      exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hda k)) (norm_nonneg _)
    · have hnorm : 0 < ‖d k‖ := ha.trans_le (hda k)
      have hpw := Real.rpow_le_rpow ha.le (hda k) (sub_nonneg.mpr hp.le)
      calc
        _ ≤ (ρ * ‖d k‖ ^ (p - 1)) * ‖d k‖ :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
            (mul_le_mul_of_nonneg_left hpw hρ.le)) (norm_nonneg _)
        _ = ρ * ‖d k‖ ^ p := by
          rw [mul_assoc]
          congr 1
          calc
            _ = ‖d k‖ ^ (p - 1) * ‖d k‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hnorm, sub_add_cancel]
        _ ≤ _ := hd
  let C := γ * c
  have hC : 0 < C := mul_pos hγ.1 hc
  have hdist (k : ℕ) : dist (x k) (x (k + 1)) ≤ (f (x k) - f (x (k + 1))) / C := by
    apply (le_div_iff₀ hC).mpr
    have he := (h.leastIndex k).1
    change DiniArmijo f γ (-fderiv ℝ f (x k) (d k)) (x k) (d k) (dyadicStep (i k)) at he
    unfold DiniArmijo at he
    rw [dist_comm, h.next k, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (dyadicStep_pos _).le]
    have hs := mul_le_mul_of_nonneg_left (hforce k)
      (mul_nonneg hγ.1.le (dyadicStep_pos (i k)).le)
    dsimp only [C]
    linarith only [he, hs]
  have hall {n m : ℕ} (hn : n ≤ m) : dist (x n) (x m) ≤ (f (x n) - f (x m)) / C := by
    induction m, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      exact (dist_triangle (x n) (x m) (x (m + 1))).trans ((add_le_add ih (hdist m)).trans_eq
        (by rw [← add_div]; congr 1; ring))
  let v := ⨅ k, f (x k)
  have hv : Tendsto (f ∘ x) atTop (𝓝 v) :=
    tendsto_atTop_ciInf (h.merit_antitone hρ hγ.1.le) hb
  have hvle (k : ℕ) : v ≤ f (x k) := ciInf_le hb k
  have hlim : Tendsto (fun k => (f (x k) - v) / C) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, zero_div] using (hv.sub_const v).div_const C
  have hCau : CauchySeq x := cauchySeq_of_le_tendsto_0' (fun k => (f (x k) - v) / C)
    (fun _ m hnm => (hall hnm).trans (div_le_div_of_nonneg_right
      (sub_le_sub_left (hvle m) _) hC.le)) hlim
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hCau
  have hd := h.tendsto_direction_of_tendsto_subseq hρ hp hγ hf strictMono_id
    (show Tendsto (x ∘ id) atTop (𝓝 y) from hy)
  have hd₀ : Tendsto (fun k => ‖d k‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, norm_zero] using hd.norm
  exact ha.not_ge (ge_of_tendsto' hd₀ hda)

end LineSearch
