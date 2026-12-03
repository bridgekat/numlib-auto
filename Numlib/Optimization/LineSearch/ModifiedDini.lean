/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.LineSearch.Dini

/-!
# A capped Armijo decrease for nonnegative objectives
-/

open Filter Set Topology Optimization

namespace LineSearch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {X : Set E} {Ξ : E → Set E}
variable {γ σ₀ : ℝ} {x₀ d₀ : E}

/-- The modified Armijo test caps the decrease by the specified fraction
of the current objective value. -/
def ModifiedDiniArmijo (f : E → ℝ) (γ σ : ℝ) (x d : E) (t : ℝ) : Prop :=
  f (x + t • d) ≤ f x - min (γ * t * σ) ((1 - γ) * f x)

/-- The modified Armijo index is the first accepted dyadic index. -/
def IsModifiedDiniArmijoIndex (f : E → ℝ) (γ σ : ℝ) (x d : E) (i : ℕ) : Prop :=
  IsLeast {j | ModifiedDiniArmijo f γ σ x d (dyadicStep j)} i

/-- The modified acceptance test has a least accepted dyadic step under
the same directional hypothesis as the ordinary Armijo test. -/
theorem exists_modifiedDiniArmijoIndex (hγ : γ < 1) (hσ : 0 < σ₀)
    (hD : upperDiniDerivative f x₀ d₀ ≤ ((-σ₀ : ℝ) : EReal)) :
    ∃ i, IsModifiedDiniArmijoIndex f γ σ₀ x₀ d₀ i := by
  obtain ⟨i, hi, _⟩ := existsUnique_diniArmijoIndex hγ hσ hD
  have hex : ∃ j, ModifiedDiniArmijo f γ σ₀ x₀ d₀ (dyadicStep j) :=
    ⟨i, hi.1.trans (sub_le_sub_left (min_le_left _ _) _)⟩
  classical
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hj ↦ Nat.find_min' hex hj⟩

/-- An infinite line-search run with the capped Armijo decrease. -/
structure ModifiedDiniArmijoRun (f : E → ℝ) (X : Set E) (Ξ : E → Set E)
    (σ : E → E → ℝ) (γ : ℝ) (x d : ℕ → E) (i : ℕ → ℕ) : Prop where
  feasible : ∀ k, x k ∈ X
  nonstationary : ∀ k, ¬ IsDiniStationary f X (x k)
  direction : ∀ k, d k ∈ Ξ (x k)
  leastIndex : ∀ k, IsModifiedDiniArmijoIndex f γ (σ (x k) (d k)) (x k) (d k) (i k)
  next : ∀ k, x (k + 1) = x k + dyadicStep (i k) • d k

/-- Along a subsequence satisfying (LS), the minimum of the objective and
the forcing value tends to zero in the modified Armijo run. -/
theorem ModifiedDiniArmijoRun.tendsto_min_objective_forcing_of_limsup
    {σ : E → E → ℝ} {x d : ℕ → E} {i κ : ℕ → ℕ}
    (h : ModifiedDiniArmijoRun f X Ξ σ γ x d i) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ x ∈ X, 0 ≤ f x) (hσ : ∀ k, 0 < σ (x k) (d k)) (hκ : StrictMono κ)
    (hLS : DiniLineSearchCondition f σ x d κ) :
    Tendsto (fun n ↦ min (f (x (κ n))) (σ (x (κ n)) (d (κ n)))) atTop (𝓝 0) := by
  let s k := σ (x k) (d k)
  let τ k := dyadicStep (i k)
  have hfx k := hf (x k) (h.feasible k)
  have hdec (k : ℕ) :
      f (x (k + 1)) ≤ f (x k) - min (γ * τ k * s k) ((1 - γ) * f (x k)) := by
    rw [h.next]
    exact (h.leastIndex k).1
  have hanti : Antitone (f ∘ x) :=
    antitone_nat_of_succ_le fun k ↦ (hdec k).trans (sub_le_self _
      (le_min (mul_nonneg (mul_nonneg hγ.1.le (dyadicStep_pos _).le) (hσ k).le)
        (mul_nonneg (sub_nonneg.mpr hγ.2.le) (hfx k))))
  have hb : BddBelow (range (f ∘ x)) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hfx k⟩
  let L := ⨅ k, f (x k)
  have hL : Tendsto (f ∘ x) atTop (𝓝 L) := tendsto_atTop_ciInf hanti hb
  have hL₀ : 0 ≤ L := ge_of_tendsto' hL hfx
  have hm k : 0 ≤ min (f (x (κ k))) (s (κ k)) := le_min (hfx _) (hσ _).le
  by_cases hz : L = 0
  · exact squeeze_zero hm (fun _ ↦ min_le_left _ _) (hz ▸ hL.comp hκ.tendsto_atTop)
  have hLpos := lt_of_le_of_ne hL₀ (Ne.symm hz)
  have hgap : Tendsto (fun k ↦ f (x (k + 1)) - γ * f (x k)) atTop (𝓝 (L - γ * L)) :=
    (hL.comp (tendsto_add_atTop_nat 1)).sub (hL.const_mul γ)
  have hgap_pos : 0 < L - γ * L := by nlinarith only [mul_pos (sub_pos.mpr hγ.2) hLpos]
  have hordinary : ∀ᶠ k in atTop, f (x (k + 1)) ≤ f (x k) - γ * τ k * s k := by
    filter_upwards [hgap.eventually (lt_mem_nhds hgap_pos)] with k hk
    have hk' : γ * f (x k) < f (x (k + 1)) := sub_pos.mp hk
    by_cases htest : γ * τ k * s k ≤ (1 - γ) * f (x k)
    · simpa only [min_eq_left htest] using hdec k
    · have hd := hdec k
      rw [min_eq_right (le_of_not_ge htest)] at hd
      linarith only [hd, hk']
  have hdiff : Tendsto (fun k ↦ (f (x k) - f (x (k + 1))) / γ) atTop (𝓝 0) := by
    simpa only [sub_self, zero_div, Function.comp_apply] using
      (hL.sub (hL.comp (tendsto_add_atTop_nat 1))).div_const γ
  have hp : Tendsto (fun k ↦ τ k * s k) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦
      mul_nonneg (dyadicStep_pos _).le (hσ k).le) ?_ hdiff
    filter_upwards [hordinary] with k hk
    exact (le_div_iff₀ hγ.1).mpr (by linarith only [hk])
  have hprev (k : ℕ) (hk : 0 < i (κ k)) :
      ¬ DiniArmijo f γ (s (κ k)) (x (κ k)) (d (κ k)) (2 * τ (κ k)) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    intro htry
    have hm' : ModifiedDiniArmijo f γ (s (κ k)) (x (κ k)) (d (κ k)) (dyadicStep j) := by
      have hstep : 2 * τ (κ k) = dyadicStep j := by
        change 2 * dyadicStep (i (κ k)) = dyadicStep j
        rw [hj, two_mul_dyadicStep_succ]
      rw [hstep] at htry
      exact htry.trans (sub_le_sub_left (min_le_left _ _) _)
    have hle := (h.leastIndex (κ k)).2
      (show j ∈ {i | ModifiedDiniArmijo f γ (s (κ k)) (x (κ k)) (d (κ k))
        (dyadicStep i)} from hm')
    exact (Nat.not_succ_le_self j) (hj ▸ hle)
  have hs := tendsto_forcing_of_limsup_of_predecessor hγ hσ (hp.comp hκ.tendsto_atTop) hprev hLS
  exact squeeze_zero hm (fun _ ↦ min_le_right _ _) hs

end LineSearch
