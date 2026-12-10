/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.LineSearch.DiniStep
import NumlibSurface.Texts.FacchineiPang.Chapter08.Section03.BouligandQuadratic
import NumlibSurface.Texts.FacchineiPang.Chapter08.Section03.SequenceCluster

/-!
# Section 8.3. Sequential convergence from forcing values
-/

open Filter Set Topology Optimization LineSearch Optimization.LineSearch
open scoped InnerProductSpace

namespace FacchineiPang.Chapter08

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => Matrix (Fin n) (Fin n) ℝ

/-- **Proposition 8.3.11** of [facchinei2003finite]. The specified forcing
bound gives vanishing displacements along a subsequence with a lower
bound on its objective values. -/
theorem proposition_8_3_11 {θ : E → ℝ} {X : Set E} {Ξ : E → Set E}
    {σ : E → E → ℝ} {γ : ℝ} {x d : ℕ → E} {i κ : ℕ → ℕ}
    (_hX : Convex ℝ X) (_hθ : LocallyLipschitzOn X θ) (_hΞ : IsDiniDirectionMap θ X Ξ)
    (h : algorithm_8_3_2 θ X Ξ σ γ x d i) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hσ : ∀ k, 0 < σ (x k) (d k)) (hκ : StrictMono κ)
    (hb : BddBelow (range fun k ↦ θ (x (κ k))))
    {c ζ : ℝ} (hc : 0 < c) (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    (hbound : ∀ k, ‖d (κ k)‖ ≤ c * max (σ (x (κ k)) (d (κ k)))
      (σ (x (κ k)) (d (κ k)) ^ ζ)) :
    Tendsto (fun k ↦ ‖x (κ k + 1) - x (κ k)‖) atTop (𝓝 0) :=
  h.tendsto_step_norm_of_forcing_bound hγ.1 (fun k ↦ (hσ k).le) hκ hb hc.le hζ hbound

/-- **Corollary 8.3.12** of [facchinei2003finite], using the full-run
positive lower quadratic bound stated before the corollary and an upper
bound on a subsequence converging to the isolated accumulation point. -/
theorem corollary_8_3_12 {θ : E → ℝ} {X : Set E} {a : E} {H : ℕ → M}
    {u d : ℕ → E} {i κ : ℕ → ℕ} {γ c C : ℝ} {L : E →L[ℝ] ℝ}
    (hX : IsClosed X) (hXc : Convex ℝ X) (hθ : ∀ x ∈ X, BouligandDifferentiableAt θ x)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hH : ∀ k, (H k).PosDef)
    (h : algorithm_8_3_6 θ X H γ u d i)
    (hκ : StrictMono κ) (hu : Tendsto (u ∘ κ) atTop (𝓝 a))
    (hIso : ∃ R > 0, ∀ z, dist z a < R → MapClusterPt z atTop u → z = a)
    (hc : 0 < c) (hC : 0 < C) (hL : HasStrictFDerivAt θ L a)
    (hlo : ∀ k (v : E), c * ‖v‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin (H k) v, v⟫_ℝ)
    (hhi : ∀ k (v : E), ⟪Matrix.toEuclideanLin (H (κ k)) v, v⟫_ℝ ≤ C * ‖v‖ ^ 2) :
    Tendsto u atTop (𝓝 a) ∧ equation_8_2_2 X θ a := by
  have hstat := proposition_8_3_7 hX hXc hθ hγ hH h hκ hc hC
    (fun k v ↦ ⟨hlo (κ k) v, hhi k v⟩) hu hL
  have ha := MapClusterPt.of_comp hκ.tendsto_atTop hu.mapClusterPt
  let σ k := -bouligandDerivative θ (u k) (d k)
  have hD k := (hθ (u k) (h.1.feasible k)).hasBouligandDerivativeAt
  have hQ k (v : E) : 0 ≤ ⟪Matrix.toEuclideanLin (H k) v, v⟫_ℝ :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hlo k v)
  have hσ k : 0 ≤ σ k :=
    (neg_pos.mpr ((h.2 k).bouligand_neg hXc (h.1.feasible k) (hD k) (hQ k)
      (h.1.nonstationary k))).le
  have hdir k : ‖d k‖ ≤ Real.sqrt (2 / c) * max (σ k) (σ k ^ (1 / 2 : ℝ)) := by
    have hm := ((h.2 k).value_nonpos_and_eq_zero_iff hXc (h.1.feasible k) (hD k) (hQ k)).1
    change bouligandDerivative θ (u k) (d k) +
      ⟪Matrix.toEuclideanLin (H k) (d k), d k⟫_ℝ / 2 ≤ 0 at hm
    have hsq : ‖d k‖ ^ 2 ≤ (2 / c) * σ k := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hc).mpr
      dsimp only [σ]
      nlinarith only [hm, hlo k (d k)]
    have hsq' : ‖d k‖ ≤ Real.sqrt (2 / c) * Real.sqrt (σ k) := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) hc.le), Real.sq_sqrt (hσ k)]
      exact hsq
    rw [Real.sqrt_eq_rpow (σ k)] at hsq'
    exact hsq'.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _))
  have hsubseqSteps (φ : ℕ → ℕ) (hφ : StrictMono φ) (hφlim : Tendsto (u ∘ φ) atTop (𝓝 a)) :
      Tendsto (fun k ↦ ‖u (φ k + 1) - u (φ k)‖) atTop (𝓝 0) :=
    h.1.tendsto_step_norm_of_forcing_bound hγ.1 hσ hφ
      ((hL.continuousAt.tendsto.comp hφlim).isCompact_insert_range.bddBelow.mono
        (subset_insert _ _))
      (Real.sqrt_nonneg (2 / c)) (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
      (fun k ↦ hdir (φ k))
  have hall := tendsto_of_isolated_mapClusterPt_of_subseq_steps ha hIso
    (fun φ hφ hl ↦ by simpa only [dist_eq_norm] using hsubseqSteps φ hφ hl)
  exact ⟨hall, hstat⟩

end FacchineiPang.Chapter08
