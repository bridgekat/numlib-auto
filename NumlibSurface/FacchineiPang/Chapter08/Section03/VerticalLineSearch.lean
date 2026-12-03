/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Numlib.Optimization.Optimality.Clarke

/-!
# Section 8.3. The vertical complementarity line-search model
-/

open Filter Set
open scoped Topology

namespace FacchineiPang.Chapter08

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- The squared minimum-residual merit function for the constrained vertical
complementarity problem in (8.3.32). -/
noncomputable def verticalMinimumMerit (F G : ι → E → ℝ) (x : E) : ℝ :=
  ∑ i, (min (F i x) (G i x)) ^ 2 / 2

/-- One term of the directional majorant in (8.3.33), using the branch
selected at the base point or the larger derivative at a tie. -/
noncomputable def verticalMinimumMajorantComponent (f g : E → ℝ) (x d : E) : ℝ :=
  if f x < g x then f x * fderiv ℝ f x d else
    if g x < f x then g x * fderiv ℝ g x d else
      max (f x * fderiv ℝ f x d) (g x * fderiv ℝ g x d)

/-- The directional majorant of the merit function used in Section 8.3.4. -/
noncomputable def verticalMinimumMajorant (F G : ι → E → ℝ) (x d : E) : ℝ :=
  ∑ i, verticalMinimumMajorantComponent (F i) (G i) x d

/-- The limsup inequality in Proposition 8.3.20 fails when the active branch
switches between the base point and the trial point. In the scalar example,
both trial and base points have identical merit, while the directional model
at the base points tends to `-1`. -/
theorem proposition_8_3_20_counterexample :
    ∃ (F G : Unit → ℝ → ℝ) (x d t : ℕ → ℝ) (x₀ d₀ : ℝ),
      (∀ i, ContDiff ℝ 1 (F i) ∧ ContDiff ℝ 1 (G i)) ∧
      Tendsto x atTop (𝓝 x₀) ∧ Tendsto d atTop (𝓝 d₀) ∧
      (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
      limsup (fun k => verticalMinimumMajorant F G (x k) (d k)) atTop <
        limsup (fun k =>
          (verticalMinimumMerit F G (x k + t k * d k) - verticalMinimumMerit F G (x k)) / t k)
          atTop := by
  let F (_ : Unit) (y : ℝ) := y - 1
  let G (_ : Unit) (y : ℝ) := -y - 1
  let t (k : ℕ) := 1 / ((k : ℝ) + 1)
  let x (k : ℕ) := t k / 2
  let d (_ : ℕ) : ℝ := -1
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have hx : Tendsto x atTop (𝓝 0) := by simpa only [x, zero_div] using ht.div_const (2 : ℝ)
  have hpx (k : ℕ) : 0 < x k := half_pos (hp k)
  refine ⟨F, G, x, d, t, 0, -1, fun _ => ⟨contDiff_id.sub contDiff_const,
    contDiff_id.neg.sub contDiff_const⟩, hx, tendsto_const_nhds, hp, ht, ?_⟩
  have hmodel (k : ℕ) : verticalMinimumMajorant F G (x k) (d k) = -x k - 1 := by
    have hF : ¬ F () (x k) < G () (x k) := by dsimp [F, G]; linarith [hpx k]
    have hG : G () (x k) < F () (x k) := by dsimp [F, G]; linarith [hpx k]
    have h : HasDerivAt (G ()) (-1) (x k) := (hasDerivAt_id (x k)).neg.sub_const (1 : ℝ)
    simp [verticalMinimumMajorant, verticalMinimumMajorantComponent, hF, hG, d,
      h.hasFDerivAt.fderiv]
    rfl
  have htrial (k : ℕ) : x k + t k * d k = -x k := by simp [x, d]; ring
  have hsame (k : ℕ) : verticalMinimumMerit F G (x k + t k * d k) =
      verticalMinimumMerit F G (x k) := by
    rw [htrial]
    simp only [verticalMinimumMerit, Fintype.sum_unique, F, G, neg_neg]
    rw [min_comm]
  have heq₁ : (fun k => verticalMinimumMajorant F G (x k) (d k)) =
      fun k => -x k - 1 := funext hmodel
  have heq₂ : (fun k =>
      (verticalMinimumMerit F G (x k + t k * d k) - verticalMinimumMerit F G (x k)) / t k)
      = fun _ : ℕ => (0 : ℝ) := by ext k; simp [hsame k]
  have hm : Tendsto (fun k => -x k - 1) atTop (𝓝 (-1 : ℝ)) := by
    simpa only [neg_zero, zero_sub] using hx.neg.sub_const (1 : ℝ)
  rw [heq₁, heq₂, hm.limsup_eq, tendsto_const_nhds.limsup_eq]
  norm_num

end FacchineiPang.Chapter08
