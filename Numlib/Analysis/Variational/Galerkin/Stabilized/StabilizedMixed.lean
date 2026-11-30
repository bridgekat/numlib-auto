/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Galerkin.Mixed.MixedStability

/-!
# Mixed stability with a pressure stabilization

Stable tests for the coarse pressure and coercivity of the penalty on the
remaining pressure give a lower bound of the stabilized mixed form.
-/

namespace NonlinearGalerkin

noncomputable section

variable {U Q : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The stabilized mixed form with negative velocity–pressure couplings
and a negative pressure penalty. -/
def stabilizedMixedForm (a : U →L[ℝ] U →L[ℝ] ℝ) (b : Q →L[ℝ] U →L[ℝ] ℝ)
    (c : Q →L[ℝ] Q →L[ℝ] ℝ) : (U × Q) →L[ℝ] (U × Q) →L[ℝ] ℝ :=
  let u := ContinuousLinearMap.fst ℝ U Q
  let p := ContinuousLinearMap.snd ℝ U Q
  a.bilinearComp u u - b.bilinearComp p u - b.flip.bilinearComp u p - c.bilinearComp p p

/-- Evaluation gives the two mixed couplings and the pressure penalty. -/
theorem stabilizedMixedForm_apply (a : U →L[ℝ] U →L[ℝ] ℝ) (b : Q →L[ℝ] U →L[ℝ] ℝ)
    (c : Q →L[ℝ] Q →L[ℝ] ℝ) (x y : U × Q) :
    stabilizedMixedForm a b c x y =
      a x.1 y.1 - b x.2 y.1 - b y.2 x.1 - c x.2 y.2 := rfl

private theorem weighted_cross_le (δ d x y : ℝ) (hδ : 0 ≤ δ) :
    δ * (d * x * y) ≤ (δ * d ^ 2) * x ^ 2 + (δ / 4) * y ^ 2 := by
  nlinarith only [mul_nonneg hδ (sq_nonneg (d * x - y / 2))]

set_option maxHeartbeats 550000 in
-- The estimate combines the coarse-pressure test with the fluctuation energy.
omit [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- Uniform mixed B-stability from prescribed bounds on the velocity
energy, divergence, and fluctuation penalty. The same constant works
for every pair of spaces and forms satisfying these bounds. -/
theorem exists_uniform_stabilizedMixedForm_bStable
    {α κ L a₀ b₀ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hL : 0 ≤ L)
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) :
    ∃ γ > 0, ∀ {U Q : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
      [NormedAddCommGroup Q] [NormedSpace ℝ Q]
      (a : U →L[ℝ] U →L[ℝ] ℝ) (b : Q →L[ℝ] U →L[ℝ] ℝ)
      (c : Q →L[ℝ] Q →L[ℝ] ℝ) (P : Q →L[ℝ] Q),
      ‖a‖ ≤ a₀ → ‖b‖ ≤ b₀ →
      (∀ u, α * ‖u‖ ^ 2 ≤ a u u) → (∀ p, ‖P p‖ ≤ ‖p‖) →
      (∀ p, ∃ v, ‖v‖ ≤ L * ‖P p‖ ∧ ‖P p‖ ^ 2 ≤ b (P p) v) →
      (∀ p, κ * ‖p - P p‖ ^ 2 ≤ c p p) →
      ∀ x : U × Q, γ * ‖x‖ ≤ ‖stabilizedMixedForm a b c x‖ := by
  let A := a₀ * L
  let B := b₀ * L
  let s := A ^ 2 + B ^ 2 + 1
  have hs : 0 < s := by dsimp only [s]; positivity
  let δ := min α κ / (2 * s)
  have hδ : 0 < δ := div_pos (lt_min hα hκ) (by positivity)
  have hδs : δ * s = min α κ / 2 := by
    dsimp only [δ]
    field_simp [hs.ne']
  have hδA : δ * A ^ 2 ≤ α / 2 := calc
    _ ≤ δ * s := mul_le_mul_of_nonneg_left (by dsimp only [s]; nlinarith only [sq_nonneg B]) hδ.le
    _ = _ := hδs
    _ ≤ _ := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδB : δ * B ^ 2 ≤ κ / 2 := calc
    _ ≤ δ * s := mul_le_mul_of_nonneg_left (by dsimp only [s]; nlinarith only [sq_nonneg A]) hδ.le
    _ = _ := hδs
    _ ≤ _ := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let m := min (α / 2) (min (δ / 2) (κ / 2))
  have hm : 0 < m := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let k := 1 + δ * L
  have hk : 0 < k := by dsimp only [k]; positivity
  refine ⟨(m / 3) / k, by positivity, ?_⟩
  intro U Q _ _ _ _ a b c P hna hnb ha hP htest hc x
  rcases x with ⟨u, p⟩
  obtain ⟨v, hv, hb⟩ := htest p
  let y : U × Q := (u - δ • v, -p)
  let x : U × Q := (u, p)
  let U₀ := ‖u‖
  let P₀ := ‖P p‖
  let R₀ := ‖p - P p‖
  let F := stabilizedMixedForm a b c
  have hay : a u v ≤ A * U₀ * P₀ := by
    calc
      _ ≤ ‖a u v‖ := le_abs_self _
      _ ≤ ‖a‖ * ‖u‖ * ‖v‖ := a.le_opNorm₂ _ _
      _ ≤ a₀ * ‖u‖ * ‖v‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hna (norm_nonneg _)) (norm_nonneg _)
      _ ≤ a₀ * ‖u‖ * (L * P₀) := by gcongr
      _ = _ := by dsimp only [A, U₀]; ring
  have hby : -(b (p - P p) v) ≤ B * R₀ * P₀ := by
    calc
      _ ≤ ‖b (p - P p) v‖ := neg_le_abs _
      _ ≤ ‖b‖ * ‖p - P p‖ * ‖v‖ := b.le_opNorm₂ _ _
      _ ≤ b₀ * ‖p - P p‖ * ‖v‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnb (norm_nonneg _)) (norm_nonneg _)
      _ ≤ b₀ * ‖p - P p‖ * (L * P₀) := by gcongr
      _ = _ := by dsimp only [B, R₀]; ring
  have hbp : P₀ ^ 2 - B * R₀ * P₀ ≤ b p v := by
    have hsplit : b p v = b (P p) v + b (p - P p) v := by
      rw [← add_apply, ← map_add, add_sub_cancel]
    linarith only [hsplit, hb, hby]
  have hrow : F x y = a u u - δ * a u v + δ * b p v + c p p := by
    change stabilizedMixedForm a b c (u, p) (u - δ • v, -p) = _
    rw [stabilizedMixedForm_apply]
    simp only [map_sub, map_smul, map_neg, smul_eq_mul, neg_apply]
    ring
  have hval : (α / 2) * U₀ ^ 2 + (δ / 2) * P₀ ^ 2 + (κ / 2) * R₀ ^ 2 ≤ F x y := by
    have h1 := mul_le_mul_of_nonneg_left hay hδ.le
    have h2 := mul_le_mul_of_nonneg_left hbp hδ.le
    have h3 := weighted_cross_le δ A U₀ P₀ hδ.le
    have h4 := weighted_cross_le δ B R₀ P₀ hδ.le
    have h5 := mul_le_mul_of_nonneg_right hδA (sq_nonneg U₀)
    have h6 := mul_le_mul_of_nonneg_right hδB (sq_nonneg R₀)
    have ha' : α * U₀ ^ 2 ≤ a u u := ha u
    have hc' : κ * R₀ ^ 2 ≤ c p p := hc p
    linarith only [hrow, h1, h2, h3, h4, h5, h6, ha', hc']
  have hcoarse : ‖p‖ ≤ P₀ + R₀ := by
    have hp : p = P p + (p - P p) := by abel
    calc
      ‖p‖ = ‖P p + (p - P p)‖ := congrArg norm hp
      _ ≤ _ := norm_add_le _ _
  have hx : ‖x‖ ≤ U₀ + P₀ + R₀ := by
    change max U₀ ‖p‖ ≤ _
    refine max_le ?_ (hcoarse.trans ?_)
    · linarith only [norm_nonneg (P p), norm_nonneg (p - P p)]
    · linarith only [norm_nonneg u]
  have hxsq : ‖x‖ ^ 2 ≤ 3 * (U₀ ^ 2 + P₀ ^ 2 + R₀ ^ 2) := by
    have ht := (sq_le_sq₀ (norm_nonneg x) (add_nonneg
      (add_nonneg (norm_nonneg u) (norm_nonneg (P p))) (norm_nonneg (p - P p)))).mpr hx
    nlinarith only [ht, sq_nonneg (U₀ - P₀), sq_nonneg (U₀ - R₀), sq_nonneg (P₀ - R₀)]
  have hnorm : (m / 3) * ‖x‖ ^ 2 ≤ F x y := by
    have h₁ : m ≤ α / 2 := min_le_left _ _
    have h₂ : m ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h₃ : m ≤ κ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hA := mul_le_mul_of_nonneg_right h₁ (sq_nonneg U₀)
    have hP' := mul_le_mul_of_nonneg_right h₂ (sq_nonneg P₀)
    have hR := mul_le_mul_of_nonneg_right h₃ (sq_nonneg R₀)
    have hh := mul_le_mul_of_nonneg_left hxsq (by positivity : 0 ≤ m / 3)
    linarith only [hh, hA, hP', hR, hval]
  have hy : ‖y‖ ≤ k * ‖x‖ := by
    change max ‖u - δ • v‖ ‖-p‖ ≤ k * ‖x‖
    have h₁ : ‖u‖ ≤ ‖x‖ := le_max_left _ _
    have h₂ : ‖p‖ ≤ ‖x‖ := le_max_right _ _
    have h₃ : ‖v‖ ≤ L * ‖x‖ := hv.trans (mul_le_mul_of_nonneg_left ((hP p).trans h₂) hL)
    rw [norm_neg]
    have hk₁ : 1 ≤ k := le_add_of_nonneg_right (mul_nonneg hδ.le hL)
    refine max_le ?_ (h₂.trans (le_mul_of_one_le_left (norm_nonneg _) hk₁))
    calc
      _ ≤ ‖u‖ + ‖δ • v‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + δ * (L * ‖x‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
        exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₃ hδ.le)
      _ = _ := by dsimp only [k]; ring
  change ((m / 3) / k) * ‖x‖ ≤ ‖F x‖
  rcases eq_or_lt_of_le (norm_nonneg x) with hz | ht
  · rw [← hz, mul_zero]
    exact norm_nonneg _
  · have hcap : (m / 3) * ‖x‖ ^ 2 ≤ ‖F x‖ * (k * ‖x‖) := calc
      _ ≤ F x y := hnorm
      _ ≤ ‖F x y‖ := le_abs_self _
      _ ≤ ‖F x‖ * ‖y‖ := (F x).le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    rw [div_mul_eq_mul_div, div_le_iff₀ hk]
    apply (mul_le_mul_iff_right₀ ht).mp
    convert hcap using 1 <;> ring


/-- Coercive velocity energy, stable divergence tests for the coarse
pressure, and a coercive penalty on the pressure fluctuation give mixed
B-stability. The constant depends on the displayed bounds and is uniform
when those bounds are fixed. -/
theorem stabilizedMixedForm_bStable_of_coarsePressure
    (a : U →L[ℝ] U →L[ℝ] ℝ) (b : Q →L[ℝ] U →L[ℝ] ℝ)
    (c : Q →L[ℝ] Q →L[ℝ] ℝ) (P : Q →L[ℝ] Q)
    {α κ L : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hL : 0 ≤ L)
    (ha : ∀ u, α * ‖u‖ ^ 2 ≤ a u u)
    (hP : ∀ p, ‖P p‖ ≤ ‖p‖)
    (htest : ∀ p, ∃ v, ‖v‖ ≤ L * ‖P p‖ ∧ ‖P p‖ ^ 2 ≤ b (P p) v)
    (hc : ∀ p, κ * ‖p - P p‖ ^ 2 ≤ c p p) :
    ∃ γ > 0, ∀ x : U × Q, γ * ‖x‖ ≤ ‖stabilizedMixedForm a b c x‖ := by
  obtain ⟨γ, hγ, h⟩ := exists_uniform_stabilizedMixedForm_bStable hα hκ hL
    (norm_nonneg a) (norm_nonneg b)
  exact ⟨γ, hγ, h a b c P le_rfl le_rfl ha hP htest hc⟩

/-- A mixed stability bound for the ordinary product transfers to the
mixed sum norm. Each norm change costs at most a factor of two. -/
theorem mixedForm_bStable_withLp_one
    (A : (U × Q) →L[ℝ] (U × Q) →L[ℝ] ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hA : ∀ x : U × Q, γ * ‖x‖ ≤ ‖A x‖)
    (z : WithLp 1 (U × Q)) :
    let e := (WithLp.prodContinuousLinearEquiv 1 ℝ U Q).toContinuousLinearMap
    (γ / 4) * ‖z‖ ≤ ‖A.bilinearComp e e z‖ := by
  let e := WithLp.prodContinuousLinearEquiv 1 ℝ U Q
  let G := A.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap z
  have hnorm (w : U × Q) : ‖e.symm w‖ ≤ 2 * ‖w‖ := by
    change ‖WithLp.toLp 1 w‖ ≤ 2 * ‖w‖
    rw [WithLp.prod_norm_eq_of_L1]
    change ‖w.1‖ + ‖w.2‖ ≤ 2 * max ‖w.1‖ ‖w.2‖
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hdual : ‖A (e z)‖ ≤ 2 * ‖G‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    calc
      ‖A (e z) w‖ = ‖G (e.symm w)‖ := by
        change ‖A (e z) w‖ = ‖A (e z) (e (e.symm w))‖
        rw [e.apply_symm_apply]
      _ ≤ ‖G‖ * ‖e.symm w‖ := G.le_opNorm _
      _ ≤ ‖G‖ * (2 * ‖w‖) := mul_le_mul_of_nonneg_left (hnorm w) (norm_nonneg _)
      _ = _ := by ring
  have hnorm' : ‖z‖ ≤ 2 * ‖e z‖ := by simpa only [e.symm_apply_apply] using hnorm (e z)
  change (γ / 4) * ‖z‖ ≤ ‖G‖
  nlinarith only [mul_le_mul_of_nonneg_left hnorm' hγ, hA (e z), hdual]


end
end NonlinearGalerkin
