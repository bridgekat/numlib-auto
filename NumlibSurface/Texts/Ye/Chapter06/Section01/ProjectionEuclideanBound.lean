/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section01.GaussianQuartic

/-!
# Ye, Section 6.1.2: The Euclidean projection bound

This module proves Theorem 6.3 of [ye1997interior] under Assumption 6.1. Retaining the negative
mixed term in the squared norm of (6.2), the fourth-power concentration of the transverse direction
gives
$$\|Pq\| \le \frac{\|r\|^2}{4}\Bigl(2\xi^2 + \frac{6.5}{n}\Bigr)^{1/2},
  \qquad \xi = \|r\|_\infty / \|r\|,$$
with probability tending to one. The weaker bound derived in the source after Lemma 6.5 is also
proved.

## Main results

* Theorem 6.3, `Ye.theorem_6_3`: both parts of the theorem.
* `Ye.theorem_6_3_i_weaker`: the bound $\frac{\|r\|^2}{4}(3\xi + \sqrt{3\log n / n})$ derived after
  Lemma 6.5.
-/

open Filter Matrix MeasureTheory Set
open scoped Matrix Topology

namespace Ye

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev O (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

private theorem projectionFrame_eta_sq {k : ℕ} (F : O (k + 1))
    {P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hs : P.IsSymm) (hi : P * P = P) :
    let g := WithLp.ofLp (projectionFrameAxis F)
    let p := P *ᵥ ((2 : ℝ) • g)
    let ζ := projectionAngle g p
    (Real.sqrt (1 - ζ ^ 2)) ^ 2 + ζ ^ 2 = 1 := by
  dsimp only
  let g := WithLp.ofLp (projectionFrameAxis F)
  let p := P *ᵥ ((2 : ℝ) • g)
  let q := (2 : ℝ) • g - p
  have hunit : g ⬝ᵥ g = 1 := by
    rw [Matrix.dotProduct_self_eq_norm_sq]
    change ‖projectionFrameAxis F‖ ^ 2 = 1
    rw [projectionFrameAxis_norm, one_pow]
  have hpq : p + q = (2 : ℝ) • g := by dsimp [q]; abel
  have hζ := projectionAngle_sq_le_one hunit hpq (projector_split_orthogonal hs hi _)
  exact (congrArg (· + projectionAngle g p ^ 2) (Real.sq_sqrt (sub_nonneg.mpr hζ))).trans
    (sub_add_cancel _ _)

/-- The deterministic estimate for Theorem 6.3(i). Its transverse term
is the sum of fourth powers, with no dependence on the axial angle. -/
theorem projection_product_sq_le_transverse_fourth {n : ℕ}
    {g u : Fin n → ℝ} (hg : ∑ i, g i ^ 2 = 1) (hu : ∑ i, u i ^ 2 = 1)
    {ζ η : ℝ} (hη : η ^ 2 + ζ ^ 2 = 1) :
    ‖(WithLp.toLp 2 (fun i ↦ ((1 + ζ) * g i + η * u i) *
      ((1 - ζ) * g i - η * u i)) : E n)‖ ^ 2 ≤ 2 * ‖g‖ ^ 2 + 2 * ∑ i, u i ^ 4 := by
  let y := η ^ 2
  let L := ∑ i, g i ^ 2 * u i ^ 2
  let M := ∑ i, u i ^ 4
  let G := ∑ i, g i ^ 4
  have hy : 0 ≤ y := sq_nonneg η
  have hy₁ : y ≤ 1 := by dsimp [y]; nlinarith only [hη, sq_nonneg ζ]
  have hL : 0 ≤ L := Finset.sum_nonneg (fun _ _ ↦ by positivity)
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ ↦ by positivity)
  have hc (i : Fin n) : g i ^ 2 ≤ ‖g‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg (g i)) (norm_le_pi_norm g i) 2
  have hL' : L ≤ ‖g‖ ^ 2 := by
    calc
      L ≤ ∑ i, ‖g‖ ^ 2 * u i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)
      _ = ‖g‖ ^ 2 := by rw [← Finset.mul_sum, hu, mul_one]
  have hG : G ≤ ‖g‖ ^ 2 := by
    calc
      G = ∑ i, g i ^ 2 * g i ^ 2 := Finset.sum_congr rfl (fun i _ ↦ by ring)
      _ ≤ ∑ i, ‖g‖ ^ 2 * g i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)
      _ = ‖g‖ ^ 2 := by rw [← Finset.mul_sum, hg, mul_one]
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ i, (((1 + ζ) * g i + η * u i) * ((1 - ζ) * g i - η * u i)) ^ 2) ≤ _
  calc
    _ ≤ ∑ i, (2 * y ^ 2 * (g i ^ 4 + u i ^ 4) +
        (8 * y - 12 * y ^ 2) * (g i ^ 2 * u i ^ 2)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [(projection_product_eq (g := g) (v := u) hη i).1]
      let A := η ^ 2 * g i ^ 2 - η ^ 2 * u i ^ 2
      let B := 2 * ζ * η * g i * u i
      have h : (A - B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A+B)]
      calc
        _ = (A - B) ^ 2 := by dsimp [A, B]; ring
        _ ≤ 2 * A ^ 2 + 2 * B ^ 2 := h
        _ = _ := by
          dsimp [A, B, y]
          nlinarith only [congrArg (· * (8 * η ^ 2 * g i ^ 2 * u i ^ 2)) hη]
    _ = 2 * y ^ 2 * (G + M) + (8 * y - 12 * y ^ 2) * L := by
      dsimp [G, M, L]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * ‖g‖ ^ 2 + 2 * M := by
      have hy₂ : y ^ 2 ≤ 1 := by simpa using (sq_le_sq₀ hy zero_le_one).2 hy₁
      have hYM : 2 * y ^ 2 * M ≤ 2 * M := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hy₂) hM]
      have hYG := mul_le_mul_of_nonneg_left hG (show 0 ≤ 2 * y ^ 2 by positivity)
      by_cases hC : 0 ≤ 8 * y - 12 * y ^ 2
      · have hCL := mul_le_mul_of_nonneg_left hL' hC
        have hcoef : 8 * y - 10 * y ^ 2 ≤ 2 := by nlinarith [sq_nonneg (5 * y - 2)]
        nlinarith only [hYG, hCL, hYM,
          mul_nonneg (sub_nonneg.mpr hcoef) (sq_nonneg ‖g‖)]
      · have hh : (8 * y - 12 * y ^ 2) * L ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) hL
        nlinarith only [hYG, hYM, hh, mul_nonneg (sub_nonneg.mpr hy₂) (sq_nonneg ‖g‖)]

/-- The residual-normalized Euclidean projection bound in terms of the
fourth powers of the transverse coordinates. -/
theorem projection_product_euclidean_of_frame_fourth {k d : ℕ}
    {μ : Measure (Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)} (hμ : assumption_6_1 d μ)
    (hd : 0 < d) (hdn : d < k + 1) {r : E (k + 1)} (F : O (k + 1))
    (hF : r = (‖r‖ / 2) • ((2 : ℝ) • projectionFrameAxis F)) (a : ℝ) :
    ∀ᵐ P ∂μ,
      (∑ i, (projectionFrameComplementIsometry F (projectionFrameDirection F P) i) ^ 4) ≤ a →
      ‖(WithLp.toLp 2 (projectionCoordinateProduct (WithLp.ofLp r) P) : E (k + 1))‖ ≤
        ‖r‖ ^ 2 / 4 * Real.sqrt (2 * (‖WithLp.ofLp r‖ / ‖r‖) ^ 2 + 2 * a) := by
  filter_upwards [lemma_6_4_projectionFrame_decomposition hμ hd hdn F,
    assumption_6_1_ae_projector hμ] with P hP hp
  intro hbound
  by_cases hr : r = 0
  · have hz : projectionCoordinateProduct 0 P = 0 := by
      ext i
      simp [projectionCoordinateProduct]
    simp [hr, hz]
  have hn := norm_ne_zero_iff.mpr hr
  let g := WithLp.ofLp (projectionFrameAxis F)
  let p := P *ᵥ ((2 : ℝ) • g)
  let q := (2 : ℝ) • g - p
  let ζ := projectionAngle g p
  let η := Real.sqrt (1 - ζ ^ 2)
  let u := projectionFrameComplement F *ᵥ WithLp.ofLp (projectionFrameDirection F P)
  have hη : η ^ 2 + ζ ^ 2 = 1 := projectionFrame_eta_sq F hp.1 hp.2.1
  have hg : ∑ i, g i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq (projectionFrameAxis F), projectionFrameAxis_norm, one_pow]
  have hu : ∑ i, u i ^ 2 = 1 := by
    change ∑ i, (projectionFrameComplementIsometry F (projectionFrameDirection F P) i) ^ 2 = 1
    rw [← EuclideanSpace.real_norm_sq_eq, LinearIsometry.norm_map, hP.1, one_pow]
  have hξ : ‖g‖ = ‖WithLp.ofLp r‖ / ‖r‖ := by
    have hr' : WithLp.ofLp r = ‖r‖ • g := by
      have he := congrArg WithLp.ofLp hF
      change WithLp.ofLp r = (‖r‖ / 2) • ((2 : ℝ) • g) at he
      rw [smul_smul, div_mul_cancel₀ _ (by norm_num)] at he
      exact he
    rw [hr', norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_div_cancel_left₀ _ hn]
  have hform : projectionCoordinateProduct ((2 : ℝ) • g) P =
      fun i ↦ ((1 + ζ) * g i + η * u i) * ((1 - ζ) * g i - η * u i) := by
    ext i
    have hpi : p i = (1 + ζ) * g i + η * u i := congrFun hP.2 i
    have hqi : q i = (1 - ζ) * g i - η * u i := by
      change 2 * g i - p i = _
      rw [hpi]
      ring
    change p i * q i = _
    rw [hpi, hqi]
  change (∑ i, u i ^ 4) ≤ a at hbound
  have ha : 0 ≤ a := (Finset.sum_nonneg fun _ _ ↦ by positivity).trans hbound
  have hnorm : ‖(WithLp.toLp 2 (projectionCoordinateProduct ((2 : ℝ) • g) P) : E (k + 1))‖ ≤
      Real.sqrt (2 * ‖g‖ ^ 2 + 2 * a) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by positivity), hform]
    exact (projection_product_sq_le_transverse_fourth hg hu hη).trans (by linarith only [hbound])
  have hr' : WithLp.ofLp r = (‖r‖ / 2) • ((2 : ℝ) • g) := congrArg WithLp.ofLp hF
  conv_lhs => rw [hr', projectionCoordinateProduct_smul, WithLp.toLp_smul, norm_smul,
    Real.norm_of_nonneg (sq_nonneg _)]
  rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← hξ]
  exact mul_le_mul_of_nonneg_left hnorm (by positivity)

/-- Theorem 6.3(i). The Euclidean norm of the coordinate product is at most
`‖r‖² / 4 * √(2ξ² + 6.5/n)`, where `ξ = ‖r‖∞/‖r‖`, with high probability. -/
theorem theorem_6_3_i
    (μ : (n : ℕ) → Measure (Matrix (Fin n) (Fin n) ℝ)) (d : ℕ → ℕ)
    (hμ : ∀ n, assumption_6_1 (d n) (μ n)) (r : ∀ n, E n) :
    Tendsto (fun n ↦ (μ n).real {P |
      ‖(WithLp.toLp 2 (projectionCoordinateProduct (WithLp.ofLp (r n)) P) : E n)‖ ≤
        ‖r n‖ ^ 2 / 4 * Real.sqrt (2 * (‖WithLp.ofLp (r n)‖ / ‖r n‖) ^ 2 + (13 / 2 : ℝ) / n)})
          atTop (𝓝 1) := by
  let B (n : ℕ) := {P : Matrix (Fin n) (Fin n) ℝ |
    ‖(WithLp.toLp 2 (projectionCoordinateProduct (WithLp.ofLp (r n)) P) : E n)‖ ≤
      ‖r n‖ ^ 2 / 4 * Real.sqrt (2 * (‖WithLp.ofLp (r n)‖ / ‖r n‖) ^ 2 + (13 / 2 : ℝ) / n)}
  choose F hF using fun k : ℕ ↦ exists_projectionFrameAxis_eq_smul k (r (k + 1))
  have hlim := gaussianSphereLaw_frameFourth_highProbability F
  change Tendsto (fun n ↦ (μ n).real (B n)) atTop (𝓝 1)
  apply (tendsto_add_atTop_iff_nat 1).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)
  · have : IsProbabilityMeasure (μ (k + 1)) := (hμ _).2.1
    let a : ℝ := (13 / 4 : ℝ) / ((k + 1 : ℕ) : ℝ)
    by_cases hd : 0 < d (k + 1) ∧ d (k + 1) < k + 1
    · refine measureReal_ge_sphere_of_ae_projectionFrameDirection (hμ _) hd.1 hd.2 (F k)
        (measurableSet_projectionFrameFourth_le (F k) a) ?_
      filter_upwards [projection_product_euclidean_of_frame_fourth (hμ _) hd.1 hd.2
        (F k) (hF k) a] with P hP
      intro hPG
      have ha : 2 * a = (13 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ) := by dsimp [a]; ring
      simpa only [B, mem_ofPred_eq, ha] using hP hPG
    · have hD := (hμ (k + 1)).1
      have htriv : d (k + 1) = 0 ∨ d (k + 1) = k + 1 := by omega
      have hfull : B (k + 1) =ᵐ[μ (k + 1)] univ := by
        filter_upwards [assumption_6_1_ae_projectionCoordinateProduct_eq_zero (hμ _) htriv
          (WithLp.ofLp (r (k + 1)))] with P hP
        simp only [B, mem_ofPred_eq, hP, WithLp.toLp_zero, norm_zero, mem_univ, iff_true]
        positivity
      rw [measureReal_congr hfull, probReal_univ]
      exact measureReal_le_one
  · have : IsProbabilityMeasure (μ (k + 1)) := (hμ _).2.1
    exact measureReal_le_one

/-- The weaker Euclidean bound stated after Lemma 6.5, rescaled to the
original residual. -/
theorem theorem_6_3_i_weaker
    (μ : (n : ℕ) → Measure (Matrix (Fin n) (Fin n) ℝ)) (d : ℕ → ℕ)
    (hμ : ∀ n, assumption_6_1 (d n) (μ n)) (r : ∀ n, E n) :
    Tendsto (fun n ↦ (μ n).real {P |
      ‖(WithLp.toLp 2 (projectionCoordinateProduct (WithLp.ofLp (r n)) P) : E n)‖ ≤
        ‖r n‖ ^ 2 / 4 * (3 * (‖WithLp.ofLp (r n)‖ / ‖r n‖) +
          Real.sqrt (3 * Real.log (n : ℝ) / (n : ℝ)))}) atTop (𝓝 1) := by
  have hlog : ∀ᶠ n : ℕ in atTop, (3 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (theorem_6_3_i μ d hμ r)
    tendsto_const_nhds ?_ (Eventually.of_forall fun n ↦ ?_)
  · filter_upwards [hlog, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
    have : IsProbabilityMeasure (μ n) := (hμ n).2.1
    refine measureReal_mono (h₂ := measure_ne_top _ _) ?_
    intro P hP
    have hξ : 0 ≤ ‖WithLp.ofLp (r n)‖ / ‖r n‖ := by positivity
    have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hcoef : (13 / 2 : ℝ) / n ≤ 3 * Real.log (n : ℝ) / n :=
      div_le_div_of_nonneg_right (by linarith) hN.le
    simp only [mem_ofPred_eq] at hP ⊢
    refine hP.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc
      Real.sqrt (2 * (‖WithLp.ofLp (r n)‖ / ‖r n‖) ^ 2 + (13 / 2 : ℝ) / n) ≤
          Real.sqrt ((3 * (‖WithLp.ofLp (r n)‖ / ‖r n‖)) ^ 2 +
            3 * Real.log (n : ℝ) / n) := by
        apply Real.sqrt_le_sqrt
        nlinarith only [hcoef, sq_nonneg (‖WithLp.ofLp (r n)‖ / ‖r n‖)]
      _ ≤ 3 * (‖WithLp.ofLp (r n)‖ / ‖r n‖) + Real.sqrt (3 * Real.log (n : ℝ) / n) := by
        let x := 3 * (‖WithLp.ofLp (r n)‖ / ‖r n‖)
        let y := 3 * Real.log (n : ℝ) / n
        change Real.sqrt (x ^ 2 + y) ≤ x + Real.sqrt y
        have hx : 0 ≤ x := by positivity
        have hy : 0 ≤ y := by dsimp [y]; positivity
        apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg hx (Real.sqrt_nonneg _))).1
        rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) hy)]
        nlinarith only [Real.sq_sqrt hy, mul_nonneg hx (Real.sqrt_nonneg y)]
  · have : IsProbabilityMeasure (μ n) := (hμ n).2.1
    exact measureReal_le_one

/-- **Theorem 6.3** of [ye1997interior]. For each $n$ let $\mu_n$ be a law of random
$d(n)$-dimensional subspaces of $\mathbb{R}^n$ satisfying Assumption 6.1, let $r_n \in
\mathbb{R}^n$, and let $\xi = \|r\|_\infty / \|r\|$. Let $p$ and $q$ be the projections of $r$ onto
the subspace and its orthogonal complement. Then, with probability tending to one as $n \to \infty$,
$$\text{(i)}\quad \|Pq\| \le \frac{\|r\|^2}{4}\Bigl(2\xi^2 + \frac{6.5}{n}\Bigr)^{1/2},
  \qquad \text{(ii)}\quad \|Pq\|_\infty^- \le \frac{\log n}{n}\|r\|^2,$$
where $Pq$ is the coordinatewise product of $p$ and $q$, and $\|Pq\|_\infty^-$ is the largest
magnitude of a negative coordinate of $Pq$ (zero if there is none). -/
theorem theorem_6_3
    (μ : (n : ℕ) → Measure (Matrix (Fin n) (Fin n) ℝ)) (d : ℕ → ℕ)
    (hμ : ∀ n, assumption_6_1 (d n) (μ n)) (r : ∀ n, E n) :
    (Tendsto (fun n ↦ (μ n).real {P |
      ‖(WithLp.toLp 2 (projectionCoordinateProduct (WithLp.ofLp (r n)) P) : E n)‖ ≤
        ‖r n‖ ^ 2 / 4 * Real.sqrt (2 * (‖WithLp.ofLp (r n)‖ / ‖r n‖) ^ 2 + (13 / 2 : ℝ) / n)})
          atTop (𝓝 1)) ∧
    Tendsto (fun n ↦ (μ n).real {P |
      ‖fun i ↦ min (projectionCoordinateProduct (WithLp.ofLp (r n)) P i) 0‖ ≤
        (Real.log (n : ℝ) / (n : ℝ)) * ‖r n‖ ^ 2}) atTop (𝓝 1) :=
  ⟨theorem_6_3_i μ d hμ r, theorem_6_3_ii μ d hμ r⟩

end Ye
