/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.BlasiusLayerApproximation
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # The fixed-degree layer obstruction for normalized similarity profiles -/

namespace ElmanSilvesterWathen.Chapter08

open Filter MeasureTheory Polynomial Set
open scoped ContDiff Topology

noncomputable section

private def transversePolynomial {k : ℕ} (c : Fin (k + 1) → ℝ) : ℝ[X] :=
  ∑ i, C (c i) * X ^ (i : ℕ)

private theorem transversePolynomial_eval {k : ℕ} (c : Fin (k + 1) → ℝ) (y : ℝ) :
    (transversePolynomial c).eval y = blasiusTransversePolynomial c y := by
  change (Polynomial.evalRingHom y) (∑ i, C (c i) * X ^ (i : ℕ)) = _
  simp [map_sum, blasiusTransversePolynomial]

private def transversePrimitive {k : ℕ} (c : Fin (k + 1) → ℝ) : ℝ[X] :=
  ∑ i, C (c i / ((i : ℝ) + 1)) * X ^ ((i : ℕ) + 1)

private theorem transversePrimitive_derivative {k : ℕ} (c : Fin (k + 1) → ℝ) :
    (transversePrimitive c).derivative = transversePolynomial c := by
  unfold transversePrimitive transversePolynomial
  rw [derivative_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_C_mul_X_pow, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  congr 2
  exact div_mul_cancel₀ _ (by positivity)

set_option maxHeartbeats 5000000 in
-- Agreement on overlapping intervals identifies their representing polynomials.
/-- For any fixed degree, a differentiable normalized layer profile has a
finite band adjacent to the wall on which its derivative differs from every
polynomial of that degree. The no-slip and free-stream conditions suffice. -/
theorem exists_blasiusSimilarity_polynomialObstruction_band {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hwall : g 0 = 0) (hfree : Tendsto g atTop (𝓝 1)) (k : ℕ) :
    ∃ b > 0, ∀ c : Fin (k + 1) → ℝ,
      ¬ EqOn (deriv g) (blasiusTransversePolynomial c) (Ioo (0 : ℝ) b) := by
  by_contra! hn
  obtain ⟨c, hc⟩ := hn 1 zero_lt_one
  have hd : EqOn (deriv g) (transversePolynomial c).eval (Ioi 0) := by
    intro t ht
    let b := max 1 t + 1
    have hmax : max 1 t < b := by dsimp [b]; linarith
    have hb₁ : 1 < b := (le_max_left 1 t).trans_lt hmax
    have hbt : t < b := (le_max_right 1 t).trans_lt hmax
    obtain ⟨d, hd⟩ := hn b (zero_lt_one.trans hb₁)
    have hpoly : transversePolynomial d = transversePolynomial c := by
      apply eq_of_infinite_eval_eq
      refine (Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).mono ?_
      intro y hy
      change (transversePolynomial d).eval y = (transversePolynomial c).eval y
      rw [transversePolynomial_eval, transversePolynomial_eval, ← hd ⟨hy.1, hy.2.trans hb₁⟩,
        hc hy]
    exact (hd ⟨ht, hbt⟩).trans ((transversePolynomial_eval d t).symm.trans
      (congrArg (Polynomial.eval t) hpoly))
  let q := transversePrimitive c
  let p := q + C (g 1 - q.eval 1)
  have hgp : EqOn g p.eval (Ioi 0) := by
    refine isOpen_Ioi.eqOn_of_deriv_eq (convex_Ioi (0 : ℝ)).isPreconnected
      (hg.differentiable (by decide)).differentiableOn p.differentiable.differentiableOn
      ?_ (mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)) ?_
    · intro t ht
      rw [p.deriv, show p.derivative = transversePolynomial c by simp [p, q,
        transversePrimitive_derivative]]
      exact hd ht
    · simp [p]
  have hp_limit : Tendsto p.eval atTop (𝓝 1) :=
    hfree.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => hgp ht)
  obtain ⟨hcoeff, hdegree⟩ := (Polynomial.tendsto_nhds_iff p).mp hp_limit
  have hp_const := Polynomial.eq_C_of_degree_le_zero hdegree
  have hone : p.coeff 0 = 1 := by
    rw [hp_const, leadingCoeff_C] at hcoeff
    exact hcoeff
  have hp₀ : p.eval 0 = 1 :=
    (congrArg (Polynomial.eval 0) hp_const).trans (eval_C.trans hone)
  have h0 : (0 : ℝ) ∈ closure (Ioi 0) := by
    rw [closure_Ioi]
    exact mem_Ici.mpr le_rfl
  have hw := hgp.closure hg.continuous p.continuous h0
  change g 0 = p.eval 0 at hw
  rw [hwall, hp₀] at hw
  exact zero_ne_one hw

/-- On some finite similarity band adjacent to the wall, the physical
squared transverse gradient error diverges for every fixed polynomial
degree, even for arbitrary viscosity-dependent coefficients. -/
theorem exists_blasiusSimilarity_polynomialError_tendsto_atTop {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hwall : g 0 = 0) (hfree : Tendsto g atTop (𝓝 1)) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    ∃ b > 0, ∀ c : ℝ → Fin (k + 1) → ℝ,
      Tendsto (fun ν : ℝ =>
        ∫ y in Ioo 0 (blasiusLayerScale ν x * b),
          (deriv (blasiusSimilarityHorizontal g ν x) y -
            blasiusTransversePolynomial (c ν) y) ^ 2) (𝓝[>] 0) atTop := by
  obtain ⟨b, hb, hnot⟩ := exists_blasiusSimilarity_polynomialObstruction_band hg hwall hfree k
  refine ⟨b, hb, fun c => ?_⟩
  simpa only [mul_zero] using
    blasiusSimilarity_transverse_polynomial_error_tendsto_atTop hg hx hnot c

end

end ElmanSilvesterWathen.Chapter08
