/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Numlib.Analysis.Variational.Inequality.CoerciveProjection

/-!
# Basic weighted projection algorithm
-/

open AffineVI Filter Metric Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F : E → E} {A : E →ₗ[ℝ] E}

private theorem weightedQuadratic_sub (hA : A.IsSymmetric) (x y : E) :
    inner ℝ (A (x - y)) (x - y) =
      inner ℝ (A x) x + inner ℝ (A y) y - 2 * inner ℝ (A y) x := by
  have he : inner ℝ (A x) y = inner ℝ (A y) x := (hA x y).trans (real_inner_comm (A y) x)
  simp only [map_sub, inner_sub_left, inner_sub_right]
  linarith only [he]

variable [FiniteDimensional ℝ E]

/-- The weighted projection step is the loaded projection with load
$Ax-F(x)$. This is the projection of $x-A^{-1}F(x)$ in the $A$ norm. -/
noncomputable def weightedProjectionStep (hne : K.Nonempty) (hcl : IsClosed K)
    (hK : Convex ℝ K) (hA : A.IsCoercive) (F : E → E) (x : E) : E :=
  coerciveProjection hne hcl hK hA (A x - F x)

/-- Fixed points of the weighted projection step are precisely the
solutions of the original VI. -/
theorem isVariationalInequalitySolution_iff_weightedProjectionStep_eq_self
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K) (hA : A.IsCoercive) {x : E} :
    IsVariationalInequalitySolution F 0 0 K x ↔ weightedProjectionStep hne hcl hK hA F x = x := by
  have hp := coerciveProjection_spec hne hcl hK hA (A x - F x)
  constructor
  · intro hx
    obtain ⟨m, hm, hAm⟩ := hA
    apply IsVariationalInequalitySolution.unique hm hAm.isStronglyMonotoneWith hp
    refine ⟨(isVariationalInequalitySolution_zero_zero_iff.mp hx).1, fun y hy => ?_⟩
    have hh := (isVariationalInequalitySolution_zero_zero_iff.mp hx).2 y hy
    simp only [Pi.zero_apply, add_zero, sub_zero, inner_sub_left]
    linarith only [hh]
  · intro he
    change IsVariationalInequalitySolution A 0 (A x - F x) K
      (weightedProjectionStep hne hcl hK hA F x) at hp
    rw [he] at hp
    refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hp.1, fun y hy => ?_⟩
    have h := hp.2 y hy
    simp only [Pi.zero_apply, add_zero, sub_zero, inner_sub_left] at h
    linarith only [h]

/-- The sequence of basic weighted projection iterates. A terminated run
is represented by continuing the fixed point constantly. -/
def IsWeightedProjectionIteration (hne : K.Nonempty) (hcl : IsClosed K)
    (hK : Convex ℝ K) (hA : A.IsCoercive) (F : E → E) (x : ℕ → E) : Prop :=
  x 0 ∈ K ∧ ∀ k, x (k + 1) = weightedProjectionStep hne hcl hK hA F (x k)

/-- With the spectral bounds $m\|v\|^2\le\langle Av,v\rangle\le B\|v\|^2$,
the condition $L^2 B<2\mu m^2$ gives a contraction in the weighted
squared distance and convergence to the unique VI solution. -/
theorem exists_weightedProjection_contraction_and_unique_solution
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K) (hA : A.IsCoercive)
    (hAs : A.IsSymmetric) {m B μ L : ℝ} (hm : 0 < m) (hB : 0 < B) (hμ : 0 < μ) (hL : 0 ≤ L)
    (hAb : ∀ x, m * ‖x‖ ^ 2 ≤ inner ℝ (A x) x ∧ inner ℝ (A x) x ≤ B * ‖x‖ ^ 2)
    (hFμ : ∀ x ∈ K, ∀ y ∈ K, μ * ‖x - y‖ ^ 2 ≤ inner ℝ (F x - F y) (x - y))
    (hFL : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hcut : L ^ 2 * B < 2 * μ * m ^ 2) :
    let T := weightedProjectionStep hne hcl hK hA F
    (∃ κ ∈ Ico (0 : ℝ) 1, ∀ x ∈ K, ∀ y ∈ K,
      inner ℝ (A (T x - T y)) (T x - T y) ≤ κ * inner ℝ (A (x - y)) (x - y)) ∧
      ∃ a, IsVariationalInequalitySolution F 0 0 K a ∧
        (∀ y, IsVariationalInequalitySolution F 0 0 K y → y = a) ∧
        ∀ x, IsWeightedProjectionIteration hne hcl hK hA F x → Tendsto x atTop (𝓝 a) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let T := weightedProjectionStep hne hcl hK hA F
  let Q (x : E) := inner ℝ (A x) x
  let w₀ := 1 + L ^ 2 / m ^ 2 - 2 * μ / B
  let κ := max 0 w₀
  have hκ : 0 ≤ κ := le_max_left _ _
  have hκ1 : κ < 1 := by
    have hi := (div_lt_div_iff₀ (sq_pos_of_pos hm) hB).mpr hcut
    exact max_lt zero_lt_one (by dsimp only [w₀]; linarith only [hi])
  have hQ (x : E) : 0 ≤ Q x := (mul_nonneg hm.le (sq_nonneg _)).trans (hAb x).1
  have hTspec (x : E) : IsVariationalInequalitySolution A 0 (A x - F x) K (T x) :=
    coerciveProjection_spec hne hcl hK hA (A x - F x)
  have hcontract (x : E) (hx : x ∈ K) (y : E) (hy : y ∈ K) : Q (T x - T y) ≤ κ * Q (x - y) := by
    let d := x - y
    let v := F x - F y
    have hsurj : Function.Surjective A := LinearMap.injective_iff_surjective.mp hA.injective
    obtain ⟨w, hw⟩ := hsurj v
    let p := T x - T y
    have hxT := hTspec x
    have hyT := hTspec y
    have hpair : Q p ≤ inner ℝ (A (d - w)) p := by
      have hhx := hxT.2 (T y) hyT.1
      have hhy := hyT.2 (T x) hxT.1
      rw [show T y - T x = -p by dsimp only [p]; abel] at hhx
      simp only [Pi.zero_apply, add_zero, sub_zero] at hhy
      change inner ℝ (A y - F y) p ≤ inner ℝ (A (T y)) p at hhy
      simp only [Pi.zero_apply, add_zero, sub_zero, inner_sub_left, inner_neg_right] at hhx hhy
      simp only [Q, p, d, map_sub, hw, v, inner_sub_left]
      linarith only [hhx, hhy]
    have hp : Q p ≤ Q (d - w) := by
      have he := weightedQuadratic_sub hAs (d - w) p
      have hc : inner ℝ (A p) (d - w) = inner ℝ (A (d - w)) p :=
        (hAs p (d - w)).trans (real_inner_comm (A (d - w)) p)
      rw [hc] at he
      change Q ((d - w) - p) = Q (d - w) + Q p - 2 * inner ℝ (A (d - w)) p at he
      linarith only [hQ ((d - w) - p), hpair, he]
    have hQw : Q w ≤ ‖v‖ ^ 2 / m := by
      have hh : Q w ≤ ‖v‖ * ‖w‖ := by
        change inner ℝ (A w) w ≤ _
        rw [hw]
        exact real_inner_le_norm _ _
      by_cases hw0 : w = 0
      · rw [hw0]
        simpa only [Q, map_zero, inner_zero_left] using (div_nonneg (sq_nonneg ‖v‖) hm.le)
      have hwp := norm_pos_iff.mpr hw0
      have hwle : ‖w‖ ≤ ‖v‖ / m := by
        rw [le_div_iff₀ hm, mul_comm]
        apply (mul_le_mul_iff_of_pos_left hwp).mp
        have hb := (hAb w).1.trans hh
        exact (by convert hb using 1 <;> ring)
      calc
        Q w ≤ ‖v‖ * ‖w‖ := hh
        _ ≤ ‖v‖ * (‖v‖ / m) := mul_le_mul_of_nonneg_left hwle (norm_nonneg _)
        _ = ‖v‖ ^ 2 / m := by ring
    have h1 : Q w ≤ (L ^ 2 / m ^ 2) * Q d := by
      have hsq : ‖v‖ ^ 2 ≤ (L * ‖d‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mpr (hFL x hx y hy)
      calc
        Q w ≤ ‖v‖ ^ 2 / m := hQw
        _ ≤ (L * ‖d‖) ^ 2 / m := div_le_div_of_nonneg_right hsq hm.le
        _ = (L ^ 2 / m ^ 2) * (m * ‖d‖ ^ 2) := by field_simp
        _ ≤ (L ^ 2 / m ^ 2) * Q d := mul_le_mul_of_nonneg_left (hAb d).1 (by positivity)
    have h2 : (μ / B) * Q d ≤ inner ℝ v d := calc
      (μ / B) * Q d ≤ (μ / B) * (B * ‖d‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hAb d).2 (div_nonneg hμ.le hB.le)
      _ = μ * ‖d‖ ^ 2 := by field_simp
      _ ≤ inner ℝ v d := hFμ x hx y hy
    have hQuad : Q (d - w) = Q d + Q w - 2 * inner ℝ v d := by
      have he := weightedQuadratic_sub hAs d w
      change Q (d - w) = Q d + Q w - 2 * inner ℝ (A w) d at he
      simpa only [hw] using he
    have hweight : Q p ≤ w₀ * Q d := calc
      Q p ≤ Q (d - w) := hp
      _ = Q d + Q w - 2 * inner ℝ v d := hQuad
      _ ≤ Q d + (L ^ 2 / m ^ 2) * Q d - 2 * ((μ / B) * Q d) :=
        sub_le_sub (add_le_add le_rfl h1) (mul_le_mul_of_nonneg_left h2 zero_le_two)
      _ = w₀ * Q d := by dsimp only [w₀]; ring
    exact hweight.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hQ d))
  refine ⟨⟨κ, ⟨hκ, hκ1⟩, hcontract⟩, ?_⟩
  obtain ⟨a, ha, hua⟩ := existsUnique_isVariationalInequalitySolution_on hne hcl hK hμ
    hFμ hFL (convexOn_const 0 hK) lowerSemicontinuousOn_const (0 : E)
  refine ⟨a, ha, hua, fun x hx => ?_⟩
  have haK := (isVariationalInequalitySolution_zero_zero_iff.mp ha).1
  have hTa :=
    (isVariationalInequalitySolution_iff_weightedProjectionStep_eq_self hne hcl hK hA).mp ha
  have hxK (k : ℕ) : x k ∈ K := by
    cases k with
    | zero => exact hx.1
    | succ j =>
      rw [hx.2 j]
      exact (hTspec (x j)).1
  have hest (k : ℕ) : Q (x k - a) ≤ κ ^ k * Q (x 0 - a) := by
    induction k with
    | zero => simp
    | succ k hk =>
      have h := hcontract (x k) (hxK k) a haK
      change T a = a at hTa
      have hTx : T (x k) = x (k + 1) := (hx.2 k).symm
      rw [hTa, hTx] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hk hκ).trans_eq (by rw [pow_succ]; ring))
  have hest' (k : ℕ) : ‖x k - a‖ ^ 2 ≤ κ ^ k * Q (x 0 - a) / m := by
    rw [le_div_iff₀ hm, mul_comm _ m]
    exact (hAb (x k - a)).1.trans (hest k)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hκ hκ1
  have hupper : Tendsto (fun k : ℕ => κ ^ k * Q (x 0 - a) / m) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_div] using (hpow.mul_const (Q (x 0 - a))).div_const m
  have hsq := squeeze_zero (fun k => sq_nonneg ‖x k - a‖) hest' hupper
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Function.comp_def, dist_eq_norm, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsq
