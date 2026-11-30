/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Numlib.NumericalAnalysis.LinearAlgebra.Multigrid.ResidualCycle

/-!
# A finite product estimate from variational smoothing losses

The approximation condition pairs each test-space increment with the current error and the loss from
one smoothing correction. A summation by parts moves the previous corrections onto the bounded
approximation complements. This is the energy-product argument used in the regularity-free multigrid
analysis of Bramble, Pasciak, Wang and Xu.
-/

open Finset LinearMap
open scoped InnerProductSpace

namespace Multigrid

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Apply the successive error factors `1 - T i`, starting at level zero. -/
def variationalErrorProduct (T : ℕ → Module.End ℝ H) : ℕ → Module.End ℝ H
  | 0 => 1
  | n + 1 => (1 - T n) * variationalErrorProduct T n

/-- A correction whose squared norm is bounded by its quadratic pairing
spends at least that squared norm from the energy in one smoothing step. -/
theorem variationalSmoothing_loss_of_inner_le (T : Module.End ℝ H) (z : H)
    (hT : ‖T z‖ ^ 2 ≤ ⟪T z, z⟫_ℝ) :
    ‖T z‖ ^ 2 ≤ ‖z‖ ^ 2 - ‖z - T z‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_comm (T z) z]
  linarith

/-- A weak-norm approximation estimate and a residual smoothing estimate
at reciprocal scales imply the energy-loss pairing used in the product bound. -/
theorem variationalSmoothing_pairing_of_scaled_residual
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Module.End ℝ H) (z u d : H) (residual increment : E)
    {κ C₁ C₂ : ℝ} (hκ : 0 < κ) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (hpair : ⟪z, d⟫_ℝ = ⟪residual, increment⟫_ℝ)
    (hmove : ‖T z‖ ^ 2 ≤ ‖z‖ ^ 2 - ‖z - T z‖ ^ 2)
    (happrox : κ * ‖increment‖ ^ 2 ≤ C₁ * ‖u‖ ^ 2)
    (hres : ‖residual‖ ^ 2 ≤ C₂ * κ * (‖z‖ ^ 2 - ‖z - T z‖ ^ 2)) :
    |⟪z, d⟫_ℝ| ≤ Real.sqrt (C₁ * C₂) * ‖u‖ * Real.sqrt (‖z‖ ^ 2 - ‖z - T z‖ ^ 2) := by
  let loss := ‖z‖ ^ 2 - ‖z - T z‖ ^ 2
  have hloss : 0 ≤ loss := (sq_nonneg _).trans hmove
  change |⟪z, d⟫_ℝ| ≤ Real.sqrt (C₁ * C₂) * ‖u‖ * Real.sqrt loss
  rw [hpair]
  apply le_of_sq_le_sq _ (by positivity)
  have ha : ‖increment‖ ^ 2 ≤ (C₁ * ‖u‖ ^ 2) / κ :=
    (le_div_iff₀ hκ).2 (by simpa only [mul_comm κ] using happrox)
  calc
    _ ≤ (‖residual‖ * ‖increment‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = ‖residual‖ ^ 2 * ‖increment‖ ^ 2 := by rw [mul_pow]
    _ ≤ (C₂ * κ * loss) * ((C₁ * ‖u‖ ^ 2) / κ) :=
      mul_le_mul hres ha (sq_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hloss, Real.sq_sqrt (mul_nonneg h₁ h₂)]
      field_simp

private theorem variationalEnergyLoss_le_sum (T Q : ℕ → Module.End ℝ H) (n : ℕ) {D K : ℝ}
    (hQ₀ : Q 0 = 0) (hQn : Q n = 1)
    (hQ : ∀ i < n, ∀ u, ‖u - Q (i + 1) u‖ ≤ K * ‖u‖)
    (hmove : ∀ i < n, ∀ z, ‖T i z‖ ^ 2 ≤ ‖z‖ ^ 2 - ‖z - T i z‖ ^ 2)
    (happrox : ∀ i < n, ∀ z u, |⟪z, Q (i + 1) u - Q i u⟫_ℝ| ≤
      D * ‖u‖ * Real.sqrt (‖z‖ ^ 2 - ‖z - T i z‖ ^ 2)) (u : H) :
    ‖u‖ ^ 2 ≤ (D + K) ^ 2 * n * (‖u‖ ^ 2 - ‖variationalErrorProduct T n u‖ ^ 2) := by
  let v i := variationalErrorProduct T i u
  let δ i := ‖v i‖ ^ 2 - ‖v (i + 1)‖ ^ 2
  let g i := ⟪v i, Q i u⟫_ℝ + ⟪u - v i, u⟫_ℝ
  have hv₀ : v 0 = u := rfl
  have hv (i : ℕ) : v (i + 1) = v i - T i (v i) := by
    simp only [v, variationalErrorProduct, Module.End.mul_apply, LinearMap.sub_apply,
      Module.End.one_apply]
  have hδ (i : ℕ) (hi : i < n) : 0 ≤ δ i := by
    change 0 ≤ ‖v i‖ ^ 2 - ‖v (i + 1)‖ ^ 2
    rw [hv]
    exact (sq_nonneg _).trans (hmove i hi (v i))
  have hg (i : ℕ) :
      g (i + 1) - g i = ⟪v i, Q (i + 1) u - Q i u⟫_ℝ +
        ⟪T i (v i), u - Q (i + 1) u⟫_ℝ := by
    dsimp only [g]
    rw [hv]
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hg₀ : g 0 = 0 := by
    simp only [g, hQ₀, LinearMap.zero_apply, inner_zero_right, hv₀, sub_self, inner_zero_left,
      add_zero]
  have hgn : g n = ‖u‖ ^ 2 := by
    simp only [g, hQn, Module.End.one_apply, inner_sub_left, ← real_inner_self_eq_norm_sq]
    ring
  have hpair (i : ℕ) (hi : i < n) :
      g (i + 1) - g i ≤ (D + K) * ‖u‖ * Real.sqrt (δ i) := by
    have hp := happrox i hi (v i) u
    rw [← hv] at hp
    have ht := hmove i hi (v i)
    rw [← hv] at ht
    have hs : ‖T i (v i)‖ ≤ Real.sqrt (δ i) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (hδ i hi)]
      exact ht
    rw [hg]
    calc
      _ ≤ D * ‖u‖ * Real.sqrt (δ i) + ‖T i (v i)‖ * ‖u - Q (i + 1) u‖ :=
        add_le_add ((le_abs_self _).trans hp) (real_inner_le_norm _ _)
      _ ≤ D * ‖u‖ * Real.sqrt (δ i) + Real.sqrt (δ i) * (K * ‖u‖) :=
        add_le_add_right
          (mul_le_mul hs (hQ i hi u) (norm_nonneg _) (Real.sqrt_nonneg _)) _
      _ = _ := by ring
  have hsum : ‖u‖ ^ 2 ≤ ((D + K) * ‖u‖) * ∑ i ∈ range n, Real.sqrt (δ i) := by
    rw [mul_sum, ← hgn, ← sub_zero (g n), ← hg₀, ← sum_range_sub g n]
    exact sum_le_sum fun i hi => hpair i (mem_range.mp hi)
  have hloss : ∑ i ∈ range n, δ i = ‖u‖ ^ 2 - ‖v n‖ ^ 2 := by
    have ht := congrArg Neg.neg (sum_range_sub (fun i => ‖v i‖ ^ 2) n)
    rw [← sum_neg_distrib] at ht
    simpa only [δ, neg_sub, hv₀] using ht
  have hcs : (∑ i ∈ range n, Real.sqrt (δ i)) ^ 2 ≤
      n * (‖u‖ ^ 2 - ‖v n‖ ^ 2) := by
    have h := sq_sum_le_card_mul_sum_sq (s := range n) (f := fun i => Real.sqrt (δ i))
    rw [card_range] at h
    rw [← hloss]
    exact h.trans_eq (congrArg (fun z : ℝ => (n : ℝ) * z)
      (sum_congr rfl fun i hi => Real.sq_sqrt (hδ i (mem_range.mp hi))))
  by_cases hu : u = 0
  · simp [hu]
  have hdivide : ‖u‖ ≤ (D + K) * ∑ i ∈ range n, Real.sqrt (δ i) := by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hu)
    convert hsum using 1 <;> ring
  change ‖u‖ ^ 2 ≤ (D + K) ^ 2 * ↑n * (‖u‖ ^ 2 - ‖v n‖ ^ 2)
  calc
    _ ≤ ((D + K) * ∑ i ∈ range n, Real.sqrt (δ i)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdivide 2
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)

/-- Variational smoothing and bounded test-space complements give a
`1 - 1 / (C n)` energy-norm contraction for the actual ordered error product.
The squared estimate holds with half the constant. No PDE regularity
is needed in this implication between the discrete estimates. -/
theorem variationalErrorProduct_contraction (T Q : ℕ → Module.End ℝ H) {n : ℕ} (hn : 0 < n)
    {D K : ℝ} (hDK : 1 ≤ D + K) (hQ₀ : Q 0 = 0) (hQn : Q n = 1)
    (hQ : ∀ i < n, ∀ u, ‖u - Q (i + 1) u‖ ≤ K * ‖u‖)
    (hmove : ∀ i < n, ∀ z, ‖T i z‖ ^ 2 ≤ ‖z‖ ^ 2 - ‖z - T i z‖ ^ 2)
    (happrox : ∀ i < n, ∀ z u, |⟪z, Q (i + 1) u - Q i u⟫_ℝ| ≤
      D * ‖u‖ * Real.sqrt (‖z‖ ^ 2 - ‖z - T i z‖ ^ 2)) (u : H) :
    let M := (D + K) ^ 2 * n
    ‖variationalErrorProduct T n u‖ ^ 2 ≤ (1 - M⁻¹) * ‖u‖ ^ 2 ∧
      ‖variationalErrorProduct T n u‖ ≤ (1 - (2 * M)⁻¹) * ‖u‖ := by
  intro M
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hM : 1 ≤ M := calc
    _ = (1 : ℝ) ^ 2 * 1 := by norm_num
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ zero_le_one hDK 2) hn' zero_le_one
      (sq_nonneg _)
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have h := variationalEnergyLoss_le_sum T Q n hQ₀ hQn hQ hmove happrox u
  have hdiv : ‖u‖ ^ 2 / M ≤ ‖u‖ ^ 2 - ‖variationalErrorProduct T n u‖ ^ 2 :=
    (div_le_iff₀ hM₀).2 (by simpa only [mul_comm _ M] using h)
  have hsq : ‖variationalErrorProduct T n u‖ ^ 2 ≤ (1 - M⁻¹) * ‖u‖ ^ 2 := by
    rw [div_eq_inv_mul] at hdiv
    linarith only [hdiv]
  refine ⟨hsq, ?_⟩
  have hinv : (2 * M)⁻¹ = M⁻¹ / 2 := by
    rw [mul_inv_rev, div_eq_mul_inv]
  have hi : M⁻¹ ≤ 1 := (inv_le_one₀ hM₀).2 hM
  have hρ : 0 ≤ 1 - (2 * M)⁻¹ := by rw [hinv]; linarith
  apply le_of_sq_le_sq _ (mul_nonneg hρ (norm_nonneg _))
  rw [mul_pow]
  exact hsq.trans (mul_le_mul_of_nonneg_right (by rw [hinv]; nlinarith only [sq_nonneg M⁻¹])
    (sq_nonneg _))

section Hierarchy

variable {Grid : ℕ → Type*} [∀ j, AddCommGroup (Grid j)] [∀ j, Module ℝ (Grid j)]

/-- Exact Petrov--Galerkin solves define the level projections in a
common finest space. Compatibility of the residual restrictions gives
the residual identity used by the V-cycle product. -/
theorem variationalGalerkinProjections_compatible
    (F : ∀ j, Module.End ℝ (Grid j)) (finest : Module.End ℝ H)
    (tr : ∀ j, TransferPair ℝ (Grid (j + 1)) (Grid j))
    (incl : ∀ j, Grid j →ₗ[ℝ] H) (test : ∀ j, H →ₗ[ℝ] Grid j)
    (solve : ∀ j, Module.End ℝ (Grid j)) {J : ℕ}
    (hleft : ∀ j ≤ J, Function.LeftInverse (solve j) (F j))
    (hright : ∀ j ≤ J, Function.RightInverse (solve j) (F j))
    (hF : ∀ j ≤ J, ∀ v, F j v = test j (finest (incl j v)))
    (htest : ∀ j < J, ∀ u, (tr j).restrict (test (j + 1) u) = test j u) :
    let proj j := (solve j).comp ((test j).comp finest)
    (∀ j ≤ J, Function.LeftInverse (proj j) (incl j)) ∧
      (∀ j < J, ∀ x, (tr j).restrict (F (j + 1) (proj (j + 1) x)) = F j (proj j x)) := by
  intro proj
  constructor
  · intro j hj v
    change solve j (test j (finest (incl j v))) = v
    rw [← hF j hj, hleft j hj v]
  · intro j hj x
    change (tr j).restrict (F (j + 1) (solve (j + 1) (test (j + 1) (finest x)))) =
      F j (solve j (test j (finest x)))
    rw [hright (j + 1) hj, hright j hj.le, htest j hj]

/-- The ordered corrections in a postsmoothing V-cycle lifted to a common
finest space. The first factor uses the exact coarse projection. -/
def variationalLevelCorrections (F B : ∀ j, Module.End ℝ (Grid j))
    (incl : ∀ j, Grid j →ₗ[ℝ] H) (proj : ∀ j, H →ₗ[ℝ] Grid j) :
    ℕ → Module.End ℝ H
  | 0 => (incl 0).comp (proj 0)
  | j + 1 => (incl (j + 1)).comp ((B (j + 1)).comp ((F (j + 1)).comp (proj (j + 1))))

/-- A residual V-cycle with an exact base solve and one postsweep is the
ordered variational error product. The projections intertwine the restricted
residuals, so the identity also applies to nonsymmetric Galerkin systems. -/
theorem vCycleResponse_post_eq_variationalErrorProduct
    (F B : ∀ j, Module.End ℝ (Grid j))
    (tr : ∀ j, TransferPair ℝ (Grid (j + 1)) (Grid j))
    (R₀ : Module.End ℝ (Grid 0)) (h₀ : Function.LeftInverse R₀ (F 0))
    (incl : ∀ j, Grid j →ₗ[ℝ] H) (proj : ∀ j, H →ₗ[ℝ] Grid j) {J : ℕ}
    (hsection : ∀ j ≤ J, Function.LeftInverse (proj j) (incl j))
    (hincl : ∀ j < J, ∀ y, incl (j + 1) ((tr j).prolong y) = incl j y)
    (hres : ∀ j < J, ∀ x, (tr j).restrict (F (j + 1) (proj (j + 1) x)) = F j (proj j x)) :
    let R := vCycleResponse F B B tr (fun _ => 1) (fun _ => 0) (fun _ => 1) R₀
    let T := variationalLevelCorrections F B incl proj
    ∀ j ≤ J, (1 : Module.End ℝ H) - (incl j).comp ((R j).comp ((F j).comp (proj j))) =
      variationalErrorProduct T (j + 1) := by
  intro R T j
  induction j with
  | zero =>
    intro _
    ext1 x
    change x - incl 0 (R₀ (F 0 (proj 0 x))) = x - incl 0 (proj 0 x)
    rw [h₀ (proj 0 x)]
  | succ j ih =>
    intro hj
    have hj' : j < J := hj
    ext1 x
    let y := proj (j + 1) x
    let c := R j (F j (proj j x))
    let p := (tr j).prolong c
    have hc := residualCorrection_vCycleResponse_succ F B B tr
      (fun _ => 1) (fun _ => 0) (fun _ => 1) R₀ j (F (j + 1) y) 0
    change residualCorrection (F (j + 1)) (R (j + 1)) (F (j + 1) y) 0 =
      twoGridStep (F (j + 1)) (tr j) (R j) 1 (B (j + 1)) (B (j + 1)) 0 1 (F (j + 1) y) 0 at hc
    simp only [twoGridStep, Function.iterate_zero, Function.iterate_one, id_eq,
      residualCorrection, map_zero, sub_zero, zero_add,
      TransferPair.coarseResponse_apply, one_smul, y, hres j hj'] at hc
    change R (j + 1) (F (j + 1) y) = p + B (j + 1) (F (j + 1) y - F (j + 1) p) at hc
    have hi : incl (j + 1) p = incl j c := hincl j hj' c
    have hp : proj (j + 1) (incl j c) = p := by
      rw [← hi]
      exact hsection (j + 1) hj p
    rw [show j + 1 + 1 = (j + 1).succ from rfl, variationalErrorProduct, ← ih hj'.le]
    change x - incl (j + 1) (R (j + 1) (F (j + 1) y)) =
      x - incl j c - incl (j + 1) (B (j + 1) (F (j + 1) (proj (j + 1) (x - incl j c))))
    rw [hc, map_add, hi, map_sub (proj (j + 1)), hp, map_sub (F (j + 1))]
    abel

/-- The variational approximation pairing and the smoothing losses yield a
`1 - 1 / (C (J + 1))` reduction for the actual postsmoothing V-cycle
in the norm of the embedded finest-level error. -/
theorem vCycleResponse_post_variational_contraction
    (F B : ∀ j, Module.End ℝ (Grid j))
    (tr : ∀ j, TransferPair ℝ (Grid (j + 1)) (Grid j))
    (R₀ : Module.End ℝ (Grid 0)) (h₀ : Function.LeftInverse R₀ (F 0))
    (incl : ∀ j, Grid j →ₗ[ℝ] H) (proj : ∀ j, H →ₗ[ℝ] Grid j) {J : ℕ}
    (hsection : ∀ j ≤ J, Function.LeftInverse (proj j) (incl j))
    (hincl : ∀ j < J, ∀ y, incl (j + 1) ((tr j).prolong y) = incl j y)
    (hres : ∀ j < J, ∀ x, (tr j).restrict (F (j + 1) (proj (j + 1) x)) = F j (proj j x))
    (Q : ℕ → Module.End ℝ H) {D K : ℝ} (hDK : 1 ≤ D + K)
    (hQ₀ : Q 0 = 0) (hQn : Q (J + 1) = 1)
    (hQ : ∀ i < J + 1, ∀ u, ‖u - Q (i + 1) u‖ ≤ K * ‖u‖) :
    let R := vCycleResponse F B B tr (fun _ => 1) (fun _ => 0) (fun _ => 1) R₀
    let T := variationalLevelCorrections F B incl proj
    (∀ i < J + 1, ∀ z, ‖T i z‖ ^ 2 ≤ ‖z‖ ^ 2 - ‖z - T i z‖ ^ 2) →
    (∀ i < J + 1, ∀ z u, |⟪z, Q (i + 1) u - Q i u⟫_ℝ| ≤
      D * ‖u‖ * Real.sqrt (‖z‖ ^ 2 - ‖z - T i z‖ ^ 2)) →
    ∀ x : Grid J, ‖incl J (residualError (F J) (R J) x)‖ ≤
      (1 - (2 * ((D + K) ^ 2 * ((J + 1 : ℕ) : ℝ)))⁻¹) * ‖incl J x‖ := by
  intro R T hmove happ x
  have hf := vCycleResponse_post_eq_variationalErrorProduct F B tr R₀ h₀ incl proj
    hsection hincl hres J le_rfl
  have he := congrArg (fun A : Module.End ℝ H => A (incl J x)) hf
  change incl J x - incl J (R J (F J (proj J (incl J x)))) =
    variationalErrorProduct T (J + 1) (incl J x) at he
  rw [hsection J le_rfl x, ← map_sub] at he
  rw [residualError_apply, he]
  exact (variationalErrorProduct_contraction T Q (Nat.succ_pos J)
    hDK hQ₀ hQn hQ hmove happ (incl J x)).2

end Hierarchy

end Multigrid
