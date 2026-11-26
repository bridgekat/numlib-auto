/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section01

/-!
# Outer GMRES bounds for a scaled right triangular Stokes operator

The pressure block is the divergence Gram matrix. The normalized
polynomial $1-z$ removes the velocity component of a full residual.
Subsequent pressure factors $1-z/2$ use the mass-relative Schur interval.
-/

namespace ElmanSilvesterWathen.Chapter09

open Matrix Polynomial Krylov
open scoped Matrix InnerProductSpace

noncomputable section

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

local notation "E[" j "]" => EuclideanSpace ℝ j

private theorem gramEnergy (D : Matrix m n ℝ) (p : E[m]) :
    ‖Dᵀ.toEuclideanLin p‖ ^ 2 = ⟪(D * Dᵀ).toEuclideanLin p, p⟫_ℝ := by
  classical
  rw [← real_inner_self_eq_norm_sq, toEuclideanLin_transpose_inner_left,
    ← toEuclideanLin_mul_apply, real_inner_comm]

private theorem gramQuadraticBounds (D : Matrix m n ℝ) {a : ℝ}
    (h : ∀ p : m → ℝ, a * (p ⬝ᵥ p) ≤ p ⬝ᵥ ((D * Dᵀ) *ᵥ p) ∧
      p ⬝ᵥ ((D * Dᵀ) *ᵥ p) ≤ 2 * (p ⬝ᵥ p))
    (p : E[m]) :
    a * ‖p‖ ^ 2 ≤ ⟪(D * Dᵀ).toEuclideanLin p, p⟫_ℝ ∧
      ⟪(D * Dᵀ).toEuclideanLin p, p⟫_ℝ ≤ 2 * ‖p‖ ^ 2 := by
  obtain ⟨q, rfl⟩ := (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.surjective p
  change a * ‖WithLp.toLp 2 q‖ ^ 2 ≤ _ ∧ _ ≤ 2 * ‖WithLp.toLp 2 q‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, toEuclideanLin_toLp, EuclideanSpace.inner_toLp_toLp,
    EuclideanSpace.inner_toLp_toLp, star_trivial, star_trivial]
  exact h q

private theorem divergenceNorm [DecidableEq n] (D : Matrix m n ℝ)
    (h : ∀ p : E[m], ⟪(D * Dᵀ).toEuclideanLin p, p⟫_ℝ ≤ 2 * ‖p‖ ^ 2) (u : E[n]) :
    ‖D.toEuclideanLin u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  classical
  have ht (p : E[m]) : ‖Dᵀ.toEuclideanLin p‖ ≤ Real.sqrt 2 * ‖p‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), gramEnergy]
    exact h p
  let x := D.toEuclideanLin u
  change ‖x‖ ≤ _
  by_cases hx : x = 0
  · rw [hx, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  calc
    ‖x‖ * ‖x‖ = ⟪Dᵀ.toEuclideanLin x, u⟫_ℝ := by
      rw [toEuclideanLin_transpose_inner_left]
      change ‖x‖ * ‖x‖ = ⟪x, x⟫_ℝ
      rw [real_inner_self_eq_norm_sq, pow_two]
    _ ≤ ‖Dᵀ.toEuclideanLin x‖ * ‖u‖ := real_inner_le_norm _ _
    _ ≤ (Real.sqrt 2 * ‖x‖) * ‖u‖ := mul_le_mul_of_nonneg_right (ht x) (norm_nonneg _)
    _ = (Real.sqrt 2 * ‖u‖) * ‖x‖ := by ring

private theorem pressureHalfStep (D : Matrix m n ℝ) {a : ℝ} (ha : a ≤ 1)
    (h : ∀ p : E[m], a * ‖p‖ ^ 2 ≤ ⟪(D * Dᵀ).toEuclideanLin p, p⟫_ℝ ∧
      ⟪(D * Dᵀ).toEuclideanLin p, p⟫_ℝ ≤ 2 * ‖p‖ ^ 2) (p : E[m]) :
    ‖p - (1 / 2 : ℝ) • (D * Dᵀ).toEuclideanLin p‖ ≤
      Real.sqrt (1 - a / 2) * ‖p‖ := by
  classical
  let H := (D * Dᵀ).toEuclideanLin
  have hn : ‖H p‖ ^ 2 ≤ 2 * ⟪H p, p⟫_ℝ := by
    have ht := divergenceNorm D (fun q => (h q).2) (Dᵀ.toEuclideanLin p)
    rw [← toEuclideanLin_mul_apply D Dᵀ p] at ht
    have hh := pow_le_pow_left₀ (norm_nonneg _) ht 2
    rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), gramEnergy] at hh
    exact hh
  have hδ : 0 ≤ 1 - a / 2 := by linarith
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  change ‖p - (1 / 2 : ℝ) • H p‖ ^ 2 ≤ _
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num),
    real_inner_comm (H p) p, mul_pow, mul_pow, Real.sq_sqrt hδ]
  have he := (h p).1
  change a * ‖p‖ ^ 2 ≤ ⟪H p, p⟫_ℝ at he
  nlinarith only [hn, he]

private def halfPolynomial : ℝ[X] := 1 - C (1 / 2) * Polynomial.X

private theorem halfPolynomial_degree : halfPolynomial.natDegree ≤ 1 := by
  unfold halfPolynomial
  compute_degree

private theorem halfPolynomial_eval {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (A : Module.End ℝ Y) (p : Y) :
    aeval A halfPolynomial p = p - (1 / 2 : ℝ) • A p := by
  simp [halfPolynomial, Algebra.algebraMap_eq_smul_one]

omit [Fintype n] [Fintype m] [DecidableEq m] in
private theorem halfPolynomial_pow_degree (k : ℕ) : (halfPolynomial ^ k).degree ≤ k := by
  apply degree_le_of_natDegree_le
  exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k halfPolynomial_degree)

/-- A uniform half-step contraction bounds the outer pressure GMRES
residual even when the scaled Schur matrix is nonsymmetric. -/
theorem pcdOuter_scaledSchur_gmres_of_contract (H : Matrix m m ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ p : E[m], ‖p - (1 / 2 : ℝ) • H.toEuclideanLin p‖ ≤ δ * ‖p‖)
    {b x₀ x : E[m]} {k : ℕ} (hx : IsMinResidualIterate H.toEuclideanLin b x₀ k x) :
    ‖b - H.toEuclideanLin x‖ ≤ δ ^ k * ‖b - H.toEuclideanLin x₀‖ := by
  let A := H.toEuclideanLin
  refine (hx.norm_residual_le_norm_aeval (halfPolynomial ^ k) (halfPolynomial_pow_degree k)
    (by simp [halfPolynomial])).trans ?_
  generalize b - A x₀ = r
  change ‖aeval A (halfPolynomial ^ k) r‖ ≤ δ ^ k * ‖r‖
  clear hx
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, halfPolynomial_eval, pow_succ']
    exact (hstep _).trans
      ((mul_le_mul_of_nonneg_left ih hδ).trans_eq (mul_assoc _ _ _).symm)

/-- The pressure Gram interval gives a half-step contraction and an
operator norm bound on the corresponding scaled divergence. -/
theorem pcdOuter_gram_contract_bounds (D : Matrix m n ℝ) {a : ℝ} (ha : a ≤ 1)
    (h : ∀ p : m → ℝ, a * (p ⬝ᵥ p) ≤ p ⬝ᵥ ((D * Dᵀ) *ᵥ p) ∧
      p ⬝ᵥ ((D * Dᵀ) *ᵥ p) ≤ 2 * (p ⬝ᵥ p)) :
    (∀ p : E[m], ‖p - (1 / 2 : ℝ) • (D * Dᵀ).toEuclideanLin p‖ ≤
      Real.sqrt (1 - a / 2) * ‖p‖) ∧
    ∀ [DecidableEq n], ∀ u : E[n], ‖D.toEuclideanLin u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have hA := gramQuadraticBounds D h
  exact ⟨pressureHalfStep D ha hA, fun [_] u => divergenceNorm D (fun q => (hA q).2) u⟩

/-- Outer GMRES on the symmetric mass-scaled Schur matrix contracts
in the normalized pressure residual norm by at least the stated
geometric bound. This is a solve with the outer Schur matrix. -/
theorem pcdOuter_scaledSchur_gmres (D : Matrix m n ℝ) {a : ℝ} (ha : a ≤ 1)
    (h : ∀ p : m → ℝ, a * (p ⬝ᵥ p) ≤ p ⬝ᵥ ((D * Dᵀ) *ᵥ p) ∧
      p ⬝ᵥ ((D * Dᵀ) *ᵥ p) ≤ 2 * (p ⬝ᵥ p))
    {b x₀ x : E[m]} {k : ℕ}
    (hx : IsMinResidualIterate (D * Dᵀ).toEuclideanLin b x₀ k x) :
    ‖b - (D * Dᵀ).toEuclideanLin x‖ ≤
      (Real.sqrt (1 - a / 2)) ^ k * ‖b - (D * Dᵀ).toEuclideanLin x₀‖ :=
  pcdOuter_scaledSchur_gmres_of_contract _ (Real.sqrt_nonneg _)
    (pressureHalfStep D ha (gramQuadraticBounds D h)) hx

omit [DecidableEq m] in
private theorem pairCoord_norm_le (z : E[n ⊕ m]) :
    ‖WithLp.toLp 2 (fun i : n => z (Sum.inl i))‖ ≤ ‖z‖ ∧
      ‖WithLp.toLp 2 (fun j : m => z (Sum.inr j))‖ ≤ ‖z‖ := by
  let u : E[n] := WithLp.toLp 2 fun i => z (Sum.inl i)
  let p : E[m] := WithLp.toLp 2 fun j => z (Sum.inr j)
  have h : ‖z‖ ^ 2 = ‖u‖ ^ 2 + ‖p‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    rfl
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [h]; exact le_add_of_nonneg_right (sq_nonneg _)),
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [h]; exact le_add_of_nonneg_left (sq_nonneg _))⟩

variable [DecidableEq n]

set_option maxHeartbeats 5200000 in
-- The first polynomial sends the full residual to the pressure injection.
/-- For the scaled triangular saddle operator, a contractive pressure
half step and a bounded velocity coupling give the full GMRES bound. -/
theorem pcdOuter_scaledTriangular_gmres_of_contract (D : Matrix m n ℝ) (H : Matrix m m ℝ)
    {c δ : ℝ} (hc : 0 ≤ c) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1)
    (hD : ∀ u : E[n], ‖D.toEuclideanLin u‖ ≤ c * ‖u‖)
    (hstep : ∀ p : E[m], ‖p - (1 / 2 : ℝ) • H.toEuclideanLin p‖ ≤ δ * ‖p‖) :
    let T := (fromBlocks (1 : Matrix n n ℝ) 0 D H).toEuclideanLin
    ∀ {b x₀ x : E[n ⊕ m]} {k : ℕ}, IsMinResidualIterate T b x₀ (k + 1) x →
      ‖b - T x‖ ≤ (c + 3) * δ ^ k * ‖b - T x₀‖ := by
  intro T b x₀ x k hx
  let A := H.toEuclideanLin
  let J := DomainDecomposition.prolong ℝ n m
  let q : ℝ[X] := halfPolynomial ^ k * (1 - Polynomial.X)
  have hq : q.degree ≤ (k + 1 : ℕ) := by
    have hdeg : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 := by compute_degree
    apply degree_le_of_natDegree_le
    exact natDegree_mul_le.trans (add_le_add
      (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k halfPolynomial_degree)) hdeg)
  have hJ (p : E[m]) : ‖J p‖ = ‖p‖ := DomainDecomposition.norm_prolong p
  have hact (u : E[n]) (p : E[m]) :
      T (WithLp.toLp 2 (Sum.elim (WithLp.ofLp u) (WithLp.ofLp p))) =
        WithLp.toLp 2 (Sum.elim (WithLp.ofLp u)
          (WithLp.ofLp (D.toEuclideanLin u + A p))) := by
    change toEuclideanLin (fromBlocks (1 : Matrix n n ℝ) 0 D H) _ = _
    rw [toEuclideanLin_toLp, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [one_mulVec, zero_mulVec, add_zero]
    rfl
  have hrestrict (p : E[m]) : T (J p) = J (A p) := by
    simpa only [J, DomainDecomposition.prolong_apply, WithLp.ofLp_zero, map_zero, zero_add]
      using hact 0 p
  have hpowers (l : ℕ) (p : E[m]) : ‖aeval T (halfPolynomial ^ l) (J p)‖ ≤ δ ^ l * ‖p‖ := by
    induction l generalizing p with
    | zero => simp [hJ]
    | succ l ih =>
      rw [pow_succ, map_mul, Module.End.mul_apply, halfPolynomial_eval, hrestrict,
        ← map_smul J, ← map_sub J, pow_succ]
      exact (ih _).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hstep p)
          (pow_nonneg hδ₀ l))
  let r := b - T x₀
  let u : E[n] := WithLp.toLp 2 fun i => r (Sum.inl i)
  let p : E[m] := WithLp.toLp 2 fun j => r (Sum.inr j)
  let d := p - A p - D.toEuclideanLin u
  have hr : r = WithLp.toLp 2 (Sum.elim (WithLp.ofLp u) (WithLp.ofLp p)) := by
    apply WithLp.ofLp_injective 2
    funext j
    cases j <;> rfl
  have hkill : aeval T (1 - Polynomial.X : ℝ[X]) r = J d := by
    simp only [map_sub, map_one, aeval_X, LinearMap.sub_apply, Module.End.one_apply]
    rw [hr, hact, DomainDecomposition.prolong_apply]
    apply WithLp.ofLp_injective 2
    funext j
    cases j <;> simp [d, sub_add_eq_sub_sub, add_comm]
  have hd : ‖d‖ ≤ (c + 3) * ‖r‖ := by
    have hnorm := pairCoord_norm_le r
    have hhalf : ‖p - (1 / 2 : ℝ) • A p‖ ≤ ‖p‖ :=
      (hstep p).trans (mul_le_of_le_one_left (norm_nonneg p) hδ)
    have hid : p - A p = (2 : ℝ) • (p - (1 / 2 : ℝ) • A p) - p := by module
    have hpp : ‖p - A p‖ ≤ 3 * ‖p‖ := calc
      _ ≤ ‖(2 : ℝ) • (p - (1 / 2 : ℝ) • A p)‖ + ‖p‖ := by
        rw [hid]
        exact norm_sub_le _ _
      _ ≤ 2 * ‖p‖ + ‖p‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        exact add_le_add (mul_le_mul_of_nonneg_left hhalf (by norm_num : 0 ≤ (2 : ℝ))) le_rfl
      _ = _ := by ring
    calc
      _ ≤ ‖p - A p‖ + ‖D.toEuclideanLin u‖ := norm_sub_le _ _
      _ ≤ 3 * ‖p‖ + c * ‖u‖ :=
        add_le_add hpp (hD u)
      _ ≤ 3 * ‖r‖ + c * ‖r‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hnorm.2 (by norm_num))
          (mul_le_mul_of_nonneg_left hnorm.1 hc)
      _ = _ := by ring
  refine (hx.norm_residual_le_norm_aeval q hq (by simp [q, halfPolynomial])).trans ?_
  change ‖aeval T (halfPolynomial ^ k * (1 - Polynomial.X)) r‖ ≤ _
  rw [map_mul, Module.End.mul_apply, hkill]
  exact (hpowers k d).trans ((mul_le_mul_of_nonneg_left hd
    (pow_nonneg hδ₀ k)).trans_eq (by ring))

/-- GMRES on the scaled right triangular saddle operator has, after
one velocity-eliminating polynomial factor and $k$ Schur factors,
a uniform full residual bound. The prefactor bounds the first
polynomial on both original residual components. -/
theorem pcdOuter_scaledTriangular_gmres (D : Matrix m n ℝ) {a : ℝ}
    (ha₀ : 0 ≤ a) (ha : a ≤ 1)
    (h : ∀ p : m → ℝ, a * (p ⬝ᵥ p) ≤ p ⬝ᵥ ((D * Dᵀ) *ᵥ p) ∧
      p ⬝ᵥ ((D * Dᵀ) *ᵥ p) ≤ 2 * (p ⬝ᵥ p)) :
    let T := (fromBlocks (1 : Matrix n n ℝ) 0 D (D * Dᵀ)).toEuclideanLin
    ∀ {b x₀ x : E[n ⊕ m]} {k : ℕ}, IsMinResidualIterate T b x₀ (k + 1) x →
      ‖b - T x‖ ≤ (Real.sqrt 2 + 3) * (Real.sqrt (1 - a / 2)) ^ k * ‖b - T x₀‖ := by
  intro T b x₀ x k hx
  have hA := gramQuadraticBounds D h
  refine pcdOuter_scaledTriangular_gmres_of_contract D (D * Dᵀ)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_
    (divergenceNorm D (fun q => (hA q).2)) (pressureHalfStep D ha hA) hx
  exact (Real.sqrt_le_sqrt (by linarith only [ha₀] : 1 - a / 2 ≤ 1)).trans_eq Real.sqrt_one

end
end ElmanSilvesterWathen.Chapter09
