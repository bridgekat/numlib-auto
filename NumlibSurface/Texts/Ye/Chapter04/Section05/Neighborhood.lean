/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section03.Algorithm
import NumlibSurface.Texts.Ye.Chapter04.Section04.SymmetricStep
import NumlibSurface.Texts.Ye.Chapter04.Section05

/-!
# Ye, Section 4.5: Central neighborhoods and Newton rays

The mean complementarity and its coordinate residual define the central
neighborhoods of [ye1997interior]. These neighborhoods bound the residual
in the norms used by the adaptive path-following methods.

## Main definitions

* `Ye.centralNeighborhoodTwo`, `Ye.centralNeighborhoodInf`, and
  `Ye.centralNeighborhoodInfLower` are the three central neighborhoods.
* Equation (4.19), `Ye.pathFollowingRay`. The primal, multiplier, and
  slack vectors move along the same Newton ray.

## Main results

* Equations (4.20)–(4.21), `Ye.complementarity_step`. The mean varies
  affinely, and the direction product is the second-order residual term.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {n : Type*} [Fintype n]

/-- The mean complementarity $\mu=x^\top s/n$. -/
noncomputable def pathFollowingMean (x s : n → ℝ) : ℝ :=
  (x ⬝ᵥ s) / (Fintype.card n : ℝ)

/-- The complementarity residual $Xs-\mu e$ from the central path. -/
noncomputable def pathFollowingResidual (x s : n → ℝ) : n → ℝ :=
  fun i => x i * s i - pathFollowingMean x s

variable {m : Type*} [Fintype m]

/-- The Euclidean central neighborhood $\mathcal N_2(\eta)$ of
[ye1997interior], Section 4.5. Its ambient states are strictly feasible. -/
def centralNeighborhoodTwo (P : LinearProgram m n) (η : ℝ) :
    Set (PrimalDualPotentialState P) :=
  {q | ‖WithLp.toLp 2 (pathFollowingResidual q.x q.ys.2)‖ ≤
    η * pathFollowingMean q.x q.ys.2}

/-- The two-sided sup-norm central neighborhood $\mathcal N_\infty(\eta)$. -/
def centralNeighborhoodInf (P : LinearProgram m n) (η : ℝ) :
    Set (PrimalDualPotentialState P) :=
  {q | ‖pathFollowingResidual q.x q.ys.2‖ ≤ η * pathFollowingMean q.x q.ys.2}

/-- The one-sided neighborhood $\mathcal N_\infty^{-}(\eta)$ bounds the
sup norm of the negative part of the complementarity residual. -/
def centralNeighborhoodInfLower (P : LinearProgram m n) (η : ℝ) :
    Set (PrimalDualPotentialState P) :=
  {q | ‖fun i => min (pathFollowingResidual q.x q.ys.2 i) 0‖ ≤
    η * pathFollowingMean q.x q.ys.2}

/-- The complementarity gap of a strictly feasible state is $n\mu$. -/
theorem PrimalDualPotentialState.gap_eq_card_mul_pathFollowingMean [Nonempty n]
    {P : LinearProgram m n} (q : PrimalDualPotentialState P) :
    q.gap = (Fintype.card n : ℝ) * pathFollowingMean q.x q.ys.2 := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := by positivity
  rw [q.gap_eq_dotProduct, pathFollowingMean, mul_comm (Fintype.card n : ℝ),
    div_mul_cancel₀ _ hN]

/-- Strict feasibility makes the mean complementarity positive. -/
theorem PrimalDualPotentialState.pathFollowingMean_pos [Nonempty n]
    {P : LinearProgram m n} (q : PrimalDualPotentialState P) :
    0 < pathFollowingMean q.x q.ys.2 := by
  rw [pathFollowingMean, ← q.gap_eq_dotProduct]
  exact div_pos q.gap_pos (by positivity)

/-- The central path lies in the Euclidean neighborhood, which lies in the
two-sided and then the one-sided sup-norm neighborhoods. -/
theorem centralNeighborhood_subset [Nonempty n] (P : LinearProgram m n) {η : ℝ}
    (hη : 0 ≤ η) :
    {q : PrimalDualPotentialState P | ∃ μ, IsLPCentralPoint P μ q.x q.ys} ⊆
      centralNeighborhoodTwo P η ∧
      centralNeighborhoodTwo P η ⊆ centralNeighborhoodInf P η ∧
      centralNeighborhoodInf P η ⊆ centralNeighborhoodInfLower P η := by
  refine ⟨?_, ?_, ?_⟩
  · rintro q ⟨μ, hc⟩
    have hconst (i : n) : q.x i * q.ys.2 i = μ := hc.2.2.2 i
    have hN : (Fintype.card n : ℝ) ≠ 0 := by positivity
    have hgap : q.x ⬝ᵥ q.ys.2 = (Fintype.card n : ℝ) * μ := by
      simp only [dotProduct, hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmean : pathFollowingMean q.x q.ys.2 = μ := by
      rw [pathFollowingMean, hgap, mul_comm, mul_div_cancel_right₀ _ hN]
    have hr : pathFollowingResidual q.x q.ys.2 = 0 := by
      ext i
      simp [pathFollowingResidual, hconst, hmean]
    change ‖WithLp.toLp 2 (pathFollowingResidual q.x q.ys.2)‖ ≤ _
    rw [hr, WithLp.toLp_zero, norm_zero]
    exact mul_nonneg hη q.pathFollowingMean_pos.le
  · intro q hq
    change ‖WithLp.toLp 2 (pathFollowingResidual q.x q.ys.2)‖ ≤
      η * pathFollowingMean q.x q.ys.2 at hq
    change ‖pathFollowingResidual q.x q.ys.2‖ ≤ _
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg hη q.pathFollowingMean_pos.le)).2
      fun i => (PiLp.norm_apply_le (WithLp.toLp 2 (pathFollowingResidual q.x q.ys.2)) i).trans hq
  · intro q hq
    change ‖pathFollowingResidual q.x q.ys.2‖ ≤ η * pathFollowingMean q.x q.ys.2 at hq
    change ‖fun i => min (pathFollowingResidual q.x q.ys.2 i) 0‖ ≤ _
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hη q.pathFollowingMean_pos.le)).2 fun i => ?_
    have hb := (norm_le_pi_norm (pathFollowingResidual q.x q.ys.2) i).trans hq
    rw [Real.norm_eq_abs, abs_of_nonpos (min_le_right _ _), neg_le]
    exact le_min (by linarith only [(abs_le.mp hb).1])
      (neg_nonpos.mpr (mul_nonneg hη q.pathFollowingMean_pos.le))

/-- **Equation (4.19)** of [ye1997interior]. All three components of a
path-following trial use the same ray parameter. -/
def pathFollowingRay {P : LinearProgram m n} (q : PrimalDualPotentialState P)
    (d : PrimalDualAnalyticNewtonDirections m n) (θ : ℝ) : (n → ℝ) × ((m → ℝ) × (n → ℝ)) :=
  (q.x + θ • d.primal, q.ys.1 + θ • d.multiplier, q.ys.2 + θ • d.slack)

/-- Every path-following ray preserves the primal and dual affine equations. -/
theorem pathFollowingRay_affine {P : LinearProgram m n} (q : PrimalDualPotentialState P)
    {d : PrimalDualAnalyticNewtonDirections m n} {target : ℝ}
    (hd : IsSymmetricNewtonDirection P.A q.x q.ys.2 target d) (θ : ℝ) :
    let u := pathFollowingRay q d θ
    P.A *ᵥ u.1 = P.b ∧ P.Aᵀ *ᵥ u.2.1 + u.2.2 = P.c := by
  have hx := (P.mem_primalInterior.mp q.primalInterior).1
  have hy := (P.mem_dualInterior.mp q.dualInterior).1
  refine ⟨?_, ?_⟩
  · change P.A *ᵥ (q.x + θ • d.primal) = _
    rw [mulVec_add, mulVec_smul, hx, hd.primal, smul_zero, add_zero]
  · change P.Aᵀ *ᵥ (q.ys.1 + θ • d.multiplier) + (q.ys.2 + θ • d.slack) = _
    rw [mulVec_add, mulVec_smul, hd.slack, smul_neg]
    calc
      _ = P.Aᵀ *ᵥ q.ys.1 + q.ys.2 := by abel
      _ = _ := hy

/-- **Equations (4.20)–(4.21)** of [ye1997interior]. Along the symmetric
Newton ray the mean varies affinely. The residual is an affine shrinkage
of the initial residual plus the quadratic direction product. -/
theorem complementarity_step [Nonempty n] {A : Matrix m n ℝ} {x s : n → ℝ}
    {d : PrimalDualAnalyticNewtonDirections m n} {γ : ℝ}
    (hd : IsSymmetricNewtonDirection A x s (γ * pathFollowingMean x s) d) (θ : ℝ) :
    let μ := pathFollowingMean x s
    let xNext := x + θ • d.primal
    let sNext := s + θ • d.slack
    pathFollowingMean xNext sNext = (1 - θ) * μ + θ * (γ * μ) ∧
      pathFollowingResidual xNext sNext = (1 - θ) • pathFollowingResidual x s +
        θ ^ 2 • (fun i => d.primal i * d.slack i) := by
  let μ := pathFollowingMean x s
  let N : ℝ := Fintype.card n
  have hN : 0 < N := by positivity
  have hm : pathFollowingMean (x + θ • d.primal) (s + θ • d.slack) =
      (1 - θ) * μ + θ * (γ * μ) := by
    change ((x + θ • d.primal) ⬝ᵥ (s + θ • d.slack)) / N = _
    rw [hd.damped_dotProduct]
    change ((x ⬝ᵥ s) + θ * (N * (γ * μ) - (x ⬝ᵥ s))) / N = _
    dsimp only [μ, pathFollowingMean]
    field_simp [hN.ne']
    ring
  refine ⟨hm, ?_⟩
  ext i
  simp only [pathFollowingResidual, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm]
  change (x i + θ * d.primal i) * (s i + θ * d.slack i) - ((1 - θ) * μ + θ * (γ * μ)) =
    (1 - θ) * (x i * s i - μ) + θ ^ 2 * (d.primal i * d.slack i)
  linear_combination θ * hd.complementarity i

/-- On a symmetric Newton segment, the Euclidean residual is bounded by
the initial residual and the quadratic product of the directions. -/
theorem pathFollowingResidual_step_norm_le [Nonempty n] {A : Matrix m n ℝ} {x s : n → ℝ}
    {d : PrimalDualAnalyticNewtonDirections m n} {γ θ : ℝ}
    (hd : IsSymmetricNewtonDirection A x s (γ * pathFollowingMean x s) d)
    (hθ₁ : θ ≤ 1) :
    ‖WithLp.toLp 2 (pathFollowingResidual (x + θ • d.primal) (s + θ • d.slack))‖ ≤
      (1 - θ) * ‖WithLp.toLp 2 (pathFollowingResidual x s)‖ +
        θ ^ 2 * ‖WithLp.toLp 2 (fun i => d.primal i * d.slack i)‖ := by
  rw [(complementarity_step hd θ).2, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ₁),
    Real.norm_of_nonneg (sq_nonneg θ)]

/-- The Euclidean norm of the quadratic direction product in Equation (4.21)
satisfies the scaled bound of Lemma 4.14. -/
theorem IsSymmetricNewtonDirection.product_norm_le {A : Matrix m n ℝ} {x s : n → ℝ}
    {d : PrimalDualAnalyticNewtonDirections m n} {γ : ℝ}
    (hd : IsSymmetricNewtonDirection A x s (γ * pathFollowingMean x s) d)
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) :
    ‖WithLp.toLp 2 (fun i => d.primal i * d.slack i)‖ ≤
      Real.sqrt 2 / 4 *
        ‖WithLp.toLp 2 (scaledDirectionResidual γ (pathFollowingMean x s) x s)‖ ^ 2 := by
  let w : n → ℝ := fun i => Real.sqrt (x i * s i)
  let p : n → ℝ := fun i => (s i * d.primal i) / w i
  let q : n → ℝ := fun i => (x i * d.slack i) / w i
  let r := scaledDirectionResidual γ (pathFollowingMean x s) x s
  have hsum (i : n) : p i + q i = r i := by
    change (s i * d.primal i) / w i + (x i * d.slack i) / w i =
      (γ * pathFollowingMean x s - x i * s i) / w i
    rw [← add_div, hd.complementarity]
  have hprod (i : n) : p i * q i = d.primal i * d.slack i := by
    have hsq : w i ^ 2 = x i * s i := Real.sq_sqrt (mul_pos (hx i) (hs i)).le
    change (s i * d.primal i) / w i * ((x i * d.slack i) / w i) = _
    rw [div_mul_div_comm, ← pow_two, hsq]
    field_simp [(hx i).ne', (hs i).ne']
  have horth : ∑ i, p i * q i = 0 := by
    simp only [hprod]
    exact hd.dotProduct_eq_zero
  simpa only [hprod, r] using (InteriorPoint.orthogonal_mul_bounds p q r hsum horth).1

/-- If the products on a ray prefix stay positive, both coordinates stay
positive from their initial positive values. -/
private theorem affine_pos_of_pos_products {a b p q θ : ℝ}
    (ha : 0 < a) (hθ : 0 ≤ θ)
    (hprod : ∀ t ∈ Icc 0 θ, 0 < (a + t * p) * (b + t * q)) : 0 < a + θ * p := by
  by_contra! h
  have hp : p < 0 := by
    by_contra! hp
    have hmul := mul_nonneg hθ hp
    linarith only [ha, hmul, h]
  let t := a / (-p)
  have hp' : 0 < -p := neg_pos.mpr hp
  have ht : t ∈ Icc 0 θ := ⟨div_nonneg ha.le hp'.le,
    (div_le_iff₀ hp').2 (by linarith only [h])⟩
  have hzero : a + t * p = 0 := by
    change a + (a / (-p)) * p = 0
    field_simp [hp.ne]
    ring
  have hp := hprod t ht
  rw [hzero, zero_mul] at hp
  exact (lt_irrefl 0) hp

/-- An entire ray prefix satisfying a relative residual bound below one,
with positive mean, stays strictly feasible. -/
theorem pathFollowingRay_pos_of_segment_bound {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (d : PrimalDualAnalyticNewtonDirections m n)
    {θ η : ℝ} (hθ : 0 ≤ θ) (hη : η < 1)
    (hseg : ∀ t ∈ Icc 0 θ,
      let u := pathFollowingRay q d t
      0 < pathFollowingMean u.1 u.2.2 ∧
        ‖WithLp.toLp 2 (pathFollowingResidual u.1 u.2.2)‖ ≤
          η * pathFollowingMean u.1 u.2.2) :
    let u := pathFollowingRay q d θ
    (∀ i, 0 < u.1 i) ∧ ∀ i, 0 < u.2.2 i := by
  have hp (t : ℝ) (ht : t ∈ Icc 0 θ) (i : n) :
      0 < (q.x i + t * d.primal i) * (q.ys.2 i + t * d.slack i) := by
    let u := pathFollowingRay q d t
    have h := hseg t ht
    have hi := (PiLp.norm_apply_le (WithLp.toLp 2 (pathFollowingResidual u.1 u.2.2)) i).trans h.2
    have hh := (abs_le.mp hi).1
    change -(η * pathFollowingMean u.1 u.2.2) ≤ u.1 i * u.2.2 i - pathFollowingMean u.1 u.2.2 at hh
    have hm : 0 < (1 - η) * pathFollowingMean u.1 u.2.2 := mul_pos (sub_pos.mpr hη) h.1
    change 0 < u.1 i * u.2.2 i
    linarith only [hh, hm]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · exact affine_pos_of_pos_products (q.primalInterior.2 i) hθ (fun t ht => hp t ht i)
  · exact affine_pos_of_pos_products (q.dualInterior.2 i) hθ
      (fun t ht => by rw [mul_comm]; exact hp t ht i)

end Ye
