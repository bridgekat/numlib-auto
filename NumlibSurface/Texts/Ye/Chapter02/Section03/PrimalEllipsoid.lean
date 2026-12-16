/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Numlib.Analysis.Normed.Lp.PiLp
import Numlib.LinearAlgebra.Matrix.NonsingularInverse
import NumlibSurface.Texts.Ye.Chapter02.Section01.AffineEllipsoidImage
import NumlibSurface.Texts.Ye.Chapter02.Section02.SlackEllipsoid
import NumlibSurface.Texts.Ye.Chapter02.Section03

/-!
# Ye, Section 2.3: Containing coordinate ellipsoids in slack space

The weighted projection onto the affine slack set gives the center of each
containing ellipsoid. The volume equals the unit-ball volume times the
exponential of the primal analytic potential. The analytic center minimizes
that volume over the family indexed by the strictly feasible primal cone.

For the projection formula in §2.3.1 of [ye1997interior], the minimization
domain is the affine slack set. The containing ellipsoid of the primal center
is the dual center's coordinate ellipsoid with its radius multiplied by the
number of inequalities.
-/

open Matrix MeasureTheory Metric Set
open scoped BigOperators ENNReal Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private theorem weightedGram_isUnit {A : Matrix m n ℝ}
    (hA : Function.Injective Aᵀ.mulVec) {x : n → ℝ} (hx : ∀ i, 0 < x i) :
    IsUnit (A * diagonal (fun i ↦ x i ^ 2) * Aᵀ) := by
  let D := diagonal x
  let B := D * Aᵀ
  have hB : Function.Injective B.mulVec := by
    intro u v huv
    apply hA
    funext j
    have h := congrFun huv j
    change ((D * Aᵀ) *ᵥ u) j = ((D * Aᵀ) *ᵥ v) j at h
    simp only [← mulVec_mulVec, D, mulVec_diagonal] at h
    exact mul_left_cancel₀ (hx j).ne' h
  have hGram : Bᴴ * B = A * diagonal (fun i ↦ x i ^ 2) * Aᵀ := by
    have hd : D * D = diagonal (fun i ↦ x i ^ 2) := by
      simp only [D, diagonal_mul_diagonal, pow_two]
    change (D * Aᵀ)ᴴ * (D * Aᵀ) = _
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
      show Dᵀ = D by simp [D], ← Matrix.mul_assoc, Matrix.mul_assoc A D D, hd]
  rw [← hGram]
  exact (Matrix.PosDef.conjTranspose_mul_self B hB).isUnit

/-- The weighted projection satisfies the normal equations on the affine slack set. -/
theorem primalSlackProjection_normalEquations {A : Matrix m n ℝ}
    (hA : Function.Injective Aᵀ.mulVec) (c : n → ℝ) {x : n → ℝ} (hx : ∀ i, 0 < x i) :
    (A * diagonal (fun i ↦ x i ^ 2)) *ᵥ primalSlackProjection A c x = 0 := by
  let Q := A * diagonal (fun i ↦ x i ^ 2)
  have hQ : IsUnit (Q * Aᵀ) := weightedGram_isUnit hA hx
  change Q *ᵥ (c - Aᵀ *ᵥ ((Q * Aᵀ)⁻¹ *ᵥ (Q *ᵥ c))) = _
  rw [mulVec_sub, mulVec_mulVec, Matrix.mulVec_nonsing_inv_mulVec hQ, sub_self]

/-- A point of the affine slack set satisfying the weighted normal equations is
the slack projection. -/
theorem primalSlackProjection_eq_of_normalEquations {A : Matrix m n ℝ}
    (hA : Function.Injective Aᵀ.mulVec) (c : n → ℝ) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {y : m → ℝ} (hy : (A * diagonal (fun i ↦ x i ^ 2)) *ᵥ polytopeSlack A c y = 0) :
    primalSlackProjection A c x = polytopeSlack A c y := by
  let Q := A * diagonal (fun i ↦ x i ^ 2)
  have hQ : IsUnit (Q * Aᵀ) := weightedGram_isUnit hA hx
  change Q *ᵥ (c - Aᵀ *ᵥ y) = 0 at hy
  rw [mulVec_sub, sub_eq_zero, mulVec_mulVec] at hy
  change polytopeSlack A c ((Q * Aᵀ)⁻¹ *ᵥ (Q *ᵥ c)) = polytopeSlack A c y
  rw [Matrix.nonsing_inv_mulVec_eq hQ hy.symm]

omit [DecidableEq m] [DecidableEq n] in
private theorem dotProduct_slack_eq_cost {A : Matrix m n ℝ} {c x t : n → ℝ}
    (hx : A *ᵥ x = 0) (ht : t ∈ slackAffineSet A c) : x ⬝ᵥ t = c ⬝ᵥ x := by
  obtain ⟨y, rfl⟩ := ht
  rw [polytopeSlack, dotProduct_sub, dotProduct_transpose_mulVec, hx, dotProduct_zero, sub_zero,
    dotProduct_comm]

omit [DecidableEq m] [DecidableEq n] in
/-- **Equation (2.9)** of [ye1997interior]. The norm of a positive primal scaling of
any feasible slack is at most the primal objective. -/
theorem slack_scaledNorm_le_primalCost {A : Matrix m n ℝ} {c x t : n → ℝ}
    (hx : x ∈ primalAnalyticCone A) (ht : t ∈ slackPolytope A c) :
    ‖(WithLp.toLp 2 (fun i ↦ x i * t i) : EuclideanSpace ℝ n)‖ ≤ c ⬝ᵥ x := by
  let u : n → ℝ := fun i ↦ x i * t i
  have hu (i : n) : 0 ≤ u i := mul_nonneg (hx.2 i).le (ht.2 i (Set.mem_univ i))
  have hsum : ∑ i, u i = c ⬝ᵥ x := dotProduct_slack_eq_cost hx.1 ht.1
  apply (sq_le_sq₀ (norm_nonneg _) (hsum ▸ Finset.sum_nonneg fun i _ ↦ hu i)).mp
  rw [← hsum, ← dotProduct_self_eq_norm_sq]
  change (∑ i, u i * u i) ≤ (∑ i, u i) ^ 2
  simp only [← pow_two]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hu i

/-- The weighted projection splits the squared norm of any affine slack into
the squared norm of the projection and the squared norm of the displacement. -/
theorem primalSlackProjection_norm_sq {A : Matrix m n ℝ}
    (hA : Function.Injective Aᵀ.mulVec) (c : n → ℝ) {x t : n → ℝ} (hx : ∀ i, 0 < x i)
    (ht : t ∈ slackAffineSet A c) :
    let p := primalSlackProjection A c x
    ‖(WithLp.toLp 2 (fun i ↦ x i * t i) : EuclideanSpace ℝ n)‖ ^ 2 =
      ‖(WithLp.toLp 2 (fun i ↦ x i * (t i - p i)) : EuclideanSpace ℝ n)‖ ^ 2 +
        ‖(WithLp.toLp 2 (fun i ↦ x i * p i) : EuclideanSpace ℝ n)‖ ^ 2 := by
  let p := primalSlackProjection A c x
  let U (v : n → ℝ) : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ x i * v i)
  let u : n → ℝ := fun i ↦ x i ^ 2 * p i
  have hn := primalSlackProjection_normalEquations hA c hx
  rw [← mulVec_mulVec] at hn
  have hu : diagonal (fun i ↦ x i ^ 2) *ᵥ p = u := by
    funext j
    rw [mulVec_diagonal]
  change A *ᵥ (diagonal (fun i ↦ x i ^ 2) *ᵥ p) = 0 at hn
  rw [hu] at hn
  have hp : p ∈ slackAffineSet A c := ⟨_, rfl⟩
  have horth : inner ℝ (U (t - p)) (U p) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have heq : (U p).ofLp ⬝ᵥ (U (t - p)).ofLp = u ⬝ᵥ (t - p) := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro i _
      change (x i * p i) * (x i * (t i - p i)) = (x i ^ 2 * p i) * (t i - p i)
      ring
    rw [heq]
    obtain ⟨y, hy⟩ := ht
    obtain ⟨z, hz⟩ := hp
    rw [← hy, ← hz, polytopeSlack, polytopeSlack]
    have he : c - Aᵀ *ᵥ y - (c - Aᵀ *ᵥ z) = Aᵀ *ᵥ (z - y) := by
      rw [mulVec_sub]
      abel
    rw [he, dotProduct_transpose_mulVec, hn, dotProduct_zero]
  have he : U (t - p) + U p = U t := by
    ext i
    change x i * (t i - p i) + x i * p i = x i * t i
    ring
  change ‖U t‖ ^ 2 = ‖U (t - p)‖ ^ 2 + ‖U p‖ ^ 2
  rw [← he, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Every primal coordinate ellipsoid contains the slack polytope in its affine section. -/
theorem slackPolytope_subset_primalCoordinateEllipsoid {A : Matrix m n ℝ}
    (hA : Function.Injective Aᵀ.mulVec) {c x : n → ℝ} (hx : x ∈ primalAnalyticCone A) :
    slackPolytope A c ⊆ primalCoordinateEllipsoid A c x ∩ slackAffineSet A c := by
  intro t ht
  refine ⟨?_, ht.1⟩
  have hcost := slack_scaledNorm_le_primalCost hx ht
  have hcost₀ := (norm_nonneg _).trans hcost
  have hsq := (sq_le_sq₀ (norm_nonneg _) hcost₀).mpr hcost
  have hp := primalSlackProjection_norm_sq hA c hx.2 ht.1
  dsimp only at hp
  change ‖(WithLp.toLp 2 (fun j ↦ x j * (t j - primalSlackProjection A c x j)) :
    EuclideanSpace ℝ n)‖ ≤ c ⬝ᵥ x
  apply (sq_le_sq₀ (norm_nonneg _) hcost₀).mp
  nlinarith only [hp, hsq, sq_nonneg
    ‖(WithLp.toLp 2 (fun j ↦ x j * primalSlackProjection A c x j) : EuclideanSpace ℝ n)‖]

/-- Euclidean volume of the primal coordinate ellipsoid in slack coordinates. -/
noncomputable def primalCoordinateEllipsoidVolume (A : Matrix m n ℝ) (c x : n → ℝ) : ℝ≥0∞ :=
  volume ((fun t : EuclideanSpace ℝ n ↦ t.ofLp) ⁻¹' primalCoordinateEllipsoid A c x)

/-- **Equation (2.10)** of [ye1997interior]. The volume of the primal coordinate
ellipsoid is the unit ball volume times $(c^T x)^n / \prod_i x_i$. -/
theorem primalCoordinateEllipsoid_volume (A : Matrix m n ℝ) {c x : n → ℝ}
    (hx : ∀ i, 0 < x i) (hc : 0 < c ⬝ᵥ x) :
    primalCoordinateEllipsoidVolume A c x =
      volume (closedBall (0 : EuclideanSpace ℝ n) 1) *
        ENNReal.ofReal ((c ⬝ᵥ x) ^ Fintype.card n / slackProduct x) := by
  let r := c ⬝ᵥ x
  let p := primalSlackProjection A c x
  let w : n → ℝ := fun i ↦ r / x i
  let d : EuclideanSpace ℝ n := WithLp.toLp 2 (w - p)
  let S := (fun t : EuclideanSpace ℝ n ↦ t.ofLp) ⁻¹' coordinateSlackEllipsoid w 1
  have hw (i : n) : 0 < w i := div_pos hc (hx i)
  have heq : (fun t : EuclideanSpace ℝ n ↦ t.ofLp) ⁻¹' primalCoordinateEllipsoid A c x =
      (fun t : EuclideanSpace ℝ n ↦ t + d) ⁻¹' S := by
    ext t
    change ‖(WithLp.toLp 2 (fun j ↦ x j * (t j - p j)) : EuclideanSpace ℝ n)‖ ≤ r ↔
      ‖(WithLp.toLp 2 (fun j ↦ ((t + d) j - w j) / w j) : EuclideanSpace ℝ n)‖ ≤ 1
    have he : (WithLp.toLp 2 (fun j ↦ ((t + d) j - w j) / w j) : EuclideanSpace ℝ n) =
        r⁻¹ • WithLp.toLp 2 (fun j ↦ x j * (t j - p j)) := by
      apply PiLp.ext
      intro j
      change (t j + (w j - p j) - w j) / (r / x j) = r⁻¹ * (x j * (t j - p j))
      field_simp
      ring
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc),
      inv_mul_le_iff₀ hc, mul_one]
  rw [primalCoordinateEllipsoidVolume, heq, measure_preimage_add_right]
  change coordinateSlackEllipsoidVolume w = _
  have hprod : slackProduct w = r ^ Fintype.card n / slackProduct x := by
    change (∏ i, r / x i) = r ^ Fintype.card n / (∏ i, x i)
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  rw [coordinateSlackEllipsoid_volume w hw, hprod, mul_comm]

/-- The volume is the unit-ball volume multiplied by the exponential of the primal potential. -/
theorem primalCoordinateEllipsoid_volume_eq_potential (A : Matrix m n ℝ) {c x : n → ℝ}
    (hx : ∀ i, 0 < x i) (hc : 0 < c ⬝ᵥ x) :
    primalCoordinateEllipsoidVolume A c x =
      volume (closedBall (0 : EuclideanSpace ℝ n) 1) *
        ENNReal.ofReal (Real.exp (primalAnalyticPotential c x)) := by
  rw [primalCoordinateEllipsoid_volume A hx hc, primalAnalyticPotential, Real.exp_sub,
    Real.exp_natCast_mul, Real.exp_log hc, exp_dualAnalyticPotential hx]

omit [DecidableEq m] [DecidableEq n] in
private theorem primalCost_pos [Nonempty n] {A : Matrix m n ℝ} {c x : n → ℝ} {y : m → ℝ}
    (hy : IsDualAnalyticCenter A c y) (hx : x ∈ primalAnalyticCone A) :
    0 < c ⬝ᵥ x := by
  have hm : polytopeSlack A c y ∈ slackAffineSet A c := ⟨y, rfl⟩
  rw [← dotProduct_slack_eq_cost hx.1 hm]
  exact Finset.sum_pos (fun j _ ↦ mul_pos (hx.2 j) (hy.positive_slack j)) Finset.univ_nonempty

omit [DecidableEq m] [DecidableEq n] in
/-- **Equation (2.11)** of [ye1997interior]. The reciprocal slack at the analytic
center is the strictly feasible primal center with cost equal to the number of inequalities. -/
theorem reciprocal_analyticCenterSlack_mem_normalizedCone {A : Matrix m n ℝ}
    {c : n → ℝ} {y : m → ℝ} (hy : IsDualAnalyticCenter A c y) :
    let xa := fun j ↦ (polytopeSlack A c y j)⁻¹
    xa ∈ primalAnalyticCone A ∧ c ⬝ᵥ xa = (Fintype.card n : ℝ) := by
  let s := polytopeSlack A c y
  let xa := fun j ↦ (s j)⁻¹
  have hxa : xa ∈ primalAnalyticCone A :=
    ⟨(isDualAnalyticCenter_iff_mulVec_inv_eq_zero hy.positive_slack).mp hy,
      fun j ↦ inv_pos.mpr (hy.positive_slack j)⟩
  refine ⟨hxa, ?_⟩
  rw [← dotProduct_slack_eq_cost hxa.1 (show s ∈ slackAffineSet A c from ⟨y, rfl⟩)]
  have he (j : n) : xa j * s j = 1 := inv_mul_cancel₀ (hy.positive_slack j).ne'
  simp only [dotProduct, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

omit [DecidableEq m] [DecidableEq n] in
private theorem analyticPrimalDualPotential_add_eq_primal {A : Matrix m n ℝ}
    {c x : n → ℝ} {y : m → ℝ} (hy : IsDualAnalyticCenter A c y)
    (hx : x ∈ primalAnalyticCone A) :
    let s := polytopeSlack A c y
    analyticPrimalDualPotential x s + dualAnalyticPotential s = primalAnalyticPotential c x := by
  let s := polytopeSlack A c y
  change analyticPrimalDualPotential x s + _ = _
  have he (i : n) : Real.log (x i * s i) = Real.log (x i) + Real.log (s i) :=
    Real.log_mul (hx.2 i).ne' (hy.positive_slack i).ne'
  rw [analyticPrimalDualPotential, primalAnalyticPotential,
    dotProduct_slack_eq_cost hx.1 (show s ∈ slackAffineSet A c from ⟨y, rfl⟩)]
  simp only [dualAnalyticPotential, he, Finset.sum_add_distrib]
  ring

omit [DecidableEq m] [DecidableEq n] in
/-- The reciprocal center slack minimizes the primal potential. Equality holds
exactly for positive multiples of that center. -/
theorem primalAnalyticPotential_min_at_center [Nonempty n] {A : Matrix m n ℝ}
    {c x : n → ℝ} {y : m → ℝ} (hy : IsDualAnalyticCenter A c y)
    (hx : x ∈ primalAnalyticCone A) :
    let s := polytopeSlack A c y
    let xa := fun j ↦ (s j)⁻¹
    primalAnalyticPotential c xa ≤ primalAnalyticPotential c x ∧
      (primalAnalyticPotential c x = primalAnalyticPotential c xa ↔
        ∀ j, x j * s j = (c ⬝ᵥ x) / (Fintype.card n : ℝ)) := by
  let s := polytopeSlack A c y
  let xa := fun j ↦ (s j)⁻¹
  have hN : 0 < (Fintype.card n : ℝ) := by positivity
  obtain ⟨hxa, hcxa⟩ := reciprocal_analyticCenterSlack_mem_normalizedCone hy
  have hs := hy.positive_slack
  have hprod (i : n) : xa i * s i = 1 := inv_mul_cancel₀ (hs i).ne'
  have hdot (w : n → ℝ) (hw : w ∈ primalAnalyticCone A) : w ⬝ᵥ s = c ⬝ᵥ w :=
    dotProduct_slack_eq_cost hw.1 ⟨y, rfl⟩
  have ha := (analyticPrimalDualPotential_min hxa.2 hs).2.mpr (fun i ↦ by
    rw [hdot xa hxa, hcxa, div_self hN.ne']; exact hprod i)
  have hpa := analyticPrimalDualPotential_add_eq_primal hy hxa
  have hp := analyticPrimalDualPotential_add_eq_primal hy hx
  obtain ⟨hmin, heq⟩ := analyticPrimalDualPotential_min hx.2 hs
  dsimp only at ha hpa hp hmin heq
  constructor
  · linarith only [ha, hpa, hp, hmin]
  · rw [hdot x hx] at heq
    constructor
    · intro h
      exact heq.mp (by linarith only [h, ha, hpa, hp])
    · intro h
      linarith only [heq.mpr h, ha, hpa, hp]

omit [DecidableEq m] [DecidableEq n] in
/-- The cost section $c^T x=n$ has exactly one minimizer, the reciprocal slack
at the dual analytic center. -/
theorem existsUnique_normalizedPrimalAnalyticCenter [Nonempty n] {A : Matrix m n ℝ}
    {c : n → ℝ} {y : m → ℝ} (hy : IsDualAnalyticCenter A c y) :
    let F := {x ∈ primalAnalyticCone A | c ⬝ᵥ x = (Fintype.card n : ℝ)}
    ∃! x, x ∈ F ∧ IsMinOn (primalAnalyticPotential c) F x := by
  let s := polytopeSlack A c y
  let xa := fun j ↦ (s j)⁻¹
  obtain ⟨hxa, hca⟩ := reciprocal_analyticCenterSlack_mem_normalizedCone hy
  refine ⟨xa, ⟨⟨hxa, hca⟩, fun x hx ↦ (primalAnalyticPotential_min_at_center hy hx.1).1⟩, ?_⟩
  intro x hx
  obtain ⟨hmin, heq⟩ := primalAnalyticPotential_min_at_center hy hx.1.1
  have hp := heq.mp (le_antisymm (hx.2 ⟨hxa, hca⟩) hmin)
  have hN : 0 < (Fintype.card n : ℝ) := by positivity
  funext j
  have hj := hp j
  rw [hx.1.2, div_self hN.ne'] at hj
  exact eq_inv_of_mul_eq_one_left hj

private theorem primalEllipsoid_eq_scaled_slack_of_constant_products [Nonempty n]
    {A : Matrix m n ℝ} (hA : Function.Injective Aᵀ.mulVec)
    {c x : n → ℝ} {y : m → ℝ} (hy : IsDualAnalyticCenter A c y)
    (hx : x ∈ primalAnalyticCone A)
    (hprod : ∀ j, x j * polytopeSlack A c y j = (c ⬝ᵥ x) / (Fintype.card n : ℝ)) :
    primalCoordinateEllipsoid A c x =
      coordinateSlackEllipsoid (polytopeSlack A c y) (Fintype.card n) := by
  let s := polytopeSlack A c y
  let N : ℝ := Fintype.card n
  let u := (c ⬝ᵥ x) / N
  have hN : 0 < N := by dsimp [N]; positivity
  have hu : 0 < u := div_pos (primalCost_pos hy hx) hN
  have hs := hy.positive_slack
  have heq : diagonal (fun i ↦ x i ^ 2) *ᵥ s = u • x := by
    funext i
    rw [mulVec_diagonal]
    change x i ^ 2 * s i = u * x i
    rw [pow_two, mul_assoc, hprod i, mul_comm]
  have hnorm : (A * diagonal (fun i ↦ x i ^ 2)) *ᵥ s = 0 := by
    rw [← mulVec_mulVec, heq, mulVec_smul, hx.1, smul_zero]
  have hprojection := primalSlackProjection_eq_of_normalEquations hA c hx.2 hnorm
  ext t
  change ‖(WithLp.toLp 2 (fun i ↦ x i * (t i - primalSlackProjection A c x i)) :
    EuclideanSpace ℝ n)‖ ≤ c ⬝ᵥ x ↔
    ‖(WithLp.toLp 2 (fun i ↦ (t i - s i) / s i) : EuclideanSpace ℝ n)‖ ≤ N
  rw [hprojection]
  have he : (WithLp.toLp 2 (fun i ↦ x i * (t i - s i)) : EuclideanSpace ℝ n) =
      u • WithLp.toLp 2 (fun i ↦ (t i - s i) / s i) := by
    apply PiLp.ext
    intro i
    change x i * (t i - s i) = u * ((t i - s i) / s i)
    rw [show x i = u / s i from (eq_div_iff (hs i).ne').mpr (hprod i)]
    ring
  have hmul : u * N = c ⬝ᵥ x := div_mul_cancel₀ _ hN.ne'
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hu, ← hmul]
  exact mul_le_mul_iff_right₀ hu

private theorem primalEllipsoidVolume_le_iff_potential_le [Nonempty n]
    {A : Matrix m n ℝ} {c x w : n → ℝ} {y : m → ℝ} (hy : IsDualAnalyticCenter A c y)
    (hx : x ∈ primalAnalyticCone A) (hw : w ∈ primalAnalyticCone A) :
    primalCoordinateEllipsoidVolume A c x ≤ primalCoordinateEllipsoidVolume A c w ↔
      primalAnalyticPotential c x ≤ primalAnalyticPotential c w := by
  let B := volume (closedBall (0 : EuclideanSpace ℝ n) 1)
  have hB : 0 < B ∧ B < ∞ := volume_unitBall_pos_lt_top
  rw [primalCoordinateEllipsoid_volume_eq_potential A hx.2 (primalCost_pos hy hx),
    primalCoordinateEllipsoid_volume_eq_potential A hw.2 (primalCost_pos hy hw)]
  change B * _ ≤ B * _ ↔ _
  simp only [mul_comm B]
  exact (ENNReal.mul_le_mul_iff_left hB.1.ne' hB.2.ne).trans
    ((ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).trans Real.exp_le_exp)

/-- **Theorem 2.12** of [ye1997interior]. The primal analytic-center vector gives
the unique minimum-volume ellipsoid in the family indexed by the strict primal
cone. Its center is the dual analytic-center slack, and shrinking its radius by
the number of inequalities gives the unit slack ellipsoid. -/
theorem theorem_2_12 [Nonempty n] {A : Matrix m n ℝ}
    (hA : Function.Injective Aᵀ.mulVec) {c : n → ℝ} {y : m → ℝ}
    (hy : IsDualAnalyticCenter A c y) :
    let s := polytopeSlack A c y
    let xa := fun i ↦ (s i)⁻¹
    let E := primalCoordinateEllipsoid A c xa
    xa ∈ primalAnalyticCone A ∧ c ⬝ᵥ xa = (Fintype.card n : ℝ) ∧
      slackPolytope A c ⊆ E ∩ slackAffineSet A c ∧
      (∀ x ∈ primalAnalyticCone A,
        primalCoordinateEllipsoidVolume A c xa ≤ primalCoordinateEllipsoidVolume A c x ∧
          (primalCoordinateEllipsoidVolume A c x = primalCoordinateEllipsoidVolume A c xa →
            primalCoordinateEllipsoid A c x = E)) ∧
      E = coordinateSlackEllipsoid s (Fintype.card n) ∧
      coordinateSlackEllipsoid s 1 ∩ slackAffineSet A c ⊆ slackPolytope A c := by
  let s := polytopeSlack A c y
  let xa := fun i ↦ (s i)⁻¹
  obtain ⟨hxa, hcost⟩ := reciprocal_analyticCenterSlack_mem_normalizedCone hy
  have hN : 0 < (Fintype.card n : ℝ) := by positivity
  have hE : primalCoordinateEllipsoid A c xa = coordinateSlackEllipsoid s (Fintype.card n) :=
    primalEllipsoid_eq_scaled_slack_of_constant_products hA hy hxa (fun i ↦ by
      rw [hcost, div_self hN.ne']
      exact inv_mul_cancel₀ (hy.positive_slack i).ne')
  refine ⟨hxa, hcost, slackPolytope_subset_primalCoordinateEllipsoid hA hxa, ?_, hE,
    (theorem_2_6 hy).2.1⟩
  intro x hx
  obtain ⟨hmin, hprod⟩ := primalAnalyticPotential_min_at_center hy hx
  refine ⟨(primalEllipsoidVolume_le_iff_potential_le hy hxa hx).mpr hmin, ?_⟩
  intro hv
  have hpot := (primalEllipsoidVolume_le_iff_potential_le hy hx hxa).mp hv.le
  rw [hE]
  exact primalEllipsoid_eq_scaled_slack_of_constant_products hA hy hx
    (hprod.mp (le_antisymm hpot hmin))

end Ye
