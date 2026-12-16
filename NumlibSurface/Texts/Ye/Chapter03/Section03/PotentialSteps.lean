/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter03.Section03.Newton

/-!
# Ye, Section 3.3.2: Primal potential steps

For the primal potential algorithm of [ye1997interior], the Karmarkar update takes
a Euclidean step in projective coordinates and uses the inverse projective map
to return to the simplex. The affine potential update takes a damped primal
Newton step on the cone.

## Main definitions

* `Ye.karmarkarPotentialStep` is the simplex-normalized projective update.
* `Ye.affinePotentialStep` is the damped primal Newton trial.

## Main results

* Equation (3.14), `Ye.primalAnalyticPotential_step_le`. The potential change is
  bounded by the linear term and the quadratic barrier remainder.
* `Ye.karmarkarPotentialStep_decrease` and `Ye.affinePotentialStep_decrease`
  give strict feasibility and the potential bounds for the two updates.

## Deviations from the source

* **Equation (3.14)** (reading). Both objective values are assumed positive. See
  `Ye.primalAnalyticPotential_step_le`.
* **Equation (3.14)** (generalization). The bound holds for $\|d\|_\infty < 1$ instead of
  $\|d\|_2 < 1$. See `Ye.primalAnalyticPotential_step_le`.
* **§3.3.2, affine potential decrease** (typo). The linear term has the unsquared proximity. See
  `Ye.affinePotentialStep_decrease`.
* **§3.3.2, uniform decrease** (correction). The source claims $\delta > 0$ for all
  $0 < \alpha < 1$; it holds exactly for $\alpha < 3/5$. See
  `Ye.primalPotential_uniformDecrease_pos_iff`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The projective coordinate map at $x$ in the Karmarkar algorithm of
[ye1997interior], Section 3.3.2. -/
noncomputable def karmarkarProjectiveMap (x u : n → ℝ) : n → ℝ :=
  let w : n → ℝ := fun i => u i / x i
  ((Fintype.card n : ℝ) / ∑ i, w i) • w

/-- The inverse projective coordinate map at $x$ in the Karmarkar algorithm of
[ye1997interior], Section 3.3.2. -/
noncomputable def karmarkarInverseProjectiveMap (x u : n → ℝ) : n → ℝ :=
  let w : n → ℝ := fun i => x i * u i
  ((Fintype.card n : ℝ) / ∑ i, w i) • w

/-- The projected Karmarkar cost $Xs(x)-(c^\top x/n)e$ in the coordinates
scaled by the current primal vector $x$. -/
noncomputable def karmarkarPotentialDirection (A : Matrix m n ℝ) (c x : n → ℝ) : n → ℝ :=
  fun i => x i * primalSlackProjection A c x i - (c ⬝ᵥ x) / (Fintype.card n : ℝ)

/-- The relative displacement in the scaled coordinates of Karmarkar's
ball-constrained linear subproblem. -/
noncomputable def karmarkarPotentialDisplacement (A : Matrix m n ℝ) (c x : n → ℝ) (α : ℝ) :
    n → ℝ :=
  let p := karmarkarPotentialDirection A c x
  (-(α / ‖(WithLp.toLp 2 p : EuclideanSpace ℝ n)‖)) • p

/-- The Karmarkar step of [ye1997interior], Section 3.3.2, takes a projected
step of length $\alpha$ from the all-ones point and maps it back to the
simplex of coordinate sum $n$. -/
noncomputable def karmarkarPotentialStep (A : Matrix m n ℝ) (c x : n → ℝ) (α : ℝ) : n → ℝ :=
  karmarkarInverseProjectiveMap x ((fun _ => 1) + karmarkarPotentialDisplacement A c x α)

/-- The affine potential trial of [ye1997interior], Section 3.3.2, takes
$\alpha/\eta_p(x)$ times the primal Newton direction from a point normalized
to objective $n$. -/
noncomputable def affinePotentialStep (A : Matrix m n ℝ) (c x : n → ℝ) (α : ℝ) : n → ℝ :=
  x + (α / primalCenterProximity A c x) • primalAnalyticNewtonDirection A c x

/-- The homogeneous constraints identify the objective with the pairing
against the least-squares slack. -/
theorem primalSlackProjection_dotProduct (A : Matrix m n ℝ) {c x : n → ℝ} (hx : A *ᵥ x = 0) :
    primalSlackProjection A c x ⬝ᵥ x = c ⬝ᵥ x := by
  rw [dotProduct_comm _ x, dotProduct_comm c x, primalSlackProjection_eq_polytopeSlack]
  change x ⬝ᵥ (c - Aᵀ *ᵥ primalCenterDualFit A c x) = _
  rw [dotProduct_sub, dotProduct_transpose_mulVec, hx, dotProduct_zero, sub_zero]

/-- The projected Karmarkar cost is orthogonal to the normalization row. -/
theorem sum_karmarkarPotentialDirection [Nonempty n] (A : Matrix m n ℝ)
    {c x : n → ℝ} (hx : A *ᵥ x = 0) :
    ∑ i, karmarkarPotentialDirection A c x i = 0 := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := by positivity
  simp only [karmarkarPotentialDirection, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  change x ⬝ᵥ primalSlackProjection A c x - (Fintype.card n : ℝ) *
    ((c ⬝ᵥ x) / (Fintype.card n : ℝ)) = 0
  rw [dotProduct_comm x, primalSlackProjection_dotProduct A hx,
    mul_comm (Fintype.card n : ℝ), div_mul_cancel₀ _ hN, sub_self]

/-- The projected Karmarkar cost is in the scaled homogeneous kernel. -/
theorem karmarkarPotentialDirection_mulVec_eq_zero (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {c x : n → ℝ} (hx : x ∈ primalAnalyticCone A) :
    A *ᵥ (diagonal x *ᵥ karmarkarPotentialDirection A c x) = 0 := by
  let e : n → ℝ := fun _ => 1
  let μ := (c ⬝ᵥ x) / (Fintype.card n : ℝ)
  have hp : karmarkarPotentialDirection A c x =
      (fun i => x i * primalSlackProjection A c x i - 1) + (1 - μ) • e := by
    ext i
    simp only [karmarkarPotentialDirection, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, mul_one, μ]
    ring
  have hXe : diagonal x *ᵥ e = x := by ext i; simp [e, mulVec_diagonal]
  rw [hp, mulVec_add, mulVec_smul, hXe, mulVec_add, mulVec_smul,
    primalSlackProjection_residual_mulVec_eq_zero A hA hx, hx.1, smul_zero, add_zero]

omit [DecidableEq n] in
/-- The primal potential is unchanged by scaling a positive point by a
positive factor, as used in the projective transformation of Section 3.3.2
of [ye1997interior]. -/
theorem primalAnalyticPotential_smul {c x : n → ℝ} {a : ℝ}
    (hx : ∀ i, 0 < x i) (hg : 0 < c ⬝ᵥ x) (ha : 0 < a) :
    primalAnalyticPotential c (a • x) = primalAnalyticPotential c x := by
  simp only [primalAnalyticPotential, dotProduct_smul, smul_eq_mul,
    dualAnalyticPotential, Pi.smul_apply, Real.log_mul ha.ne' hg.ne']
  simp_rw [Real.log_mul ha.ne' (hx _).ne']
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

omit [DecidableEq n] in
/-- Karmarkar's projective map sends the current positive iterate to the
all-ones point. -/
theorem karmarkarProjectiveMap_self [Nonempty n] {x : n → ℝ} (hx : ∀ i, 0 < x i) :
    karmarkarProjectiveMap x x = (fun _ => 1) := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := by positivity
  have hxdiv (i : n) : x i / x i = 1 := div_self (hx i).ne'
  simp only [karmarkarProjectiveMap, hxdiv, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, div_self hN, one_smul]

omit [DecidableEq n] in
/-- The projective transformation changes the potential value by the
fixed constant $\sum_i \log x_i$ for all transformed points. Thus
potential differences are invariant. -/
theorem karmarkarProjectiveMap_potential [Nonempty n] {c x u : n → ℝ}
    (hx : ∀ i, 0 < x i) (hu : ∀ i, 0 < u i) (hg : 0 < c ⬝ᵥ u) :
    primalAnalyticPotential (fun i => x i * c i) (karmarkarProjectiveMap x u) =
      primalAnalyticPotential c u + ∑ i, Real.log (x i) := by
  let w : n → ℝ := fun i => u i / x i
  let cx : n → ℝ := fun i => x i * c i
  let a : ℝ := (Fintype.card n : ℝ) / ∑ i, w i
  have hw (i : n) : 0 < w i := div_pos (hu i) (hx i)
  have ha : 0 < a := div_pos (by positivity)
    (Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty)
  have hg' : cx ⬝ᵥ w = c ⬝ᵥ u := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change (x i * c i) * (u i / x i) = c i * u i
    field_simp [(hx i).ne']
  have hlog (i : n) : Real.log (w i) = Real.log (u i) - Real.log (x i) :=
    Real.log_div (hu i).ne' (hx i).ne'
  change primalAnalyticPotential cx (a • w) = _
  rw [primalAnalyticPotential_smul hw (hg'.symm ▸ hg) ha]
  simp only [primalAnalyticPotential, hg', dualAnalyticPotential, hlog, Finset.sum_sub_distrib]
  ring

omit [DecidableEq n] in
/-- The inverse Karmarkar map recovers every positive point on the simplex. -/
theorem karmarkarInverseProjectiveMap_projectiveMap [Nonempty n] {x u : n → ℝ}
    (hx : ∀ i, 0 < x i) (hu : ∀ i, 0 < u i) (hnorm : ∑ i, u i = (Fintype.card n : ℝ)) :
    karmarkarInverseProjectiveMap x (karmarkarProjectiveMap x u) = u := by
  let w : n → ℝ := fun i => u i / x i
  let a : ℝ := (Fintype.card n : ℝ) / ∑ i, w i
  have hN : 0 < (Fintype.card n : ℝ) := by positivity
  have ha : 0 < a := div_pos hN
    (Finset.sum_pos (fun i _ => div_pos (hu i) (hx i)) Finset.univ_nonempty)
  have hrecover : (fun i => x i * karmarkarProjectiveMap x u i) = a • u := by
    ext i
    change x i * (a * (u i / x i)) = a * u i
    field_simp [(hx i).ne']
  unfold karmarkarInverseProjectiveMap
  dsimp only
  rw [hrecover]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hnorm]
  rw [smul_smul]
  have hc : ((Fintype.card n : ℝ) / (a * (Fintype.card n : ℝ))) * a = 1 := by
    field_simp [hN.ne', ha.ne']
  rw [hc, one_smul]

/-- **Equation (3.14)** of [ye1997interior]. For a relative step $d$ with
$\|d\|_\infty<1$, the potential change is bounded by the linearization and
the logarithmic barrier's quadratic remainder.

**Reading.** The logarithmic bound needs positive objective values $c^T x$ and $c^T x^+$,
which the source leaves implicit.

**Generalization.** The source assumes $\|d\|_2 < 1$. The statement assumes only
$\|d\|_\infty < 1$. -/
theorem primalAnalyticPotential_step_le {c x d : n → ℝ}
    (hx : ∀ i, 0 < x i) (hg : 0 < c ⬝ᵥ x) (hd : ‖d‖ < 1)
    (hu : 0 < c ⬝ᵥ (x + diagonal x *ᵥ d)) :
    primalAnalyticPotential c (x + diagonal x *ᵥ d) - primalAnalyticPotential c x ≤
      ((Fintype.card n : ℝ) / (c ⬝ᵥ x)) * (c ⬝ᵥ (diagonal x *ᵥ d)) - (∑ i, d i) +
        ‖(WithLp.toLp 2 d : EuclideanSpace ℝ n)‖ ^ 2 / (2 * (1 - ‖d‖)) := by
  let u := x + diagonal x *ᵥ d
  let N : ℝ := Fintype.card n
  have hunit (i : n) : 0 < 1 + d i := by
    have hi : |d i| < 1 := (norm_le_pi_norm d i).trans_lt hd
    linarith only [(abs_lt.mp hi).1]
  have hlogs (i : n) : Real.log (u i) = Real.log (x i) + Real.log (1 + d i) := by
    have hi : u i = x i * (1 + d i) := by simp only [u, Pi.add_apply, mulVec_diagonal]; ring
    rw [hi, Real.log_mul (hx i).ne' (hunit i).ne']
  have hlog : Real.log (c ⬝ᵥ u) - Real.log (c ⬝ᵥ x) ≤
      (c ⬝ᵥ (diagonal x *ᵥ d)) / (c ⬝ᵥ x) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hu hg)
    rw [Real.log_div hu.ne' hg.ne'] at h
    convert h using 1
    change _ = (c ⬝ᵥ (x + diagonal x *ᵥ d)) / (c ⬝ᵥ x) - 1
    rw [dotProduct_add, add_div, div_self hg.ne']
    ring
  have hlog' := mul_le_mul_of_nonneg_left hlog (show 0 ≤ N by positivity)
  rw [mul_sub] at hlog'
  have hlinear : N * ((c ⬝ᵥ (diagonal x *ᵥ d)) / (c ⬝ᵥ x)) =
      N / (c ⬝ᵥ x) * (c ⬝ᵥ (diagonal x *ᵥ d)) := by ring
  rw [hlinear] at hlog'
  have hbarrier := (lemma_3_1 d hd).1
  change (N * Real.log (c ⬝ᵥ u) - ∑ i, Real.log (u i)) -
    (N * Real.log (c ⬝ᵥ x) - ∑ i, Real.log (x i)) ≤ _
  simp_rw [hlogs, Finset.sum_add_distrib]
  linarith only [hlog', hbarrier]

/-- In the original scale the relative Karmarkar displacement gives
$x+Xd$ before normalization to the simplex. -/
theorem karmarkarPotentialStep_eq_smul (A : Matrix m n ℝ) (c x : n → ℝ) (α : ℝ) :
    let d := karmarkarPotentialDisplacement A c x α
    let u := x + diagonal x *ᵥ d
    karmarkarPotentialStep A c x α = ((Fintype.card n : ℝ) / ∑ i, u i) • u := by
  have hu : (fun i => x i *
      ((fun _ : n => (1 : ℝ)) + karmarkarPotentialDisplacement A c x α) i) =
      x + diagonal x *ᵥ karmarkarPotentialDisplacement A c x α := by
    ext i
    simp only [Pi.add_apply, mulVec_diagonal]
    ring
  unfold karmarkarPotentialStep karmarkarInverseProjectiveMap
  dsimp only
  rw [← hu]

omit [DecidableEq m] [DecidableEq n] in
/-- Strict primal and dual feasibility ensure that the primal objective is
positive on the homogeneous cone. -/
theorem primalAnalyticCone_objective_pos [Nonempty n] {A : Matrix m n ℝ}
    {c x : n → ℝ} {y : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hy : y ∈ strictAnalyticPolytope A c) : 0 < c ⬝ᵥ x := by
  have hpair : c ⬝ᵥ x = x ⬝ᵥ polytopeSlack A c y := by
    rw [dotProduct_comm c]
    change x ⬝ᵥ c = x ⬝ᵥ (c - Aᵀ *ᵥ y)
    rw [dotProduct_sub, dotProduct_transpose_mulVec, hx.1, dotProduct_zero, sub_zero]
  rw [hpair, dotProduct]
  exact Finset.sum_pos (fun i _ => mul_pos (hx.2 i) (hy i)) Finset.univ_nonempty

/-- Before its final normalization, the Karmarkar step preserves strict
feasibility and satisfies the stated potential bound. The same trial coincides
with the affine potential step if the source objective is normalized to $n$. -/
theorem primalAnalyticPotential_karmarkarTrial_le [Nonempty n] (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {c x : n → ℝ} {y : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hy : y ∈ strictAnalyticPolytope A c) {α : ℝ} (hα : 0 ≤ α) (hα₁ : α < 1)
    (hp : karmarkarPotentialDirection A c x ≠ 0) :
    let p := karmarkarPotentialDirection A c x
    let d := karmarkarPotentialDisplacement A c x α
    let u := x + diagonal x *ᵥ d
    u ∈ primalAnalyticCone A ∧ primalAnalyticPotential c u - primalAnalyticPotential c x ≤
      -α * ((Fintype.card n : ℝ) / (c ⬝ᵥ x)) * ‖(WithLp.toLp 2 p : EuclideanSpace ℝ n)‖ +
        α ^ 2 / (2 * (1 - α)) := by
  let p := karmarkarPotentialDirection A c x
  let d := karmarkarPotentialDisplacement A c x α
  let u := x + diagonal x *ᵥ d
  let N : ℝ := Fintype.card n
  let g := c ⬝ᵥ x
  let r := ‖(WithLp.toLp 2 p : EuclideanSpace ℝ n)‖
  let s := primalSlackProjection A c x
  have hN : 0 < N := by positivity
  have hg : 0 < g := primalAnalyticCone_objective_pos hx hy
  have hr : 0 < r := norm_pos_iff.mpr fun hz =>
    hp ((WithLp.toLp_injective 2) (by simpa only [WithLp.toLp_zero] using hz))
  have hd₂ : ‖(WithLp.toLp 2 d : EuclideanSpace ℝ n)‖ = α := by
    change ‖(WithLp.toLp 2 (-(α / r) • p) : EuclideanSpace ℝ n)‖ = α
    rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
    change |-(α / r)| * r = α
    rw [abs_neg, abs_of_nonneg (div_nonneg hα hr.le), div_mul_cancel₀ _ hr.ne']
  have hd (i : n) : |d i| ≤ α := hd₂ ▸ PiLp.norm_apply_le (WithLp.toLp 2 d) i
  have hdSup : ‖d‖ ≤ α := (pi_norm_le_iff_of_nonneg hα).mpr hd
  have hker : A *ᵥ (diagonal x *ᵥ d) = 0 := by
    change A *ᵥ (diagonal x *ᵥ (-(α / r) • p)) = 0
    rw [mulVec_smul, mulVec_smul, karmarkarPotentialDirection_mulVec_eq_zero A hA hx, smul_zero]
  have hu : u ∈ primalAnalyticCone A := by
    refine ⟨?_, fun i => ?_⟩
    · change A *ᵥ (x + diagonal x *ᵥ d) = 0
      rw [mulVec_add, hx.1, hker, add_zero]
    · have hi : u i = x i * (1 + d i) := by simp only [u, Pi.add_apply, mulVec_diagonal]; ring
      rw [hi]
      exact mul_pos (hx.2 i) (by linarith only [hα₁, (neg_le_neg (hd i)).trans (neg_abs_le (d i))])
  refine ⟨hu, (primalAnalyticPotential_step_le hx.2 hg (hdSup.trans_lt hα₁)
    (primalAnalyticCone_objective_pos hu hy)).trans ?_⟩
  have hs : c ⬝ᵥ (diagonal x *ᵥ d) = s ⬝ᵥ (diagonal x *ᵥ d) := by
    change c ⬝ᵥ (diagonal x *ᵥ d) =
      (c - Aᵀ *ᵥ primalCenterDualFit A c x) ⬝ᵥ (diagonal x *ᵥ d)
    rw [sub_dotProduct, dotProduct_comm (Aᵀ *ᵥ primalCenterDualFit A c x),
      dotProduct_transpose_mulVec, hker, dotProduct_zero, sub_zero]
  have hlin : N / g * (c ⬝ᵥ (diagonal x *ᵥ d)) - ∑ i, d i = N / g * (p ⬝ᵥ d) := by
    rw [hs]
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change N / g * (s i * (x i * d i)) - d i = N / g * ((x i * s i - g / N) * d i)
    field_simp [hg.ne', hN.ne']
  have hdesc : p ⬝ᵥ d = -α * r := by
    change p ⬝ᵥ (-(α / r) • p) = _
    rw [dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq]
    change -(α / r) * r ^ 2 = _
    rw [sq, ← mul_assoc, neg_mul, div_mul_cancel₀ _ hr.ne']
  have hrem : α ^ 2 / (2 * (1 - ‖d‖)) ≤ α ^ 2 / (2 * (1 - α)) :=
    div_le_div_of_nonneg_left (sq_nonneg α) (mul_pos (by norm_num) (sub_pos.mpr hα₁))
      (by linarith only [hdSup])
  rw [hd₂, hlin, hdesc]
  calc
    _ = -α * (N / g) * r + α ^ 2 / (2 * (1 - ‖d‖)) := by ring
    _ ≤ _ := add_le_add_right hrem _

/-- With objective normalized to $n$, the affine step is the unnormalized
lift of the Karmarkar trial. -/
theorem affinePotentialStep_eq_karmarkarTrial [Nonempty n] (A : Matrix m n ℝ)
    {c x : n → ℝ} (hx : c ⬝ᵥ x = (Fintype.card n : ℝ)) (α : ℝ) :
    affinePotentialStep A c x α = x + diagonal x *ᵥ karmarkarPotentialDisplacement A c x α := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := by positivity
  have hp : karmarkarPotentialDirection A c x =
      (fun i => x i * primalSlackProjection A c x i - 1) := by
    unfold karmarkarPotentialDirection
    rw [hx, div_self hN]
  unfold affinePotentialStep primalAnalyticNewtonDirection karmarkarPotentialDisplacement
  rw [hp, mulVec_smul, neg_smul, smul_neg]
  rfl

/-- The simplex normalization preserves strict primal feasibility and the
potential decrease of the Karmarkar trial. -/
theorem karmarkarPotentialStep_decrease [Nonempty n] (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {c x : n → ℝ} {y : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hy : y ∈ strictAnalyticPolytope A c) {α : ℝ} (hα : 0 ≤ α) (hα₁ : α < 1)
    (hp : karmarkarPotentialDirection A c x ≠ 0) :
    let p := karmarkarPotentialDirection A c x
    let xNext := karmarkarPotentialStep A c x α
    xNext ∈ primalAnalyticCone A ∧ (∑ i, xNext i) = (Fintype.card n : ℝ) ∧
      primalAnalyticPotential c xNext - primalAnalyticPotential c x ≤
        -α * ((Fintype.card n : ℝ) / (c ⬝ᵥ x)) * ‖(WithLp.toLp 2 p : EuclideanSpace ℝ n)‖ +
          α ^ 2 / (2 * (1 - α)) := by
  let u := x + diagonal x *ᵥ karmarkarPotentialDisplacement A c x α
  let N : ℝ := Fintype.card n
  have hN : 0 < N := by positivity
  obtain ⟨hu, hdescent⟩ := primalAnalyticPotential_karmarkarTrial_le A hA hx hy hα hα₁ hp
  have hsum : 0 < ∑ i, u i := Finset.sum_pos (fun i _ => hu.2 i) Finset.univ_nonempty
  let a := N / ∑ i, u i
  have ha : 0 < a := div_pos hN hsum
  dsimp only
  rw [karmarkarPotentialStep_eq_smul]
  change a • u ∈ primalAnalyticCone A ∧ (∑ i, (a • u) i) = N ∧ _
  refine ⟨⟨?_, fun i => mul_pos ha (hu.2 i)⟩, ?_, ?_⟩
  · rw [mulVec_smul, hu.1, smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, a, div_mul_cancel₀ _ hsum.ne']
  · rwa [primalAnalyticPotential_smul hu.2 (primalAnalyticCone_objective_pos hu hy) ha]

/-- The affine potential step preserves the strict primal cone. Its potential
decrease is governed by the nonsquared primal proximity. Substituting
`Ye.affinePotentialStep` into Equation (3.14) gives the bound below.

**Typo.** In the display of §3.3.2 the linear term is printed with the squared proximity, and
the inequality in its last line is reversed. The bound here has the unsquared proximity. -/
theorem affinePotentialStep_decrease [Nonempty n] (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {c x : n → ℝ} {y : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hy : y ∈ strictAnalyticPolytope A c) (hnorm : c ⬝ᵥ x = (Fintype.card n : ℝ))
    {α : ℝ} (hα : 0 ≤ α) (hα₁ : α < 1) (hη : 0 < primalCenterProximity A c x) :
    let xNext := affinePotentialStep A c x α
    xNext ∈ primalAnalyticCone A ∧ primalAnalyticPotential c xNext - primalAnalyticPotential c x ≤
      -α * primalCenterProximity A c x + α ^ 2 / (2 * (1 - α)) := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := by positivity
  have hp : karmarkarPotentialDirection A c x =
      (fun i => x i * primalSlackProjection A c x i - 1) := by
    unfold karmarkarPotentialDirection
    rw [hnorm, div_self hN]
  have hp₀ : karmarkarPotentialDirection A c x ≠ 0 := by
    intro hz
    change 0 < ‖(WithLp.toLp 2 (fun i => x i * primalSlackProjection A c x i - 1) :
      EuclideanSpace ℝ n)‖ at hη
    rw [← hp, hz, WithLp.toLp_zero, norm_zero] at hη
    exact (lt_irrefl 0) hη
  dsimp only
  rw [affinePotentialStep_eq_karmarkarTrial A hnorm]
  have h := primalAnalyticPotential_karmarkarTrial_le A hA hx hy hα hα₁ hp₀
  dsimp only at h
  rw [hnorm, div_self hN, mul_one, hp] at h
  exact h

/-- Within the feasible radius range, the uniform decrease at proximity
threshold $3/4$ is positive exactly for $\alpha<3/5$.

**Correction.** The source asserts $\delta = 3\alpha/4 - \alpha^2/(2(1-\alpha)) > 0$ for every
constant $0 < \alpha < 1$. This theorem refutes it for $3/5 \le \alpha < 1$; the algorithm of
Theorem 3.9 uses $\alpha = 1/3$. -/
theorem primalPotential_uniformDecrease_pos_iff {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    0 < 3 * α / 4 - α ^ 2 / (2 * (1 - α)) ↔ α < 3 / 5 := by
  have hd : 0 < 2 * (1 - α) := mul_pos (by norm_num) (sub_pos.mpr hα₁)
  rw [sub_pos, div_lt_iff₀ hd]
  have he : 3 * α / 4 * (2 * (1 - α)) - α ^ 2 = α * ((3 - 5 * α) / 2) := by ring
  rw [← sub_pos, he, mul_pos_iff_of_pos_left hα]
  constructor <;> intro h <;> linarith only [h]

end Ye
