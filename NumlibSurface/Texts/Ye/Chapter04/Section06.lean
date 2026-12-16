/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Set.Face
import Numlib.Optimization.InteriorPoint.AffineScaling
import Numlib.Topology.MetricSpace.Descent
import NumlibSurface.Texts.Ye.Chapter01.Section03

/-!
# Ye, Section 4.6: Affine scaling algorithm

In [ye1997interior], the long-step primal affine-scaling method constructs a feasible direction from
a diagonal least-squares fit to the objective. It then takes a fixed fraction of the distance to the
boundary along the negative direction. The objective values decrease and converge, and the scaled
least-squares residual tends to zero.

## Main definitions

* `Ye.affineScalingRun` is the sequence of long-step primal iterates.
* Assumption 4.1, `Ye.assumption_4_1`, is boundedness and nonconstancy of the primal objective.
* Definition 4.1, `Ye.definition_4_1`, is the potential for a specified subset of coordinates.

## Main results

* Proposition 4.21, `Ye.proposition_4_21`, proves strict feasibility, convergence of the objective,
  and vanishing of the scaled residual.
* Theorem 4.22, `Ye.theorem_4_22`, proves convergence of the primal sequence and bounds its distance
  to the limit.
* Lemma 4.23, `Ye.lemma_4_23`, identifies the objective-constant face supported on the limit.
* Lemma 4.24, `Ye.lemma_4_24`, bounds the ratio of objective error to the mass on the zero support.

## Deviations from the source

* **Proposition 4.21 and Theorem 4.22** (reading). The long-step fraction satisfies
  $0<\alpha<1$; at $\alpha=1$ the step reaches the boundary of the orthant. See
  `Ye.proposition_4_21` and `Ye.theorem_4_22`.
* **Lemma 4.23** (generalization). The face identity holds for any complementary dual slack at
  the limit, not only for an accumulation point of the dual iterates. See `Ye.lemma_4_23`.
-/

open Matrix Filter Set Topology

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Assumption 4.1** of [ye1997interior]. The primal objective is bounded below and nonconstant on
the primal feasible set. -/
def assumption_4_1 (P : LinearProgram m n) : Prop :=
  BddBelow (P.primalObjective '' P.primalFeasible) ∧
    ∃ u ∈ P.primalFeasible, ∃ v ∈ P.primalFeasible, P.primalObjective u ≠ P.primalObjective v

/-- **Equation (4.30)** of [ye1997interior]. The long-step affine-scaling run starts at
$x^0$ and uses a fixed fraction $\alpha$ of the distance to the orthant boundary. -/
noncomputable def affineScalingRun [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) (α : ℝ) (x₀ : n → ℝ) (k : ℕ) : n → ℝ :=
  (InteriorPoint.affineScalingStep P.A P.c α)^[k] x₀

/-- The initial iterate of the long-step run is its starting point. -/
@[simp]
theorem affineScalingRun_zero [DecidableEq m] [DecidableEq n] (P : LinearProgram m n)
    (α : ℝ) (x₀ : n → ℝ) : affineScalingRun P α x₀ 0 = x₀ :=
  rfl

/-- The successor iterate is obtained by applying the long-step update to the current iterate. -/
theorem affineScalingRun_succ [DecidableEq m] [DecidableEq n] (P : LinearProgram m n)
    (α : ℝ) (x₀ : n → ℝ) (k : ℕ) :
    affineScalingRun P α x₀ (k + 1) =
      InteriorPoint.affineScalingStep P.A P.c α (affineScalingRun P α x₀ k) :=
  Function.iterate_succ_apply' _ _ _

omit [Fintype m] in
private theorem exists_feasible_objective_ne {P : LinearProgram m n} (hP : assumption_4_1 P) :
    ∃ u v, P.A *ᵥ u = P.b ∧ 0 ≤ u ∧ P.A *ᵥ v = P.b ∧ 0 ≤ v ∧ P.c ⬝ᵥ u ≠ P.c ⬝ᵥ v := by
  obtain ⟨u, hu, v, hv, hf⟩ := hP.2
  exact ⟨u, v, hu.1, hu.2, hv.1, hv.2, hf⟩

/-- **Proposition 4.21** of [ye1997interior]. Under Assumption 4.1 each long-step iterate is
strictly primal feasible, the objective decreases strictly to a finite limit, and the scaled
residual $X^ks^k$ tends to zero, for every fraction $0<\alpha<1$.

**Reading.** The source does not fix the range of $\alpha$ for the long step (4.30); it
requires $\alpha\le1$ for the short step. The proof uses $(1-\alpha)e>0$, so the proposition is
read for $\alpha<1$: at $\alpha=1$ the step makes a coordinate attaining the largest positive
scaled residual zero, and the iterate leaves the interior. -/
theorem proposition_4_21 [DecidableEq m] [DecidableEq n] [Nonempty n]
    (P : LinearProgram m n) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hP : assumption_4_1 P) {x₀ : n → ℝ} (hx₀ : x₀ ∈ P.primalInterior) :
    let x := affineScalingRun P α x₀
    (∀ k, x k ∈ P.primalInterior) ∧
      (StrictAnti (fun k => P.primalObjective (x k)) ∧
        ∃ L : ℝ, Tendsto (fun k => P.primalObjective (x k)) atTop (𝓝 L)) ∧
      Tendsto (fun k => WithLp.toLp 2 (InteriorPoint.affineScalingResidual P.A P.c (x k)))
        atTop (𝓝 0) := by
  let x := affineScalingRun P α x₀
  let f := fun k => P.primalObjective (x k)
  let p := fun k => WithLp.toLp 2 (InteriorPoint.affineScalingResidual P.A P.c (x k))
  have hnonconst := exists_feasible_objective_ne hP
  have hstep (k : ℕ) (hk : x k ∈ P.primalInterior) :
      x (k + 1) ∈ P.primalInterior ∧ 0 < α * ‖p k‖ ∧
        α * ‖p k‖ ≤ f k - f (k + 1) := by
    obtain ⟨heq, hpos⟩ := P.mem_primalInterior.mp hk
    have hu : x (k + 1) = InteriorPoint.affineScalingStep P.A P.c α (x k) :=
      affineScalingRun_succ P α x₀ k
    simp only [f, p, hu, LinearProgram.primalObjective, LinearProgram.mem_primalInterior]
    obtain ⟨hA, hx, hd, hn⟩ :=
      InteriorPoint.affineScalingStep_properties hα hα₁ heq hpos hnonconst hP.1
    exact ⟨⟨hA, hx⟩, hd, hn⟩
  have hfeas (k : ℕ) : x k ∈ P.primalInterior := by
    induction k with
    | zero => exact hx₀
    | succ k ih => exact (hstep k ih).1
  have hdesc : StrictAnti f := strictAnti_nat_of_succ_lt fun k => by
    obtain ⟨_, hp, hb⟩ := hstep k (hfeas k)
    linarith
  have hbounded : BddBelow (range f) := by
    apply hP.1.mono
    rintro _ ⟨k, rfl⟩
    exact ⟨x k, (hfeas k).1, rfl⟩
  have hlim := tendsto_atTop_ciInf hdesc.antitone hbounded
  refine ⟨hfeas, ⟨hdesc, ⟨_, hlim⟩⟩, ?_⟩
  have hdiff : Tendsto (fun k => (f k - f (k + 1)) / α) atTop (𝓝 0) := by
    simpa only [sub_self, zero_div, Function.comp_apply] using
      (hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))).div_const α
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun k => (le_div_iff₀ hα).2 (by rw [mul_comm]; exact (hstep k (hfeas k)).2.2)) hdiff


/-- **Theorem 4.22** of [ye1997interior]. A positive constant determined by the matrix and objective
bounds the norm of each affine-scaling direction by the squared norm of the scaled residual. The
primal iterates converge to a feasible $\bar x$ and $\|x^k-\bar x\|_2\le M(c^T x^k-c^T\bar x)$. The
constant $M$ is the same for every fraction $0<\alpha<1$ and every interior start.

**Reading.** As in `Ye.proposition_4_21`, the fraction is read as $0<\alpha<1$. -/
theorem theorem_4_22 [DecidableEq m] [DecidableEq n] [Nonempty n]
    (P : LinearProgram m n) :
    ∃ M : ℝ, 0 < M ∧ ∀ {α : ℝ}, 0 < α → α < 1 →
      assumption_4_1 P → ∀ {x₀ : n → ℝ}, x₀ ∈ P.primalInterior →
      let x := affineScalingRun P α x₀
      (∀ k, ‖WithLp.toLp 2 (InteriorPoint.affineScalingDirection P.A P.c (x k))‖ ≤
        M * ‖WithLp.toLp 2 (InteriorPoint.affineScalingResidual P.A P.c (x k))‖ ^ 2 ∧
        M * ‖WithLp.toLp 2 (InteriorPoint.affineScalingResidual P.A P.c (x k))‖ ^ 2 =
          M * (P.c ⬝ᵥ InteriorPoint.affineScalingDirection P.A P.c (x k))) ∧
      ∃ xbar ∈ P.primalFeasible,
        Tendsto (fun k => WithLp.toLp 2 (x k)) atTop (𝓝 (WithLp.toLp 2 xbar)) ∧
        ∀ k, ‖WithLp.toLp 2 (x k - xbar)‖ ≤
          M * (P.primalObjective (x k) - P.primalObjective xbar) := by
  obtain ⟨M, hM, hbound⟩ := InteriorPoint.exists_affineScalingDirection_norm_le P.A P.c
  refine ⟨M, hM, ?_⟩
  intro α hα hα₁ hP x₀ hx₀
  let x := affineScalingRun P α x₀
  let f := fun k => P.primalObjective (x k)
  obtain ⟨hfeas, ⟨_, L, hlim⟩, _⟩ := proposition_4_21 P hα hα₁ hP hx₀
  have hnonconst := exists_feasible_objective_ne hP
  have hstep (k : ℕ) : dist (WithLp.toLp 2 (x k)) (WithLp.toLp 2 (x (k + 1))) ≤
      M * (f k - f (k + 1)) := by
    obtain ⟨heq, hpos⟩ := P.mem_primalInterior.mp (hfeas k)
    have hρ := InteriorPoint.affineScalingResidual_iSup_pos heq hpos hnonconst hP.1
    have hu : x (k + 1) = InteriorPoint.affineScalingStep P.A P.c α (x k) :=
      affineScalingRun_succ P α x₀ k
    simpa only [f, hu, LinearProgram.primalObjective] using
      InteriorPoint.affineScalingStep_dist_le hα.le hρ (hbound (x k) hpos)
  refine ⟨fun k => ?_, ?_⟩
  · rw [← InteriorPoint.dotProduct_affineScalingDirection]
    exact ⟨hbound (x k) (P.mem_primalInterior.mp (hfeas k)).2, rfl⟩
  obtain ⟨v, hv, hdist⟩ := exists_tendsto_of_dist_succ_le_sub hM hlim hstep
  let xbar := WithLp.ofLp v
  have hxbar : xbar ∈ P.primalFeasible := by
    rw [LinearProgram.mem_primalFeasible]
    constructor
    · have hmap := (toEuclideanLin P.A).continuous_of_finiteDimensional.continuousAt.tendsto.comp hv
      have hconst : Tendsto (fun _ : ℕ => WithLp.toLp 2 P.b) atTop
          (𝓝 (toEuclideanLin P.A v)) := by
        have hAx (k : ℕ) : P.A *ᵥ x k = P.b := (P.mem_primalInterior.mp (hfeas k)).1
        change Tendsto (fun k => toEuclideanLin P.A (WithLp.toLp 2 (x k)))
          atTop (𝓝 (toEuclideanLin P.A v)) at hmap
        simpa only [toEuclideanLin_toLp, hAx] using hmap
      have heq := tendsto_nhds_unique hconst tendsto_const_nhds
      exact (WithLp.toLp_injective 2) (by simpa only [xbar, toEuclideanLin_apply] using heq)
    · intro i
      have hcoordinate := (PiLp.continuous_apply 2 (fun _ : n => ℝ) i).continuousAt.tendsto.comp hv
      exact ge_of_tendsto hcoordinate (Eventually.of_forall fun k =>
        ((P.mem_primalInterior.mp (hfeas k)).2 i).le)
  have hcost : Continuous (fun z : EuclideanSpace ℝ n => P.primalObjective (WithLp.ofLp z)) := by
    simp only [LinearProgram.primalObjective, dotProduct]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ : n => ℝ) i)
  have hL : L = P.primalObjective xbar :=
    tendsto_nhds_unique hlim (hcost.continuousAt.tendsto.comp hv)
  refine ⟨xbar, hxbar, ?_, fun k => ?_⟩
  · simpa only [xbar, WithLp.toLp_ofLp] using hv
  · simpa only [hL, dist_eq_norm, xbar, f, WithLp.toLp_ofLp, WithLp.toLp_sub] using hdist k



/-- The limit of an affine-scaling run admits multipliers and slacks satisfying
$A^T\bar y+\bar s=c$ and $\bar x_i\bar s_i=0$. The fit on the positive coordinates
follows from the vanishing scaled residual and the closedness of the range of the
corresponding transpose block. -/
theorem affineScaling_limit_exists_complementarySlacks
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    (P : LinearProgram m n) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hP : assumption_4_1 P)
    {x₀ xbar : n → ℝ} (hx₀ : x₀ ∈ P.primalInterior) (hbar : xbar ∈ P.primalFeasible)
    (hlim : Tendsto (fun k => WithLp.toLp 2 (affineScalingRun P α x₀ k))
      atTop (𝓝 (WithLp.toLp 2 xbar))) :
    ∃ (ybar : m → ℝ) (sbar : n → ℝ),
      P.Aᵀ *ᵥ ybar + sbar = P.c ∧ ∀ i, xbar i * sbar i = 0 := by
  classical
  let x := affineScalingRun P α x₀
  let y := fun k => InteriorPoint.affineScalingDual P.A P.c (x k)
  let p := fun k => InteriorPoint.affineScalingResidual P.A P.c (x k)
  let I := {i : n // 0 < xbar i}
  let B : Matrix I m ℝ := P.Aᵀ.submatrix Subtype.val id
  let q : I → ℝ := fun i => P.c i
  have hp := (proposition_4_21 P hα hα₁ hP hx₀).2.2
  have hcoord (i : I) : Tendsto (fun k => x k i) atTop (𝓝 (xbar i)) :=
    (PiLp.continuous_apply 2 (fun _ : n => ℝ) i).continuousAt.tendsto.comp hlim
  have hzero (i : I) : Tendsto (fun k => p k i) atTop (𝓝 0) :=
    (PiLp.continuous_apply 2 (fun _ : n => ℝ) i).continuousAt.tendsto.comp hp
  have hfit : Tendsto (fun k => B *ᵥ y k) atTop (𝓝 q) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hs : Tendsto (fun k => p k i / x k i) atTop (𝓝 0) := by
      simpa only [zero_div, Pi.div_def] using (hzero i).div (hcoord i) i.2.ne'
    have htarget : Tendsto (fun k => q i - p k i / x k i) atTop (𝓝 (q i)) := by
      simpa only [sub_zero, Pi.sub_def] using tendsto_const_nhds.sub hs
    convert htarget using 1
    ext k
    have hxk : 0 < x k i :=
      (P.mem_primalInterior.mp ((proposition_4_21 P hα hα₁ hP hx₀).1 k)).2 i
    change (P.Aᵀ *ᵥ y k) i = P.c i - p k i / x k i
    have hpi : p k i = x k i * (P.c i - (P.Aᵀ *ᵥ y k) i) := by
      simp only [p, InteriorPoint.affineScalingResidual, mulVec_diagonal, Pi.sub_apply, y]
    rw [hpi, mul_div_cancel_left₀ _ hxk.ne', sub_sub_cancel]
  have hq : q ∈ LinearMap.range B.mulVecLin :=
    (LinearMap.range B.mulVecLin).isClosed_of_finiteDimensional.mem_of_tendsto hfit
      (Eventually.of_forall fun k => ⟨y k, rfl⟩)
  obtain ⟨ybar, hy⟩ := hq
  refine ⟨ybar, P.c - P.Aᵀ *ᵥ ybar, add_sub_cancel _ _, fun i => ?_⟩
  by_cases hi : xbar i = 0
  · simp [hi]
  · have hip : 0 < xbar i := lt_of_le_of_ne (hbar.2 i) (Ne.symm hi)
    have he := congrFun hy ⟨i, hip⟩
    change (P.Aᵀ *ᵥ ybar) i = P.c i at he
    simp [Pi.sub_apply, he]

/-- **Lemma 4.23** of [ye1997interior]. Fix a feasible point $\bar x$ and a multiplier and slack
satisfying $A^T\bar y+\bar s=c$ and $\bar x_i\bar s_i=0$. The primal feasible points that are zero
at the zero coordinates of $\bar x$ form a face on which the objective is constant. For every primal
feasible $x$, the objective difference equals the pairing with $\bar s$ and the corresponding
pairing restricted to the zero coordinates of $\bar x$.

**Generalization.** The source takes $\bar x$ to be the limit of the affine scaling run and
$(\bar y,\bar s)$ an accumulation point of its dual estimates. The statement holds for any
feasible $\bar x$ and any complementary dual slack. -/
theorem lemma_4_23 (P : LinearProgram m n) {xbar : n → ℝ}
    (hbar : xbar ∈ P.primalFeasible) {ybar : m → ℝ} {sbar : n → ℝ}
    (hdual : P.Aᵀ *ᵥ ybar + sbar = P.c) (hcomp : ∀ i, xbar i * sbar i = 0) :
    let Z := Finset.univ.filter fun i => xbar i = 0
    let F := P.primalFeasible ∩ {x | ∀ i ∈ Z, x i = 0}
    ConvexAnalysis.IsFace P.primalFeasible F ∧
      (∀ x ∈ F, P.primalObjective x = P.primalObjective xbar) ∧
      ∀ x ∈ P.primalFeasible, P.c ⬝ᵥ (x - xbar) = sbar ⬝ᵥ (x - xbar) ∧
        sbar ⬝ᵥ (x - xbar) = ∑ i ∈ Z, sbar i * x i := by
  classical
  let Z := Finset.univ.filter fun i => xbar i = 0
  let F := P.primalFeasible ∩ {x | ∀ i ∈ Z, x i = 0}
  let g : (n → ℝ) →ₗ[ℝ] ℝ := -∑ i ∈ Z, LinearMap.proj i
  have hg (x : n → ℝ) : g x = -(∑ i ∈ Z, x i) := by
    simp [g]
  have hconv : Convex ℝ P.primalFeasible := by
    intro u hu v hv a b ha hb hab
    have heu := (P.mem_primalFeasible.mp hu).1
    have hev := (P.mem_primalFeasible.mp hv).1
    rw [LinearProgram.mem_primalFeasible]
    refine ⟨?_, fun i => ?_⟩
    · rw [mulVec_add, mulVec_smul, mulVec_smul, heu, hev, ← add_smul, hab, one_smul]
    · exact add_nonneg (mul_nonneg ha (hu.2 i)) (mul_nonneg hb (hv.2 i))
  have hface : ConvexAnalysis.IsFace P.primalFeasible F := by
    have hfaceEq : F = P.primalFeasible ∩ {x | g x = 0} := by
      ext x
      simp only [F, mem_inter_iff, mem_ofPred_eq, hg, neg_eq_zero]
      exact and_congr_right fun hx =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hx.2 i)).symm
    rw [hfaceEq]
    exact hconv.isFace_inter_setOf_eq fun x hx =>
      hg x ▸ neg_nonpos.mpr (Finset.sum_nonneg fun i _ => hx.2 i)
  have hobj (x : n → ℝ) (hx : x ∈ P.primalFeasible) :
      P.c ⬝ᵥ (x - xbar) = sbar ⬝ᵥ (x - xbar) := by
    have hker : P.A *ᵥ (x - xbar) = 0 := by rw [mulVec_sub, hx.1, hbar.1, sub_self]
    rw [← hdual, add_dotProduct, dotProduct_comm (P.Aᵀ *ᵥ ybar),
      dotProduct_transpose_mulVec, hker, dotProduct_zero, zero_add]
  have hslack (x : n → ℝ) : sbar ⬝ᵥ (x - xbar) = ∑ i ∈ Z, sbar i * x i := by
    rw [dotProduct, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : xbar i = 0
    · simp [hi, Pi.sub_apply]
    · have hsi : sbar i = 0 := (mul_eq_zero.mp (hcomp i)).resolve_left hi
      simp [hi, hsi]
  refine ⟨hface, ?_, fun x hx => ⟨hobj x hx, hslack x⟩⟩
  intro x hx
  have hx' : x ∈ P.primalFeasible ∧ ∀ i ∈ Z, x i = 0 := hx
  have hs : sbar ⬝ᵥ (x - xbar) = 0 := by
    rw [hslack]
    exact Finset.sum_eq_zero fun i hi => by simp [hx'.2 i hi]
  have hcost := (hobj x hx'.1).trans hs
  exact sub_eq_zero.mp (by simpa only [LinearProgram.primalObjective, dotProduct_sub] using hcost)

/-- **Definition 4.1** of [ye1997interior]. The support-restricted potential is
$|Z|\log(c^T x-\bar z)-\sum_{i\in Z}\log x_i$ on strictly feasible $x$ with $c^T x>\bar z$. -/
noncomputable def definition_4_1 (P : LinearProgram m n) (Z : Finset n) (x : n → ℝ)
    (zbar : ℝ) : ℝ :=
  (Z.card : ℝ) * Real.log (P.primalObjective x - zbar) - ∑ i ∈ Z, Real.log (x i)

omit [Fintype m] in
/-- Given the distance bound of Theorem 4.22 and a nonempty zero
support $Z$ of the limit, the ratio of objective error to the sum of the positive
iterate coordinates in $Z$ is at least $1/(\sqrt{|Z|}M)$. -/
private theorem restrictedGapRatio_lower_bound (P : LinearProgram m n) {M : ℝ} (hM : 0 < M)
    {x xbar : n → ℝ} (hx : x ∈ P.primalInterior)
    (hZ : (Finset.univ.filter fun i => xbar i = 0).Nonempty)
    (hbound : ‖WithLp.toLp 2 (x - xbar)‖ ≤ M * (P.primalObjective x - P.primalObjective xbar)) :
    let Z := Finset.univ.filter fun i => xbar i = 0
    1 / (Real.sqrt (Z.card : ℝ) * M) ≤
      (P.primalObjective x - P.primalObjective xbar) / ∑ i ∈ Z, x i := by
  let Z := Finset.univ.filter fun i => xbar i = 0
  have hpos (i : n) : 0 < x i := (P.mem_primalInterior.mp hx).2 i
  have hsum : 0 < ∑ i ∈ Z, x i := Finset.sum_pos (fun i _ => hpos i) hZ
  have hsqrt : 0 < Real.sqrt (Z.card : ℝ) := Real.sqrt_pos.mpr (by
    exact_mod_cast Finset.card_pos.mpr hZ)
  have hnorm : Real.sqrt (∑ i ∈ Z, x i ^ 2) ≤ ‖WithLp.toLp 2 (x - xbar)‖ := by
    rw [PiLp.norm_eq_of_L2]
    apply Real.sqrt_le_sqrt
    calc
      ∑ i ∈ Z, x i ^ 2 = ∑ i ∈ Z, ((x - xbar) i) ^ 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : xbar i = 0 := (Finset.mem_filter.mp hi).2
        simp [Pi.sub_apply, hi']
      _ ≤ ∑ i, ((x - xbar) i) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Z) (fun _ _ _ => sq_nonneg _)
      _ = ∑ i, ‖(WithLp.toLp 2 (x - xbar)) i‖ ^ 2 := by
        simp only [Real.norm_eq_abs, sq_abs]
  have hcs : ∑ i ∈ Z, x i ≤ Real.sqrt (Z.card : ℝ) * Real.sqrt (∑ i ∈ Z, x i ^ 2) := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Real.sum_mul_le_sqrt_mul_sqrt Z (fun _ => (1 : ℝ)) x
  change 1 / (Real.sqrt (Z.card : ℝ) * M) ≤
    (P.primalObjective x - P.primalObjective xbar) / ∑ i ∈ Z, x i
  rw [div_le_div_iff₀ (mul_pos hsqrt hM) hsum, one_mul]
  calc
    ∑ i ∈ Z, x i ≤ Real.sqrt (Z.card : ℝ) * ‖WithLp.toLp 2 (x - xbar)‖ :=
      hcs.trans (mul_le_mul_of_nonneg_left hnorm hsqrt.le)
    _ ≤ Real.sqrt (Z.card : ℝ) * (M * (P.primalObjective x - P.primalObjective xbar)) :=
      mul_le_mul_of_nonneg_left hbound hsqrt.le
    _ = (P.primalObjective x - P.primalObjective xbar) * (Real.sqrt (Z.card : ℝ) * M) := by ring

/-- **Lemma 4.24** of [ye1997interior]. Along the affine-scaling run the ratio of objective error to
the sum of the iterate coordinates on the zero support $Z$ of the limit is at least
$1/(\sqrt{|Z|}M)$, where $M$ is the data-dependent direction bound. -/
theorem lemma_4_24 [DecidableEq m] [DecidableEq n] [Nonempty n] (P : LinearProgram m n) :
    ∃ M : ℝ, 0 < M ∧ ∀ {α : ℝ}, 0 < α → α < 1 →
      assumption_4_1 P → ∀ {x₀ : n → ℝ}, x₀ ∈ P.primalInterior →
      let x := affineScalingRun P α x₀
      ∃ xbar ∈ P.primalFeasible,
        Tendsto (fun k => WithLp.toLp 2 (x k)) atTop (𝓝 (WithLp.toLp 2 xbar)) ∧
        let Z := Finset.univ.filter fun i => xbar i = 0
        Z.Nonempty ∧ ∀ k, 1 / (Real.sqrt (Z.card : ℝ) * M) ≤
          (P.primalObjective (x k) - P.primalObjective xbar) / ∑ i ∈ Z, x k i := by
  obtain ⟨M, hM, hruns⟩ := theorem_4_22 P
  refine ⟨M, hM, ?_⟩
  intro α hα hα₁ hP x₀ hx₀
  obtain ⟨_, xbar, hbar, hlim, hbound⟩ := hruns hα hα₁ hP hx₀
  obtain ⟨ybar, sbar, hdual, hcomp⟩ :=
    affineScaling_limit_exists_complementarySlacks P hα hα₁ hP hx₀ hbar hlim
  let Z := Finset.univ.filter fun i => xbar i = 0
  have hZ : Z.Nonempty := by
    by_contra hz
    have hzero : Z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hz
    obtain ⟨u, hu, v, hv, hne⟩ := hP.2
    have hcost := (lemma_4_23 P hbar hdual hcomp).2.1
    have hcost' (z : n → ℝ) (hzmem : z ∈ P.primalFeasible) :
        P.primalObjective z = P.primalObjective xbar := by
      refine hcost z ⟨hzmem, ?_⟩
      change ∀ i ∈ Z, z i = 0
      simp [hzero]
    exact hne ((hcost' u hu).trans (hcost' v hv).symm)
  have hfeas := (proposition_4_21 P hα hα₁ hP hx₀).1
  exact ⟨xbar, hbar, hlim, hZ, fun k =>
    restrictedGapRatio_lower_bound P hM (hfeas k) hZ (hbound k)⟩

end Ye
