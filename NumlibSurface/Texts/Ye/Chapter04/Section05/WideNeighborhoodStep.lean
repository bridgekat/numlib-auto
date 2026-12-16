/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section05.Neighborhood
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ye, Section 4.5.2: Wide-neighborhood steps

The two wide neighborhoods of [ye1997interior] use the full or negative-part
supremum norm. Quadratic coordinate inequalities characterize membership
along a Newton ray.

## Main definitions

* `Ye.wideNeighborhoodDomain` gives the tolerance-capped Newton domain
  used by Algorithm 4.6.

## Main results

* Lemma 4.19, `Ye.lemma_4_19`. The largest parameter is at least the smaller
  of the tolerance cap and the radius based on the quadratic product.

## Deviations from the source

* **Lemma 4.19** (reading). At $\|Pq\|_\infty=0$ the bound $\theta_2$ is read as $1$, and the
  bound is the minimum with the tolerance cap. See `Ye.lemma_4_19`.
* **Algorithm 4.6** (reading). The maximal prefix is capped where the gap reaches the
  positive tolerance. See `Ye.wideNeighborhoodDomain`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

/-- The two wide neighborhoods of Algorithm 4.6. -/
inductive WideNeighborhoodVariant
  | twoSided
  | oneSided

variable {n : Type*} [Fintype n]

/-- The full or negative-part supremum norm used by a wide neighborhood. -/
noncomputable def wideNeighborhoodMeasure (kind : WideNeighborhoodVariant) (r : n → ℝ) : ℝ :=
  match kind with
  | .twoSided => ‖r‖
  | .oneSided => ‖fun i => min (r i) 0‖

/-- Each wide-neighborhood measure is nonnegative. -/
theorem wideNeighborhoodMeasure_nonneg (kind : WideNeighborhoodVariant) (r : n → ℝ) :
    0 ≤ wideNeighborhoodMeasure kind r := by
  cases kind <;> exact norm_nonneg _

/-- The wide-neighborhood bound controls every lower coordinate, and every
upper coordinate in the two-sided variant. -/
theorem wideNeighborhoodMeasure_le_iff (kind : WideNeighborhoodVariant) {r : n → ℝ}
    {B : ℝ} (hB : 0 ≤ B) :
    wideNeighborhoodMeasure kind r ≤ B ↔
      ∀ i, -B ≤ r i ∧ (kind = .twoSided → r i ≤ B) := by
  cases kind with
  | twoSided =>
    change ‖r‖ ≤ B ↔ _
    rw [pi_norm_le_iff_of_nonneg hB]
    exact ⟨fun h i => ⟨(abs_le.mp (h i)).1, fun _ => (abs_le.mp (h i)).2⟩,
      fun h i => abs_le.mpr ⟨(h i).1, (h i).2 rfl⟩⟩
  | oneSided =>
    change ‖fun i => min (r i) 0‖ ≤ B ↔ _
    rw [pi_norm_le_iff_of_nonneg hB]
    constructor
    · intro h i
      have hi := h i
      rw [Real.norm_eq_abs, abs_of_nonpos (min_le_right _ _), neg_le] at hi
      exact ⟨hi.trans (min_le_left _ _), fun he => by cases he⟩
    · intro h i
      rw [Real.norm_eq_abs, abs_of_nonpos (min_le_right _ _), neg_le]
      exact le_min (h i).1 (neg_nonpos.mpr hB)

/-- Either wide-neighborhood measure is bounded above by the full sup norm. -/
theorem wideNeighborhoodMeasure_le_norm (kind : WideNeighborhoodVariant) (r : n → ℝ) :
    wideNeighborhoodMeasure kind r ≤ ‖r‖ := by
  refine (wideNeighborhoodMeasure_le_iff kind (norm_nonneg r)).2 fun i => ?_
  have hi : |r i| ≤ ‖r‖ := norm_le_pi_norm r i
  exact ⟨(abs_le.mp hi).1, fun _ => (abs_le.mp hi).2⟩

/-- The wide-neighborhood measures are continuous functions of the residual. -/
theorem continuous_wideNeighborhoodMeasure (kind : WideNeighborhoodVariant) :
    Continuous (wideNeighborhoodMeasure kind (n := n)) := by
  cases kind with
  | twoSided => exact continuous_norm
  | oneSided =>
    change Continuous (fun r : n → ℝ => ‖fun i => min (r i) 0‖)
    exact (continuous_pi fun i => (continuous_apply i).min continuous_const).norm

variable {m : Type*} [Fintype m]

/-- The selected wide neighborhood in Algorithm 4.6. -/
def wideNeighborhood (P : LinearProgram m n) (kind : WideNeighborhoodVariant) (η : ℝ) :
    Set (PrimalDualPotentialState P) :=
  match kind with
  | .twoSided => centralNeighborhoodInf P η
  | .oneSided => centralNeighborhoodInfLower P η

/-- A state lies in the selected wide neighborhood with radius $\eta$ if and only if the
selected supremum measure of its residual $Xs-\mu e$ is at most $\eta\mu$. -/
theorem mem_wideNeighborhood {P : LinearProgram m n} (kind : WideNeighborhoodVariant)
    (q : PrimalDualPotentialState P) (η : ℝ) :
    q ∈ wideNeighborhood P kind η ↔ wideNeighborhoodMeasure kind
      (pathFollowingResidual q.x q.ys.2) ≤ η * pathFollowingMean q.x q.ys.2 := by
  cases kind <;> rfl

/-- At radius one the one-sided wide neighborhood includes every strictly
feasible state. -/
theorem centralNeighborhoodInfLower_one_eq_univ [Nonempty n] (P : LinearProgram m n) :
    centralNeighborhoodInfLower P 1 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  let μ := pathFollowingMean q.x q.ys.2
  change wideNeighborhoodMeasure .oneSided (pathFollowingResidual q.x q.ys.2) ≤ 1 * μ
  rw [one_mul]
  refine (wideNeighborhoodMeasure_le_iff .oneSided q.pathFollowingMean_pos.le).2 fun i => ?_
  refine ⟨?_, fun he => by cases he⟩
  change -μ ≤ q.x i * q.ys.2 i - μ
  linarith only [(mul_pos (q.primalInterior.2 i) (q.dualInterior.2 i)).le]

variable [Nonempty n] [DecidableEq m] [DecidableEq n]

/-- The wide-neighborhood direction uses the complementarity target
$\gamma\mu$ from Equation (4.17). -/
noncomputable def wideNeighborhoodDirection {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (γ : ℝ) : PrimalDualAnalyticNewtonDirections m n :=
  symmetricNewtonDirection P.A q.x q.ys.2 (γ * pathFollowingMean q.x q.ys.2)

/-- The tolerance cap is the parameter for which the affine gap in
Equation (4.27) equals the positive tolerance. -/
noncomputable def wideNeighborhoodGapCap {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (γ ε : ℝ) : ℝ :=
  (1 - ε / q.gap) / (1 - γ)

/-- The largest-prefix search set for **Algorithm 4.6** of [ye1997interior]: the parameters
$\theta$ up to the tolerance cap such that the ray stays in the selected wide neighborhood on
$[0,\theta]$. At positive tolerance the coordinate products and the residual inequalities
imply strict positivity throughout any admitted prefix.

**Reading.** Step 2 of the source takes the largest $\bar\theta$ with the prefix in the
neighborhood. The neighborhood consists of strictly positive pairs, so the supremum need not
be attained when the ray reaches zero gap; the search is capped where the gap reaches the
positive tolerance. -/
noncomputable def wideNeighborhoodDomain {P : LinearProgram m n} (q : PrimalDualPotentialState P)
    (kind : WideNeighborhoodVariant) (η γ ε : ℝ) : Set ℝ :=
  let d := wideNeighborhoodDirection q γ
  {θ | θ ∈ Icc 0 (wideNeighborhoodGapCap q γ ε) ∧ ∀ t ∈ Icc 0 θ,
    let u := pathFollowingRay q d t
    wideNeighborhoodMeasure kind (pathFollowingResidual u.1 u.2.2) ≤
      η * pathFollowingMean u.1 u.2.2}

/-- The tolerance-capped domain of Algorithm 4.6 has a largest parameter
whenever the current gap is above tolerance. -/
theorem wideNeighborhoodDomain_exists_isGreatest {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (kind : WideNeighborhoodVariant) {η γ ε : ℝ}
    (hq : q ∈ wideNeighborhood P kind η) (hγ₁ : γ < 1) (hεg : ε < q.gap) :
    ∃ θ, IsGreatest (wideNeighborhoodDomain q kind η γ ε) θ := by
  let d := wideNeighborhoodDirection q γ
  let u := pathFollowingRay q d
  let cap := wideNeighborhoodGapCap q γ ε
  let D := wideNeighborhoodDomain q kind η γ ε
  let f : ℝ → ℝ := fun t =>
    wideNeighborhoodMeasure kind (pathFollowingResidual (u t).1 (u t).2.2) -
      η * pathFollowingMean (u t).1 (u t).2.2
  have hcap : 0 ≤ cap := (div_pos (sub_pos.mpr ((div_lt_one q.gap_pos).2 hεg))
    (sub_pos.mpr hγ₁)).le
  have hD0 : 0 ∈ D := by
    refine ⟨⟨le_rfl, hcap⟩, fun t ht => ?_⟩
    have hzero : t = 0 := le_antisymm ht.2 ht.1
    rw [hzero]
    simpa only [pathFollowingRay, zero_smul, add_zero] using (mem_wideNeighborhood kind q η).mp hq
  have hxc (i : n) : Continuous (fun t => (u t).1 i) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hsc (i : n) : Continuous (fun t => (u t).2.2 i) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hμc : Continuous (fun t => pathFollowingMean (u t).1 (u t).2.2) := by
    change Continuous (fun t => (∑ i, (u t).1 i * (u t).2.2 i) / (Fintype.card n : ℝ))
    exact (continuous_finsetSum _ (fun i _ => (hxc i).mul (hsc i))).div_const _
  have hrc : Continuous (fun t => pathFollowingResidual (u t).1 (u t).2.2) :=
    continuous_pi (fun i => ((hxc i).mul (hsc i)).sub hμc)
  have hfc : Continuous f :=
    ((continuous_wideNeighborhoodMeasure kind).comp hrc).sub (continuous_const.mul hμc)
  have hDeq : D = Icc 0 cap ∩ ⋂ a : Icc (0 : ℝ) 1, {t : ℝ | f (a.val * t) ≤ 0} := by
    ext t
    change (t ∈ Icc 0 cap ∧ ∀ y ∈ Icc 0 t, wideNeighborhoodMeasure kind
      (pathFollowingResidual (u y).1 (u y).2.2) ≤ η * pathFollowingMean (u y).1 (u y).2.2) ↔ _
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine and_congr_right fun ht => ⟨?_, ?_⟩
    · intro h a
      have ha : a.val * t ∈ Icc 0 t :=
        ⟨mul_nonneg a.property.1 ht.1,
          (mul_le_mul_of_nonneg_right a.property.2 ht.1).trans_eq (one_mul _)⟩
      exact sub_nonpos.mpr (h _ ha)
    · intro h y hy
      by_cases ht0 : t = 0
      · have hy0 : y = 0 := le_antisymm (ht0 ▸ hy.2) hy.1
        have he : (0 : ℝ) * t = y := by rw [zero_mul, hy0]
        exact sub_nonpos.mp (he ▸ h ⟨0, le_rfl, zero_le_one⟩)
      · have htpos := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        let a : Icc (0 : ℝ) 1 := ⟨y / t, div_nonneg hy.1 ht.1, (div_le_one htpos).2 hy.2⟩
        have he : a.val * t = y := div_mul_cancel₀ _ ht0
        exact sub_nonpos.mp (he ▸ h a)
  have hDc : IsClosed D := by
    rw [hDeq]
    exact isClosed_Icc.inter (isClosed_iInter fun a =>
      isClosed_le (hfc.comp (continuous_const.mul continuous_id)) continuous_const)
  have hDcompact : IsCompact D := isCompact_Icc.of_isClosed_subset hDc (fun _ ht => ht.1)
  obtain ⟨θ, hθ, hmax⟩ := hDcompact.exists_isMaxOn ⟨0, hD0⟩ continuousOn_id
  exact ⟨θ, hθ, fun _ ht => isMaxOn_iff.mp hmax _ ht⟩

/-- The bound $\theta_2=\min\{1,\eta\gamma\mu/\|Pq\|\}$ of **Lemma 4.19** of [ye1997interior],
with target $\eta\gamma\mu$ and measure $R=\|Pq\|$. At $R=0$ the bound is $1$. -/
noncomputable def wideNeighborhoodStepBound (target R : ℝ) : ℝ :=
  if R = 0 then 1 else min 1 (target / R)

/-- A step below the bound in Lemma 4.19 controls the quadratic term. -/
theorem wideNeighborhoodStepBound_spec {target R : ℝ}
    (htarget : 0 < target) (hR : 0 ≤ R) :
    let b := wideNeighborhoodStepBound target R
    0 < b ∧ b ≤ 1 ∧ ∀ θ ∈ Icc 0 b, θ * R ≤ target := by
  by_cases hR₀ : R = 0
  · simp [wideNeighborhoodStepBound, hR₀, htarget.le]
  have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR₀)
  simp only [wideNeighborhoodStepBound, ite_eq_right hR₀]
  refine ⟨lt_min zero_lt_one (div_pos htarget hRpos), min_le_left _ _, fun θ hθ => ?_⟩
  exact (le_div_iff₀ hRpos).mp (hθ.2.trans (min_le_right _ _))

omit [DecidableEq m] [DecidableEq n] in
/-- Before the bound in Lemma 4.19, the residual remains in the selected
wide neighborhood relative to the changing mean. -/
theorem wideNeighborhoodRay_segment_bound {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (kind : WideNeighborhoodVariant) {η γ : ℝ}
    (hη : 0 < η) (hγ : 0 < γ) (hq : q ∈ wideNeighborhood P kind η)
    {d : PrimalDualAnalyticNewtonDirections m n}
    (hd : IsSymmetricNewtonDirection P.A q.x q.ys.2 (γ * pathFollowingMean q.x q.ys.2) d)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (wideNeighborhoodStepBound
      (η * γ * pathFollowingMean q.x q.ys.2)
      (wideNeighborhoodMeasure kind (fun i => d.primal i * d.slack i)))) :
    let u := pathFollowingRay q d θ
    wideNeighborhoodMeasure kind (pathFollowingResidual u.1 u.2.2) ≤
      η * pathFollowingMean u.1 u.2.2 := by
  let μ := pathFollowingMean q.x q.ys.2
  let W : n → ℝ := fun i => d.primal i * d.slack i
  let R := wideNeighborhoodMeasure kind W
  have hμ : 0 < μ := q.pathFollowingMean_pos
  have htarget : 0 < η * γ * μ := by positivity
  have hR : 0 ≤ R := wideNeighborhoodMeasure_nonneg kind W
  have hb := wideNeighborhoodStepBound_spec htarget hR
  have hθ₁ : θ ≤ 1 := hθ.2.trans hb.2.1
  have hterm : θ ^ 2 * R ≤ θ * (η * γ * μ) := by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb.2.2 θ hθ) hθ.1
  have hinitial := (wideNeighborhoodMeasure_le_iff kind (mul_nonneg hη.le hμ.le)).mp
    ((mem_wideNeighborhood kind q η).mp hq)
  have hproduct := (wideNeighborhoodMeasure_le_iff kind hR).mp le_rfl
  have hμθ : 0 ≤ (1 - θ) * μ + θ * (γ * μ) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hθ₁) hμ.le)
      (mul_nonneg hθ.1 (mul_nonneg hγ.le hμ.le))
  change wideNeighborhoodMeasure kind
    (pathFollowingResidual (q.x + θ • d.primal) (q.ys.2 + θ • d.slack)) ≤
    η * pathFollowingMean (q.x + θ • d.primal) (q.ys.2 + θ • d.slack)
  rw [(complementarity_step hd θ).1, (complementarity_step hd θ).2]
  refine (wideNeighborhoodMeasure_le_iff kind (mul_nonneg hη.le hμθ)).mpr fun i => ⟨?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h₁ := mul_le_mul_of_nonneg_left (hinitial i).1 (sub_nonneg.mpr hθ₁)
    have h₂ := mul_le_mul_of_nonneg_left (hproduct i).1 (sq_nonneg θ)
    linarith only [h₁, h₂, hterm]
  · intro hk
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h₁ := mul_le_mul_of_nonneg_left ((hinitial i).2 hk) (sub_nonneg.mpr hθ₁)
    have h₂ := mul_le_mul_of_nonneg_left ((hproduct i).2 hk) (sq_nonneg θ)
    linarith only [h₁, h₂, hterm]

/-- **Lemma 4.19** of [ye1997interior], with the positive gap tolerance cap.
The maximal admissible step is at least the minimum of the cap and the
full-norm or negative-part bound $\theta_2$ or $\theta_2^-$, as appropriate.

**Reading.** The source divides by $\|Pq\|_\infty$ or $\|Pq\|_\infty^-$, which may vanish; the
bound is then read as $1$. The minimum with the cap comes from the capped search of
`Ye.wideNeighborhoodDomain`. -/
theorem lemma_4_19 {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A)
    (q : PrimalDualPotentialState P) (kind : WideNeighborhoodVariant)
    {η γ ε θ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hγ₁ : γ < 1) (hεg : ε < q.gap)
    (hq : q ∈ wideNeighborhood P kind η)
    (hθ : IsGreatest (wideNeighborhoodDomain q kind η γ ε) θ) :
    let d := wideNeighborhoodDirection q γ
    min (wideNeighborhoodGapCap q γ ε)
      (wideNeighborhoodStepBound (η * γ * pathFollowingMean q.x q.ys.2)
        (wideNeighborhoodMeasure kind (fun i => d.primal i * d.slack i))) ≤ θ := by
  let d := wideNeighborhoodDirection q γ
  let μ := pathFollowingMean q.x q.ys.2
  let W : n → ℝ := fun i => d.primal i * d.slack i
  let R := wideNeighborhoodMeasure kind W
  let b := wideNeighborhoodStepBound (η * γ * μ) R
  let cap := wideNeighborhoodGapCap q γ ε
  let t₀ := min cap b
  have hcap : 0 ≤ cap := (div_pos (sub_pos.mpr ((div_lt_one q.gap_pos).2 hεg))
    (sub_pos.mpr hγ₁)).le
  have hμ : 0 < μ := q.pathFollowingMean_pos
  have hb : 0 < b := (wideNeighborhoodStepBound_spec (by positivity : 0 < η * γ * μ)
    (wideNeighborhoodMeasure_nonneg kind W)).1
  have hd : IsSymmetricNewtonDirection P.A q.x q.ys.2 (γ * μ) d :=
    symmetricNewtonDirection_spec P.A hA q.primalInterior.2 q.dualInterior.2 _
  apply hθ.2
  change t₀ ∈ wideNeighborhoodDomain q kind η γ ε
  refine ⟨⟨le_min hcap hb.le, min_le_left _ _⟩, fun t ht => ?_⟩
  exact wideNeighborhoodRay_segment_bound q kind hη hγ hq hd
    ⟨ht.1, ht.2.trans (min_le_right _ _)⟩

/-- A continuous factor of positive products along an interval stays
positive from a positive initial value. -/
private theorem continuous_pos_on_segment_of_pos_products {f g : ℝ → ℝ} {θ : ℝ}
    (hf : Continuous f) (hstart : 0 < f 0) (hθ : 0 ≤ θ)
    (h : ∀ t ∈ Icc 0 θ, 0 < f t * g t) : 0 < f θ := by
  by_contra! hn
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' hθ hf.continuousOn ⟨hn, hstart.le⟩
  have hp := h t ht
  rw [hzero, zero_mul] at hp
  exact (lt_irrefl 0) hp

/-- The wide-neighborhood ray at an admissible parameter is strictly
feasible, remains in the selected neighborhood, and satisfies Equation
(4.27) for the gap. -/
theorem wideNeighborhoodDomain_spec {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A)
    (q : PrimalDualPotentialState P) (kind : WideNeighborhoodVariant) {η γ ε θ : ℝ}
    (hη : 0 < η) (hη₁ : η < 1) (hγ₁ : γ < 1) (hε : 0 < ε)
    (hθ : θ ∈ wideNeighborhoodDomain q kind η γ ε) :
    let d := wideNeighborhoodDirection q γ
    let u := pathFollowingRay q d θ
    u.1 ∈ P.primalInterior ∧ u.2 ∈ P.dualInterior ∧
      u.1 ⬝ᵥ u.2.2 = (1 - θ * (1 - γ)) * q.gap ∧
      wideNeighborhoodMeasure kind (pathFollowingResidual u.1 u.2.2) ≤
        η * pathFollowingMean u.1 u.2.2 := by
  let μ := pathFollowingMean q.x q.ys.2
  let d := wideNeighborhoodDirection q γ
  let u := pathFollowingRay q d
  let cap := wideNeighborhoodGapCap q γ ε
  have hd : IsSymmetricNewtonDirection P.A q.x q.ys.2 (γ * μ) d :=
    symmetricNewtonDirection_spec P.A hA q.primalInterior.2 q.dualInterior.2 _
  have hcap : cap * (1 - γ) = 1 - ε / q.gap :=
    div_mul_cancel₀ _ (sub_pos.mpr hγ₁).ne'
  have hμpos : 0 < μ := q.pathFollowingMean_pos
  have hμt (t : ℝ) : pathFollowingMean (u t).1 (u t).2.2 = (1 - t * (1 - γ)) * μ := by
    change pathFollowingMean (q.x + t • d.primal) (q.ys.2 + t • d.slack) = _
    rw [(complementarity_step hd t).1]
    ring
  have hμtpos (t : ℝ) (ht : t ∈ Icc 0 θ) : 0 < pathFollowingMean (u t).1 (u t).2.2 := by
    rw [hμt]
    have hle := mul_le_mul_of_nonneg_right (ht.2.trans hθ.1.2) (sub_nonneg.mpr hγ₁.le)
    change t * (1 - γ) ≤ cap * (1 - γ) at hle
    rw [hcap] at hle
    exact mul_pos (by linarith only [hle, div_pos hε q.gap_pos]) hμpos
  have hprod (t : ℝ) (ht : t ∈ Icc 0 θ) (i : n) : 0 < (u t).1 i * (u t).2.2 i := by
    let μt := pathFollowingMean (u t).1 (u t).2.2
    have hh := ((wideNeighborhoodMeasure_le_iff kind
      (mul_nonneg hη.le (hμtpos t ht).le)).mp (hθ.2 t ht) i).1
    change -(η * μt) ≤ (u t).1 i * (u t).2.2 i - μt at hh
    have hpos : 0 < (1 - η) * μt := mul_pos (sub_pos.mpr hη₁) (hμtpos t ht)
    linarith only [hh, hpos]
  have hx (i : n) : 0 < (u θ).1 i := by
    apply continuous_pos_on_segment_of_pos_products
      (f := fun t => (u t).1 i) (g := fun t => (u t).2.2 i)
      (continuous_const.add (continuous_id.mul continuous_const)) _ hθ.1.1
      (fun t ht => hprod t ht i)
    simpa only [u, pathFollowingRay, zero_smul, add_zero] using q.primalInterior.2 i
  have hs (i : n) : 0 < (u θ).2.2 i := by
    apply continuous_pos_on_segment_of_pos_products
      (f := fun t => (u t).2.2 i) (g := fun t => (u t).1 i)
      (continuous_const.add (continuous_id.mul continuous_const)) _ hθ.1.1
      (fun t ht => by rw [mul_comm]; exact hprod t ht i)
    simpa only [u, pathFollowingRay, zero_smul, add_zero] using q.dualInterior.2 i
  have haff := pathFollowingRay_affine q hd θ
  have hgap : (u θ).1 ⬝ᵥ (u θ).2.2 = (1 - θ * (1 - γ)) * q.gap := by
    have h := hμt θ
    have hN : (Fintype.card n : ℝ) ≠ 0 := by positivity
    change ((u θ).1 ⬝ᵥ (u θ).2.2) / (Fintype.card n : ℝ) =
      (1 - θ * (1 - γ)) * ((q.x ⬝ᵥ q.ys.2) / (Fintype.card n : ℝ)) at h
    rw [← mul_div_assoc] at h
    rw [q.gap_eq_dotProduct]
    exact (div_left_inj₀ hN).mp h
  exact ⟨P.mem_primalInterior.mpr ⟨haff.1, hx⟩, P.mem_dualInterior.mpr ⟨haff.2, hs⟩,
    hgap, hθ.2 θ ⟨hθ.1.1, le_rfl⟩⟩

omit [DecidableEq m] [DecidableEq n] in
/-- At a fixed parameter, the one-sided neighborhood tests one quadratic
inequality per coordinate and the two-sided neighborhood also tests the
opposite inequality, as in Algorithm 4.6. -/
theorem wideNeighborhoodRay_measure_le_iff_quadratic {A : Matrix m n ℝ} {x s : n → ℝ}
    {d : PrimalDualAnalyticNewtonDirections m n} (kind : WideNeighborhoodVariant) {η γ θ : ℝ}
    (hd : IsSymmetricNewtonDirection A x s (γ * pathFollowingMean x s) d)
    (hη : 0 ≤ η)
    (hθμ : 0 ≤ (1 - θ) * pathFollowingMean x s + θ * (γ * pathFollowingMean x s)) :
    let μ := pathFollowingMean x s
    let v := pathFollowingResidual x s
    let w : n → ℝ := fun i => d.primal i * d.slack i
    wideNeighborhoodMeasure kind (pathFollowingResidual (x + θ • d.primal) (s + θ • d.slack)) ≤
      η * pathFollowingMean (x + θ • d.primal) (s + θ • d.slack) ↔
      ∀ i, 0 ≤ (1 - θ) * (v i + η * μ) + θ * (η * γ * μ) + θ ^ 2 * w i ∧
        (kind = .twoSided →
          0 ≤ (1 - θ) * (η * μ - v i) + θ * (η * γ * μ) - θ ^ 2 * w i) := by
  let μ := pathFollowingMean x s
  let v := pathFollowingResidual x s
  let w : n → ℝ := fun i => d.primal i * d.slack i
  change wideNeighborhoodMeasure kind (pathFollowingResidual (x + θ • d.primal)
    (s + θ • d.slack)) ≤ η * pathFollowingMean (x + θ • d.primal) (s + θ • d.slack) ↔ _
  rw [(complementarity_step hd θ).1, (complementarity_step hd θ).2,
    wideNeighborhoodMeasure_le_iff kind (mul_nonneg hη hθμ)]
  change
    (∀ i, -(η * ((1 - θ) * μ + θ * (γ * μ))) ≤ (1 - θ) * v i + θ ^ 2 * w i ∧
      (kind = .twoSided → (1 - θ) * v i + θ ^ 2 * w i ≤ η * ((1 - θ) * μ + θ * (γ * μ)))) ↔ _
  constructor
  · intro h i
    refine ⟨by linarith only [(h i).1], fun hk => ?_⟩
    linarith only [(h i).2 hk]
  · intro h i
    refine ⟨by linarith only [(h i).1], fun hk => ?_⟩
    linarith only [(h i).2 hk]

omit [Nonempty n] [DecidableEq m] [DecidableEq n] in
/-- The full supremum-norm estimate of Lemma 4.14 applied to the quadratic
product along a symmetric Newton ray. -/
theorem IsSymmetricNewtonDirection.product_sup_norm_le {A : Matrix m n ℝ} {x s : n → ℝ}
    {d : PrimalDualAnalyticNewtonDirections m n} {γ : ℝ}
    (hd : IsSymmetricNewtonDirection A x s (γ * pathFollowingMean x s) d)
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) :
    ‖fun i => d.primal i * d.slack i‖ ≤
      ‖WithLp.toLp 2 (scaledDirectionResidual γ (pathFollowingMean x s) x s)‖ ^ 2 / 4 := by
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
  obtain ⟨_, _, _, _, _, h⟩ := lemma_4_14 p q r hsum horth
  simpa only [hprod, r] using h

end Ye
