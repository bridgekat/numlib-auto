/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section04
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Ye, Section 8.4.2: The homogeneous complementarity field

The homogeneous extension of a field $f$ adds a scalar coordinate and has
zero pairing with its argument [ye1997interior]. Its Jacobian quadratic
form is the quadratic form of the original Jacobian applied to the
direction obtained by differentiating the normalized primal coordinates.

The positive-last-coordinate equivalence in Theorem 8.25(v) is expressed
through existence of such a homogeneous solution. Comparing it with a
maximal complementary solution requires the support result for the
homogeneous central path.

## Deviations from the source

* **Equation (8.24)** (typo). The lower-left block contains $\nabla f(x/\tau)^T$; differentiating
  $-x^Tf(x/\tau)$ gives $\nabla f(x/\tau)$, as (8.25) uses. See `Ye.homogeneousMcpDerivative`.
* **Section 8.4, asymptotic feasibility** (reading). A limit point of a bounded sequence is
  encoded as the limit of a convergent sequence. See `Ye.IsAsymptoticallyFeasiblePoint`.
-/

open Set Filter Complementarity Complementarity.InteriorPoint
open scoped Topology RealInnerProductSpace

namespace Ye

variable {n : Type*} [Fintype n]

local notation "V" => EuclideanSpace ℝ n
local notation "W" => EuclideanSpace ℝ (n ⊕ Unit)

/-- Separate the original coordinates of a homogeneous MCP vector from its
last coordinate. -/
noncomputable def homogeneousMcpBlocks : W ≃L[ℝ] V × ℝ :=
  EuclideanSpace.sumEquivProd.trans
    ((ContinuousLinearEquiv.refl ℝ V).prodCongr
      (PiLp.equivOfUnique 2 ℝ (fun _ : Unit => ℝ)))

/-- The first block of $p$ consists of its original coordinates. -/
@[simp]
theorem homogeneousMcpBlocks_fst_apply (p : W) (i : n) :
    (homogeneousMcpBlocks p).1 i = p (Sum.inl i) := rfl

/-- The second block of $p$ is its last coordinate. -/
@[simp]
theorem homogeneousMcpBlocks_snd (p : W) :
    (homogeneousMcpBlocks p).2 = p (Sum.inr ()) := rfl

/-- The original coordinates of the vector assembled from $(x,t)$ are those of $x$. -/
@[simp]
theorem homogeneousMcpBlocks_symm_apply_inl (x : V) (t : ℝ) (i : n) :
    homogeneousMcpBlocks.symm (x, t) (Sum.inl i) = x i := rfl

/-- The last coordinate of the vector assembled from $(x,t)$ is $t$. -/
@[simp]
theorem homogeneousMcpBlocks_symm_apply_inr (x : V) (t : ℝ) :
    homogeneousMcpBlocks.symm (x, t) (Sum.inr ()) = t := rfl

/-- The augmented Euclidean pairing is the pairing of the original
coordinates plus the product of the last coordinates. -/
theorem inner_homogeneousMcpBlocks (p q : W) :
    ⟪p, q⟫ = ⟪(homogeneousMcpBlocks p).1, (homogeneousMcpBlocks q).1⟫ +
      (homogeneousMcpBlocks p).2 * (homogeneousMcpBlocks q).2 := by
  simp [inner_eq_sum_coordProduct, Fintype.sum_sum_type]

/-- A homogeneous vector is strictly positive precisely when its two
coordinate blocks are strictly positive. -/
theorem mem_positiveOrthant_homogeneousMcpBlocks {p : W} :
    p ∈ interior (nonnegOrthant (n ⊕ Unit)) ↔
      (homogeneousMcpBlocks p).1 ∈ interior (nonnegOrthant n) ∧
      0 < (homogeneousMcpBlocks p).2 := by
  simp only [mem_interior_nonnegOrthant_iff, homogeneousMcpBlocks_fst_apply,
    homogeneousMcpBlocks_snd]
  constructor
  · intro h
    exact ⟨fun i => h (Sum.inl i), h (Sum.inr ())⟩
  · rintro ⟨hx, ht⟩ (i | ⟨⟩)
    · exact hx i
    · exact ht

/-- The original coordinate block as a continuous linear map. -/
noncomputable def homogeneousMcpFirstBlock : W →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ V ℝ).comp homogeneousMcpBlocks.toContinuousLinearMap

/-- The last coordinate as a continuous linear map. -/
noncomputable def homogeneousMcpLastCoordinate : W →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ V ℝ).comp homogeneousMcpBlocks.toContinuousLinearMap

local notation "X" => homogeneousMcpFirstBlock
local notation "T" => homogeneousMcpLastCoordinate

/-- The normalized primal coordinates $x/\tau$ of $(x,\tau)$. -/
noncomputable def homogeneousMcpNormalize (p : W) : V :=
  (T p)⁻¹ • X p

local notation "Y" => homogeneousMcpNormalize

/-- **Equation (8.23)** of [ye1997interior]. The homogeneous field is
$\psi(x,\tau)=(\tau f(x/\tau),-x^Tf(x/\tau))$ for $\tau>0$. -/
noncomputable def homogeneousMcpField (f : V → V) (p : W) : W :=
  homogeneousMcpBlocks.symm (T p • f (Y p), -⟪X p, f (Y p)⟫)

/-- Coordinate form of the homogeneous field. -/
theorem homogeneousMcpBlocks_field (f : V → V) (p : W) :
    homogeneousMcpBlocks (homogeneousMcpField f p) =
      ((homogeneousMcpBlocks p).2 • f (homogeneousMcpNormalize p),
        -⟪(homogeneousMcpBlocks p).1, f (homogeneousMcpNormalize p)⟫) :=
  homogeneousMcpBlocks.apply_symm_apply _

private theorem smul_normalize {p : W} (hp : T p ≠ 0) : T p • Y p = X p := by
  simp [homogeneousMcpNormalize, smul_smul, hp]

/-- The adjusted direction $d_x-d_\tau(x/\tau)$ in the Jacobian formula. -/
noncomputable def homogeneousMcpDirection (p : W) : W →L[ℝ] V :=
  X - homogeneousMcpLastCoordinate.smulRight (Y p)

local notation "C" => homogeneousMcpDirection

private theorem hasFDerivAt_homogeneousMcpNormalize {p : W} (hp : T p ≠ 0) :
    HasFDerivAt Y ((T p)⁻¹ • C p) p := by
  have hinv := (hasFDerivAt_inv hp).comp p homogeneousMcpLastCoordinate.hasFDerivAt
  have hraw := hinv.smul homogeneousMcpFirstBlock.hasFDerivAt
  change HasFDerivAt Y _ p at hraw
  convert hraw using 1
  ext d : 1
  simp only [homogeneousMcpDirection, smul_apply, sub_apply,
    ContinuousLinearMap.smulRight_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, homogeneousMcpNormalize,
    Function.comp_apply, smul_sub, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

/-- **Equation (8.24)** of [ye1997interior]. The derivative of the homogeneous
field has block directions
$(\tau' f(y)+A(d_x-\tau' y),-d_x^Tf(y)-y^TA(d_x-\tau' y))$,
where $y=x/\tau$ and $A$ is the derivative of $f$ at $y$.

**Typo.** In the lower-left block of (8.24) the source prints
$-f(x/\tau)^T-(x/\tau)^T\nabla f(x/\tau)^T$. With the derivative acting on column directions,
as in the upper-left block, differentiating $-x^Tf(x/\tau)$ gives
$-f(x/\tau)^T-(x/\tau)^T\nabla f(x/\tau)$, which is also the form used in (8.25). -/
noncomputable def homogeneousMcpDerivative (f : V → V) (p : W)
    (A : V →L[ℝ] V) : W →L[ℝ] W :=
  homogeneousMcpBlocks.symm.toContinuousLinearMap.comp
    ((homogeneousMcpLastCoordinate.smulRight (f (Y p)) + A.comp (C p)).prod
      (-(innerSL ℝ (f (Y p))).comp X - (innerSL ℝ (Y p)).comp (A.comp (C p))))

/-- Applying the augmented Jacobian gives the two block directions of Equation (8.24). -/
theorem homogeneousMcpDerivative_blocks (f : V → V) (p d : W) (A : V →L[ℝ] V) :
    homogeneousMcpBlocks (homogeneousMcpDerivative f p A d) =
      (T d • f (Y p) + A (C p d), -⟪X d, f (Y p)⟫ - ⟪Y p, A (C p d)⟫) := by
  simp [homogeneousMcpDerivative, real_inner_comm (X d) (f (Y p))]

/-- The block formula in Equation (8.24) is the Fréchet derivative of (8.23)
at every point with nonzero last coordinate. -/
theorem hasFDerivAt_homogeneousMcpField {f : V → V} {p : W}
    (hp : (homogeneousMcpBlocks p).2 ≠ 0) {A : V →L[ℝ] V}
    (hf : HasFDerivAt f A (Y p)) :
    HasFDerivAt (homogeneousMcpField f) (homogeneousMcpDerivative f p A) p := by
  change T p ≠ 0 at hp
  have hfn := hf.comp p (hasFDerivAt_homogeneousMcpNormalize hp)
  have huv := homogeneousMcpLastCoordinate.hasFDerivAt.smul hfn
  have hsc := (homogeneousMcpFirstBlock.hasFDerivAt.inner ℝ hfn).neg
  have hder := homogeneousMcpBlocks.symm.toContinuousLinearMap.hasFDerivAt.comp p
    (huv.prodMk hsc)
  change HasFDerivAt (homogeneousMcpField f) _ p at hder
  convert hder using 1
  ext d : 1
  apply homogeneousMcpBlocks.injective
  rw [homogeneousMcpDerivative_blocks]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.prod_apply,
    add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hp, one_smul,
    neg_apply, fderivInnerCLM_apply, real_inner_smul_right]
  rw [add_comm (A (C p d))]
  simp only [sub_eq_add_neg, neg_add_rev, Function.comp_apply,
    homogeneousMcpNormalize, real_inner_smul_left]

/-- **Equation (8.25)** of [ye1997interior]. The derivative quadratic form
depends only on the direction $d_x-d_\tau(x/\tau)$. -/
theorem homogeneousMcpDerivative_quadratic (f : V → V) (p d : W) (A : V →L[ℝ] V) :
    ⟪d, homogeneousMcpDerivative f p A d⟫ = ⟪C p d, A (C p d)⟫ := by
  rw [inner_homogeneousMcpBlocks, homogeneousMcpDerivative_blocks]
  change ⟪X d, T d • f (Y p) + A (C p d)⟫ +
      T d * (-⟪X d, f (Y p)⟫ - ⟪Y p, A (C p d)⟫) = _
  simp only [homogeneousMcpDirection, sub_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_right, real_inner_smul_right,
    inner_sub_left, real_inner_smul_left]
  ring

/-- **Lemma 8.24** of [ye1997interior]. If the derivative of $f$ at
$x/\tau$ has nonnegative quadratic form, the derivative of $\psi$
at $(x,\tau)$ also has nonnegative quadratic form. -/
theorem lemma_8_24 {f : V → V} {p : W}
    (hp : 0 < (homogeneousMcpBlocks p).2) {A : V →L[ℝ] V}
    (hf : HasFDerivAt f A (Y p)) (hA : ∀ v, 0 ≤ ⟪v, A v⟫) :
    HasFDerivAt (homogeneousMcpField f) (homogeneousMcpDerivative f p A) p ∧
      ∀ d, 0 ≤ ⟪d, homogeneousMcpDerivative f p A d⟫ := by
  refine ⟨hasFDerivAt_homogeneousMcpField hp.ne' hf, fun d => ?_⟩
  rw [homogeneousMcpDerivative_quadratic]
  exact hA _


/-- **Section 8.4** of [ye1997interior]. An asymptotically feasible point
is a limit of strictly positive pairs whose residual tends to zero.

**Reading.** The source defines an asymptotically feasible point as a limit point of a bounded
positive sequence whose residual tends to zero. Each such limit point is the limit of a
convergent subsequence, so the definition uses convergent sequences. -/
def IsAsymptoticallyFeasiblePoint (f : V → V) (p : V × V) : Prop :=
  ∃ u : ℕ → V × V, (∀ k, u k ∈ positivePairs n) ∧
    Tendsto u atTop (𝓝 p) ∧ Tendsto (fun k => (u k).2 - f (u k).1) atTop (𝓝 0)

/-- **Section 8.4** of [ye1997interior]. A problem is asymptotically solvable if
an asymptotically feasible pair has zero complementarity gap. -/
def IsAsymptoticallySolvable (f : V → V) : Prop :=
  ∃ p : V × V, IsAsymptoticallyFeasiblePoint f p ∧ ⟪p.1, p.2⟫ = 0

/-- **Section 8.4** of [ye1997interior]. A problem is strongly infeasible if no
sequence of strictly positive pairs has residual tending to zero. -/
def IsStronglyInfeasible (f : V → V) : Prop :=
  ¬ ∃ u : ℕ → V × V, (∀ k, u k ∈ positivePairs n) ∧
    Tendsto (fun k => (u k).2 - f (u k).1) atTop (𝓝 0)

/-- An asymptotically feasible pair has nonnegative coordinates. -/
theorem IsAsymptoticallyFeasiblePoint.nonneg {f : V → V} {p : V × V}
    (hp : IsAsymptoticallyFeasiblePoint f p) : p ∈ nonnegPairs n := by
  obtain ⟨u, hu, hlim, _⟩ := hp
  exact (isClosed_nonnegOrthant.prod isClosed_nonnegOrthant).mem_of_tendsto hlim
    (Eventually.of_forall fun k => ⟨interior_subset (hu k).1, interior_subset (hu k).2⟩)

/-- Strong infeasibility holds exactly when the closure of the positive
residual range omits zero. -/
theorem isStronglyInfeasible_iff_zero_notMem_closure {f : V → V} :
    IsStronglyInfeasible f ↔ (0 : V) ∉ closure (positiveResidualRange f) := by
  rw [positiveResidualRange_eq_image, mem_closure_iff_seq_limit]
  apply not_congr
  constructor
  · rintro ⟨u, hu, ht⟩
    exact ⟨_, fun k => ⟨u k, hu k, rfl⟩, ht⟩
  · rintro ⟨r, hr, ht⟩
    choose u hu he using hr
    exact ⟨u, hu, ht.congr fun k => (he k).symm⟩

/-- **Theorem 8.25(i)** of [ye1997interior]. The homogeneous field has degree
one under positive scaling. -/
theorem theorem_8_25_i_homogeneous (f : V → V) (p : W) {a : ℝ}
    (ha : 0 < a) : homogeneousMcpField f (a • p) = a • homogeneousMcpField f p := by
  have hn : Y (a • p) = Y p := by
    simp [homogeneousMcpNormalize, smul_eq_mul, mul_inv_rev, smul_smul, ha.ne']
  apply homogeneousMcpBlocks.injective
  simp only [map_smul, homogeneousMcpBlocks_field, hn]
  change (T (a • p) • f (Y p), -⟪X (a • p), f (Y p)⟫) =
    (a • (T p • f (Y p)), a • (-⟪X p, f (Y p)⟫))
  simp [smul_eq_mul, mul_smul, mul_neg, real_inner_smul_left]

/-- **Theorem 8.25(i)** of [ye1997interior]. The Euclidean pairing of a
homogeneous vector and its field value is zero. -/
theorem theorem_8_25_i_inner (f : V → V) (p : W) :
    ⟪p, homogeneousMcpField f p⟫ = 0 := by
  rw [inner_homogeneousMcpBlocks, homogeneousMcpBlocks_field]
  change ⟪X p, T p • f (Y p)⟫ + T p * (-⟪X p, f (Y p)⟫) = 0
  rw [real_inner_smul_right, mul_neg, add_neg_cancel]

/-- **Theorem 8.25(i)** of [ye1997interior]. The derivative of the zero
pairing identity gives $p^T\nabla\psi(p)=-\psi(p)^T$. -/
theorem theorem_8_25_i_inner_derivative (f : V → V) {p : W}
    (hp : (homogeneousMcpBlocks p).2 ≠ 0) (d : W) (A : V →L[ℝ] V) :
    ⟪p, homogeneousMcpDerivative f p A d⟫ = -⟪homogeneousMcpField f p, d⟫ := by
  change T p ≠ 0 at hp
  rw [inner_homogeneousMcpBlocks p, inner_homogeneousMcpBlocks (homogeneousMcpField f p),
    homogeneousMcpDerivative_blocks, homogeneousMcpBlocks_field]
  change ⟪X p, T d • f (Y p) + A (C p d)⟫ +
      T p * (-⟪X d, f (Y p)⟫ - ⟪Y p, A (C p d)⟫) =
    -(⟪T p • f (Y p), X d⟫ + (-⟪X p, f (Y p)⟫) * T d)
  simp only [inner_add_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_comm (f (Y p)) (X d)]
  rw [show ⟪X p, A (C p d)⟫ = T p * ⟪Y p, A (C p d)⟫ by
    rw [← real_inner_smul_left, smul_normalize hp]]
  ring

/-- Normalization preserves strict positivity of the original coordinates. -/
theorem normalize_mem_positiveOrthant {p : W}
    (hp : p ∈ interior (nonnegOrthant (n ⊕ Unit))) :
    Y p ∈ interior (nonnegOrthant n) := by
  obtain ⟨hx, ht⟩ := mem_positiveOrthant_homogeneousMcpBlocks.mp hp
  refine mem_interior_nonnegOrthant_iff.mpr fun i => ?_
  exact mul_pos (inv_pos.mpr ht) (mem_interior_nonnegOrthant_iff.mp hx i)

/-- **Theorem 8.25(i)–(ii)** of [ye1997interior]. Continuity on the
strictly positive orthant is preserved by the homogeneous extension. -/
theorem theorem_8_25_i_continuousOn {f : V → V}
    (hf : ContinuousOn f (interior (nonnegOrthant n))) :
    ContinuousOn (homogeneousMcpField f) (interior (nonnegOrthant (n ⊕ Unit))) := by
  have hfirst := homogeneousMcpFirstBlock.continuous.continuousOn
    (s := interior (nonnegOrthant (n ⊕ Unit)))
  have hlast := homogeneousMcpLastCoordinate.continuous.continuousOn
    (s := interior (nonnegOrthant (n ⊕ Unit)))
  have hn : ContinuousOn Y (interior (nonnegOrthant (n ⊕ Unit))) :=
    (hlast.inv₀ fun _ hp => (mem_positiveOrthant_homogeneousMcpBlocks.mp hp).2.ne').smul hfirst
  have hm := hf.comp hn fun _ => normalize_mem_positiveOrthant
  exact homogeneousMcpBlocks.symm.continuous.comp_continuousOn
    ((hlast.smul hm).prodMk (hfirst.inner hm).neg)

/-- Differences of homogeneous field values satisfy the perspective
monotonicity identity. -/
theorem inner_sub_homogeneousMcpField (f : V → V) {p q : W}
    (hp : (homogeneousMcpBlocks p).2 ≠ 0) (hq : (homogeneousMcpBlocks q).2 ≠ 0) :
    ⟪p - q, homogeneousMcpField f p - homogeneousMcpField f q⟫ =
      ((homogeneousMcpBlocks p).2 * (homogeneousMcpBlocks q).2) *
        ⟪Y p - Y q, f (Y p) - f (Y q)⟫ := by
  change T p ≠ 0 at hp
  change T q ≠ 0 at hq
  simp only [inner_sub_left, inner_sub_right, theorem_8_25_i_inner, sub_zero, zero_sub]
  rw [inner_homogeneousMcpBlocks p, inner_homogeneousMcpBlocks q,
    homogeneousMcpBlocks_field, homogeneousMcpBlocks_field]
  change - (⟪X q, T p • f (Y p)⟫ + T q * (-⟪X p, f (Y p)⟫)) -
      (⟪X p, T q • f (Y q)⟫ + T p * (-⟪X q, f (Y q)⟫)) = _
  rw [← smul_normalize hp, ← smul_normalize hq]
  simp only [real_inner_smul_left, real_inner_smul_right]
  change _ = (T p * T q) * _
  ring

/-- **Theorem 8.25(ii)** of [ye1997interior]. A monotone field on the
strictly positive orthant lifts to a monotone homogeneous field. -/
theorem theorem_8_25_ii {f : V → V}
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫)
    {p q : W} (hp : p ∈ interior (nonnegOrthant (n ⊕ Unit)))
    (hq : q ∈ interior (nonnegOrthant (n ⊕ Unit))) :
    0 ≤ ⟪p - q, homogeneousMcpField f p - homogeneousMcpField f q⟫ := by
  have ht := (mem_positiveOrthant_homogeneousMcpBlocks.mp hp).2
  have hu := (mem_positiveOrthant_homogeneousMcpBlocks.mp hq).2
  rw [inner_sub_homogeneousMcpField f ht.ne' hu.ne']
  exact mul_nonneg (mul_nonneg ht.le hu.le)
    (hf _ (normalize_mem_positiveOrthant hp) _ (normalize_mem_positiveOrthant hq))

/-- **Theorem 8.25(iv)** of [ye1997interior]. The origin is asymptotically
feasible for the homogeneous problem. -/
theorem theorem_8_25_iv_feasible (f : V → V) :
    IsAsymptoticallyFeasiblePoint (homogeneousMcpField f) (0, 0) := by
  let p : W := WithLp.toLp 2 (fun _ => 1)
  let a (k : ℕ) : ℝ := 1 / (↑k + 1)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun k => (a k • p, a k • p), fun k => ?_, ?_, ?_⟩
  · have hp : a k • p ∈ interior (nonnegOrthant (n ⊕ Unit)) :=
      mem_interior_nonnegOrthant_iff.mpr fun i => by
        change 0 < a k * 1
        have : 0 < a k := by dsimp [a]; positivity
        simpa only [mul_one] using this
    exact ⟨hp, hp⟩
  · have hlim := ha.smul (tendsto_const_nhds (x := p))
    rw [zero_smul] at hlim
    exact hlim.prodMk_nhds hlim
  · have hlim := ha.smul (tendsto_const_nhds (x := p - homogeneousMcpField f p))
    rw [zero_smul] at hlim
    refine hlim.congr fun k => ?_
    rw [smul_sub, theorem_8_25_i_homogeneous f p (show 0 < a k by dsimp [a]; positivity)]

/-- **Theorem 8.25(iv)** of [ye1997interior]. Every asymptotically feasible
point of the homogeneous problem is complementary. -/
theorem theorem_8_25_iv_complementary {f : V → V} {p : W × W}
    (hp : IsAsymptoticallyFeasiblePoint (homogeneousMcpField f) p) :
    ⟪p.1, p.2⟫ = 0 := by
  obtain ⟨u, _, hu, hr⟩ := hp
  have hie := hu.fst_nhds.inner (𝕜 := ℝ) hr
  have hip := hu.fst_nhds.inner (𝕜 := ℝ) hu.snd_nhds
  rw [inner_zero_right] at hie
  apply tendsto_nhds_unique hip
  exact hie.congr fun k => by rw [inner_sub_right, theorem_8_25_i_inner, sub_zero]


/-- Normalize a homogeneous primal and slack pair by the last primal
coordinate. -/
noncomputable def homogeneousMcpDehomogenize (p : W × W) : V × V :=
  (Y p.1, (T p.1)⁻¹ • X p.2)

/-- **Theorem 8.25(v)** of [ye1997interior]. A homogeneous complementary
solution with positive last primal coordinate gives an asymptotically
feasible complementary solution of the original problem by normalization. -/
theorem theorem_8_25_v_dehomogenize {f : V → V} {p : W × W}
    (hp : IsAsymptoticallyFeasiblePoint (homogeneousMcpField f) p)
    (hτ : 0 < (homogeneousMcpBlocks p.1).2) :
    IsAsymptoticallyFeasiblePoint f (homogeneousMcpDehomogenize p) ∧
      ⟪(homogeneousMcpDehomogenize p).1, (homogeneousMcpDehomogenize p).2⟫ = 0 := by
  change 0 < T p.1 at hτ
  have hnon := hp.nonneg
  have hgap := theorem_8_25_iv_complementary hp
  obtain ⟨u, hpos, hu, hr⟩ := hp
  have ht (k : ℕ) : 0 < T (u k).1 := (mem_positiveOrthant_homogeneousMcpBlocks.mp (hpos k).1).2
  have htend :=
    (homogeneousMcpLastCoordinate.continuous.continuousAt.tendsto.comp hu.fst_nhds).inv₀ hτ.ne'
  have htx := htend.smul (homogeneousMcpFirstBlock.continuous.continuousAt.tendsto.comp hu.fst_nhds)
  have hts := htend.smul (homogeneousMcpFirstBlock.continuous.continuousAt.tendsto.comp hu.snd_nhds)
  refine ⟨⟨homogeneousMcpDehomogenize ∘ u, fun k => ?_, htx.prodMk_nhds hts, ?_⟩, ?_⟩
  · refine ⟨normalize_mem_positiveOrthant (hpos k).1,
      mem_interior_nonnegOrthant_iff.mpr fun i => ?_⟩
    exact mul_pos (inv_pos.mpr (ht k)) (mem_interior_nonnegOrthant_iff.mp
      (mem_positiveOrthant_homogeneousMcpBlocks.mp (hpos k).2).1 i)
  · have hres := htend.smul (homogeneousMcpFirstBlock.continuous.continuousAt.tendsto.comp hr)
    rw [map_zero, smul_zero] at hres
    refine hres.congr fun k => ?_
    change (T (u k).1)⁻¹ • X ((u k).2 - homogeneousMcpField f (u k).1) =
      (T (u k).1)⁻¹ • X (u k).2 - f (Y (u k).1)
    rw [map_sub, smul_sub]
    have he : X (homogeneousMcpField f (u k).1) = T (u k).1 • f (Y (u k).1) :=
      congrArg Prod.fst (homogeneousMcpBlocks_field f (u k).1)
    rw [he, smul_smul, inv_mul_cancel₀ (ht k).ne', one_smul]
  · rw [inner_homogeneousMcpBlocks] at hgap
    have hx (i : n) : 0 ≤ X p.1 i := hnon.1 (Sum.inl i)
    have hs (i : n) : 0 ≤ X p.2 i := hnon.2 (Sum.inl i)
    have hcross : 0 ≤ ⟪X p.1, X p.2⟫ := by
      rw [inner_eq_sum_coordProduct]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hs i)
    have htail : 0 ≤ T p.1 * T p.2 := mul_nonneg hτ.le (hnon.2 (Sum.inr ()))
    change ⟪X p.1, X p.2⟫ + T p.1 * T p.2 = 0 at hgap
    have hzero : ⟪X p.1, X p.2⟫ = 0 := by linarith only [hcross, htail, hgap]
    change ⟪(T p.1)⁻¹ • X p.1, (T p.1)⁻¹ • X p.2⟫ = 0
    rw [real_inner_smul_left, real_inner_smul_right, hzero, mul_zero, mul_zero]

/-- **Theorem 8.25(v)** of [ye1997interior]. A complementary solution of
the original problem lifts to a homogeneous solution with last primal
coordinate one and last slack coordinate zero. -/
theorem theorem_8_25_v_lift {f : V → V} {p : V × V}
    (hp : IsAsymptoticallyFeasiblePoint f p) (hg : ⟪p.1, p.2⟫ = 0) :
    IsAsymptoticallyFeasiblePoint (homogeneousMcpField f)
      (homogeneousMcpBlocks.symm (p.1, 1), homogeneousMcpBlocks.symm (p.2, 0)) := by
  obtain ⟨u, hpos, hu, hr⟩ := hp
  let a (k : ℕ) : ℝ := 1 / (↑k + 1)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let b (k : ℕ) : W × W :=
    (homogeneousMcpBlocks.symm ((u k).1, 1), homogeneousMcpBlocks.symm ((u k).2, a k))
  have hc : Tendsto (fun k => ⟪(u k).1, f (u k).1⟫) atTop (𝓝 0) := by
    have hf := hu.snd_nhds.sub hr
    rw [sub_zero] at hf
    have hft : Tendsto (fun k => f (u k).1) atTop (𝓝 p.2) :=
      hf.congr fun k => sub_sub_cancel _ _
    rw [← hg]
    exact hu.fst_nhds.inner (𝕜 := ℝ) hft
  refine ⟨b, fun k => ?_, ?_, ?_⟩
  · refine ⟨mem_positiveOrthant_homogeneousMcpBlocks.mpr ?_,
      mem_positiveOrthant_homogeneousMcpBlocks.mpr ?_⟩
    · dsimp only [b]
      rw [homogeneousMcpBlocks.apply_symm_apply]
      exact ⟨(hpos k).1, one_pos⟩
    · dsimp only [b]
      rw [homogeneousMcpBlocks.apply_symm_apply]
      exact ⟨(hpos k).2, by dsimp [a]; positivity⟩
  · exact ((homogeneousMcpBlocks.symm.continuous.continuousAt.tendsto.comp
      (hu.fst_nhds.prodMk_nhds tendsto_const_nhds)).prodMk_nhds
        (homogeneousMcpBlocks.symm.continuous.continuousAt.tendsto.comp
          (hu.snd_nhds.prodMk_nhds ha)))
  · have hb := ha.add hc
    rw [add_zero] at hb
    have hlim := homogeneousMcpBlocks.symm.continuous.continuousAt.tendsto.comp
      (hr.prodMk_nhds hb)
    change Tendsto _ atTop (𝓝 (homogeneousMcpBlocks.symm (0, 0))) at hlim
    change Tendsto _ atTop (𝓝 (homogeneousMcpBlocks.symm (0 : V × ℝ))) at hlim
    rw [map_zero] at hlim
    refine hlim.congr fun k => ?_
    apply homogeneousMcpBlocks.injective
    simp only [b, map_sub, homogeneousMcpBlocks_field,
      ContinuousLinearEquiv.apply_symm_apply]
    have hy : Y (homogeneousMcpBlocks.symm ((u k).1, 1)) = (u k).1 := by
      change ((homogeneousMcpBlocks (homogeneousMcpBlocks.symm ((u k).1, 1))).2)⁻¹ •
        (homogeneousMcpBlocks (homogeneousMcpBlocks.symm ((u k).1, 1))).1 = _
      simp
    rw [hy]
    simp [sub_neg_eq_add]

/-- **Theorem 8.25(v)** of [ye1997interior]. Asymptotic solvability is
equivalent to the existence of a homogeneous complementary solution with
positive last primal coordinate. -/
theorem theorem_8_25_v {f : V → V} :
    IsAsymptoticallySolvable f ↔ ∃ p : W × W,
      IsAsymptoticallyFeasiblePoint (homogeneousMcpField f) p ∧
      0 < (homogeneousMcpBlocks p.1).2 := by
  constructor
  · rintro ⟨p, hp, hg⟩
    refine ⟨_, theorem_8_25_v_lift hp hg, ?_⟩
    exact one_pos
  · rintro ⟨p, hp, ht⟩
    exact ⟨_, theorem_8_25_v_dehomogenize hp ht⟩

end Ye
