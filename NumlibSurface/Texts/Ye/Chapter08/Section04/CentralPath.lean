/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section04.Homogeneous
import Mathlib.Analysis.Convex.Topology

/-!
# Ye, Section 8.4.3: The homogeneous central path

The positive homogeneous central path scales the starting residual and the
coordinate products by the same parameter [ye1997interior]. Its cluster
points as that parameter tends to zero are complementary and contain the
support of every asymptotically feasible pair.

## Deviations from the source

* **Equations (8.39)–(8.40)** (typo). The source prints the products as $Xz$; they are $Xs$, as
  in the starting condition and the proof. See `Ye.homogeneousMcpCentralPath`.
* **Theorem 8.26(iv)** (correction). The source asserts that the path has a limit point at
  $\theta=0$ that is a maximal complementary solution. The path need not converge
  (`Ye.exists_homogeneousMcpCentralPath_without_limit`); every cluster point is maximal. See
  `Ye.theorem_8_26_iv`.
-/

open Set Filter Bornology Complementarity Complementarity.InteriorPoint
open scoped Topology RealInnerProductSpace

namespace Ye

variable {n : Type*} [Fintype n]

local notation "V" => EuclideanSpace ℝ n
local notation "W" => EuclideanSpace ℝ (n ⊕ Unit)
local notation "W₊" => interior (nonnegOrthant (n ⊕ Unit))

/-- The all-ones vector in the augmented space. It encodes the primal and
slack blocks of the starting point used in (8.39). -/
def homogeneousMcpOnes : W :=
  WithLp.toLp 2 (fun _ => 1)

local notation "e" => homogeneousMcpOnes

omit [Fintype n] in
/-- Every coordinate of the all-ones vector is $1$. -/
@[simp]
theorem homogeneousMcpOnes_apply (i : n ⊕ Unit) : (e : W) i = 1 := rfl

/-- **Equation (8.38)** of [ye1997interior]. The residual of a positive
homogeneous primal and slack pair. -/
noncomputable def homogeneousMcpResidual (f : V → V) (p : W × W) : W :=
  p.2 - homogeneousMcpField f p.1

/-- **Equation (8.40)** of [ye1997interior]. The positive central path at $\theta$ consists of the
strictly positive pairs whose coordinate products equal $\theta e$ and whose residual is $\theta$
times the residual of the all-ones pair.

**Typo.** The source prints the coordinate products in (8.39) and (8.40) as $Xz$. They are $Xs$,
as in the starting condition $X^0s^0=e$ and in the proof. -/
def homogeneousMcpCentralPath (f : V → V) (θ : ℝ) : Set (W × W) :=
  {p ∈ positivePairs (n ⊕ Unit) |
    residualMap (homogeneousMcpField f) p = (θ • e, θ • homogeneousMcpResidual f (e, e))}

/-- A point on the path is positive and has the prescribed coordinate
products and the prescribed residual. -/
theorem mem_homogeneousMcpCentralPath {f : V → V} {θ : ℝ} {p : W × W} :
    p ∈ homogeneousMcpCentralPath f θ ↔
      p ∈ positivePairs (n ⊕ Unit) ∧
      coordProduct p.1 p.2 = θ • e ∧
      homogeneousMcpResidual f p = θ • homogeneousMcpResidual f (e, e) := by
  simp only [homogeneousMcpCentralPath, mem_ofPred_eq, residualMap, Prod.mk.injEq]
  rfl

private theorem homogeneousMcpOnes_pos : (e : W) ∈ W₊ :=
  mem_interior_nonnegOrthant_iff.mpr fun _ => one_pos

private theorem zero_mem_closure_homogeneousMcpResidualRange (f : V → V) :
    (0 : W) ∈ closure (positiveResidualRange (homogeneousMcpField f)) := by
  obtain ⟨u, hu, _, hr⟩ := theorem_8_25_iv_feasible f
  rw [positiveResidualRange_eq_image]
  exact isClosed_closure.mem_of_tendsto hr
    (Eventually.of_forall fun k => subset_closure ⟨u k, hu k, rfl⟩)

/-- **Theorem 8.26(i)** of [ye1997interior]. Every positive scaling by at most
one of the residual of a positive start is the residual of a positive pair. -/
theorem theorem_8_26_i {f : V → V}
    (hc : ContinuousOn f (interior (nonnegOrthant n)))
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫)
    {p₀ : W × W} (hp₀ : p₀ ∈ positivePairs (n ⊕ Unit))
    {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) 1) :
    θ • homogeneousMcpResidual f p₀ ∈ positiveResidualRange (homogeneousMcpField f) := by
  have hres : homogeneousMcpResidual f p₀ ∈
      positiveResidualRange (homogeneousMcpField f) := by
    rw [positiveResidualRange_eq_image]
    exact ⟨p₀, hp₀, rfl⟩
  obtain ⟨hopen, hconv⟩ := theorem_8_23 (theorem_8_25_i_continuousOn hc)
    (fun _ hx _ hy => theorem_8_25_ii hf hx hy)
  rcases hθ.2.eq_or_lt with h | h
  · simpa only [h, one_smul] using hres
  · have hseg : θ • homogeneousMcpResidual f p₀ ∈
        openSegment ℝ (0 : W) (homogeneousMcpResidual f p₀) := by
      refine ⟨1 - θ, θ, sub_pos.mpr h, hθ.1, by ring, by simp⟩
    have hsubset := hconv.openSegment_closure_interior_subset_interior
      (zero_mem_closure_homogeneousMcpResidualRange f) (hopen.interior_eq ▸ hres)
    exact interior_subset (hsubset hseg)

/-- **Theorem 8.26(ii)** of [ye1997interior]. The positive central path is a
continuous function of $0<\theta\leq1$ with exactly one pair for each
parameter. -/
theorem theorem_8_26_ii {f : V → V}
    (hc : ContinuousOn f (interior (nonnegOrthant n)))
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) :
    ∃ path : Ioc (0 : ℝ) 1 → W × W, Continuous path ∧
      ∀ (θ : Ioc (0 : ℝ) 1) p, p ∈ homogeneousMcpCentralPath f θ ↔ p = path θ := by
  obtain ⟨E, hE⟩ := theorem_8_19 (theorem_8_25_i_continuousOn hc)
    (fun _ hx _ hy => theorem_8_25_ii hf hx hy)
  let target (θ : Ioc (0 : ℝ) 1) :
      (W₊ ×ˢ positiveResidualRange (homogeneousMcpField f)) :=
    ⟨((θ : ℝ) • e, (θ : ℝ) • homogeneousMcpResidual f (e, e)),
      mem_interior_nonnegOrthant_iff.mpr (fun i => by
        change 0 < (θ : ℝ) * (e : W) i
        simpa only [homogeneousMcpOnes_apply, mul_one] using θ.2.1),
      theorem_8_26_i hc hf ⟨homogeneousMcpOnes_pos, homogeneousMcpOnes_pos⟩ θ.2⟩
  have htarget : Continuous target := by
    refine (show Continuous (fun θ : Ioc (0 : ℝ) 1 =>
      ((θ : ℝ) • e, (θ : ℝ) • homogeneousMcpResidual f (e, e))) by fun_prop).subtype_mk _
  let path (θ : Ioc (0 : ℝ) 1) := (E.symm (target θ)).val
  refine ⟨path, continuous_subtypeVal.comp (E.symm.continuous.comp htarget), ?_⟩
  intro θ p
  constructor
  · intro hp
    have hpos : p ∈ positivePairs (n ⊕ Unit) := hp.1
    have hv : E ⟨p, hpos⟩ = target θ :=
      Subtype.ext ((hE ⟨p, hpos⟩).trans hp.2)
    exact congrArg Subtype.val ((E.eq_symm_apply).mpr hv)
  · rintro rfl
    refine ⟨(E.symm (target θ)).property, ?_⟩
    exact (hE (E.symm (target θ))).symm.trans
      (congrArg Subtype.val (E.apply_symm_apply (target θ)))

private theorem homogeneousMcpCentralPath_product {f : V → V} {θ : ℝ} {p : W × W}
    (hp : p ∈ homogeneousMcpCentralPath f θ) (i : n ⊕ Unit) :
    p.1 i * p.2 i = θ := by
  have h := congrArg (fun x : W => x i) (mem_homogeneousMcpCentralPath.mp hp).2.1
  change p.1 i * p.2 i = θ * (e : W) i at h
  simpa only [homogeneousMcpOnes_apply, mul_one] using h

private theorem homogeneousMcpCentralPath_gap {f : V → V} {θ : ℝ} {p : W × W}
    (hp : p ∈ homogeneousMcpCentralPath f θ) :
    ⟪p.1, p.2⟫ = θ * Fintype.card (n ⊕ Unit) := by
  rw [inner_eq_sum_coordProduct]
  simp only [homogeneousMcpCentralPath_product hp, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_comm]

private theorem homogeneousMcpCentralPath_pairing {f : V → V} {θ : ℝ} {p : W × W}
    (hθ : θ ≠ 0) (hp : p ∈ homogeneousMcpCentralPath f θ) :
    ⟪p.1, homogeneousMcpResidual f (e, e)⟫ = Fintype.card (n ⊕ Unit) := by
  have he := congrArg (fun r : W => ⟪p.1, r⟫) (mem_homogeneousMcpCentralPath.mp hp).2.2
  change ⟪p.1, p.2 - homogeneousMcpField f p.1⟫ =
    ⟪p.1, θ • homogeneousMcpResidual f (e, e)⟫ at he
  rw [inner_sub_right, theorem_8_25_i_inner, sub_zero,
    real_inner_smul_right, homogeneousMcpCentralPath_gap hp] at he
  exact (mul_left_cancel₀ hθ he).symm

/-- **Theorem 8.26(iii)** of [ye1997interior]. The union of the positive
central path over $0<\theta\leq1$ is bounded. -/
theorem theorem_8_26_iii_bounded {f : V → V}
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) :
    IsBounded (⋃ θ ∈ Ioc (0 : ℝ) 1, homogeneousMcpCentralPath f θ) := by
  let d : ℝ := Fintype.card (n ⊕ Unit)
  refine isBounded_iff_forall_norm_le.mpr
    ⟨‖(WithLp.toLp 2 (fun _ : n ⊕ Unit => (2 * d) / 1) : W)‖, ?_⟩
  intro p hp
  obtain ⟨θ, hθ, hp⟩ := mem_iUnion₂.mp hp
  have hx := (mem_homogeneousMcpCentralPath.mp hp).1.1
  have hs := (mem_homogeneousMcpCentralPath.mp hp).1.2
  have hmono := theorem_8_25_ii hf hx (homogeneousMcpOnes_pos (n := n))
  have hpair := homogeneousMcpCentralPath_pairing hθ.1.ne' hp
  have hre : homogeneousMcpField f p.1 = p.2 - θ • homogeneousMcpResidual f (e, e) := by
    have hr := (mem_homogeneousMcpCentralPath.mp hp).2.2
    change p.2 - homogeneousMcpField f p.1 = _ at hr
    rw [← hr, sub_sub_cancel]
  have hinit : ⟪(e : W), homogeneousMcpResidual f (e, e)⟫ = d := by
    change ⟪(e : W), e - homogeneousMcpField f e⟫ = d
    rw [inner_sub_right, theorem_8_25_i_inner, sub_zero, inner_eq_sum_coordProduct]
    simp [d]
  have hcross : ⟪p.1, (e : W)⟫ + ⟪p.2, (e : W)⟫ ≤ (1 + θ) * d := by
    simp only [inner_sub_left, inner_sub_right, theorem_8_25_i_inner, zero_sub,
      sub_zero] at hmono
    rw [hre, inner_sub_right, real_inner_smul_right, hinit, real_inner_comm p.2 (e : W)] at hmono
    change ⟪p.1, (e : W) - homogeneousMcpField f e⟫ = d at hpair
    rw [inner_sub_right] at hpair
    linarith only [hmono, hpair]
  refine norm_pair_le_of_nonneg_cross_bound (interior_subset hx) (interior_subset hs)
    one_pos (a := e) (b := e) (fun _ => le_rfl) (fun _ => le_rfl) (hcross.trans ?_)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_right (add_le_add_left hθ.2 1) hd
  linarith only [hh]

/-- **Theorem 8.26(iii)** of [ye1997interior]. The unique continuous
parameterization of the positive path has bounded range. -/
theorem theorem_8_26_iii {f : V → V}
    (hc : ContinuousOn f (interior (nonnegOrthant n)))
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) :
    ∃ path : Ioc (0 : ℝ) 1 → W × W, Continuous path ∧
      (∀ (θ : Ioc (0 : ℝ) 1) p, p ∈ homogeneousMcpCentralPath f θ ↔ p = path θ) ∧
      IsBounded (range path) := by
  obtain ⟨path, hpath, hmem⟩ := theorem_8_26_ii hc hf
  refine ⟨path, hpath, hmem, (theorem_8_26_iii_bounded hf).subset ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact mem_iUnion₂.mpr ⟨θ, θ.2, (hmem θ (path θ)).mpr rfl⟩


/-- Monotonicity can compare a positive field point with an asymptotically
feasible pair by taking the limit of the positive approximating sequence. -/
theorem IsAsymptoticallyFeasiblePoint.monotone_comparison {g : V → V}
    (hg : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, g x - g y⟫)
    {q : V × V} (hq : IsAsymptoticallyFeasiblePoint g q)
    {x : V} (hx : x ∈ interior (nonnegOrthant n)) :
    0 ≤ ⟪x - q.1, g x - q.2⟫ := by
  obtain ⟨u, hpos, hu, hr⟩ := hq
  have hg₀ := hu.snd_nhds.sub hr
  rw [sub_zero] at hg₀
  have hg₁ : Tendsto (fun k => g (u k).1) atTop (𝓝 q.2) :=
    hg₀.congr fun k => sub_sub_cancel _ _
  have hlim := (tendsto_const_nhds (x := x)).sub hu.fst_nhds |>.inner (𝕜 := ℝ)
    ((tendsto_const_nhds (x := g x)).sub hg₁)
  exact ge_of_tendsto' hlim fun k => hg x hx (u k).1 (hpos k).1

private theorem homogeneousMcpCentralPath_cross_le {f : V → V}
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫)
    {q p : W × W} (hq : IsAsymptoticallyFeasiblePoint (homogeneousMcpField f) q)
    {θ : ℝ} (hp : p ∈ homogeneousMcpCentralPath f θ) :
    ⟪p.1, q.2⟫ + ⟪q.1, p.2⟫ ≤ θ * ⟪q.1, homogeneousMcpResidual f (e, e)⟫ := by
  have hgap := theorem_8_25_iv_complementary hq
  have hmono := hq.monotone_comparison (fun _ hx _ hy => theorem_8_25_ii hf hx hy)
    (mem_homogeneousMcpCentralPath.mp hp).1.1
  have hres : homogeneousMcpField f p.1 = p.2 - θ • homogeneousMcpResidual f (e, e) := by
    have he := (mem_homogeneousMcpCentralPath.mp hp).2.2
    change p.2 - homogeneousMcpField f p.1 = _ at he
    rw [← he, sub_sub_cancel]
  have hzero := theorem_8_25_i_inner f p.1
  simp only [inner_sub_left, inner_sub_right, hgap, hzero, sub_zero, zero_sub] at hmono
  rw [hres, inner_sub_right, real_inner_smul_right] at hmono
  linarith only [hmono]

/-- The positive coordinates of any comparison solution give uniform
positive lower bounds for the corresponding coordinates along the path. -/
theorem homogeneousMcpCentralPath_support_bound {f : V → V}
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫)
    {q p : W × W} (hq : IsAsymptoticallyFeasiblePoint (homogeneousMcpField f) q)
    {θ : ℝ} (hθ : 0 < θ) (hp : p ∈ homogeneousMcpCentralPath f θ) (i : n ⊕ Unit) :
    let C := max 1 ⟪q.1, homogeneousMcpResidual f (e, e)⟫
    q.1 i ≤ C * p.1 i ∧ q.2 i ≤ C * p.2 i := by
  let C := max 1 ⟪q.1, homogeneousMcpResidual f (e, e)⟫
  change q.1 i ≤ C * p.1 i ∧ q.2 i ≤ C * p.2 i
  have hc := (homogeneousMcpCentralPath_cross_le hf hq hp).trans
    (mul_le_mul_of_nonneg_left (le_max_right 1 _) hθ.le)
  have hpi := (mem_homogeneousMcpCentralPath.mp hp).1
  have hx := mem_interior_nonnegOrthant_iff.mp hpi.1
  have hs := mem_interior_nonnegOrthant_iff.mp hpi.2
  have hn := hq.nonneg
  have hpr := homogeneousMcpCentralPath_product hp i
  rw [inner_eq_sum_coordProduct, inner_eq_sum_coordProduct] at hc
  have hnonneg₁ (j : n ⊕ Unit) : 0 ≤ p.1 j * q.2 j := mul_nonneg (hx j).le (hn.2 j)
  have hnonneg₂ (j : n ⊕ Unit) : 0 ≤ q.1 j * p.2 j := mul_nonneg (hn.1 j) (hs j).le
  constructor
  · apply le_of_mul_le_mul_right _ (hs i)
    calc
      _ ≤ ∑ j, q.1 j * p.2 j := Finset.single_le_sum (fun j _ => hnonneg₂ j) (Finset.mem_univ i)
      _ ≤ _ := (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hnonneg₁ j)).trans hc
      _ = _ := by rw [mul_assoc, hpr, mul_comm]
  · apply le_of_mul_le_mul_right _ (hx i)
    calc
      _ = p.1 i * q.2 i := mul_comm _ _
      _ ≤ ∑ j, p.1 j * q.2 j := Finset.single_le_sum (fun j _ => hnonneg₁ j) (Finset.mem_univ i)
      _ ≤ _ := (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hnonneg₂ j)).trans hc
      _ = _ := by rw [mul_assoc, mul_comm (p.2 i), hpr, mul_comm]

/-- The primal and slack coordinates that are strictly positive in a
homogeneous complementary pair. -/
noncomputable def homogeneousMcpSupport (p : W × W) :
    Finset ((n ⊕ Unit) ⊕ (n ⊕ Unit)) := by
  classical
  exact Finset.univ.filter fun i => 0 < Sum.elim (fun j => p.1 j) (fun j => p.2 j) i

/-- A primal coordinate is in the support exactly when it is positive. -/
@[simp]
theorem mem_homogeneousMcpSupport_inl {p : W × W} {i : n ⊕ Unit} :
    Sum.inl i ∈ homogeneousMcpSupport p ↔ 0 < p.1 i := by
  classical
  simp [homogeneousMcpSupport]

/-- A slack coordinate is in the support exactly when it is positive. -/
@[simp]
theorem mem_homogeneousMcpSupport_inr {p : W × W} {i : n ⊕ Unit} :
    Sum.inr i ∈ homogeneousMcpSupport p ↔ 0 < p.2 i := by
  classical
  simp [homogeneousMcpSupport]

/-- A maximal homogeneous complementary solution is an asymptotically
feasible pair of zero gap with the largest number of positive coordinates. -/
def IsHomogeneousMcpMaximalSolution (f : V → V) (p : W × W) : Prop :=
  IsAsymptoticallyFeasiblePoint (homogeneousMcpField f) p ∧ ⟪p.1, p.2⟫ = 0 ∧
    ∀ q, IsAsymptoticallyFeasiblePoint (homogeneousMcpField f) q →
      (homogeneousMcpSupport q).card ≤ (homogeneousMcpSupport p).card

/-- A cluster point of the homogeneous central path at zero is a limit
of path points whose positive parameters tend to zero. -/
def IsHomogeneousMcpPathClusterPoint (f : V → V) (p : W × W) : Prop :=
  ∃ (θ : ℕ → ℝ) (u : ℕ → W × W),
    (∀ k, θ k ∈ Ioc (0 : ℝ) 1 ∧ u k ∈ homogeneousMcpCentralPath f (θ k)) ∧
    Tendsto θ atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 p)

/-- A cluster point is asymptotically feasible for the homogeneous problem. -/
theorem IsHomogeneousMcpPathClusterPoint.asymptoticallyFeasible
    {f : V → V} {p : W × W} (hp : IsHomogeneousMcpPathClusterPoint f p) :
    IsAsymptoticallyFeasiblePoint (homogeneousMcpField f) p := by
  obtain ⟨θ, u, hmem, hθ, hu⟩ := hp
  refine ⟨u, fun k => (hmem k).2.1, hu, ?_⟩
  have hr := hθ.smul (tendsto_const_nhds (x := homogeneousMcpResidual f (e, e)))
  rw [zero_smul] at hr
  exact hr.congr fun k => (mem_homogeneousMcpCentralPath.mp (hmem k).2).2.2.symm

/-- Every cluster point as $\theta\downarrow0$ contains the positive
coordinates of every asymptotically feasible homogeneous pair. -/
theorem IsHomogeneousMcpPathClusterPoint.support_superset {f : V → V}
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫)
    {p q : W × W} (hp : IsHomogeneousMcpPathClusterPoint f p)
    (hq : IsAsymptoticallyFeasiblePoint (homogeneousMcpField f) q) :
    homogeneousMcpSupport q ⊆ homogeneousMcpSupport p := by
  obtain ⟨θ, u, hmem, _, hu⟩ := hp
  let C := max 1 ⟪q.1, homogeneousMcpResidual f (e, e)⟫
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hle (k : ℕ) (i : n ⊕ Unit) :
      q.1 i ≤ C * (u k).1 i ∧ q.2 i ≤ C * (u k).2 i :=
    homogeneousMcpCentralPath_support_bound hf hq (hmem k).1.1 (hmem k).2 i
  intro j hj
  rcases j with i | i
  · have hcont : Continuous (fun x : W => x i) := by fun_prop
    have hlim := (tendsto_const_nhds (x := C)).mul (hcont.continuousAt.tendsto.comp hu.fst_nhds)
    have h := ge_of_tendsto' hlim fun k => (hle k i).1
    rw [mem_homogeneousMcpSupport_inl] at hj ⊢
    exact pos_of_mul_pos_right (hj.trans_le h) hC
  · have hcont : Continuous (fun x : W => x i) := by fun_prop
    have hlim := (tendsto_const_nhds (x := C)).mul (hcont.continuousAt.tendsto.comp hu.snd_nhds)
    have h := ge_of_tendsto' hlim fun k => (hle k i).2
    rw [mem_homogeneousMcpSupport_inr] at hj ⊢
    exact pos_of_mul_pos_right (hj.trans_le h) hC

/-- **Theorem 8.26(iv)** of [ye1997interior]. For a monotone field $f$ on the positive orthant,
each cluster point of the homogeneous central path as $\theta\to0$ is a maximal complementary
solution of (HMCP).

**Correction.** The source asserts that the path has a limit point $(x(0),\tau(0),s(0),\kappa(0))$
at $\theta=0$, treated as the limit of the path, and that it is a maximal complementary solution.
The path of a continuous monotone field need not converge, see
`Ye.exists_homogeneousMcpCentralPath_without_limit`. The proof in the source shows maximality of
each cluster point, which is stated here; a cluster point exists by
`Ye.exists_homogeneousMcpPathClusterPoint`. The path converges when the graph of the
homogeneous field is semianalytic, see `Ye.theorem_8_26_limit_of_isSemianalytic_graph`. -/
theorem theorem_8_26_iv {f : V → V}
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫)
    {p : W × W} (hp : IsHomogeneousMcpPathClusterPoint f p) :
    IsHomogeneousMcpMaximalSolution f p :=
  ⟨hp.asymptoticallyFeasible, theorem_8_25_iv_complementary hp.asymptoticallyFeasible,
    fun _ hq => Finset.card_le_card (hp.support_superset hf hq)⟩

/-- The bounded positive central path has a cluster point as its
parameter tends to zero. -/
theorem exists_homogeneousMcpPathClusterPoint {f : V → V}
    (hc : ContinuousOn f (interior (nonnegOrthant n)))
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫) :
    ∃ p, IsHomogeneousMcpPathClusterPoint f p := by
  obtain ⟨path, _, hpath, hB⟩ := theorem_8_26_iii hc hf
  let θ (k : ℕ) : Ioc (0 : ℝ) 1 := ⟨1 / (↑k + 1),
    by positivity, (div_le_iff₀ (by positivity)).mpr (by norm_num)⟩
  have hθ : Tendsto (fun k => (θ k : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨p, _, σ, hσ, hp⟩ := tendsto_subseq_of_bounded hB
    (fun k => mem_range_self (θ k))
  exact ⟨p, (fun k => θ (σ k)), path ∘ θ ∘ σ,
    fun k => ⟨(θ (σ k)).2, (hpath (θ (σ k)) _).mpr rfl⟩, hθ.comp hσ.tendsto_atTop, hp⟩

/-- Every maximal homogeneous solution has all the positive coordinates of
every asymptotically feasible homogeneous pair. -/
theorem IsHomogeneousMcpMaximalSolution.support_superset {f : V → V}
    (hc : ContinuousOn f (interior (nonnegOrthant n)))
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫)
    {p q : W × W} (hp : IsHomogeneousMcpMaximalSolution f p)
    (hq : IsAsymptoticallyFeasiblePoint (homogeneousMcpField f) q) :
    homogeneousMcpSupport q ⊆ homogeneousMcpSupport p := by
  obtain ⟨u, hu⟩ := exists_homogeneousMcpPathClusterPoint hc hf
  have he := Finset.eq_of_subset_of_card_le (hu.support_superset hf hp.1)
    (hp.2.2 u hu.asymptoticallyFeasible)
  rw [he]
  exact hu.support_superset hf hq

/-- **Theorem 8.25(v)** of [ye1997interior]. For any maximal homogeneous
complementary solution, its last primal coordinate is positive exactly
when the original problem is asymptotically solvable. -/
theorem theorem_8_25_v_of_maximal {f : V → V}
    (hc : ContinuousOn f (interior (nonnegOrthant n)))
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫)
    {p : W × W} (hp : IsHomogeneousMcpMaximalSolution f p) :
    IsAsymptoticallySolvable f ↔ 0 < (homogeneousMcpBlocks p.1).2 := by
  constructor
  · intro h
    obtain ⟨q, hq, ht⟩ := theorem_8_25_v.mp h
    have hh := hp.support_superset hc hf hq (mem_homogeneousMcpSupport_inl.mpr ht)
    exact mem_homogeneousMcpSupport_inl.mp hh
  · intro ht
    exact theorem_8_25_v.mpr ⟨p, hp.1, ht⟩

end Ye
