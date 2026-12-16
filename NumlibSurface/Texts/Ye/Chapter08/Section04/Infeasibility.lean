/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter08.Section04.CentralPath

/-!
# Ye, Section 8.4.2: The homogeneous strong-infeasibility certificate

The last slack coordinate of a maximal homogeneous complementary solution
detects strong infeasibility of the original problem [ye1997interior].
When this coordinate is positive, the normalized first primal block
separates the positive residual range from zero.

For the forward implication, the positive central path directly controls
the original residual after dehomogenization. The proof uses that estimate
to pass to a cluster point with positive last slack coordinate.
-/

open Set Filter Complementarity Complementarity.InteriorPoint
open scoped Topology RealInnerProductSpace

namespace Ye

variable {n : Type*} [Fintype n]

local notation "V" => EuclideanSpace ℝ n
local notation "W" => EuclideanSpace ℝ (n ⊕ Unit)
local notation "W₊" => interior (nonnegOrthant (n ⊕ Unit))

/-- The normalized primal and slack blocks $(x/\kappa,s/\kappa)$ of the
infeasibility certificate in Theorem 8.25(vi). -/
noncomputable def homogeneousMcpInfeasibilityCertificate (p : W × W) : V × V :=
  let κ := (homogeneousMcpBlocks p.2).2
  (κ⁻¹ • (homogeneousMcpBlocks p.1).1, κ⁻¹ • (homogeneousMcpBlocks p.2).1)

/-- **Theorem 8.25(vi)** of [ye1997interior]. An asymptotically feasible
homogeneous pair with positive last slack coordinate gives a normalized
primal certificate separating the entire strictly positive residual range
from zero by a margin of at least one. -/
theorem theorem_8_25_vi_certificate {f : V → V}
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫)
    {p : W × W} (hp : IsAsymptoticallyFeasiblePoint (homogeneousMcpField f) p)
    (hκ : 0 < (homogeneousMcpBlocks p.2).2) :
    ∀ r ∈ positiveResidualRange f,
      1 ≤ ⟪(homogeneousMcpInfeasibilityCertificate p).1, r⟫ := by
  let a := (homogeneousMcpBlocks p.1).1
  let τ := (homogeneousMcpBlocks p.1).2
  let b := (homogeneousMcpBlocks p.2).1
  let κ := (homogeneousMcpBlocks p.2).2
  have hκ' : 0 < κ := hκ
  have hnn := hp.nonneg
  have ha (i : n) : 0 ≤ a i := hnn.1 (Sum.inl i)
  have hb (i : n) : 0 ≤ b i := hnn.2 (Sum.inl i)
  have hτ : 0 ≤ τ := hnn.1 (Sum.inr ())
  have hgap := theorem_8_25_iv_complementary hp
  have hab : 0 ≤ ⟪a, b⟫ := by
    rw [inner_eq_sum_coordProduct]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hb i)
  have hz : τ = 0 := by
    rw [inner_homogeneousMcpBlocks] at hgap
    change ⟪a, b⟫ + τ * κ = 0 at hgap
    have htκ := mul_nonneg hτ hκ'.le
    exact (mul_eq_zero.mp (by linarith only [hgap, hab, htκ] : τ * κ = 0)).resolve_right hκ'.ne'
  rw [positiveResidualRange_eq_image]
  rintro r ⟨⟨x, s⟩, hxs, rfl⟩
  let q : W := homogeneousMcpBlocks.symm (x, 1)
  have hq : q ∈ W₊ := by
    apply mem_positiveOrthant_homogeneousMcpBlocks.mpr
    simpa only [q, ContinuousLinearEquiv.apply_symm_apply] using
      (show x ∈ interior (nonnegOrthant n) ∧ (0 : ℝ) < 1 from ⟨hxs.1, one_pos⟩)
  have hm := hp.monotone_comparison (fun _ hx _ hy => theorem_8_25_ii hf hx hy) hq
  simp only [inner_sub_left, inner_sub_right, theorem_8_25_i_inner, hgap, zero_sub, sub_zero] at hm
  rw [inner_homogeneousMcpBlocks p.1, inner_homogeneousMcpBlocks q p.2,
    homogeneousMcpBlocks_field] at hm
  have hy : homogeneousMcpNormalize q = x := by
    change ((homogeneousMcpBlocks q).2)⁻¹ • (homogeneousMcpBlocks q).1 = _
    simp [q]
  simp only [hy, q, ContinuousLinearEquiv.apply_symm_apply] at hm
  change 0 ≤ -(⟪a, (1 : ℝ) • f x⟫ + τ * (-⟪x, f x⟫)) -
    (⟪x, b⟫ + 1 * κ) at hm
  rw [one_smul, hz, zero_mul, add_zero, one_mul] at hm
  have hxb : 0 ≤ ⟪x, b⟫ := by
    rw [inner_eq_sum_coordProduct]
    exact Finset.sum_nonneg fun i _ => mul_nonneg
      (mem_interior_nonnegOrthant_iff.mp hxs.1 i).le (hb i)
  have has : 0 ≤ ⟪a, s⟫ := by
    rw [inner_eq_sum_coordProduct]
    exact Finset.sum_nonneg fun i _ => mul_nonneg
      (ha i) (mem_interior_nonnegOrthant_iff.mp hxs.2 i).le
  change 1 ≤ ⟪κ⁻¹ • a, s - f x⟫
  rw [real_inner_smul_left, ← div_eq_inv_mul]
  exact (le_div_iff₀ hκ').mpr (by rw [one_mul, inner_sub_right]; linarith only [hm, hxb, has])

/-- **Theorem 8.25(vi)** of [ye1997interior]. A positive last slack
coordinate of a homogeneous solution implies strong infeasibility of
the original problem. -/
theorem theorem_8_25_vi_stronglyInfeasible {f : V → V}
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫)
    {p : W × W} (hp : IsAsymptoticallyFeasiblePoint (homogeneousMcpField f) p)
    (hκ : 0 < (homogeneousMcpBlocks p.2).2) : IsStronglyInfeasible f := by
  rintro ⟨u, hu, hr⟩
  let a := (homogeneousMcpInfeasibilityCertificate p).1
  have hlim := (tendsto_const_nhds (x := a)).inner (𝕜 := ℝ) hr
  rw [inner_zero_right] at hlim
  have hint (k : ℕ) : (u k).2 - f (u k).1 ∈ positiveResidualRange f := by
    rw [positiveResidualRange_eq_image]
    exact ⟨u k, hu k, rfl⟩
  have hbad : (1 : ℝ) ≤ 0 := ge_of_tendsto' hlim fun k =>
    theorem_8_25_vi_certificate hf hp hκ _ (hint k)
  exact (not_le_of_gt zero_lt_one) hbad


/-- The certificate pair in **Theorem 8.25(vi)** of [ye1997interior]
has nonnegative coordinates and zero pairing. Its first block separates
the positive residual range from zero. -/
theorem theorem_8_25_vi_certificate_pair {f : V → V}
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫)
    {p : W × W} (hp : IsAsymptoticallyFeasiblePoint (homogeneousMcpField f) p)
    (hκ : 0 < (homogeneousMcpBlocks p.2).2) :
    let q := homogeneousMcpInfeasibilityCertificate p
    q ∈ nonnegPairs n ∧ ⟪q.1, q.2⟫ = 0 ∧
      ∀ r ∈ positiveResidualRange f, 1 ≤ ⟪q.1, r⟫ := by
  have hnonneg := hp.nonneg
  let t := ((homogeneousMcpBlocks p.2).2)⁻¹
  have ht : 0 ≤ t := (inv_pos.mpr hκ).le
  let a := (homogeneousMcpBlocks p.1).1
  let b := (homogeneousMcpBlocks p.2).1
  have ha (i : n) : 0 ≤ a i := hnonneg.1 (Sum.inl i)
  have hb (i : n) : 0 ≤ b i := hnonneg.2 (Sum.inl i)
  refine ⟨⟨fun i => mul_nonneg ht (ha i), fun i => mul_nonneg ht (hb i)⟩, ?_,
    theorem_8_25_vi_certificate hf hp hκ⟩
  have hgap := theorem_8_25_iv_complementary hp
  rw [inner_homogeneousMcpBlocks] at hgap
  have hab : 0 ≤ ⟪a, b⟫ := by
    rw [inner_eq_sum_coordProduct]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hb i)
  have hκτ : 0 ≤ (homogeneousMcpBlocks p.1).2 * (homogeneousMcpBlocks p.2).2 :=
    mul_nonneg (hnonneg.1 (Sum.inr ())) hκ.le
  change ⟪a, b⟫ + (homogeneousMcpBlocks p.1).2 * (homogeneousMcpBlocks p.2).2 = 0 at hgap
  have he : ⟪a, b⟫ = 0 := by linarith only [hgap, hab, hκτ]
  change ⟪t • a, t • b⟫ = 0
  rw [real_inner_smul_left, real_inner_smul_right, he, mul_zero, mul_zero]

private theorem homogeneousMcpNormalizedPath_residual {f : V → V}
    {p : W × W} {θ : ℝ} (hp : p ∈ homogeneousMcpCentralPath f θ) :
    homogeneousMcpLastCoordinate p.2 • homogeneousMcpFirstBlock
      (homogeneousMcpResidual f (homogeneousMcpOnes, homogeneousMcpOnes)) ∈
        positiveResidualRange f := by
  let τ := homogeneousMcpLastCoordinate p.1
  let κ := homogeneousMcpLastCoordinate p.2
  let s := homogeneousMcpFirstBlock p.2
  let r₀ := homogeneousMcpFirstBlock
    (homogeneousMcpResidual f (homogeneousMcpOnes, homogeneousMcpOnes))
  obtain ⟨hpos, hprod, hres⟩ := mem_homogeneousMcpCentralPath.mp hp
  obtain ⟨_, hτ⟩ := mem_positiveOrthant_homogeneousMcpBlocks.mp hpos.1
  obtain ⟨hs, _⟩ := mem_positiveOrthant_homogeneousMcpBlocks.mp hpos.2
  have hτ' : 0 < τ := hτ
  have htκ : τ * κ = θ := by
    have he := congrArg (fun z : W => z (Sum.inr ())) hprod
    change τ * κ = θ * (homogeneousMcpOnes : W) (Sum.inr ()) at he
    simpa only [homogeneousMcpOnes_apply, mul_one] using he
  have hY : homogeneousMcpNormalize p.1 ∈ interior (nonnegOrthant n) :=
    normalize_mem_positiveOrthant hpos.1
  have hSn : τ⁻¹ • s ∈ interior (nonnegOrthant n) :=
    mem_interior_nonnegOrthant_iff.mpr fun i =>
      mul_pos (inv_pos.mpr hτ') (mem_interior_nonnegOrthant_iff.mp hs i)
  change κ • r₀ ∈ positiveResidualRange f
  rw [positiveResidualRange_eq_image]
  refine ⟨(homogeneousMcpNormalize p.1, τ⁻¹ • s), ⟨hY, hSn⟩, ?_⟩
  have hfirst := congrArg homogeneousMcpFirstBlock hres
  change homogeneousMcpFirstBlock (p.2 - homogeneousMcpField f p.1) =
    homogeneousMcpFirstBlock (θ •
      homogeneousMcpResidual f (homogeneousMcpOnes, homogeneousMcpOnes)) at hfirst
  rw [map_sub, map_smul] at hfirst
  have hfield : homogeneousMcpFirstBlock (homogeneousMcpField f p.1) =
      τ • f (homogeneousMcpNormalize p.1) :=
    congrArg Prod.fst (homogeneousMcpBlocks_field f p.1)
  rw [hfield] at hfirst
  change s - τ • f (homogeneousMcpNormalize p.1) = θ • r₀ at hfirst
  change τ⁻¹ • s - f (homogeneousMcpNormalize p.1) = κ • r₀
  calc
    _ = τ⁻¹ • (s - τ • f (homogeneousMcpNormalize p.1)) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hτ'.ne', one_smul]
    _ = (τ⁻¹ * θ) • r₀ := by rw [hfirst, smul_smul]
    _ = _ := by rw [← htκ, ← mul_assoc, inv_mul_cancel₀ hτ'.ne', one_mul]

/-- **Theorem 8.25(vi)** of [ye1997interior]. Strong infeasibility forces
the last slack coordinate of every homogeneous path cluster point to be
positive. At a positive path point, the dehomogenized residual equals
$\kappa$ times the first block of the initial homogeneous residual. -/
theorem IsHomogeneousMcpPathClusterPoint.lastSlack_pos_of_stronglyInfeasible
    {f : V → V} {p : W × W} (hp : IsHomogeneousMcpPathClusterPoint f p)
    (hf : IsStronglyInfeasible f) : 0 < (homogeneousMcpBlocks p.2).2 := by
  have h0 := isStronglyInfeasible_iff_zero_notMem_closure.mp hf
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl (0 : V) h0
  have hsep (r : V) (hr : r ∈ positiveResidualRange f) : δ ≤ ‖r‖ := by
    apply le_of_not_gt
    intro hn
    exact hball (show r ∈ Metric.ball 0 δ by rwa [Metric.mem_ball, dist_zero_right])
      (subset_closure hr)
  let r₀ := homogeneousMcpFirstBlock
    (homogeneousMcpResidual f (homogeneousMcpOnes, homogeneousMcpOnes))
  obtain ⟨_, u, hmem, _, hu⟩ := hp
  have hbound (k : ℕ) : δ ≤ homogeneousMcpLastCoordinate (u k).2 * ‖r₀‖ := by
    have hr := homogeneousMcpNormalizedPath_residual (hmem k).2
    change homogeneousMcpLastCoordinate (u k).2 • r₀ ∈ positiveResidualRange f at hr
    have hκk : 0 < homogeneousMcpLastCoordinate (u k).2 :=
      (mem_positiveOrthant_homogeneousMcpBlocks.mp (hmem k).2.1.2).2
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hκk] using hsep _ hr
  have hlim := (homogeneousMcpLastCoordinate.continuous.continuousAt.tendsto.comp hu.snd_nhds).mul
    (tendsto_const_nhds (x := ‖r₀‖))
  have hb := ge_of_tendsto' hlim hbound
  exact pos_of_mul_pos_left (hδ.trans_le hb) (norm_nonneg _)

/-- **Theorem 8.25(vi)** of [ye1997interior]. For any maximal homogeneous
complementary solution, its last slack coordinate is positive exactly
when the original problem is strongly infeasible. -/
theorem theorem_8_25_vi_of_maximal {f : V → V}
    (hc : ContinuousOn f (interior (nonnegOrthant n)))
    (hf : ∀ x ∈ interior (nonnegOrthant n), ∀ y ∈ interior (nonnegOrthant n),
      0 ≤ ⟪x - y, f x - f y⟫)
    {p : W × W} (hp : IsHomogeneousMcpMaximalSolution f p) :
    IsStronglyInfeasible f ↔ 0 < (homogeneousMcpBlocks p.2).2 := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := exists_homogeneousMcpPathClusterPoint hc hf
    have hh := hp.support_superset hc hf hq.asymptoticallyFeasible
      (mem_homogeneousMcpSupport_inr.mpr (hq.lastSlack_pos_of_stronglyInfeasible h))
    exact mem_homogeneousMcpSupport_inr.mp hh
  · intro h
    exact theorem_8_25_vi_stronglyInfeasible hf hp.1 h

end Ye
