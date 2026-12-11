/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.EntropyScalar

/-!
# Full-range Bregman entropies on rectangles

On a finite product, separable Bregman divergence is the sum of the
scalar divergences and gradient surjectivity is coordinatewise.
-/

open Set Filter Metric ConvexAnalysis InnerProductSpace
open scoped Topology

namespace FacchineiPang.Chapter12

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

omit [Fintype ι] in
private theorem interior_product_zone (K : ι → Set ℝ) [Finite ι] :
    interior {x : E | ∀ i, x i ∈ K i} = {x : E | ∀ i, x i ∈ interior (K i)} := by
  let e := PiLp.homeomorph 2 (fun _ : ι => ℝ)
  have he (Q : ι → Set ℝ) : {x : E | ∀ i, x i ∈ Q i} = e ⁻¹' univ.pi Q := by
    ext x
    simp [e, Set.mem_pi]
    rfl
  rw [he K, ← e.preimage_interior, interior_pi_set finite_univ, ← he]

private theorem separable_gradient (g : ι → ℝ → ℝ) (K : ι → Set ℝ)
    (h : ∀ i, IsBregmanFunction (g i) (K i)) {x : E} (hx : ∀ i, x i ∈ interior (K i)) :
    gradient (fun x : E => ∑ i, g i (x i)) x =
      WithLp.toLp 2 (fun i => gradient (g i) (x i)) := by
  have hd (i : ι) : DifferentiableAt ℝ (g i) (x i) :=
    ((h i).contDiffOn.differentiableOn (by norm_num) _ (hx i)).differentiableAt
      (isOpen_interior.mem_nhds (hx i))
  let L (i : ι) := (fderiv ℝ (g i) (x i)).comp (PiLp.proj 2 (fun _ : ι => ℝ) i)
  have hs : HasFDerivAt (fun z : E => ∑ i, g i (z i)) (∑ i, L i) x :=
    HasFDerivAt.fun_sum fun i _ =>
      (hd i).hasFDerivAt.comp x (PiLp.proj 2 (fun _ : ι => ℝ) i).hasFDerivAt
  apply (toDual ℝ E).injective
  ext v
  rw [toDual_gradient, hs.fderiv, toDual_apply_apply, PiLp.inner_apply, sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ (g i) (x i) (v i) = inner ℝ (gradient (g i) (x i)) (v i)
  exact (inner_gradient_left (𝕜 := ℝ)).symm

private theorem separable_divergence (g : ι → ℝ → ℝ) (K : ι → Set ℝ)
    (h : ∀ i, IsBregmanFunction (g i) (K i)) (x y : E) (hy : ∀ i, y i ∈ interior (K i)) :
    bregmanDivergence (fun x : E => ∑ i, g i (x i)) x y =
      ∑ i, bregmanDivergence (g i) (x i) (y i) := by
  rw [bregmanDivergence, separable_gradient g K h hy, PiLp.inner_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  rfl

set_option maxHeartbeats 2100000 in
-- The finite-coordinate bound collects the separate scalar divergence sublevels.
private theorem fullRange_separable (g : ι → ℝ → ℝ) (K : ι → Set ℝ)
    (h : ∀ i, IsFullRangeBregmanFunction (g i) (K i)) :
    IsFullRangeBregmanFunction (fun x : E => ∑ i, g i (x i)) {x | ∀ i, x i ∈ K i} := by
  classical
  let S : Set E := {x | ∀ i, x i ∈ K i}
  let f (x : E) := ∑ i, g i (x i)
  have ho : interior S = {x : E | ∀ i, x i ∈ interior (K i)} := interior_product_zone K
  have hc : IsClosed S := by
    have he : S = ⋂ i, {x : E | x i ∈ K i} := by ext x; simp [S]
    rw [he]
    exact isClosed_iInter fun i => (h i).1.isClosed.preimage
      (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i)
  have hconv : StrictConvexOn ℝ S f := by
    refine ⟨fun x hx y hy a b ha hb hab i =>
      (h i).1.strictConvexOn.convexOn.1 (hx i) (hy i) ha hb hab, ?_⟩
    intro x hx y hy hne a b ha hb hab
    have hne' : ∃ i, x i ≠ y i := by
      by_contra hn
      apply hne
      apply WithLp.ofLp_injective 2
      funext i
      exact of_not_not (fun hi => hn ⟨i, hi⟩)
    change (∑ i, g i ((a • x + b • y) i)) < a * (∑ i, g i (x i)) + b * (∑ i, g i (y i))
    simp only [PiLp.add_apply, PiLp.smul_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro i _
      exact (h i).1.strictConvexOn.convexOn.2 (hx i) (hy i) ha.le hb.le hab
    · obtain ⟨i, hi⟩ := hne'
      exact ⟨i, Finset.mem_univ i, (h i).1.strictConvexOn.2 (hx i) (hy i) hi ha hb hab⟩
  refine ⟨⟨?_, hc, hconv, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [ho]
    choose x hx using fun i => (h i).1.solid
    exact ⟨WithLp.toLp 2 x, fun i => hx i⟩
  · exact continuousOn_finsetSum _ fun i _ =>
      (h i).1.continuousOn.comp
        (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).continuousOn (fun x hx => hx i)
  · rw [ho]
    apply ContDiffOn.sum
    intro i _
    let p : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
    have hd : ContDiff ℝ 1 p := p.contDiff
    exact (h i).1.contDiffOn.comp hd.contDiffOn (fun x hx => hx i)
  · intro x hx η
    rw [ho]
    choose C hC hbound using fun i =>
      ((h i).1.isBounded_sublevel (x i) (hx i) η).exists_pos_norm_le
    apply isBounded_iff_forall_norm_le.mpr
    let R := ∑ i, (C i) ^ 2
    have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨R + 1, fun y ⟨hy, hyD⟩ => ?_⟩
    rw [separable_divergence g K (fun i => (h i).1) x y hy] at hyD
    have hy₀ (i : ι) : ‖y i‖ ≤ C i := by
      refine hbound i _ ⟨hy i, ?_⟩
      refine le_trans ?_ hyD
      exact Finset.single_le_sum (fun j _ => (h j).1.nonneg (hx j) (hy j)) (Finset.mem_univ i)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hy₀ i) 2).trans
      (by nlinarith only [hR, sq_nonneg R])
  · rw [ho]
    intro x y hy ht
    have hd (i : ι) : Tendsto (fun k => bregmanDivergence (g i) (x i) ((y k) i)) atTop (𝓝 0) :=
      (h i).1.tendsto_divergence_zero (fun k => hy k i)
        (((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).tendsto x).comp ht)
    have hs : Tendsto (fun k => ∑ i, bregmanDivergence (g i) (x i) ((y k) i)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hd i)
    exact hs.congr fun k => (separable_divergence g K (fun i => (h i).1) x (y k) (hy k)).symm
  · rw [ho]
    intro z _
    choose x hx he using fun i => (h i).2 (mem_univ (z i))
    let y : E := WithLp.toLp 2 x
    refine ⟨y, fun i => hx i, ?_⟩
    rw [separable_gradient g K (fun i => (h i).1) (fun i => hx i)]
    apply WithLp.ofLp_injective 2
    funext i
    exact he i

/-- Example 12.7.4 of [facchinei2003finite]. Coordinate entropy is
a full-range Bregman function on the nonnegative orthant. -/
theorem example_12_7_4 :
    IsFullRangeBregmanFunction (fun x : E => ∑ i, x i * Real.log (x i))
      {x : E | ∀ i, 0 ≤ x i} :=
  fullRange_separable (fun _ => scalarEntropy) (fun _ => Ici 0) (fun _ => scalarEntropy_fullRange)

/-- Example 12.7.5 of [facchinei2003finite]. The sum of entropy of
the endpoint slacks is full-range on a finite box. -/
theorem example_12_7_5 (a b : ι → ℝ) (hab : ∀ i, a i < b i) :
    IsFullRangeBregmanFunction (fun x : E => ∑ i,
      ((x i - a i) * Real.log (x i - a i) + (b i - x i) * Real.log (b i - x i)))
      {x : E | ∀ i, a i ≤ x i ∧ x i ≤ b i} :=
  fullRange_separable (fun i => scalarBoxEntropy (a i) (b i)) (fun i => Icc (a i) (b i))
    (fun i => scalarBoxEntropy_fullRange (hab i))

end FacchineiPang.Chapter12
