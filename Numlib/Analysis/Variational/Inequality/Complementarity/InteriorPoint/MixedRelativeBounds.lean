/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.EquiProper
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Compact target bounds for monotone mixed complementarity graphs
-/

open Set Filter Metric Bornology InnerProductSpace Complementarity
open scoped RealInnerProductSpace Topology

namespace Complementarity.InteriorPoint

variable {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z]

local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × Z
local notation "W" => WithLp 2 (V × Z)
local notation "P" => interior (domain ι Z)

/-- The implicit residual obtained by introducing a slack for the first
block of a mixed complementarity graph. -/
noncomputable def mixedGraphField (f : V × Z → V) (g : V × Z → Z) (p : E) : W :=
  WithLp.toLp 2 (f (p.1, p.2.2) - p.2.1, g (p.1, p.2.2))

set_option maxHeartbeats 500000 in
-- Subsequential limits involve projections of nested normed products.
/-- For a monotone mixed complementarity graph, compact subsets of the
convex hull of the open positive field range bound the free block. -/
theorem isFreeBlockCoerciveOver_mixedGraph {f : V × Z → V} {g : V × Z → Z}
    (hm : ∀ p q : V × Z, p.1 ∈ nonnegOrthant ι → q.1 ∈ nonnegOrthant ι →
      0 ≤ ⟪p.1 - q.1, f p - f q⟫ + ⟪p.2 - q.2, g p - g q⟫)
    (ho : IsOpenMap (Set.domRestrict P (mixedGraphField f g))) :
    IsFreeBlockCoerciveOver (mixedGraphField f g)
      (convexHull ℝ (positiveFieldRange (mixedGraphField f g))) := by
  let H := mixedGraphField f g
  intro K hK hKS R
  rw [isBounded_iff_forall_norm_le]
  by_contra! hcontra
  choose p hp hpBig using fun k : ℕ => hcontra (max R ((k : ℝ) + 1))
  have hpair (k : ℕ) : ‖((p k).1, (p k).2.1)‖ ≤ R := (hp k).2.1
  have hzBig (k : ℕ) : (k : ℝ) + 1 < ‖(p k).2.2‖ := by
    by_contra! hz
    apply (hpBig k).not_ge
    exact max_le
      (((le_max_left _ _).trans (hpair k)).trans (le_max_left _ _))
      (max_le (((le_max_right _ _).trans (hpair k)).trans (le_max_left _ _))
        (hz.trans (le_max_right _ _)))
  let e (k : ℕ) := ‖(p k).2.2‖⁻¹ • (p k).2.2
  have he (k : ℕ) : e k ∈ sphere (0 : Z) 1 := by
    rw [mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp
      ((by positivity : (0 : ℝ) ≤ (k : ℝ) + 1).trans_lt (hzBig k)))
  let S := K ×ˢ (closedBall (0 : V × V) R ×ˢ sphere (0 : Z) 1)
  have hS : IsCompact S := hK.prod ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))
  let u (k : ℕ) : W × (V × V) × Z := (H (p k), ((p k).1, (p k).2.1), e k)
  have hu (k : ℕ) : u k ∈ S := ⟨(hp k).2.2, mem_closedBall_zero_iff.mpr (hpair k), he k⟩
  obtain ⟨b, hb, φ, hφ, ht⟩ := hS.tendsto_subseq hu
  let a (k : ℕ) := p (φ k)
  let d : Z := b.2.2
  have hd : ‖d‖ = 1 := by
    have he' : d ∈ sphere (0 : Z) 1 := hb.2.2
    simpa only [mem_sphere, dist_zero_right] using he'
  change Tendsto (fun k => u (φ k)) atTop (𝓝 b) at ht
  have htH : Tendsto (fun k => H (a k)) atTop (𝓝 b.1) :=
    (continuous_fst.tendsto b).comp ht
  have htx : Tendsto (fun k => (a k).1) atTop (𝓝 b.2.1.1) :=
    ((continuous_fst.comp (continuous_fst.comp continuous_snd)).tendsto b).comp ht
  have hty : Tendsto (fun k => (a k).2.1) atTop (𝓝 b.2.1.2) :=
    ((continuous_snd.comp (continuous_fst.comp continuous_snd)).tendsto b).comp ht
  have hte : Tendsto (fun k => e (φ k)) atTop (𝓝 d) :=
    ((continuous_snd.comp continuous_snd).tendsto b).comp ht
  have hc₁ : Continuous (WithLp.fst : W → V) := WithLp.continuous_fst 2 V Z
  have hc₂ : Continuous (WithLp.snd : W → Z) := WithLp.continuous_snd 2 V Z
  have htf : Tendsto (fun k => f ((a k).1, (a k).2.2)) atTop (𝓝 (b.1.fst + b.2.1.2)) := by
    have ht' : Tendsto (fun k => f ((a k).1, (a k).2.2) - (a k).2.1) atTop (𝓝 b.1.fst) :=
      (hc₁.tendsto b.1).comp htH
    simpa only [sub_add_cancel] using ht'.add hty
  have htg : Tendsto (fun k => g ((a k).1, (a k).2.2)) atTop (𝓝 b.1.snd) :=
    (hc₂.tendsto b.1).comp htH
  let r (k : ℕ) : ℝ := ‖(a k).2.2‖⁻¹
  have hr : Tendsto r atTop (𝓝 0) := by
    have ht' : Tendsto (fun k => ‖(p k).2.2‖) atTop atTop :=
      tendsto_atTop_mono (fun k => (le_add_of_nonneg_right zero_le_one).trans (hzBig k).le)
        tendsto_natCast_atTop_atTop
    exact (ht'.comp hφ.tendsto_atTop).inv_tendsto_atTop
  have hsupp (q : V × Z) (hq : q.1 ∈ nonnegOrthant ι) :
      ⟪d, g q⟫ ≤ ⟪d, b.1.snd⟫ := by
    have hsmall : Tendsto (fun k => r k * ⟪(a k).1 - q.1, f ((a k).1, (a k).2.2) - f q⟫)
        atTop (𝓝 0) := by
      simpa only [zero_mul] using hr.mul
        ((htx.sub tendsto_const_nhds).inner (htf.sub tendsto_const_nhds))
    have hrest : Tendsto (fun k => r k • ((a k).2.2 - q.2)) atTop (𝓝 d) := by
      simpa only [smul_sub, zero_smul, sub_zero] using hte.sub (hr.smul_const q.2)
    have hconst : Tendsto (fun _ : ℕ => g q) atTop (𝓝 (g q)) := tendsto_const_nhds
    have hlim := hsmall.add (hrest.inner (htg.sub hconst))
    have hzero : 0 ≤ 0 + ⟪d, b.1.snd - g q⟫ :=
      ge_of_tendsto' hlim fun k => by
        have hmono := hm ((a k).1, (a k).2.2) q (hp (φ k)).1.1 hq
        rw [real_inner_smul_left, ← mul_add]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hmono
    rwa [zero_add, inner_sub_right, sub_nonneg] at hzero
  let L : W →ₗ[ℝ] Z := (LinearMap.snd ℝ V Z).comp (WithLp.linearEquiv 2 ℝ (V × Z)).toLinearMap
  let T := L '' positiveFieldRange H
  have hoH : IsOpen (positiveFieldRange H) := by
    simpa only [positiveFieldRange, H, image_univ, range_domRestrict] using ho univ isOpen_univ
  have hoL : IsOpenMap L := isOpenMap_snd.comp (WithLp.homeomorphProd 2 V Z).isOpenMap
  have hT : IsOpen (convexHull ℝ T) := (hoL _ hoH).convexHull
  have hbT : b.1.snd ∈ convexHull ℝ T := by
    change b.1.snd ∈ convexHull ℝ (Set.image L (positiveFieldRange H))
    rw [← L.image_convexHull]
    exact ⟨b.1, hKS hb.1, rfl⟩
  have hh : convexHull ℝ T ⊆ {w | ⟪d, w⟫ ≤ ⟪d, b.1.snd⟫} := by
    apply convexHull_min
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact hsupp (v.1, v.2.2) (interior_subset hv).1
    · exact convex_halfSpace_le (innerSL ℝ d).toLinearMap.isLinear _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hT _ hbT
  have hn : b.1.snd + (ε / 2) • d ∈ convexHull ℝ T := hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hε), hd, mul_one]
    linarith only [hε])
  have hineq := hh hn
  change ⟪d, b.1.snd + (ε / 2) • d⟫ ≤ ⟪d, b.1.snd⟫ at hineq
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hd] at hineq
  linarith only [hineq, hε]

end Complementarity.InteriorPoint
