/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Trace.Data
import Mathlib.Analysis.Convex.Star

/-!
# Finite star-shaped covers of bounded Lipschitz domains

In a Lipschitz graph chart, a sufficiently narrow cylinder has a band of centers above the graph.
The vertical rise from any point of the epigraph to a center dominates the variation of the graph
along the horizontal segment. Compactness gives finitely many such chart neighborhoods and interior
balls.
-/

open Set TopologicalSpace Metric
open scoped NNReal

noncomputable section

namespace EuclideanSpace

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin (d + 1))
local notation "V'" => EuclideanSpace ℝ (Fin d)
local notation "last" => Fin.last d

private theorem le_graph_add_mul_dist {g : V' → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (x y : V') : g x ≤ g y + (K : ℝ) * dist x y := by
  have h := hg.dist_le_mul x y
  rw [Real.dist_eq] at h
  linarith only [h, le_abs_self (g x - g y)]

private theorem exists_graphWindow_starShaped {g : V' → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (p : V) (hp : p last = g (init p)) {r : ℝ} (hr : 0 < r) :
    ∃ W : Set V, IsOpen W ∧ p ∈ W ∧ W ⊆ Metric.ball p r ∧
      ∃ c : V, ∃ ρ > 0, Metric.ball c ρ ⊆ W ∩ epigraph g ∧
        ∀ z ∈ Metric.ball c ρ, StarConvex ℝ z (W ∩ epigraph g) := by
  let δ := r / (8 * ((K : ℝ) + 1))
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hden : 0 < 8 * ((K : ℝ) + 1) := by linarith
  have hδ : 0 < δ := div_pos hr hden
  have hδ' : δ * (8 * ((K : ℝ) + 1)) = r := div_mul_cancel₀ _ hden.ne'
  have hδr : δ ≤ r / 8 := by nlinarith [mul_nonneg hK hδ.le]
  have hδK : (K : ℝ) * δ ≤ r / 8 := by nlinarith [hδ.le]
  let H := Metric.ball (init p) δ
  let J := Ioo (p last - 3 * r / 4) (p last + 3 * r / 4)
  let L := EuclideanSpace.proj (𝕜 := ℝ) last
  let W : Set V := (init ⁻¹' H) ∩ (L ⁻¹' J)
  have hW : IsOpen W := (Metric.isOpen_ball.preimage continuous_init).inter
    (isOpen_Ioo.preimage L.continuous)
  have hpW : p ∈ W := ⟨Set.mem_preimage.2 (Metric.mem_ball_self hδ), by
    change p last - 3 * r / 4 < p last ∧ p last < p last + 3 * r / 4
    constructor <;> linarith⟩
  have hWconv : Convex ℝ W :=
    ((convex_ball (init p) δ).linear_preimage initL.toLinearMap).inter
      ((convex_Ioo _ _).linear_preimage L.toLinearMap)
  have hWr : W ⊆ Metric.ball p r := by
    intro x hx
    have hh : ‖init x - init p‖ < δ := by
      have h := Metric.mem_ball.mp (Set.mem_preimage.1 hx.1)
      rwa [dist_eq_norm] at h
    have hv : |x last - p last| < 3 * r / 4 := by
      have hv' : p last - 3 * r / 4 < x last ∧ x last < p last + 3 * r / 4 := hx.2
      exact abs_lt.2 ⟨by linarith only [hv'.1], by linarith only [hv'.2]⟩
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖x - p‖ = ‖snocLast (init x - init p) (x last - p last)‖ := by
        rw [← init_sub, ← PiLp.sub_apply, snocLast_init_last]
      _ ≤ ‖init x - init p‖ + |x last - p last| := norm_snocLast_le _ _
      _ < r := by linarith
  let C := W ∩ {z : V | p last + r / 2 < z last}
  have hCopen : IsOpen C := hW.inter (isOpen_lt continuous_const L.continuous)
  let c := snocLast (init p) (p last + 5 * r / 8)
  have hc : c ∈ C := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change init c ∈ H
      rw [show init c = init p from init_snocLast _ _]
      exact Metric.mem_ball_self hδ
    · change p last - 3 * r / 4 < c last ∧ c last < p last + 3 * r / 4
      rw [show c last = p last + 5 * r / 8 from snocLast_apply_last _ _]
      exact ⟨by linarith, by linarith⟩
    · change p last + r / 2 < c last
      rw [show c last = p last + 5 * r / 8 from snocLast_apply_last _ _]
      linarith
  obtain ⟨ρ, hρ, hρC⟩ := Metric.isOpen_iff.1 hCopen c hc
  have hgraph (x : V) (hx : x ∈ W) : g (init x) ≤ p last + (K : ℝ) * δ := by
    rw [hp]
    exact (le_graph_add_mul_dist hg _ _).trans
      (add_le_add_right
        (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp (Set.mem_preimage.1 hx.1)).le hK) _)
  refine ⟨W, hW, hpW, hWr, c, ρ, hρ, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hzC := hρC hz
    refine ⟨hzC.1, ?_⟩
    change g (init z) < z last
    have hh : p last + r / 2 < z last := hzC.2
    linarith only [hgraph z hzC.1, hδK, hr, hh]
  · have hzC := hρC hz
    intro x hx a b ha hb hab
    refine ⟨hWconv hzC.1 hx.1 ha hb hab, ?_⟩
    have hhigh : g (init x) + (K : ℝ) * (2 * δ) < z last := by
      have hh : p last + r / 2 < z last := hzC.2
      linarith only [hgraph x hx.1, hδK, hr, hh]
    have hdist : dist (init z) (init x) ≤ 2 * δ := by
      have hz' := Metric.mem_ball.mp (Set.mem_preimage.1 hzC.1.1)
      have hx' := Metric.mem_ball.mp (Set.mem_preimage.1 hx.1.1)
      exact (dist_triangle_right _ _ (init p)).trans (by linarith only [hz', hx'])
    have he : dist (init (a • z + b • x)) (init x) = a * dist (init z) (init x) := by
      have hb' : b = 1 - a := by linarith
      rw [dist_eq_norm, dist_eq_norm, init_add, init_smul, init_smul]
      have hv : a • init z + b • init x - init x = a • (init z - init x) := by
        rw [hb']
        module
      rw [hv, norm_smul, Real.norm_of_nonneg ha]
    have hbound : g (init (a • z + b • x)) ≤ g (init x) + a * ((K : ℝ) * (2 * δ)) := by
      apply (le_graph_add_mul_dist hg _ _).trans
      rw [he]
      have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hK) ha
      linarith only [hle]
    have hbelow : g (init x) < x last := hx.2
    change g (init (a • z + b • x)) < (a • z + b • x) last
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    apply hbound.trans_lt
    rcases lt_or_eq_of_le ha with hap | haz
    · nlinarith only [mul_lt_mul_of_pos_left hhigh hap,
        mul_le_mul_of_nonneg_left hbelow.le hb, congrArg (fun t : ℝ ↦ t * g (init x)) hab]
    · have hb' : b = 1 := by linarith
      simpa only [← haz, hb', zero_mul, zero_add, add_zero, one_mul] using hbelow

end EuclideanSpace

namespace IsBoundaryGraphAt

open EuclideanSpace
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin (d + 1))
local notation "V'" => EuclideanSpace ℝ (Fin d)

/-- Every ball of positive radius around a Lipschitz boundary point contains an open neighborhood
of that point whose intersection with the domain is star-shaped with respect to a ball. -/
theorem exists_starShaped_neighborhood_subset_ball {Ω : Set V} (hΩ : IsOpen Ω) {x : V}
    (hx : x ∈ frontier Ω) {r : ℝ} (hr : 0 < r)
    (hgraph : IsBoundaryGraphAt {g : V' → ℝ | ∃ K, LipschitzWith K g} Ω x r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧ U ⊆ Metric.ball x ε ∧
      ∃ c : V, ∃ ρ > 0, Metric.ball c ρ ⊆ Ω ∩ U ∧
        ∀ y ∈ Metric.ball c ρ, StarConvex ℝ y (Ω ∩ U) := by
  obtain ⟨T, g, ⟨K, hK⟩, h⟩ := hgraph
  have hcent := last_eq_of_mem_frontier hK.continuous hΩ hx hr h
  obtain ⟨W, hW, hxW, hWr, c, ρ, hρ, hball, hstar⟩ :=
    EuclideanSpace.exists_graphWindow_starShaped hK (T x) hcent (lt_min hr hε)
  let U := T ⁻¹' W
  have hUball : U ⊆ Metric.ball x (min r ε) := by
    intro z hz
    simpa only [Metric.mem_ball, T.dist_map] using hWr hz
  have heq : Ω ∩ U = T ⁻¹' (W ∩ epigraph g) := by
    ext z
    have hb (hz : z ∈ U) : z ∈ Metric.ball x r :=
      Metric.ball_subset_ball (min_le_left r ε) (hUball hz)
    constructor
    · rintro ⟨hz, hzW⟩
      have hz' : z ∈ Ω ∩ Metric.ball x r := ⟨hz, hb hzW⟩
      rw [h] at hz'
      exact ⟨hzW, hz'.2⟩
    · rintro ⟨hzW, hz⟩
      have hz' : z ∈ Ω ∩ Metric.ball x r := by
        rw [h]
        exact ⟨hb hzW, hz⟩
      exact ⟨hz'.1, hzW⟩
  have hTb (z : V) (hz : z ∈ Metric.ball (T.symm c) ρ) : T z ∈ Metric.ball c ρ := by
    simpa only [Metric.mem_ball, ← T.dist_map z (T.symm c), T.apply_symm_apply] using hz
  have hUε := hUball.trans (Metric.ball_subset_ball (min_le_right r ε))
  refine ⟨U, hW.preimage T.continuous, hxW, hUε, T.symm c, ρ, hρ, ?_, ?_⟩
  · intro z hz
    rw [heq]
    exact hball (hTb z hz)
  · intro z hz
    rw [heq]
    exact (hstar (T z) (hTb z hz)).affine_preimage T.toAffineEquiv.toAffineMap

/-- A Lipschitz graph chart has an open neighborhood whose intersection with the domain is
star-shaped with respect to a ball. -/
theorem exists_starShaped_neighborhood {Ω : Set V} (hΩ : IsOpen Ω) {x : V}
    (hx : x ∈ frontier Ω) {r : ℝ} (hr : 0 < r)
    (hgraph : IsBoundaryGraphAt {g : V' → ℝ | ∃ K, LipschitzWith K g} Ω x r) :
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧ ∃ c : V, ∃ ρ > 0, Metric.ball c ρ ⊆ Ω ∩ U ∧
      ∀ y ∈ Metric.ball c ρ, StarConvex ℝ y (Ω ∩ U) := by
  obtain ⟨U, hU, hxU, _, hstar⟩ := hgraph.exists_starShaped_neighborhood_subset_ball hΩ hx hr hr
  exact ⟨U, hU, hxU, hstar⟩

end IsBoundaryGraphAt

namespace IsLipschitzDomain

open EuclideanSpace
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin (d + 1))

/-- A bounded Lipschitz domain admits a finite open cover by subdomains
that are star-shaped with respect to interior balls. -/
theorem exists_finite_starShapedCover {Ω : Set V} (hΩ : IsLipschitzDomain Ω)
    (hbounded : Bornology.IsBounded Ω) :
    ∃ (ι : Type) (_ : Finite ι) (D : ι → Opens V), (∀ i, (D i : Set V) ⊆ Ω) ∧
      (⋃ i, (D i : Set V)) = Ω ∧
      ∀ i, ∃ c : V, ∃ r > 0, Metric.ball c r ⊆ (D i : Set V) ∧
        ∀ y ∈ Metric.ball c r, StarConvex ℝ y (D i : Set V) := by
  have hloc (x : closure Ω) :
      ∃ U : Set V, IsOpen U ∧ x.val ∈ U ∧ ∃ c : V, ∃ r > 0, Metric.ball c r ⊆ Ω ∩ U ∧
        ∀ y ∈ Metric.ball c r, StarConvex ℝ y (Ω ∩ U) := by
    by_cases hx : x.val ∈ Ω
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ.1 x.val hx
      have he : Ω ∩ Metric.ball x.val r = Metric.ball x.val r :=
        inter_eq_right.2 hball
      refine ⟨Metric.ball x.val r, Metric.isOpen_ball, Metric.mem_ball_self hr,
        x.val, r, hr, ?_, ?_⟩
      · rw [he]
      · rw [he]
        exact fun y hy ↦ (convex_ball _ _).starConvex hy
    · have hxF : x.val ∈ frontier Ω := ⟨x.property, fun h ↦ hx (interior_subset h)⟩
      obtain ⟨r, hr, hgraph⟩ := hΩ.2 x.val hxF
      exact hgraph.exists_starShaped_neighborhood hΩ.1 hxF hr
  choose U hU hxU c r hr hball hstar using hloc
  have hcover : closure Ω ⊆ ⋃ x : closure Ω, U x :=
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hbounded.isCompact_closure.elim_finite_subcover U hU hcover
  let D (i : (s : Set (closure Ω))) : Opens V := ⟨Ω ∩ U i, hΩ.1.inter (hU i)⟩
  refine ⟨_, inferInstance, D, fun _ ↦ inter_subset_left, ?_, ?_⟩
  · apply Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left)
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hs (subset_closure hx))
    obtain ⟨his, hxi⟩ := mem_iUnion.1 hi
    exact mem_iUnion.2 ⟨⟨i, his⟩, hx, hxi⟩
  · intro i
    exact ⟨c i, r i, hr i, hball i, hstar i⟩

end IsLipschitzDomain
