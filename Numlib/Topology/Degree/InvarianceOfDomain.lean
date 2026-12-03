/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Int.Order.Units
import Numlib.Topology.Degree.Product

/-!
# The degree of an injection and invariance of domain

A smooth approximation to the inverse on the compact image lets one factor
an oriented quarter turn on a product domain by homotopy.
-/

open Bornology Filter Metric Set Topology
open scoped ContDiff

namespace BrouwerDegree

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "W" => EuclideanSpace ℝ (ι ⊕ ι)

private theorem exists_continuousOn_inverse_of_compact {X : Type*}
    [TopologicalSpace X] [T2Space X] [Zero X] {K : Set X} {f : X → X}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hi : InjOn f K) :
    ∃ g : X → X, ContinuousOn g (f '' K) ∧ ∀ x ∈ K, g (f x) = x := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F (x : K) : f '' K := ⟨f x, mem_image_of_mem f x.2⟩
  have hFc : Continuous F :=
    (continuousOn_iff_continuous_domRestrict.mp hf).codRestrict fun x => mem_image_of_mem f x.2
  have hFi : Function.Injective F := fun x y he =>
    Subtype.ext (hi x.2 y.2 (congrArg Subtype.val he))
  have hFs : Function.Surjective F := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let e := (isHomeomorph_iff_continuous_bijective.mpr ⟨hFc, hFi, hFs⟩).homeomorph
  let g (y : X) : X := if hy : y ∈ f '' K then (e.symm ⟨y, hy⟩).1 else 0
  refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_⟩
  · have hc : Continuous (fun y : f '' K => (e.symm y).1) :=
      continuous_subtype_val.comp e.symm.continuous
    refine hc.congr fun y => ?_
    change (e.symm y).1 = if hy : (y : X) ∈ f '' K then (e.symm ⟨y, hy⟩).1 else 0
    rw [dite_eq_left y.2]
  · intro x hx
    change (if hy : f x ∈ f '' K then (e.symm ⟨f x, hy⟩).1 else 0) = x
    rw [dite_eq_left (mem_image_of_mem f hx)]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)

private theorem value_quarterTurn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : BrouwerDegree (X × X)) {D : Set (X × X)} (hD : IsOpen D)
    (hDb : IsBounded D) {z : X × X} (hz : z ∈ D) :
    d.value (fun x => (z.2 - x.2, x.1 - z.1)) D 0 = 1 := by
  let A (p : ℝ × (X × X)) :=
    ((1 - p.1) • (p.2.1 - z.1) - p.1 • (p.2.2 - z.2),
      p.1 • (p.2.1 - z.1) + (1 - p.1) • (p.2.2 - z.2))
  have hAc : Continuous A := by unfold A; fun_prop
  have hAn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier D, A (t, x) ≠ 0 := by
    intro t _ x hx he
    let u := x.1 - z.1
    let v := x.2 - z.2
    have h₁ : (1 - t) • u - t • v = 0 := congrArg Prod.fst he
    have h₂ : t • u + (1 - t) • v = 0 := congrArg Prod.snd he
    have hpos : 0 < (1 - t)^2 + t^2 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hu : ((1 - t)^2 + t^2) • u = 0 := calc
      _ = (1 - t) • ((1 - t) • u - t • v) + t • (t • u + (1 - t) • v) := by module
      _ = 0 := by simp [h₁, h₂]
    have hv : ((1 - t)^2 + t^2) • v = 0 := calc
      _ = (1 - t) • (t • u + (1 - t) • v) - t • ((1 - t) • u - t • v) := by module
      _ = 0 := by simp [h₁, h₂]
    have hEq : x = z := Prod.ext (sub_eq_zero.mp ((smul_eq_zero.mp hu).resolve_left hpos.ne'))
      (sub_eq_zero.mp ((smul_eq_zero.mp hv).resolve_left hpos.ne'))
    exact hx.2 (hD.interior_eq.symm ▸ hEq.symm ▸ hz)
  have hId : Admissible id D z := by
    refine ⟨hD, hDb, continuous_id.continuousOn, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact hx.2 (hD.interior_eq.symm ▸ hz)
  have he := d.homotopy_invariance hD hDb hAc.continuousOn
    (continuousOn_const (c := (0 : X × X))) hAn 1 (by simp) 0 (by simp)
  have hswap : (fun x => A (1, x)) = fun x => (z.2 - x.2, x.1 - z.1) := by
    funext x
    simp [A, neg_sub]
  have hshift : (fun x => A (0, x)) = fun x => id x - z := by
    funext x
    simp [A, Prod.sub_def]
  rw [hswap, hshift, ← d.value_sub_target hId, d.normalization hD hDb hz] at he
  exact he

private theorem exists_radius_avoiding_regular_fiber {g : E → E} {p a : E} {ρ : ℝ}
    (hρ : 0 < ρ) (hgc : ContDiff ℝ 1 g) (hgr : ∀ x, g x = a → (fderiv ℝ g x).det ≠ 0) :
    ∃ r ∈ Ioo (ρ / 2) ρ, ∀ y ∈ frontier (ball p r), g y ≠ a := by
  have hfinite := finite_regular_fiber_inter_compact (isCompact_closedBall p ρ) hgc
    (fun x _ => hgr x)
  have hdist := hfinite.image (fun y => dist y p)
  have hn : ¬ Ioo (ρ / 2) ρ ⊆ (fun y => dist y p) '' (closedBall p ρ ∩ g ⁻¹' {a}) :=
    fun h => Ioo_infinite (half_lt_self hρ) (hdist.subset h)
  obtain ⟨r, hr, hrs⟩ := not_subset.mp hn
  refine ⟨r, hr, fun y hy he => hrs ?_⟩
  have hd : dist y p = r := mem_sphere.mp (frontier_ball_subset_sphere hy)
  exact ⟨y, ⟨mem_closedBall.mpr (hd.trans_le hr.2.le), he⟩, hd⟩

/-- A Euclidean degree and the degree in twice its dimension give unit degree
for every admissible injection at each target in its interior image. -/
theorem hasUnitValueOnInjective_of_product_degree (d : BrouwerDegree E) (dW : BrouwerDegree W) :
    d.HasUnitValueOnInjective := by
  intro f U p hf hi hp
  obtain ⟨a, ha, rfl⟩ := hp
  let p := f a
  obtain ⟨ρ, hρ, hρf⟩ := hf.exists_pos_le_dist_of_mem_frontier
  obtain ⟨g₀, hgc₀, hg₀⟩ := exists_continuousOn_inverse_of_compact hf.2.1.isCompact_closure
    hf.2.2.1 hi
  have hnf : f ⁻¹' ball p (ρ / 2) ∈ 𝓝[closure U] a :=
    hf.2.2.1 a (subset_closure ha) (ball_mem_nhds p (half_pos hρ))
  obtain ⟨δ, hδ, hδf⟩ := Metric.mem_nhdsWithin_iff.mp hnf
  obtain ⟨g, hgc, hgclose, hgr⟩ := exists_smooth_regularApproximation
    (hf.2.1.isCompact_closure.image_of_continuousOn hf.2.2.1) hgc₀ a hδ
  have hgcont : Continuous g := hgc.continuous
  have hgx (x : E) (hx : x ∈ closure U) : dist (g (f x)) x < δ := by
    have h := hgclose (f x) (mem_image_of_mem f hx)
    rwa [hg₀ x hx] at h
  obtain ⟨r, hr, hgfr⟩ := exists_radius_avoiding_regular_fiber hρ (hgc.of_le (by simp)) hgr
  let V := ball p r
  let D := U ×ˢ V
  have hV : IsOpen V := isOpen_ball
  have hVb : IsBounded V := isBounded_ball
  have hpV : p ∈ V := mem_ball_self ((half_pos hρ).trans hr.1)
  have hD := hf.1.prod hV
  have hDb := hf.2.1.prod hVb
  have hg : Admissible g V a := by
    refine ⟨hV, hVb, hgc.continuous.continuousOn, ?_⟩
    rintro ⟨y, hy, he⟩
    exact hgfr y hy he
  let e : W ≃L[ℝ] E × E := EuclideanSpace.sumEquivProd
  let dP := dW.conjContinuousLinearEquiv e.symm
  let z : E × E := (0, a)
  have hf' : ContinuousOn (fun q : ℝ × (E × E) => f q.2.1) (Icc 0 1 ×ˢ closure D) := by
    apply hf.2.2.1.comp (continuous_fst.comp continuous_snd).continuousOn
    intro q hq
    have hq' := hq.2
    rw [show D = U ×ˢ V from rfl, closure_prod_eq] at hq'
    exact hq'.1
  let A (q : ℝ × (E × E)) :=
    (f q.2.1 - (p + q.1 • (q.2.2 - p)), g q.2.2)
  have hA : ContinuousOn A (Icc 0 1 ×ˢ closure D) := by
    exact (hf'.sub (by fun_prop)).prodMk (by fun_prop)
  have hAn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier D, A (t, x) ≠ z := by
    intro t ht x hx he
    change x ∈ frontier (U ×ˢ V) at hx
    rw [frontier_prod_eq] at hx
    rcases hx with hx | hx
    · exact hgfr x.2 hx.2 (congrArg Prod.snd he)
    · have hEq : f x.1 = p + t • (x.2 - p) := sub_eq_zero.mp (congrArg Prod.fst he)
      have hdist : dist (f x.1) p = t * dist x.2 p := by
        rw [hEq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht.1, dist_eq_norm]
      have hy : dist x.2 p ≤ r := closure_ball_subset_closedBall hx.2
      exact hr.2.not_ge ((hρf _ hx.1).trans (hdist.le.trans
        ((mul_le_of_le_one_left dist_nonneg ht.2).trans hy)))
  let B (q : ℝ × (E × E)) :=
    (f q.2.1 - q.2.2, q.2.1 + (1 - q.1) • (g q.2.2 - q.2.1))
  have hB : ContinuousOn B (Icc 0 1 ×ˢ closure D) := by
    exact (hf'.sub (by fun_prop)).prodMk (by fun_prop)
  have hBn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier D, B (t, x) ≠ z := by
    intro t ht x hx he
    have hxy : f x.1 = x.2 := sub_eq_zero.mp (congrArg Prod.fst he)
    have hxC : x.1 ∈ closure U := by
      have hc := frontier_subset_closure hx
      change x ∈ closure (U ×ˢ V) at hc
      rw [closure_prod_eq] at hc
      exact hc.1
    have hEq : x.1 + (1 - t) • (g x.2 - x.1) = a := congrArg Prod.snd he
    have hdist : dist x.1 a = (1 - t) * dist (g x.2) x.1 := by
      rw [dist_comm x.1 a, ← hEq, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2), dist_eq_norm]
    have hxδ : dist x.1 a < δ := hdist.trans_lt
      ((mul_le_of_le_one_left dist_nonneg (by linarith only [ht.1])).trans_lt
        (hxy ▸ hgx x.1 hxC))
    have hy : dist x.2 p < ρ / 2 := hxy ▸ hδf ⟨hxδ, hxC⟩
    change x ∈ frontier (U ×ˢ V) at hx
    rw [frontier_prod_eq] at hx
    rcases hx with hx | hx
    · exact (hr.1.trans_le (mem_sphere.mp (frontier_ball_subset_sphere hx.2)).symm.le).not_gt hy
    · apply (hρf _ hx.1).not_gt
      rw [hxy]
      exact hy.trans (half_lt_self hρ)
  let C (q : ℝ × (E × E)) :=
    (p + (1 - q.1) • (f q.2.1 - p) - q.2.2, q.2.1)
  have hC : ContinuousOn C (Icc 0 1 ×ˢ closure D) := by
    exact ((continuousOn_const.add ((by fun_prop : ContinuousOn (fun q : ℝ × (E × E) =>
      1 - q.1) _).smul (hf'.sub continuousOn_const))).sub (by fun_prop)).prodMk (by fun_prop)
  have hCn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier D, C (t, x) ≠ z := by
    intro t _ x hx he
    have hx₁ : x.1 = a := congrArg Prod.snd he
    have hx₂ : x.2 = p := by
      have hh : p + (1 - t) • (f x.1 - p) - x.2 = 0 := congrArg Prod.fst he
      simpa [hx₁, p, sub_eq_zero, eq_comm] using hh
    exact hx.2 (hD.interior_eq.symm ▸ show x ∈ D from ⟨hx₁ ▸ ha, hx₂ ▸ hpV⟩)
  have heA := dP.homotopy_invariance hD hDb hA (continuousOn_const (c := z))
    hAn 0 (by simp) 1 (by simp)
  have heB := dP.homotopy_invariance hD hDb hB (continuousOn_const (c := z))
    hBn 0 (by simp) 1 (by simp)
  have heC := dP.homotopy_invariance hD hDb hC (continuousOn_const (c := z))
    hCn 0 (by simp) 1 (by simp)
  have hchain : dP.value (fun x => (f x.1 - p, g x.2)) D z =
      dP.value (fun x => (p - x.2, x.1)) D z := by
    calc
      _ = dP.value (fun x => (f x.1 - x.2, g x.2)) D z := by simpa [A] using heA
      _ = dP.value (fun x => (f x.1 - x.2, x.1)) D z := by simpa [B] using heB
      _ = _ := by simpa [C] using heC
  have hfinish : Admissible (fun x : E × E => (p - x.2, x.1)) D z := by
    refine ⟨hD, hDb, by fun_prop, ?_⟩
    rintro ⟨x, hx, he⟩
    exact hCn 1 (by simp) x hx (by simpa [C] using he)
  have hfinal : dP.value (fun x => (p - x.2, x.1)) D z = 1 := by
    rw [dP.value_sub_target hfinish]
    simpa [z, Prod.sub_def] using value_quarterTurn dP hD hDb (z := (a, p)) ⟨ha, hpV⟩
  have hf₀ : Admissible (fun x => f x - p) U 0 := by
    refine ⟨hf.1, hf.2.1, hf.2.2.1.sub continuousOn_const, ?_⟩
    rintro ⟨x, hx, he⟩
    exact hf.2.2.2 ⟨x, hx, sub_eq_zero.mp he⟩
  have hpEq := value_prodMap d d dW hf₀ hg
  have hprod : d.value f U p * d.value g V a = 1 := by
    rw [d.value_sub_target hf]
    change dP.value (fun x => (f x.1 - p, g x.2)) D z = _ at hpEq
    rw [← hpEq, hchain, hfinal]
  exact Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr ⟨d.value g V a, hprod.symm⟩)

/-- Invariance of domain in Euclidean space, from degrees in the space and
its Cartesian square. -/
theorem isOpen_image_of_injOn_of_product_degree (d : BrouwerDegree E) (dW : BrouwerDegree W)
    {f : E → E} {U : Set E} (hU : IsOpen U) (hf : ContinuousOn f U) (hi : InjOn f U) :
    IsOpen (f '' U) := by
  apply Metric.isOpen_iff.mpr
  rintro p ⟨a, ha, rfl⟩
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU a ha
  let V := ball a (ρ / 2)
  have hV : IsOpen V := isOpen_ball
  have haV : a ∈ V := mem_ball_self (half_pos hρ)
  have hVU : closure V ⊆ U := closure_ball_subset_closedBall.trans
    ((closedBall_subset_ball (half_lt_self hρ)).trans hρU)
  have hadm : Admissible f V (f a) := by
    refine ⟨hV, isBounded_ball, hf.mono hVU, ?_⟩
    rintro ⟨x, hx, he⟩
    have hxEq := hi (hVU hx.1) ha he
    exact hx.2 (hV.interior_eq.symm ▸ hxEq.symm ▸ haV)
  obtain ⟨ε, hε, hεf⟩ := hadm.exists_pos_le_dist_of_mem_frontier
  have hunit := hasUnitValueOnInjective_of_product_degree d dW hadm
    (hi.mono hVU) (mem_image_of_mem f haV)
  have hne : d.value f V (f a) ≠ 0 := by rcases hunit with h | h <;> simp [h]
  refine ⟨ε, hε, fun q hq => ?_⟩
  have hqf (x : E) (hx : x ∈ frontier V) : dist (f a) q < dist (f x) (f a) := by
    rw [dist_comm (f a) q]
    exact (mem_ball.mp hq).trans_le (hεf x hx)
  have hqadm : Admissible f V q := by
    refine ⟨hadm.1, hadm.2.1, hadm.2.2.1, ?_⟩
    rintro ⟨x, hx, rfl⟩
    have hlt := hqf x hx
    rw [dist_comm (f a) (f x)] at hlt
    exact (lt_irrefl _) hlt
  exact image_mono (subset_closure.trans hVU)
    (d.exists_preimage_of_value_ne_zero hqadm ((d.value_eq_at_nearby_target hadm hqf) ▸ hne))

end BrouwerDegree
