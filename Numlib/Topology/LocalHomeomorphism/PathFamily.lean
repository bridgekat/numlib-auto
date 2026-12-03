/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.LocalHomeomorphism.Continuation
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-!
# Continuous families of paths lifted through a local homeomorphism
-/

open Filter Metric Set Topology
open scoped unitInterval

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {f : X → Y}

/-- If the individual paths are continuous lifts and their initial values
vary continuously, the resulting family of lifts is jointly continuous. -/
theorem IsLocalHomeomorph.continuous_family_of_lifts [T2Space X]
    (hf : IsLocalHomeomorph f) {q : Z × I → Y} {p : Z × I → X}
    (hq : Continuous q) (hp : ∀ z, Continuous (fun t : I ↦ p (z, t)))
    (he : ∀ z t, f (p (z, t)) = q (z, t))
    (hinit : Continuous (fun z ↦ p (z, 0))) : Continuous p := by
  rw [continuous_iff_continuousAt]
  rintro ⟨z, t₀⟩
  let A : Set I := {t | ContinuousAt (fun w ↦ p (w, t)) z}
  have hlocal (t : I) : ∃ V ∈ 𝓝 t, ∀ r ∈ V, r ∈ A →
      ∀ s ∈ V, ContinuousAt p (z, s) := by
    obtain ⟨e, het, rfl⟩ := hf (p (z, t))
    have hq₀ : q (z, t) ∈ e.target := he z t ▸ e.map_source het
    have hq₁ := hq.continuousAt (x := (z, t)) (e.open_target.mem_nhds hq₀)
    rw [nhds_prod_eq] at hq₁
    obtain ⟨U, hU, W, hW, hUW⟩ := Filter.mem_prod_iff.mp hq₁
    have hp₁ := (hp z).continuousAt (x := t) (e.open_source.mem_nhds het)
    obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp (inter_mem hW hp₁)
    refine ⟨ball t ε, ball_mem_nhds t hε, ?_⟩
    intro r hr hrA s hs
    have hU' : U ∩ {y | p (y, r) ∈ e.source} ∈ 𝓝 z :=
      inter_mem hU (hrA (e.open_source.mem_nhds (hB hr).2))
    have hall : ∀ y ∈ U ∩ {y | p (y, r) ∈ e.source}, ∀ u ∈ ball t ε,
        e.symm (q (y, u)) = p (y, u) := by
      intro y hy u hu
      have hI : uIcc r u ⊆ ball t ε := by
        intro v hv
        change dist (v : ℝ) (t : ℝ) < ε
        change dist (r : ℝ) (t : ℝ) < ε at hr
        change dist (u : ℝ) (t : ℝ) < ε at hu
        rw [Real.dist_eq, abs_lt] at hr hu ⊢
        rcases le_total r u with hru | hur
        · rw [uIcc_of_le hru] at hv
          have hv₁ : (r : ℝ) ≤ (v : ℝ) := hv.1
          have hv₂ : (v : ℝ) ≤ (u : ℝ) := hv.2
          exact ⟨hr.1.trans_le (sub_le_sub_right hv₁ _),
            (sub_le_sub_right hv₂ _).trans_lt hu.2⟩
        · rw [uIcc_comm, uIcc_of_le hur] at hv
          have hv₁ : (u : ℝ) ≤ (v : ℝ) := hv.1
          have hv₂ : (v : ℝ) ≤ (r : ℝ) := hv.2
          exact ⟨hu.1.trans_le (sub_le_sub_right hv₁ _),
            (sub_le_sub_right hv₂ _).trans_lt hr.2⟩
      have htarget : MapsTo (fun v : I ↦ q (y, v)) (uIcc r u) e.target :=
        fun v hv ↦ hUW ⟨hy.1, (hB (hI hv)).1⟩
      have hlocalCont : ContinuousOn (fun v : I ↦ e.symm (q (y, v))) (uIcc r u) :=
        e.symm.continuousOn.comp ((hq.comp (continuous_const.prodMk continuous_id)).continuousOn)
          htarget
      refine (T2Space.isSeparatedMap (e : X → Y)).eqOn_of_comp_eqOn hf.isLocallyInjective
        isPreconnected_uIcc hlocalCont (hp y).continuousOn ?_ left_mem_uIcc ?_ right_mem_uIcc
      · intro v hv
        exact (e.right_inv (htarget hv)).trans (he y v).symm
      · exact (congrArg e.symm (he y r).symm).trans (e.left_inv hy.2)
    have htargetₛ : q (z, s) ∈ e.target := hUW ⟨mem_of_mem_nhds hU, (hB hs).1⟩
    have hc := (e.symm.continuousAt htargetₛ).comp (hq.continuousAt (x := (z, s)))
    apply hc.congr
    rw [nhds_prod_eq]
    exact mem_of_superset (prod_mem_prod hU' (isOpen_ball.mem_nhds hs))
      (fun v hv ↦ hall v.1 hv.1 v.2 hv.2)
  have hAt (t : I) (ht : ContinuousAt p (z, t)) : t ∈ A := by
    have hpair : ContinuousAt (fun w : Z ↦ (w, t)) z :=
      continuous_id.continuousAt.prodMk continuousAt_const
    exact ContinuousAt.comp (f := fun w : Z ↦ (w, t)) (g := p) (x := z) ht hpair
  have hAo : IsOpen A := isOpen_iff_mem_nhds.mpr fun t ht ↦ by
    obtain ⟨V, hV, hlocalV⟩ := hlocal t
    exact mem_of_superset hV fun s hs ↦ hAt s (hlocalV t (mem_of_mem_nhds hV) ht s hs)
  have hAc : IsClosed A := isClosed_of_closure_subset fun t ht ↦ by
    obtain ⟨V, hV, hlocalV⟩ := hlocal t
    obtain ⟨r, hrA, hrV⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually hV).exists
    exact hAt t (hlocalV r hrV hrA t (mem_of_mem_nhds hV))
  have hA : A = univ := IsClopen.eq_univ ⟨hAc, hAo⟩ ⟨0, hinit.continuousAt⟩
  obtain ⟨V, hV, hlocalV⟩ := hlocal t₀
  exact hlocalV t₀ (mem_of_mem_nhds hV) (hA.symm ▸ mem_univ t₀) t₀ (mem_of_mem_nhds hV)

/-- Continuation for each path of a continuous family gives a unique
continuous family of lifts with the specified continuous initial values. -/
theorem IsLocalHomeomorph.exists_lift_family [T2Space X] (hf : IsLocalHomeomorph f)
    {q : Z × I → Y} (hq : Continuous q) {r : Z → X} (hr : Continuous r)
    (hrq : ∀ z, f (r z) = q (z, 0))
    (hcont : ∀ z, HasPathContinuation f (fun t ↦ q (z, projIcc 0 1 zero_le_one t))) :
    ∃! p : Z × I → X, Continuous p ∧ (∀ z t, f (p (z, t)) = q (z, t)) ∧
      ∀ z, p (z, 0) = r z := by
  have hvex (z : Z) :=
    hf.exists_lift_of_hasPathContinuation
      ((hq.comp (continuous_const.prodMk continuous_projIcc)).continuousOn) (hcont z)
      (show f (r z) = q (z, projIcc 0 1 zero_le_one 0) by simpa using hrq z)
  choose v hvC hvq hv₀ _ using hvex
  let p (zt : Z × I) := v zt.1 zt.2
  have hp (z : Z) : Continuous (fun t : I ↦ p (z, t)) :=
    continuousOn_iff_continuous_domRestrict.mp (hvC z)
  have he (z : Z) (t : I) : f (p (z, t)) = q (z, t) := by
    simpa only [Function.comp_apply, projIcc_val] using hvq z t.property
  have hp₀ (z : Z) : p (z, 0) = r z := hv₀ z
  have hpcont := hf.continuous_family_of_lifts hq hp he
    (show Continuous (fun z ↦ p (z, 0)) by simpa only [hp₀] using hr)
  refine ⟨p, ⟨hpcont, he, hp₀⟩, fun w ⟨hw, hwq, hw₀⟩ ↦ ?_⟩
  funext zt
  obtain ⟨z, t⟩ := zt
  have hwz : Continuous (fun s : I ↦ w (z, s)) :=
    hw.comp (continuous_const.prodMk continuous_id)
  have eq := (T2Space.isSeparatedMap f).eq_of_comp_eq hf.isLocallyInjective hwz (hp z)
    (funext fun s ↦ (hwq z s).trans (he z s).symm) (0 : I) ((hw₀ z).trans (hp₀ z).symm)
  exact congrFun eq t
