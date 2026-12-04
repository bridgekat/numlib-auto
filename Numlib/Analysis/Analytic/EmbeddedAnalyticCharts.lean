/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local graph charts for embedded analytic strata
-/

open Filter Set
open scoped Topology

namespace RealAnalyticGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- An embedded analytic chart through the set germ with a specified coordinate dimension. -/
def HasEmbeddedAnalyticChartAtWithDimension (S : Set E) (x : E) (n : ℕ) : Prop :=
  ∃ (π : E →L[ℝ] Coordinates n) (g : Coordinates n → E),
    AnalyticAt ℝ g (π x) ∧ (∀ᶠ y in 𝓝 (π x), π (g y) = y) ∧
      ∀ᶠ z in 𝓝 x, z ∈ S ↔ g (π z) = z

/-- A local analytic graph chart is an analytic section of a linear coordinate
projection whose graph agrees locally with the given set. -/
def HasEmbeddedAnalyticChartAt (S : Set E) (x : E) : Prop :=
  ∃ n : ℕ, HasEmbeddedAnalyticChartAtWithDimension S x n

/-- An embedded analytic set has a local analytic graph chart at each of its points.
The chart dimension can vary across components. -/
def IsEmbeddedAnalytic (S : Set E) : Prop :=
  ∀ x ∈ S, HasEmbeddedAnalyticChartAt S x

/-- A function has ambient analytic extensions near each point of its domain,
with agreement on the domain near that point. -/
def HasAnalyticGermsOn (f : E → F) (S : Set E) : Prop :=
  ∀ x ∈ S, ∃ g : E → F, AnalyticAt ℝ g x ∧ g x = f x ∧ f =ᶠ[𝓝[S] x] g

/-- Analytic graph charts only depend on the set germ. -/
theorem HasEmbeddedAnalyticChartAt.congr {S T : Set E} {x : E}
    (h : HasEmbeddedAnalyticChartAt S x) (he : S =ᶠ[𝓝 x] T) :
    HasEmbeddedAnalyticChartAt T x := by
  obtain ⟨n, π, g, hg, hπ, hS⟩ := h
  refine ⟨n, π, g, hg, hπ, ?_⟩
  filter_upwards [he, hS] with z hz hs
  exact (Iff.of_eq hz).symm.trans hs

/-- An open subset admits an analytic chart of the full ambient dimension. -/
theorem _root_.IsOpen.hasEmbeddedAnalyticChartAtWithDimension [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsOpen S) {x : E} (hx : x ∈ S) :
    HasEmbeddedAnalyticChartAtWithDimension S x (Module.finrank ℝ E) := by
  let e : E ≃L[ℝ] Coordinates (Module.finrank ℝ E) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Coordinates])
  refine ⟨e.toContinuousLinearMap, e.symm, e.symm.toContinuousLinearMap.analyticAt _,
    Eventually.of_forall e.apply_symm_apply, ?_⟩
  filter_upwards [hS.mem_nhds hx] with z hz
  exact iff_of_true hz (e.symm_apply_apply z)

/-- An open subset inherits embedded analytic charts. -/
theorem _root_.IsOpen.isEmbeddedAnalytic [FiniteDimensional ℝ E] {S : Set E} (hS : IsOpen S) :
    IsEmbeddedAnalytic S :=
  fun _ hx => ⟨_, hS.hasEmbeddedAnalyticChartAtWithDimension hx⟩

/-- Restriction to an ambient open set preserves the embedded analytic charts. -/
theorem IsEmbeddedAnalytic.inter_isOpen {S U : Set E} (hS : IsEmbeddedAnalytic S)
    (hU : IsOpen U) : IsEmbeddedAnalytic (S ∩ U) := by
  intro x hx
  apply (hS x hx.1).congr
  filter_upwards [hU.mem_nhds hx.2] with z hz
  exact propext ⟨fun h ↦ ⟨h, hz⟩, fun h ↦ h.1⟩

/-- Taking a product with a full finite-dimensional space adds its dimension
to an embedded analytic chart. -/
theorem HasEmbeddedAnalyticChartAtWithDimension.prod_univ [FiniteDimensional ℝ F]
    {S : Set E} {x : E} {n : ℕ} (hS : HasEmbeddedAnalyticChartAtWithDimension S x n)
    (t : F) :
    HasEmbeddedAnalyticChartAtWithDimension (S ×ˢ (univ : Set F)) (x, t)
      (n + Module.finrank ℝ F) := by
  obtain ⟨π, g, hg, hπ, hgraph⟩ := hS
  let e : (Coordinates n × F) ≃L[ℝ] Coordinates (n + Module.finrank ℝ F) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Coordinates, Module.finrank_prod])
  let P := e.toContinuousLinearMap.comp (π.prodMap (ContinuousLinearMap.id ℝ F))
  let G (y : Coordinates (n + Module.finrank ℝ F)) : E × F :=
    (g (e.symm y).1, (e.symm y).2)
  have hP (z : E × F) : P z = e (π z.1, z.2) := rfl
  have hGe (z : Coordinates n × F) : G (e z) = (g z.1, z.2) := by
    simp only [G, e.symm_apply_apply]
  have heInv : AnalyticAt ℝ e.symm (P (x, t)) := e.symm.toContinuousLinearMap.analyticAt _
  have hG : AnalyticAt ℝ G (P (x, t)) := by
    have hG₀ : AnalyticAt ℝ (fun z : Coordinates n × F ↦ (g z.1, z.2)) (π x, t) :=
      (hg.fun_comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
    exact hG₀.fun_comp_of_eq heInv (by rw [hP, e.symm_apply_apply])
  have hInv₀ : e.symm (P (x, t)) = (π x, t) := by rw [hP, e.symm_apply_apply]
  have hfst : Tendsto (fun z ↦ (e.symm z).1) (𝓝 (P (x, t))) (𝓝 (π x)) := by
    simpa only [Function.comp_def, hInv₀] using
      (continuous_fst.comp e.symm.continuous).continuousAt.tendsto (x := P (x, t))
  refine ⟨P, G, hG, ?_, ?_⟩
  · filter_upwards [hfst.eventually hπ] with z hz
    rw [← e.apply_symm_apply z, hGe, hP]
    exact congrArg e (Prod.ext hz rfl)
  · have ht : Tendsto (Prod.fst : E × F → E) (𝓝 (x, t)) (𝓝 x) :=
      continuous_fst.continuousAt
    filter_upwards [ht.eventually hgraph] with z hz
    rcases z with ⟨z, w⟩
    simpa only [hP, hGe, Prod.mk.injEq, mem_prod, mem_univ, and_true] using hz

/-- Taking the product with a full finite-dimensional normed space preserves
embedded analytic charts. -/
theorem IsEmbeddedAnalytic.prod_univ [FiniteDimensional ℝ F] {S : Set E}
    (hS : IsEmbeddedAnalytic S) : IsEmbeddedAnalytic (S ×ˢ (univ : Set F)) := by
  rintro ⟨x, t⟩ hx
  obtain ⟨n, hn⟩ := hS x hx.1
  exact ⟨_, hn.prod_univ t⟩

/-- A graph given by local analytic extensions has the chart dimension
of its base. -/
theorem HasEmbeddedAnalyticChartAtWithDimension.graphOn {S : Set E} {x : E} {n : ℕ}
    (hS : HasEmbeddedAnalyticChartAtWithDimension S x n) (hx : x ∈ S)
    {f : E → F} (hf : HasAnalyticGermsOn f S) :
    HasEmbeddedAnalyticChartAtWithDimension (S.graphOn f) (x, f x) n := by
  obtain ⟨π, g, hg, hπ, hgraph⟩ := hS
  obtain ⟨a, ha, _, he⟩ := hf x hx
  let P := π.comp (ContinuousLinearMap.fst ℝ E F)
  let G (u : Coordinates n) := (g u, a (g u))
  have hg₀ : g (π x) = x := hgraph.self_of_nhds.mp hx
  have hG : AnalyticAt ℝ G (P (x, f x)) := hg.prod (ha.fun_comp_of_eq hg hg₀)
  have he' : ∀ᶠ z in 𝓝 x, z ∈ S → f z = a z := eventually_nhdsWithin_iff.mp he
  have ht : Tendsto (Prod.fst : E × F → E) (𝓝 (x, f x)) (𝓝 x) :=
    continuous_fst.continuousAt
  refine ⟨P, G, hG, hπ, ?_⟩
  filter_upwards [ht.eventually hgraph, ht.eventually he'] with z hz hez
  rw [mem_graphOn]
  constructor
  · rintro ⟨hzS, hzf⟩
    have hgz := hz.mp hzS
    exact Prod.ext hgz (by change a (g (π z.1)) = z.2; rw [hgz, ← hez hzS, hzf])
  · intro h
    have hgz : g (π z.1) = z.1 := congrArg Prod.fst h
    have hzS := hz.mpr hgz
    refine ⟨hzS, ?_⟩
    have haz : a (g (π z.1)) = z.2 := congrArg Prod.snd h
    rwa [hgz, ← hez hzS] at haz

/-- A graph of a function with local analytic extensions over an embedded
analytic set is again embedded analytic. -/
theorem IsEmbeddedAnalytic.graphOn {S : Set E} (hS : IsEmbeddedAnalytic S) {f : E → F}
    (hf : HasAnalyticGermsOn f S) : IsEmbeddedAnalytic (S.graphOn f) := by
  rintro ⟨x, y⟩ hxy
  obtain ⟨hx, hy⟩ := mem_graphOn.mp hxy
  change f x = y at hy
  subst y
  obtain ⟨n, hn⟩ := hS x hx
  exact ⟨n, hn.graphOn hx hf⟩

/-- A local analytic section gives a literal graph in a continuous linear
splitting into horizontal coordinates and the kernel of the projection. -/
theorem HasEmbeddedAnalyticChartAt.exists_graph_in_linear_splitting {S : Set E} {x : E}
    (hS : HasEmbeddedAnalyticChartAt S x) :
    ∃ (n : ℕ) (π : E →L[ℝ] Coordinates n) (e : E ≃L[ℝ] Coordinates n × π.ker)
      (a : Coordinates n → π.ker), (∀ z, (e z).1 = π z) ∧ AnalyticAt ℝ a (e x).1 ∧
        ∀ᶠ z in 𝓝 x, z ∈ S ↔ (e z).2 = a (e z).1 := by
  obtain ⟨n, π, g, hg, hπ, hgraph⟩ := hS
  let D := fderiv ℝ g (π x)
  have hder : HasFDerivAt (fun y ↦ π (g y)) (π.comp D) (π x) :=
    π.hasFDerivAt.comp (π x) hg.differentiableAt.hasFDerivAt
  have hid : HasFDerivAt (id : Coordinates n → Coordinates n) (π.comp D) (π x) :=
    hder.congr_of_eventuallyEq (hπ.mono fun _ hr ↦ hr.symm)
  have hD : Function.RightInverse D π := by
    have he := hid.unique (hasFDerivAt_id (π x))
    intro y
    exact congrArg (fun L : Coordinates n →L[ℝ] Coordinates n ↦ L y) he
  let e := ContinuousLinearEquiv.equivOfRightInverse π D hD
  let a (y : Coordinates n) := (e (g y)).2
  have ha : AnalyticAt ℝ a (e x).1 :=
    analyticAt_snd.fun_comp (e.toContinuousLinearMap.analyticAt _ |>.fun_comp hg)
  refine ⟨n, π, e, a, fun _ ↦ rfl, ha, ?_⟩
  filter_upwards [hgraph, π.continuous.continuousAt.tendsto.eventually hπ] with z hz hzπ
  constructor
  · intro hs
    change (e z).2 = (e (g (π z))).2
    rw [hz.mp hs]
  · intro hs
    apply hz.mpr
    apply e.injective
    exact Prod.ext hzπ hs.symm

/-- Pullback by an invertible affine coordinate change preserves chart dimension. -/
theorem HasEmbeddedAnalyticChartAtWithDimension.preimage_affine {S : Set F}
    (e : E ≃L[ℝ] F) (c : F) {x : E} {n : ℕ}
    (hS : HasEmbeddedAnalyticChartAtWithDimension S (e x + c) n) :
    HasEmbeddedAnalyticChartAtWithDimension ((fun z ↦ e z + c) ⁻¹' S) x n := by
  let w := e x + c
  obtain ⟨π, g, hg, hπ, hgraph⟩ := hS
  let P := π.comp e.toContinuousLinearMap
  let v := π c
  let G (y : Coordinates n) := e.symm (g (y + v) - c)
  have hcoord (z : E) : π (e z + c) = P z + v := map_add π _ _
  have hshift : AnalyticAt ℝ (fun y : Coordinates n ↦ y + v) (P x) :=
    analyticAt_id.add analyticAt_const
  have hshift₀ : P x + v = π w := (hcoord x).symm
  have hG : AnalyticAt ℝ G (P x) :=
    (e.symm.toContinuousLinearMap.analyticAt _).fun_comp
      ((hg.fun_comp_of_eq hshift hshift₀).sub analyticAt_const)
  have hshiftT : Tendsto (fun y : Coordinates n ↦ y + v) (𝓝 (P x)) (𝓝 (π w)) :=
    hshift₀ ▸ hshift.continuousAt.tendsto
  have hmap : Tendsto (fun z : E ↦ e z + c) (𝓝 x) (𝓝 w) :=
    (e.continuous.add continuous_const).continuousAt
  refine ⟨P, G, hG, ?_, ?_⟩
  · filter_upwards [hshiftT.eventually hπ] with y hy
    change π (e (e.symm (g (y + v) - c))) = y
    rw [e.apply_symm_apply, map_sub, hy, add_sub_cancel_right]
  · filter_upwards [hmap.eventually hgraph] with z hz
    change e z + c ∈ S ↔ e.symm (g (P z + v) - c) = z
    rw [hz, hcoord]
    constructor
    · intro h
      rw [h, add_sub_cancel_right, e.symm_apply_apply]
    · intro h
      have he := congrArg e h
      change e (e.symm (g (P z + v) - c)) = e z at he
      rwa [e.apply_symm_apply, sub_eq_iff_eq_add] at he

/-- Pullback by an invertible affine coordinate change preserves embedded
analytic charts. -/
theorem IsEmbeddedAnalytic.preimage_affine {S : Set F} (hS : IsEmbeddedAnalytic S)
    (e : E ≃L[ℝ] F) (c : F) : IsEmbeddedAnalytic ((fun z ↦ e z + c) ⁻¹' S) := by
  intro x hx
  obtain ⟨n, hn⟩ := hS (e x + c) hx
  exact ⟨n, hn.preimage_affine e c⟩

end RealAnalyticGeometry
