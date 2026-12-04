/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PlanarCurveSelection

/-!
# Analytic arcs from semianalytic witnesses of dimension at most two
-/

open Filter Set Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real semianalytic sets have analytic curve selection in every
finite-dimensional real normed space of dimension at most two. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_finrank_le_two [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsSemianalytic S) (hE : Module.finrank ℝ E ≤ 2)
    {x : E} (hx : x ∈ closure S) (hxS : x ∉ S) : HasAnalyticArcWithinAt S x := by
  let H := EuclideanSpace ℝ (Fin (2 - Module.finrank ℝ E))
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (E × H) := by
    simp only [Module.finrank_prod, Module.finrank_self]
    have hH : Module.finrank ℝ H = 2 - Module.finrank ℝ E := by simp [H]
    omega
  let e : (ℝ × ℝ) ≃L[ℝ] (E × H) :=
    (LinearEquiv.ofFinrankEq (ℝ × ℝ) (E × H) hdim).toContinuousLinearEquiv
  let B := S ×ˢ ({0} : Set H)
  let A := e ⁻¹' B
  have hzero : IsSemianalytic ({0} : Set H) := by
    convert isSemianalytic_setOf_eq (f := fun y : H => ‖y‖ ^ 2) (g := fun _ => 0)
      analyticOnNhd_norm_sq analyticOnNhd_const using 1
    ext y
    simp
  have hA : IsSemianalytic A :=
    (hS.prod hzero).preimage (e.toContinuousLinearMap.analyticOnNhd univ)
  let y := e.symm (x, 0)
  have he : e y = (x, 0) := e.apply_symm_apply _
  have hy : y ∈ closure A := by
    change y ∈ closure (e.toHomeomorph ⁻¹' B)
    rw [← e.toHomeomorph.preimage_closure, mem_preimage]
    change e y ∈ closure (S ×ˢ ({0} : Set H))
    rw [he, closure_prod_eq, closure_singleton]
    exact ⟨hx, mem_singleton _⟩
  have hyA : y ∉ A := by
    intro hyA
    change e y ∈ B at hyA
    rw [he] at hyA
    exact hxS hyA.1
  have hArc := hA.hasAnalyticArcWithinAt hy hyA
  let π := (ContinuousLinearMap.fst ℝ E H).comp e.toContinuousLinearMap
  have hπ : MapsTo π A S := fun z hz => hz.1
  have hImg := hArc.mapsTo (π.analyticOnNhd univ) hπ
  have hπ₀ : π y = x := congrArg Prod.fst he
  rwa [hπ₀] at hImg

/-- An accumulating point in a finite union of analytic images of bounded
planar semianalytic sets admits an analytic arc in that union. -/
theorem hasAnalyticArcWithinAt_of_finite_planar_images
    {ι : Type*} [Finite ι] {A : ι → Set (ℝ × ℝ)} {φ : ι → (ℝ × ℝ) → E}
    {S : Set E} {x : E} (hA : ∀ i, IsSemianalytic (A i))
    (hAc : ∀ i, IsCompact (closure (A i))) (hφ : ∀ i, AnalyticOnNhd ℝ (φ i) univ)
    (himg : S = ⋃ i, φ i '' A i) (hx : x ∈ closure S) (hxS : x ∉ S) :
    HasAnalyticArcWithinAt S x := by
  rw [himg, closure_iUnion_of_finite] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have hsub : closure (φ i '' A i) ⊆ φ i '' closure (A i) :=
    closure_minimal (image_mono subset_closure) ((hAc i).image (hφ i).continuous).isClosed
  obtain ⟨y, hy, hEq⟩ := hsub hi
  have hmaps : MapsTo (φ i) (A i) S :=
    fun z hz => himg.symm ▸ mem_iUnion.mpr ⟨i, mem_image_of_mem _ hz⟩
  have hyA : y ∉ A i := fun hyA => hxS (hEq ▸ hmaps hyA)
  have hArc := ((hA i).hasAnalyticArcWithinAt hy hyA).mapsTo (hφ i) hmaps
  rwa [hEq] at hArc

/-- A local finite planar image description is sufficient for analytic
curve selection, independently of the dimension of the image space. -/
theorem hasAnalyticArcWithinAt_of_local_finite_planar_images
    {ι : Type*} [Finite ι] {A : ι → Set (ℝ × ℝ)} {φ : ι → (ℝ × ℝ) → E}
    {S U : Set E} {x : E} (hA : ∀ i, IsSemianalytic (A i))
    (hAc : ∀ i, IsCompact (closure (A i))) (hφ : ∀ i, AnalyticOnNhd ℝ (φ i) univ)
    (himg : S ∩ U = ⋃ i, φ i '' A i) (hU : U ∈ 𝓝 x)
    (hx : x ∈ closure S) (hxS : x ∉ S) : HasAnalyticArcWithinAt S x := by
  have hloc : x ∈ closure (S ∩ U) := by
    rw [mem_closure_iff_nhdsWithin_neBot,
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hU)]
    exact mem_closure_iff_nhdsWithin_neBot.mp hx
  have hArc := hasAnalyticArcWithinAt_of_finite_planar_images hA hAc hφ himg hloc
    (fun h => hxS h.1)
  exact hArc.mapsTo analyticOnNhd_id (fun _ h => h.1)

end RealAnalyticGeometry
