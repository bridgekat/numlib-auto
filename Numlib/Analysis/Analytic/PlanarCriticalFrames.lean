/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Numlib.Analysis.Analytic.ArcFrontierComplement
import Numlib.Analysis.Analytic.EmbeddedAnalyticDimension

/-!
# Orthonormal frame witnesses for critical values in the plane
-/

open Bornology Filter Metric Set
open scoped Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem exists_smul_eq_of_planar_det_eq_zero {u v : ℝ × ℝ}
    (hu : u ≠ 0) (h : u.1 * v.2 = u.2 * v.1) : ∃ c : ℝ, c • u = v := by
  by_cases hu₁ : u.1 = 0
  · have hu₂ : u.2 ≠ 0 := fun h₂ => hu (Prod.ext hu₁ h₂)
    have hv₁ : v.1 = 0 := by
      rw [hu₁, zero_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hu₂
    refine ⟨v.2 / u.2, Prod.ext ?_ ?_⟩
    · change v.2 / u.2 * u.1 = v.1
      rw [hu₁, hv₁, mul_zero]
    · exact div_mul_cancel₀ _ hu₂
  · refine ⟨v.1 / u.1, Prod.ext ?_ ?_⟩
    · exact div_mul_cancel₀ _ hu₁
    · change v.1 / u.1 * u.2 = v.2
      field_simp [hu₁]
      nlinarith

private theorem finrank_span_planar_range_le_one_iff {ι : Type*} (v : ι → ℝ × ℝ) :
    Module.finrank ℝ (Submodule.span ℝ (range v)) ≤ 1 ↔
      ∀ i j, (v i).1 * (v j).2 = (v i).2 * (v j).1 := by
  let W := Submodule.span ℝ (range v)
  have hv (i : ι) : v i ∈ W := Submodule.subset_span (mem_range_self i)
  constructor
  · intro h i j
    obtain ⟨w, hw⟩ := finrank_le_one_iff.mp h
    obtain ⟨a, ha⟩ := hw ⟨v i, hv i⟩
    obtain ⟨b, hb⟩ := hw ⟨v j, hv j⟩
    have ha' : a • (w : ℝ × ℝ) = v i := congrArg Subtype.val ha
    have hb' : b • (w : ℝ × ℝ) = v j := congrArg Subtype.val hb
    rw [← ha', ← hb']
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · intro h
    by_cases hv₀ : ∃ i, v i ≠ 0
    · obtain ⟨i, hi⟩ := hv₀
      have hle : W ≤ ℝ ∙ v i := Submodule.span_le.mpr (by
        rintro _ ⟨j, rfl⟩
        exact Submodule.mem_span_singleton.mpr (exists_smul_eq_of_planar_det_eq_zero hi (h i j)))
      exact (Submodule.finrank_mono hle).trans (finrank_span_singleton hi).le
    · have hle : W ≤ ⊥ := Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        exact (Submodule.mem_bot ℝ).mpr (Classical.byContradiction fun hi => hv₀ ⟨i, hi⟩))
      exact (Submodule.finrank_mono hle).trans (by simp)

/-- The critical points of a linear map to the plane on an embedded analytic set,
characterized by chart derivatives of rank at most one. -/
def planarCriticalPoints (L : E →L[ℝ] ℝ × ℝ) (S : Set E) : Set E :=
  {x | x ∈ S ∧ ∃ (n : ℕ) (π : E →L[ℝ] Coordinates n) (g : Coordinates n → E),
    AnalyticAt ℝ g (π x) ∧ (∀ᶠ y in 𝓝 (π x), π (g y) = y) ∧
    (∀ᶠ z in 𝓝 x, z ∈ S ↔ g (π z) = z) ∧
    Module.finrank ℝ (L.comp (fderiv ℝ g (π x))).toLinearMap.range ≤ 1}

/-- A full orthonormal tangent frame witnesses criticality when the images
of its vectors have all pairwise determinants zero. -/
def planarCriticalFrameWitness (L : E →L[ℝ] ℝ × ℝ) (S : Set E)
    (T : Set (E × E)) (n : ℕ) : Set (E × (Fin n → E)) :=
  {z | z.1 ∈ S ∧ Orthonormal ℝ z.2 ∧ (∀ i, (z.1, z.2 i) ∈ T) ∧
    ∀ i j, (L (z.2 i)).1 * (L (z.2 j)).2 = (L (z.2 i)).2 * (L (z.2 j)).1}

private theorem isSemianalytic_univ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsSemianalytic (univ : Set X) := by
  simpa using (isSemianalytic_setOf_eq (f := fun _ : X => (0 : ℝ)) (g := fun _ => 0)
    analyticOnNhd_const analyticOnNhd_const)

private theorem analyticOnNhd_inner_real {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → E} (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ) :
    AnalyticOnNhd ℝ (fun x => inner ℝ (f x) (g x)) univ := by
  have hn {a : X → E} (ha : AnalyticOnNhd ℝ a univ) :
      AnalyticOnNhd ℝ (fun x => ‖a x‖ ^ 2) univ :=
    analyticOnNhd_norm_sq.comp ha (mapsTo_univ _ _)
  have h : AnalyticOnNhd ℝ
      (fun x => (1 / 2 : ℝ) * (‖f x + g x‖ ^ 2 - ‖f x‖ ^ 2 - ‖g x‖ ^ 2)) univ :=
    analyticOnNhd_const.mul (((hn (hf.add hg)).sub (hn hf)).sub (hn hg))
  convert h using 1
  ext x
  rw [norm_add_sq_real]
  ring

/-- Semianalytic tangent membership gives a semianalytic critical-frame witness. -/
theorem isSemianalytic_planarCriticalFrameWitness (L : E →L[ℝ] ℝ × ℝ)
    {S : Set E} {T : Set (E × E)} (hS : IsSemianalytic S) (hT : IsSemianalytic T) (n : ℕ) :
    IsSemianalytic (planarCriticalFrameWitness L S T n) := by
  classical
  let X := E × (Fin n → E)
  let α (i : Fin n) : X →L[ℝ] E :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ E (Fin n → E))
  let β (i : Fin n) : X →L[ℝ] (E × E) :=
    (ContinuousLinearMap.fst ℝ E (Fin n → E)).prod (α i)
  let u (i : Fin n) : X → ℝ := fun z => (L (α i z)).1
  let v (i : Fin n) : X → ℝ := fun z => (L (α i z)).2
  have hα (i : Fin n) : AnalyticOnNhd ℝ (α i) univ := (α i).analyticOnNhd univ
  have hu (i : Fin n) : AnalyticOnNhd ℝ (u i) univ :=
    analyticOnNhd_fst.comp ((L.analyticOnNhd univ).comp (hα i) (mapsTo_univ _ _))
      (mapsTo_univ _ _)
  have hv (i : Fin n) : AnalyticOnNhd ℝ (v i) univ :=
    analyticOnNhd_snd.comp ((L.analyticOnNhd univ).comp (hα i) (mapsTo_univ _ _))
      (mapsTo_univ _ _)
  let A : Set X := ⋂ ij : Fin n × Fin n,
    {z | inner ℝ (α ij.1 z) (α ij.2 z) = if ij.1 = ij.2 then 1 else 0}
  let B : Set X := ⋂ i : Fin n, β i ⁻¹' T
  let C : Set X := ⋂ ij : Fin n × Fin n, {z | u ij.1 z * v ij.2 z = v ij.1 z * u ij.2 z}
  have hA : IsSemianalytic A := IsSemianalytic.iInter_finite fun ij =>
    isSemianalytic_setOf_eq (analyticOnNhd_inner_real (hα ij.1) (hα ij.2)) analyticOnNhd_const
  have hB : IsSemianalytic B := IsSemianalytic.iInter_finite fun i =>
    hT.preimage ((β i).analyticOnNhd univ)
  have hC : IsSemianalytic C := IsSemianalytic.iInter_finite fun ij =>
    isSemianalytic_setOf_eq ((hu ij.1).mul (hv ij.2)) ((hv ij.1).mul (hu ij.2))
  convert (hS.prod isSemianalytic_univ).inter (hA.inter (hB.inter hC)) using 1
  ext z
  simp only [planarCriticalFrameWitness, A, B, C, u, v, β, α, mem_inter_iff, mem_prod, mem_univ,
    mem_ofPred_eq, and_true, mem_iInter, mem_preimage, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Prod.forall,
    orthonormal_iff_ite]
  rfl

/-- The base point lies in the bounded piece, and each frame vector has norm one. -/
theorem isBounded_planarCriticalFrameWitness (L : E →L[ℝ] ℝ × ℝ)
    {S : Set E} (hS : IsBounded S) (T : Set (E × E)) (n : ℕ) :
    IsBounded (planarCriticalFrameWitness L S T n) := by
  refine (hS.prod (isBounded_closedBall (x := (0 : Fin n → E)) (r := 1))).subset ?_
  rintro z ⟨hx, horth, _, _⟩
  exact ⟨hx, mem_closedBall_zero_iff.mpr
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (horth.norm_eq_one i).le)⟩

private theorem chartDerivative_injective {n : ℕ} {π : E →L[ℝ] Coordinates n}
    {g : Coordinates n → E} {y : Coordinates n} (hg : AnalyticAt ℝ g y)
    (hπ : ∀ᶠ z in 𝓝 y, π (g z) = z) :
    Function.Injective (fderiv ℝ g y) := by
  let D := fderiv ℝ g y
  have hD : HasFDerivAt (fun z => π (g z)) (π.comp D) y :=
    π.hasFDerivAt.comp y hg.differentiableAt.hasFDerivAt
  have hid : HasFDerivAt (id : Coordinates n → Coordinates n) (π.comp D) y :=
    hD.congr_of_eventuallyEq (hπ.mono fun _ he => he.symm)
  have he := hid.unique (hasFDerivAt_id y)
  have hInv : Function.LeftInverse π D := fun v =>
    congrArg (fun p : Coordinates n →L[ℝ] Coordinates n => p v) he
  exact hInv.injective

/-- The frame criterion is equivalent to critical rank for a chart whose derivative
range is the specified tangent fiber. -/
theorem exists_planarCriticalFrameWitness_iff [FiniteDimensional ℝ E]
    (L : E →L[ℝ] ℝ × ℝ) {S : Set E} {T : Set (E × E)} {x : E} (hx : x ∈ S)
    {n : ℕ} {π : E →L[ℝ] Coordinates n} {g : Coordinates n → E}
    (hg : AnalyticAt ℝ g (π x)) (hπ : ∀ᶠ y in 𝓝 (π x), π (g y) = y)
    (hT : ∀ v : E, (x, v) ∈ T ↔ v ∈ (fderiv ℝ g (π x)).toLinearMap.range) :
    (∃ b : Fin n → E, (x, b) ∈ planarCriticalFrameWitness L S T n) ↔
      Module.finrank ℝ (L.comp (fderiv ℝ g (π x))).toLinearMap.range ≤ 1 := by
  let D := fderiv ℝ g (π x)
  let W := D.toLinearMap.range
  have hW : Module.finrank ℝ W = n := by
    simpa [W, Coordinates] using
      (LinearEquiv.ofInjective D.toLinearMap (chartDerivative_injective hg hπ)).finrank_eq.symm
  have hmap : W.map L.toLinearMap = (L.comp D).toLinearMap.range := by
    ext v
    exact ⟨fun ⟨_, ⟨y, rfl⟩, he⟩ => ⟨y, he⟩, fun ⟨y, he⟩ => ⟨D y, ⟨y, rfl⟩, he⟩⟩
  have hspan {b : Fin n → E} (hb : Orthonormal ℝ b) (hbW : ∀ i, b i ∈ W) :
      (Submodule.span ℝ (range fun i => L (b i))) = (L.comp D).toLinearMap.range := by
    have hBW : Submodule.span ℝ (range b) = W := by
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨i, rfl⟩
        exact hbW i
      · rw [finrank_span_eq_card hb.linearIndependent, hW, Fintype.card_fin]
    rw [← hmap, ← hBW, Submodule.map_span, range_comp']
    rfl
  constructor
  · rintro ⟨b, _, hb, hbT, hdet⟩
    rw [← hspan hb (fun i => (hT (b i)).mp (hbT i))]
    exact (finrank_span_planar_range_le_one_iff (fun i => L (b i))).mpr hdet
  · intro hr
    let e : OrthonormalBasis (Fin n) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
    let b (i : Fin n) := (e i : E)
    have hb : Orthonormal ℝ b := W.subtypeₗᵢ.orthonormal_comp_iff.mpr e.orthonormal
    have hbW (i : Fin n) : b i ∈ W := (e i).property
    refine ⟨b, hx, hb, fun i => (hT (b i)).mpr (hbW i), ?_⟩
    apply (finrank_span_planar_range_le_one_iff (fun i => L (b i))).mp
    rwa [hspan hb hbW]

/-- The critical values on a bounded preconnected semianalytic embedded piece
are subanalytic if its tangent membership relation is semianalytic. -/
theorem isSubanalytic_image_planarCriticalPoints [FiniteDimensional ℝ E]
    (L : E →L[ℝ] ℝ × ℝ) {S : Set E} {T : Set (E × E)}
    (hSb : IsBounded S) (hS : IsSemianalytic S) (hconn : IsPreconnected S)
    (hE : IsEmbeddedAnalytic S) (hT : IsSemianalytic T)
    (hchart : ∀ (x : E), x ∈ S → ∀ (n : ℕ) (π : E →L[ℝ] Coordinates n)
      (g : Coordinates n → E), AnalyticAt ℝ g (π x) →
      (∀ᶠ y in 𝓝 (π x), π (g y) = y) →
      (∀ᶠ z in 𝓝 x, z ∈ S ↔ g (π z) = z) →
      ∀ v : E, (x, v) ∈ T ↔ v ∈ (fderiv ℝ g (π x)).toLinearMap.range) :
    IsSubanalytic (L '' planarCriticalPoints L S) := by
  obtain ⟨n, hN⟩ := hE.exists_chart_dimension_of_isPreconnected hconn
  let W := planarCriticalFrameWitness L S T n
  have heq : planarCriticalPoints L S = Prod.fst '' W := by
    ext x
    constructor
    · rintro ⟨hx, m, π, g, hg, hπ, hSg, hr⟩
      have hm : HasEmbeddedAnalyticChartAtWithDimension S x m := ⟨π, g, hg, hπ, hSg⟩
      have he := hm.unique (hN x hx) hx
      subst m
      obtain ⟨b, hb⟩ := (exists_planarCriticalFrameWitness_iff L hx hg hπ
        (hchart x hx n π g hg hπ hSg)).mpr hr
      exact ⟨(x, b), hb, rfl⟩
    · rintro ⟨⟨x, b⟩, hb, rfl⟩
      have hx : x ∈ S := hb.1
      obtain ⟨π, g, hg, hπ, hSg⟩ := hN x hx
      exact ⟨hx, n, π, g, hg, hπ, hSg, (exists_planarCriticalFrameWitness_iff L hx hg hπ
        (hchart x hx n π g hg hπ hSg)).mp ⟨b, hb⟩⟩
  let X := E × (Fin n → E)
  let f : X →L[ℝ] ℝ × ℝ := L.comp (ContinuousLinearMap.fst ℝ E (Fin n → E))
  have hW : IsSemianalytic W := isSemianalytic_planarCriticalFrameWitness L hS hT n
  have hWb : IsBounded W := isBounded_planarCriticalFrameWitness L hSb T n
  have hG := isSemianalytic_graphOn_analytic_of_isClosed isClosed_univ
    (isSemianalytic_univ (X := X)) (f.analyticOnNhd univ)
  have hGW : IsSemianalytic (W.graphOn f) := by
    convert hG.inter (hW.preimage analyticOnNhd_fst) using 1
    ext z
    simp only [mem_graphOn, mem_inter_iff, mem_univ, true_and, mem_preimage, and_comm]
  have hGWb : IsBounded (W.graphOn f) := by
    refine (hWb.prod (f.lipschitzWith.isBounded_image hWb)).subset ?_
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := mem_graphOn.mp hz
    exact ⟨hz₁, z.1, hz₁, hz₂⟩
  have hp := hGW.isSubanalytic.image_snd_of_isCompact_closure hGWb.isCompact_closure
  rw [heq, image_image]
  change IsSubanalytic ((f : X → ℝ × ℝ) '' W)
  simpa only [graphOn, image_image] using hp

end RealAnalyticGeometry
