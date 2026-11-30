/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Extension.AxisBoxExtension
import Numlib.Analysis.Sobolev.Density.ConvexDensity
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BilinearCellCalculus

/-!
# Elman, Silvester and Wathen, Chapter 1: Local smooth Sobolev approximation on bilinear quadrilaterals

The bilinear chart identifies the reference and physical cell interiors. Its bounded second-order
Sobolev pullback gives a continuous representative up to the physical boundary. Convex-domain
density gives ambient smooth functions converging in the physical $H^2$ norm and uniformly on the
closed cell. This is the local approximation step for the isoparametric case of Remark 1.20 of
[elman2014finite].
-/

open Approximation EuclideanSpace Filter MeasureTheory Metric Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "S" => axisBox (fun _ : Fin 2 => -1) (fun _ : Fin 2 => 1)
local notation "D[" v "]" => quadrilateralOpenCell v
local notation "H₁[" U "]" => SobolevEuclidean 2 1 2 U
local notation "H₂[" U "]" => SobolevEuclidean 2 2 2 U
local notation "μ[" U "]" => volume.restrict (U : Set V)
local notation "Basis2" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)

private theorem referenceSquare_eq_interior :
    (S : Set V) = interior quadrilateralReferenceCell := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  have hs : quadrilateralReferenceSquare = univ.pi (fun _ : Fin 2 => Icc (-1 : ℝ) 1) := by
    ext x
    simp only [Set.mem_pi, mem_univ, true_implies]
    rfl
  change _ = interior (e ⁻¹' quadrilateralReferenceSquare)
  rw [← e.preimage_interior, hs, interior_pi_set (finite_univ : (univ : Set (Fin 2)).Finite)]
  ext x
  change x ∈ S ↔ _
  rw [mem_axisBox]
  simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, interior_Icc]
  rfl

/-- The bilinear map of a strictly convex quadrilateral maps the open reference
square onto the open physical quadrilateral. -/
theorem quadrilateralElementMap_image_referenceSquare {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) :
    quadrilateralElementMap v '' (S : Set V) = (D[v] : Set V) := by
  rw [referenceSquare_eq_interior]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact quadrilateralElementMap_mem_interior hv hx
  let F := quadrilateralElementMap v
  let Q := quadrilateralReferenceCell
  let J := {x : V | (quadrilateralJacobian v x).det ≠ 0}
  have hJ : IsOpen J := isClosed_singleton.isOpen_compl.preimage
    (continuous_quadrilateralJacobian_det v)
  obtain ⟨r, hr, hsub⟩ :=
    isCompact_quadrilateralReferenceCell.exists_thickening_subset_open hJ
      (quadrilateralJacobian_det_ne_zero_of_convex_vertices hv)
  let U := thickening r Q
  have hQU : Q ⊆ U := self_subset_thickening hr _
  have hinj : InjOn F U := quadrilateralElementMap_injOn_convex v
    (convex_quadrilateralReferenceCell.thickening r) (fun x hx => hsub hx)
  let A := U ∩ F ⁻¹' (D[v] : Set V)
  have hAo : IsOpen A := isOpen_thickening.inter
    ((D[v]).isOpen.preimage (quadrilateralElementMap_contDiff_order v 1).continuous)
  have hAQ : A ⊆ Q := by
    intro x hx
    have hFx : F x ∈ quadrilateralCell v := interior_subset hx.2
    obtain ⟨y, hy, he⟩ := hFx
    exact (hinj (hQU hy) hx.1 he) ▸ hy
  intro y hy
  obtain ⟨x, hx, rfl⟩ : y ∈ F '' Q := interior_subset hy
  exact ⟨x, interior_maximal hAQ hAo ⟨hQU hx, hy⟩, rfl⟩

/-- A globally differentiable choice of inverse coordinates gives the actual
bilinear diffeomorphism between the open cells with bounded derivatives. -/
theorem exists_quadrilateralCell_diffeo {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v) :
    ∃ (G : V → V) (M : ℝ), ContDiff ℝ 1 G ∧ EqOn G (quadrilateralReferenceCoords hv)
        (quadrilateralCell v) ∧
      IsDiffeoOnWithBoundedJacobian (quadrilateralElementMap v) G (S : Set V) (D[v] : Set V) M := by
  obtain ⟨G, hG, hGe⟩ := exists_contDiff_quadrilateralReferenceCoords hv
  let F := quadrilateralElementMap v
  have hF := quadrilateralElementMap_contDiff_order v 1
  have hSQ : (S : Set V) ⊆ quadrilateralReferenceCell :=
    referenceSquare_eq_interior ▸ interior_subset
  have hFS : F '' (S : Set V) = (D[v] : Set V) :=
    quadrilateralElementMap_image_referenceSquare hv
  have hbij : BijOn F (S : Set V) (D[v] : Set V) := hFS ▸
    ((quadrilateralElementMap_injOn_of_det_ne_zero v
      (quadrilateralJacobian_det_ne_zero_of_convex_vertices hv)).mono hSQ).bijOn_image
  have hleft : LeftInvOn G F (S : Set V) := by
    intro x hx
    exact (hGe ⟨x, hSQ hx, rfl⟩).trans (quadrilateralReferenceCoords_leftInvOn hv (hSQ hx))
  have hright : RightInvOn G F (D[v] : Set V) := by
    intro x hx
    exact (congrArg F (hGe (interior_subset hx))).trans
      (quadrilateralReferenceCoords_rightInvOn hv (interior_subset hx))
  obtain ⟨A, hA⟩ := isCompact_quadrilateralReferenceCell.exists_bound_of_continuousOn
    (hF.continuous_fderiv (by decide)).continuousOn
  obtain ⟨B, hB⟩ := (compact_quadrilateralCell v).exists_bound_of_continuousOn
    (hG.continuous_fderiv (by decide)).continuousOn
  exact ⟨G, max A B, hG, hGe, (S).isOpen, (D[v]).isOpen, hbij, ⟨hleft, hright⟩,
    hF.contDiffOn, hG.contDiffOn, fun x hx => (hA x (hSQ hx)).trans (le_max_left _ _),
    fun x hx => (hB x (interior_subset hx)).trans (le_max_right _ _)⟩

/-- The actual bilinear change of variables pulls physical $H^2$ data back to the
reference square by a bounded linear map. -/
theorem exists_quadrilateralCell_h2Pullback {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) :
    ∃ P : H₂[D[v]] →L[ℝ] H₂[S],
      ∀ u, fn (P u) =ᵐ[μ[S]] fn u ∘ quadrilateralElementMap v := by
  obtain ⟨G, M, _, _, h⟩ := exists_quadrilateralCell_diffeo hv
  let R : H₁[D[v]] →L[ℝ] H₁[S] := compDiffeoL ℝ Basis2 2 volume h
  have hR (u : H₂[D[v]]) :
      fn (R (toLowerOrderL ℝ Basis2 2 D[v] volume (by decide : 1 ≤ 2) u))
        =ᵐ[μ[S]] fn u ∘ quadrilateralElementMap v :=
    fn_compDiffeoL h _
  obtain ⟨P, hP⟩ := exists_continuousLinearMap_of_order (by decide : 1 ≤ 2) R fun u => by
    have hF := quadrilateralElementMap_contDiff_order v 2
    have hm := MemSobolevMultiIndex.comp_diffeoOn_of_order 2 h.symm isOpen_univ hF.contDiffOn
      isCompact_quadrilateralReferenceCell
      (referenceSquare_eq_interior ▸ interior_subset) (subset_univ _)
      (memSobolevMultiIndex u)
    exact hm.congr_ae (hR u).symm
  exact ⟨P, fun u => (hP u).trans (hR u)⟩

private theorem referenceSquare_extensionAll : IsSobolevExtensionDomainAll 2 S :=
  isSobolevExtensionDomainAll_axisBox _ _ (fun _ => by norm_num)

private def closedReferenceCoords {v : Fin 4 → V} (hv : IsCyclicStrictConvexQuadrilateral v) :
    C(quadrilateralCell v, quadrilateralReferenceCell) :=
  ⟨(quadrilateralElementHomeomorph hv).symm,
    (quadrilateralElementHomeomorph hv).symm.continuous⟩

/-- The continuous representative on the closed physical cell depends
continuously and linearly on the physical $H^2$ class. -/
theorem exists_quadrilateralCell_h2ContinuousMap {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) :
    ∃ P : H₂[D[v]] →L[ℝ] C(quadrilateralCell v, ℝ),
      ∀ u : H₂[D[v]], ∃ f : V → ℝ, ContinuousOn f (quadrilateralCell v) ∧
        fn u =ᵐ[μ[D[v]]] f ∧ ∀ x : quadrilateralCell v, P u x = f x := by
  obtain ⟨P, hP⟩ := exists_quadrilateralCell_h2Pullback hv
  obtain ⟨G, M, _, hGe, h⟩ := exists_quadrilateralCell_diffeo hv
  let : CompactSpace quadrilateralReferenceCell :=
    isCompact_iff_compactSpace.mp isCompact_quadrilateralReferenceCell
  let : CompactSpace (quadrilateralCell v) :=
    isCompact_iff_compactSpace.mp (compact_quadrilateralCell v)
  have hSQ : (S : Set V) ⊆ quadrilateralReferenceCell :=
    referenceSquare_eq_interior ▸ interior_subset
  obtain ⟨ι, hi, _⟩ :=
    SobolevEuclidean.exists_isCompactEmbedding_toContinuousMap_of_order (p := (2 : NNReal))
      1 referenceSquare_extensionAll (Or.inl le_rfl) (by norm_num) hSQ
  let C := ContinuousMap.compCLM ℝ ℝ (closedReferenceCoords hv)
  refine ⟨C.comp (ι.comp P), fun u => ?_⟩
  obtain ⟨f, hfc, hf, hval⟩ := hi (P u)
  refine ⟨f ∘ quadrilateralReferenceCoords hv,
    hfc.comp_continuousOn (continuousOn_quadrilateralReferenceCoords hv), ?_, fun x => ?_⟩
  · have hcomp := h.symm.ae_comp_restrict (μ := (volume : Measure V)) ((hP u).symm.trans hf)
    filter_upwards [hcomp, ae_restrict_mem (D[v]).isOpen.measurableSet] with x hx hxD
    have hxQ : x ∈ quadrilateralCell v := interior_subset hxD
    change fn u (quadrilateralElementMap v (G x)) = f (G x) at hx
    rw [h.invOn.2 hxD, hGe hxQ] at hx
    exact hx
  · change ι (P u) (closedReferenceCoords hv x) = f (quadrilateralReferenceCoords hv x)
    rw [quadrilateralReferenceCoords_apply hv x.property]
    exact hval (closedReferenceCoords hv x)

/-- The continuous representatives of any locally H²-convergent sequence
converge uniformly on the closed physical cell. -/
theorem exists_quadrilateralCell_h2_representative_uniformly {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (u : H₂[D[v]]) :
    ∃ f : V → ℝ, ContinuousOn f (quadrilateralCell v) ∧ fn u =ᵐ[μ[D[v]]] f ∧
      ∀ (w : ℕ → H₂[D[v]]) (g : ℕ → V → ℝ), Tendsto w atTop (𝓝 u) →
        (∀ n, ContinuousOn (g n) (quadrilateralCell v)) →
        (∀ n, fn (w n) =ᵐ[μ[D[v]]] g n) →
        TendstoUniformlyOn g f atTop (quadrilateralCell v) := by
  obtain ⟨P, hP⟩ := exists_quadrilateralCell_h2ContinuousMap hv
  obtain ⟨f, hfc, hfu, hfP⟩ := hP u
  refine ⟨f, hfc, hfu, fun w g hw hgc hg => ?_⟩
  let : CompactSpace (quadrilateralCell v) :=
    isCompact_iff_compactSpace.mp (compact_quadrilateralCell v)
  have hPw (n : ℕ) (x : quadrilateralCell v) : P (w n) x = g n x := by
    obtain ⟨q, hqc, hqw, hqP⟩ := hP (w n)
    have hqc' : ContinuousOn q (closure (D[v] : Set V)) := by
      rwa [closure_quadrilateralOpenCell hv]
    have hgc' : ContinuousOn (g n) (closure (D[v] : Set V)) := by
      rw [closure_quadrilateralOpenCell hv]
      exact hgc n
    have he := hqc'.eqOn_closure_of_ae_eq (D[v]).isOpen hgc' (hqw.symm.trans (hg n))
    rw [closure_quadrilateralOpenCell hv] at he
    exact (hqP x).trans (he x.property)
  have hlim := (P.continuous.tendsto u).comp hw
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim
  rw [Metric.tendstoUniformlyOn_iff]
  refine fun ε hε => (hlim.eventually (eventually_lt_nhds hε)).mono fun n hn x hx => ?_
  have hd := (P u - P (w n)).norm_coe_le_norm ⟨x, hx⟩
  rw [ContinuousMap.sub_apply, hfP, hPw, ← dist_eq_norm, norm_sub_rev] at hd
  exact hd.trans_lt hn

/-- Local smooth approximation on a strictly convex bilinear quadrilateral.
The ambient approximants converge in the physical $H^2$ norm and uniformly on
the closed cell, including all four nodal values. -/
theorem quadrilateralCell_h2_smoothDensity {v : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (u : H₂[D[v]]) :
    ∃ (f : V → ℝ) (g : ℕ → V → ℝ) (w : ℕ → H₂[D[v]]),
      ContinuousOn f (quadrilateralCell v) ∧ fn u =ᵐ[μ[D[v]]] f ∧
      (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      (∀ n, fn (w n) =ᵐ[μ[D[v]]] g n) ∧ Tendsto w atTop (𝓝 u) ∧
      TendstoUniformlyOn g f atTop (quadrilateralCell v) ∧
      ∀ i : Fin 4, Tendsto (fun n => g n (v i)) atTop (𝓝 (f (v i))) := by
  have hc : Convex ℝ (D[v] : Set V) := by
    change Convex ℝ (interior (quadrilateralCell v))
    rw [quadrilateralCell_eq_convexHull hv]
    exact (convex_convexHull ℝ _).interior
  have hb : Bornology.IsBounded (D[v] : Set V) :=
    (compact_quadrilateralCell v).isBounded.subset interior_subset
  obtain ⟨g, hgs, hgc, w, hwg, hwu⟩ :=
    SobolevEuclidean.exists_seq_contDiff_hasCompactSupport_tendsto_of_convex hc hb
      (nonempty_interior_quadrilateralCell hv) u
  obtain ⟨f, hfc, hfu, hstab⟩ := exists_quadrilateralCell_h2_representative_uniformly hv u
  have ht := hstab w g hwu (fun n => (hgs n).continuous.continuousOn) hwg
  refine ⟨f, g, w, hfc, hfu, hgs, hgc, hwg, hwu, ht, fun i => ht.tendsto_at ?_⟩
  rw [quadrilateralCell_eq_convexHull hv]
  exact subset_convexHull ℝ _ (mem_range_self i)

end
end ElmanSilvesterWathen.Chapter01
