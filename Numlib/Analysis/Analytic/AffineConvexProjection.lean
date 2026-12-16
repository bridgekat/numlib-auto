/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.ConvexMaximum
import Numlib.Analysis.Analytic.ConvexProjection
import Numlib.Analysis.Convex.Set.RelativeInterior
import Numlib.Analysis.InnerProductSpace.Projection.AffineCoordinates

/-!
# Projector graphs for convex analytic inequalities in their affine hull
-/

open Constrained ConvexAnalysis Filter InnerProductSpace Metric Set Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A projector graph in affine subspace coordinates gives the ambient
projector graph by an analytic preimage and an affine output condition. -/
theorem isSubanalytic_graph_bestApprox_of_affine_coordinates (V : Submodule ℝ E) (a : E)
    {S : Set E} (hne : S.Nonempty) (hcl : IsClosed S) (hcv : Convex ℝ S)
    (hsub : ∀ y ∈ S, y - a ∈ V)
    (hgraph : IsSubanalytic (range (fun z : V ↦
      (z, bestApprox ((fun v : V ↦ a + (v : E)) ⁻¹' S) z)))) :
    IsSubanalytic (range (fun z ↦ (z, bestApprox S z))) := by
  let := FiniteDimensional.completeSpace ℝ E
  let := FiniteDimensional.completeSpace ℝ V
  let embed (v : V) := a + (v : E)
  let proj (y : E) := V.orthogonalProjectionOnto (y - a)
  let G := range (fun z : V ↦ (z, bestApprox (embed ⁻¹' S) z))
  let Q (z : E × E) := (proj z.1, proj z.2)
  have hEmbed : AnalyticOnNhd ℝ embed univ :=
    analyticOnNhd_const.add (V.subtypeL.analyticOnNhd univ)
  have hProj : AnalyticOnNhd ℝ proj univ :=
    (V.orthogonalProjectionOnto.analyticOnNhd univ).comp
      (analyticOnNhd_id.sub analyticOnNhd_const) (mapsTo_univ _ _)
  have hQ : AnalyticOnNhd ℝ Q univ :=
    (hProj.comp analyticOnNhd_fst (mapsTo_univ _ _)).prod
      (hProj.comp analyticOnNhd_snd (mapsTo_univ _ _))
  let A := {y : E | ‖embed (proj y) - y‖ ^ 2 = 0}
  have hA : IsSubanalytic A := by
    exact (isSemianalytic_setOf_eq
      (analyticOnNhd_norm_sq.comp
        ((hEmbed.comp hProj (mapsTo_univ _ _)).sub analyticOnNhd_id) (mapsTo_univ _ _))
      (analyticOnNhd_const (v := (0 : ℝ)))).isSubanalytic
  have hmemA (y : E) : y ∈ A ↔ embed (proj y) = y := by
    simp only [A, mem_ofPred_eq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  have hproj_embed (v : V) : proj (embed v) = v := by
    change V.orthogonalProjectionOnto (a + (v : E) - a) = v
    rw [show a + (v : E) - a = (v : E) by abel]
    exact V.orthogonalProjectionOnto_mem_subspace_eq_self v
  have hbest (x : E) : bestApprox S x = embed (bestApprox (embed ⁻¹' S) (proj x)) :=
    V.bestApprox_eq_add_of_sub_mem hne hcl hcv a hsub x
  have hG : IsSubanalytic G := hgraph
  convert (hG.preimage hQ).inter (hA.preimage analyticOnNhd_snd) using 1
  ext ⟨x, y⟩
  constructor
  · rintro ⟨z, hz⟩
    have hzx : z = x := congrArg Prod.fst hz
    subst z
    have hey : embed (bestApprox (embed ⁻¹' S) (proj x)) = y :=
      (hbest x).symm.trans (congrArg Prod.snd hz)
    have he : proj y = bestApprox (embed ⁻¹' S) (proj x) := by
      rw [← hey, hproj_embed]
    exact ⟨⟨proj x, Prod.ext rfl he.symm⟩,
      (hmemA y).mpr (by rw [he]; exact hey)⟩
  · rintro ⟨⟨z, hz⟩, hy⟩
    have hzx : z = proj x := congrArg Prod.fst hz
    subst z
    have he : bestApprox (embed ⁻¹' S) (proj x) = proj y := congrArg Prod.snd hz
    exact ⟨x, Prod.ext rfl ((hbest x).trans ((congrArg embed he).trans ((hmemA y).mp hy)))⟩

/-- The projector onto the nonempty feasible set of finitely many convex
analytic inequalities has a subanalytic graph. On the affine hull the
constraints tight at a relative-interior point are constant, and the
remaining constraints have a strict feasible point. -/
theorem isSubanalytic_graph_bestApprox_of_nonempty_analytic_inequalities
    {ι : Type*} [Finite ι] {g : ι → E → ℝ}
    (hg : ∀ i, AnalyticOnNhd ℝ (g i) univ) (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hne : (inequalityFeasible g).Nonempty) :
    IsSubanalytic (range (fun z ↦ (z, bestApprox (inequalityFeasible g) z))) := by
  classical
  let K := inequalityFeasible g
  have hK : K = ⋂ i, {p | g i p ≤ 0} := by ext p; simp [K, inequalityFeasible]
  have hcl : IsClosed K := by
    rw [hK]
    exact isClosed_iInter fun i ↦
      isClosed_le (continuousOn_univ.mp (hg i).continuousOn) continuous_const
  have hc : Convex ℝ K := by
    rw [hK]
    exact convex_iInter fun i ↦ by simpa using (hcv i).convex_le 0
  obtain ⟨a, ha⟩ := (intrinsicInterior_nonempty hc).mpr hne
  have haK : a ∈ K := intrinsicInterior_subset ha
  obtain ⟨haAff, ε, hε, hball⟩ := mem_intrinsicInterior_iff.mp ha
  let V := (affineSpan ℝ K).direction
  let embed (v : V) := a + (v : E)
  let f (i : ι) (v : V) := g i (embed v)
  have hEmbed : AnalyticOnNhd ℝ embed univ :=
    analyticOnNhd_const.add (V.subtypeL.analyticOnNhd univ)
  have hf (i : ι) : AnalyticOnNhd ℝ (f i) univ := (hg i).comp hEmbed (mapsTo_univ _ _)
  have hfConvex (i : ι) : ConvexOn ℝ univ (f i) := by
    have h := ((hcv i).translate_right a).comp_linearMap V.subtype
    simp only [Set.preimage_univ] at h
    exact h
  have hnear : ∀ᶠ v : V in 𝓝 (0 : V), embed v ∈ K := by
    filter_upwards [ball_mem_nhds (0 : V) hε] with v hv
    have hAff : embed v ∈ affineSpan ℝ K := by
      change a + (v : E) ∈ affineSpan ℝ K
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction v.2 haAff
    apply hball (embed v) hAff
    rw [dist_eq_norm, show embed v - a = (v : E) by dsimp [embed]; abel]
    exact mem_ball_zero_iff.mp hv
  have hf0 (i : ι) : f i 0 = g i a := by simp [f, embed]
  have hflat (i : ι) (hi : g i a = 0) (v : V) : f i v = 0 := by
    have hmax : IsLocalMax (f i) (0 : V) := by
      change ∀ᶠ v in 𝓝 (0 : V), f i v ≤ f i 0
      exact hnear.mono fun v hv ↦ (hv i).trans_eq (hi.symm.trans (hf0 i).symm)
    have he := (hfConvex i).eq_const_of_analyticOnNhd_of_isLocalMax (hf i) hmax
    exact (congrFun he v).trans ((hf0 i).trans hi)
  let J := {i : ι // g i a < 0}
  let fJ (j : J) := f j.1
  have hdelete : embed ⁻¹' K = inequalityFeasible fJ := by
    ext v
    constructor
    · intro hv j
      exact hv j.1
    · intro hv i
      by_cases hi : g i a < 0
      · exact hv ⟨i, hi⟩
      · exact (hflat i (le_antisymm (haK i) (le_of_not_gt hi)) v).le
  have hstrict (j : J) : fJ j 0 < 0 := (hf0 j.1).trans_lt j.2
  have hcoord : IsSubanalytic (range (fun z : V ↦ (z, bestApprox (embed ⁻¹' K) z))) := by
    rw [hdelete]
    exact isSubanalytic_graph_bestApprox_of_analytic_inequalities
      (fun j ↦ hf j.1) (fun j ↦ hfConvex j.1) hstrict
  have hsub (y : E) (hy : y ∈ K) : y - a ∈ V :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hy) haAff
  exact isSubanalytic_graph_bestApprox_of_affine_coordinates V a hne hcl hc hsub hcoord

end RealAnalyticGeometry
