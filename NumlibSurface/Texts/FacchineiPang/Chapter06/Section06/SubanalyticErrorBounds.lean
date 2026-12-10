/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Continuous
import Numlib.Analysis.Analytic.SubanalyticResidualBound
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section06.ErrorBounds

/-!
# Subanalytic error bounds for finite constraint systems
-/

open Bornology ErrorBound Metric RealAnalyticGeometry Set

namespace FacchineiPang.Chapter06

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {X T : Set E} {g : ι → E → ℝ} {h : κ → E → ℝ}

private theorem sum_posPart_eq_zero_iff {f : ι → ℝ} :
    (∑ i, max 0 (f i)) = 0 ↔ ∀ i, f i ≤ 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ le_max_left 0 (f i))]
  simp only [Finset.mem_univ, true_implies, max_eq_left_iff]

private theorem sum_abs_eq_zero_iff {f : κ → ℝ} :
    (∑ j, |f j|) = 0 ↔ ∀ j, f j = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg (f j))]
  simp only [Finset.mem_univ, true_implies, abs_eq_zero]

/-- The compact bound in **Corollary 6.6.4** of [facchinei2003finite], from
bounded subanalytic complementation and planar analytic curve selection.
The constraint graphs are restricted to the closed ambient constraint domain. -/
theorem corollary_6_6_4_of_subanalytic_geometry
    (hX : IsClosed X) (hXs : IsSubanalytic X) (hT : IsCompact T)
    (hTs : IsSubanalytic T) (hTX : T ⊆ X)
    (hg : ∀ i, ContinuousOn (g i) X) (hh : ∀ j, ContinuousOn (h j) X)
    (hgs : ∀ i, IsSubanalytic (X.graphOn (g i))) (hhs : ∀ j, IsSubanalytic (X.graphOn (h j)))
    (hne : {x ∈ X | (∀ i, g i x ≤ 0) ∧ ∀ j, h j x = 0}.Nonempty)
    (hcomp : HasBoundedSubanalyticComplement (E × ℝ))
    (hplanar : HasBoundedSubanalyticComplement (ℝ × ℝ))
    (hselect : HasPlanarSubanalyticCurveSelection) :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x ∈ T,
      infDist x {y ∈ X | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} ≤
        c * ((∑ i, max 0 (g i x)) + ∑ j, |h j x|) ^ γ := by
  let S := {x ∈ X | (∀ i, g i x ≤ 0) ∧ ∀ j, h j x = 0}
  have hS : S = (X ∩ ⋂ i, X ∩ (g i) ⁻¹' Iic 0) ∩ ⋂ j, X ∩ (h j) ⁻¹' ({0} : Set ℝ) := by
    ext x
    simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Iic,
      mem_singleton_iff]
    exact ⟨fun ⟨hx, hg, hh⟩ ↦ ⟨⟨hx, fun i ↦ ⟨hx, hg i⟩⟩, fun j ↦ ⟨hx, hh j⟩⟩,
      fun ⟨⟨hx, hg⟩, hh⟩ ↦ ⟨hx, fun i ↦ (hg i).2, fun j ↦ (hh j).2⟩⟩
  have hSc : IsClosed S := by
    rw [hS]
    exact (hX.inter (isClosed_iInter fun i ↦
      (hg i).preimage_isClosed_of_isClosed hX isClosed_Iic)).inter
      (isClosed_iInter fun j ↦ (hh j).preimage_isClosed_of_isClosed hX isClosed_singleton)
  have hI : IsSubanalytic (Iic (0 : ℝ)) :=
    (isSemianalytic_setOf_le analyticOnNhd_id analyticOnNhd_const).isSubanalytic
  have hZ : IsSubanalytic ({0} : Set ℝ) :=
    (isSemianalytic_setOf_eq analyticOnNhd_id analyticOnNhd_const).isSubanalytic
  have hSs : IsSubanalytic S := by
    rw [hS]
    exact (hXs.inter (IsSubanalytic.iInter_finite fun i ↦
      isSubanalytic_inter_preimage_of_isClosed hX hXs (hg i) (hgs i) hI)).inter
      (IsSubanalytic.iInter_finite fun j ↦
        isSubanalytic_inter_preimage_of_isClosed hX hXs (hh j) (hhs j) hZ)
  let r₁ (x : E) := ∑ i, max 0 (g i x)
  let r₂ (x : E) := ∑ j, |h j x|
  have hc₁ : ∀ i, ContinuousOn (fun x ↦ max 0 (g i x)) T := fun i ↦
    continuousOn_const.sup ((hg i).mono hTX)
  have hc₂ : ∀ j, ContinuousOn (fun x ↦ |h j x|) T := fun j ↦ ((hh j).mono hTX).abs
  have hs₁ : IsSubanalytic (T.graphOn r₁) :=
    isSubanalytic_graphOn_sum_of_compact hT hTs _ _ (fun i _ ↦ hc₁ i) fun i _ ↦
      isSubanalytic_graphOn_postcomp_of_compact hT ((hg i).mono hTX)
        (continuous_const.max continuous_id).continuousOn
        (isSubanalytic_graphOn_restrict hTs hTX (hgs i)) isSemianalytic_graph_posPart.isSubanalytic
  have hs₂ : IsSubanalytic (T.graphOn r₂) :=
    isSubanalytic_graphOn_sum_of_compact hT hTs _ _ (fun j _ ↦ hc₂ j) fun j _ ↦
      isSubanalytic_graph_abs (isSubanalytic_graphOn_restrict hTs hTX (hhs j))
  have hr₁ : ContinuousOn r₁ T := continuousOn_finsetSum _ (fun i _ ↦ hc₁ i)
  have hr₂ : ContinuousOn r₂ T := continuousOn_finsetSum _ (fun j _ ↦ hc₂ j)
  have hnonneg₁ (x : E) : 0 ≤ r₁ x := Finset.sum_nonneg fun i _ ↦ le_max_left 0 (g i x)
  have hnonneg₂ (x : E) : 0 ≤ r₂ x := Finset.sum_nonneg fun j _ ↦ abs_nonneg (h j x)
  have hzero (x : E) (hx : x ∈ T) (he : r₁ x + r₂ x = 0) : x ∈ S := by
    obtain ⟨he₁, he₂⟩ := (add_eq_zero_iff_of_nonneg (hnonneg₁ x) (hnonneg₂ x)).mp he
    exact ⟨hTX hx, sum_posPart_eq_zero_iff.mp he₁, sum_abs_eq_zero_iff.mp he₂⟩
  obtain ⟨ρ, hρ, N, hN, hb⟩ := exists_compact_distance_power_comparison_of_subanalytic_graphOn
    hSc hne hSs hT (hr₁.add hr₂) (isSubanalytic_graphOn_add_of_compact hT hr₁ hr₂ hs₁ hs₂)
    (fun x _ ↦ add_nonneg (hnonneg₁ x) (hnonneg₂ x)) hzero hcomp hplanar hselect
  exact corollary_6_6_4_of_power_comparison hρ hN hb

/-- The compact bound in **Corollary 6.6.4** of [facchinei2003finite] with its
pointwise subanalytic graph hypotheses on a neighborhood of the domain. -/
theorem corollary_6_6_4_of_pointwise_subanalytic_geometry {U : Set E}
    (hX : IsClosed X) (hXs : IsSubanalytic X) (hT : IsCompact T)
    (hTs : IsSubanalytic T) (hTX : T ⊆ X) (hXU : X ⊆ U)
    (hg : ∀ i, ContinuousOn (g i) U) (hh : ∀ j, ContinuousOn (h j) U)
    (hgs : ∀ i, ∀ z ∈ U.graphOn (g i), IsSubanalyticAt (U.graphOn (g i)) z)
    (hhs : ∀ j, ∀ z ∈ U.graphOn (h j), IsSubanalyticAt (U.graphOn (h j)) z)
    (hne : {x ∈ X | (∀ i, g i x ≤ 0) ∧ ∀ j, h j x = 0}.Nonempty)
    (hcomp : HasBoundedSubanalyticComplement (E × ℝ))
    (hplanar : HasBoundedSubanalyticComplement (ℝ × ℝ))
    (hselect : HasPlanarSubanalyticCurveSelection) :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x ∈ T,
      infDist x {y ∈ X | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} ≤
        c * ((∑ i, max 0 (g i x)) + ∑ j, |h j x|) ^ γ :=
  corollary_6_6_4_of_subanalytic_geometry hX hXs hT hTs hTX
    (fun i ↦ (hg i).mono hXU) (fun j ↦ (hh j).mono hXU)
    (fun i ↦ isSubanalytic_graphOn_of_isClosed_of_pointwise hX hXs hXU
      ((hg i).mono hXU) (hgs i))
    (fun j ↦ isSubanalytic_graphOn_of_isClosed_of_pointwise hX hXs hXU
      ((hh j).mono hXU) (hhs j)) hne hcomp hplanar hselect

/-- The global bound in **Corollary 6.6.5** of [facchinei2003finite], from
bounded subanalytic complementation and planar analytic curve selection. -/
theorem corollary_6_6_5_of_subanalytic_geometry
    (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hgs : ∀ i, IsSubanalytic (univ.graphOn (g i)))
    (hne : {x | ∀ i, g i x ≤ 0}.Nonempty) (hbdd : IsBounded {x | ∀ i, g i x ≤ 0})
    (hcomp : HasBoundedSubanalyticComplement (E × ℝ))
    (hplanar : HasBoundedSubanalyticComplement (ℝ × ℝ))
    (hselect : HasPlanarSubanalyticCurveSelection) :
    ∃ c > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ x,
      infDist x {y | ∀ i, g i y ≤ 0} ≤ c * ((∑ i, max 0 (g i x)) + (∑ i, max 0 (g i x)) ^ γ) := by
  let r (x : E) := ∑ i, max 0 (g i x)
  have hg : ∀ i, ContinuousOn (g i) univ := fun i ↦ (hcv i).continuousOn isOpen_univ
  have hr : IsResidual r {x | ∀ i, g i x ≤ 0} :=
    ⟨fun x ↦ Finset.sum_nonneg fun i _ ↦ le_max_left 0 (g i x),
      fun _ ↦ sum_posPart_eq_zero_iff⟩
  have hrc : Continuous r := continuous_finsetSum _ fun i _ ↦
    continuous_const.max (continuousOn_univ.mp (hg i))
  have hrv : ConvexOn ℝ univ r := by
    classical
    unfold r
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((convexOn_const (0 : ℝ) convex_univ).sup (hcv i)).add ih
  refine corollary_6_6_5_of_compact_bounds hne hbdd hr hrc hrv fun U hU ↦ ?_
  obtain ⟨R, hUR⟩ := hU.isBounded.subset_closedBall (0 : E)
  have hUniv : IsSubanalytic (univ : Set E) := by
    have h' : IsSemianalytic {x : E | (0 : ℝ) = 0} :=
      isSemianalytic_setOf_eq analyticOnNhd_const analyticOnNhd_const
    simpa using h'.isSubanalytic
  obtain ⟨c, hc, γ, hγ, hh⟩ := corollary_6_6_4_of_subanalytic_geometry
    (h := fun j : Fin 0 ↦ j.elim0) isClosed_univ hUniv (isCompact_closedBall 0 R)
    (isSemianalytic_closedBall 0 R).isSubanalytic (subset_univ _) hg (fun j ↦ j.elim0)
    hgs (fun j ↦ j.elim0) (by simpa using hne) hcomp hplanar hselect
  exact ⟨c, hc, γ, hγ, fun x hx ↦ by simpa [r] using hh x (hUR hx)⟩

end FacchineiPang.Chapter06
