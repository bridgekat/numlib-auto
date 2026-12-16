/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SemianalyticGraphLimits
import NumlibSurface.Texts.Ye.Chapter01.Section03.NonlinearComplementarity
import NumlibSurface.Texts.Ye.Chapter01.Section03.NonlinearComplementarityBasics
import NumlibSurface.Texts.Ye.Chapter02.Section05

/-!
# Ye, Section 2.5: Nonlinear complementarity central paths

The extension after Corollary 2.19 of [ye1997interior] gives unique
central pairs at positive parameters for a continuous monotone field on
the nonnegative orthant. Their boundedness yields maximal complementary
cluster points at zero. A semianalytic field graph gives convergence of
the entire central family by analytic curve selection.

## Deviations from the source

* **Paragraph after Corollary 2.19** (correction). The source extends the convergence of
  Corollary 2.19 to monotone complementarity problems. The library proves that cluster points
  exist and are maximal, and convergence for a semianalytic graph. See
  `Ye.ncpCentralPath_cluster_maximal` and the counterexample
  `Ye.exists_ncpCentralPath_without_limit`.
-/

open Filter Matrix Set Topology Complementarity RealAnalyticGeometry
open scoped Matrix

namespace Ye

variable {n : Type*} [Fintype n]

/-- The central point equations for the nonlinear extension of Corollary 2.19
of [ye1997interior]. A central pair has positive coordinates and common
coordinate product equal to the positive central parameter. -/
def IsNCPCentralPoint (f : (n → ℝ) → n → ℝ) (μ : ℝ) (x s : n → ℝ) : Prop :=
  (x, s) ∈ ncpFeasibleSet f ∧ (∀ j, 0 < x j) ∧ (∀ j, 0 < s j) ∧
    0 < μ ∧ ∀ j, x j * s j = μ

open Complementarity.InteriorPoint in
/-- For a continuous monotone nonlinear complementarity problem with a
strictly feasible pair, every positive parameter has a unique central pair. -/
theorem ncpCentral_existsUnique {f : (n → ℝ) → n → ℝ}
    (hf : ContinuousOn f {x | 0 ≤ x})
    (hm : ∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (x - z) ⬝ᵥ (f x - f z))
    (hfeas : ∃ x₀, (∀ j, 0 < x₀ j) ∧ (∀ j, 0 < f x₀ j))
    {μ : ℝ} (hμ : 0 < μ) :
    ∃! p : (n → ℝ) × (n → ℝ), IsNCPCentralPoint f μ p.1 p.2 := by
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := n)
  let F : EuclideanSpace ℝ n → EuclideanSpace ℝ n := fun x ↦ e.symm (f (e x))
  let c : EuclideanSpace ℝ n := e.symm fun _ ↦ μ
  obtain ⟨x₀, hx₀, hs₀⟩ := hfeas
  have hcont : ContinuousOn F (interior (nonnegOrthant n)) :=
    e.symm.continuous.comp_continuousOn
      (hf.comp e.continuous.continuousOn fun _ hx ↦
        interior_subset (s := nonnegOrthant n) hx)
  have hmono (x y : EuclideanSpace ℝ n)
      (hx : x ∈ nonnegOrthant n) (hy : y ∈ nonnegOrthant n) :
      0 ≤ inner ℝ (x - y) (F x - F y) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    exact hm (e x) (e y) hx hy
  have hc : c ∈ interior (nonnegOrthant n) :=
    mem_interior_nonnegOrthant_iff.mpr fun _ ↦ hμ
  have hp₀ : (e.symm x₀, F (e.symm x₀)) ∈ positivePairs n := by
    refine ⟨mem_interior_nonnegOrthant_iff.mpr hx₀, mem_interior_nonnegOrthant_iff.mpr ?_⟩
    change ∀ j, 0 < e (F (e.symm x₀)) j
    simpa only [F, e.apply_symm_apply] using hs₀
  have hrange : (c, (0 : EuclideanSpace ℝ n)) ∈ residualMap F '' positivePairs n := by
    rw [image_residualMap_eq hcont
      (fun x hx y hy ↦ hmono x y (interior_subset hx) (interior_subset hy))]
    exact ⟨hc, (e.symm x₀, F (e.symm x₀)), hp₀, sub_self _⟩
  obtain ⟨⟨x, s⟩, hpos, he⟩ := hrange
  have hx := mem_interior_nonnegOrthant_iff.mp hpos.1
  have hs := mem_interior_nonnegOrthant_iff.mp hpos.2
  have hprod : coordProduct x s = c := congrArg Prod.fst he
  have hg : s = F x := sub_eq_zero.mp (congrArg Prod.snd he)
  have hsf : e s = f (e x) := by simp only [hg, F, e.apply_symm_apply]
  refine ⟨(e x, e s), ⟨⟨hsf, fun j ↦ (hx j).le, fun j ↦ (hs j).le⟩, hx, hs, hμ,
    fun j ↦ congrArg (fun a : EuclideanSpace ℝ n ↦ a j) hprod⟩, ?_⟩
  rintro ⟨z, t⟩ ⟨⟨ht, hzn, _⟩, hz, htpos, _, hzc⟩
  have hpos' : (e.symm z, e.symm t) ∈ positivePairs n :=
    ⟨mem_interior_nonnegOrthant_iff.mpr hz, mem_interior_nonnegOrthant_iff.mpr htpos⟩
  have hprod' : coordProduct (e.symm z) (e.symm t) = c := PiLp.ext hzc
  have hteq : F (e.symm z) = e.symm t := by
    change t = f z at ht
    simp only [F, e.apply_symm_apply, ht]
  have hpair := hmono (e.symm z) x hzn (interior_subset hpos.1)
  rw [hteq, ← hg] at hpair
  obtain ⟨hzEq, htEq⟩ := eq_of_coordProduct_eq_of_nonneg_inner_sub hpos' hpos
    (hprod'.trans hprod.symm) hpair
  exact Prod.ext (by rw [← hzEq, e.apply_symm_apply]) (by rw [← htEq, e.apply_symm_apply])

private theorem IsNCPCentralPoint.dotProduct_eq {f : (n → ℝ) → n → ℝ}
    {x s : n → ℝ} {μ : ℝ} (h : IsNCPCentralPoint f μ x s) :
    x ⬝ᵥ s = Fintype.card n * μ := by
  simp only [dotProduct, h.2.2.2.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem ncp_cross_dotProduct_le {f : (n → ℝ) → n → ℝ}
    (hm : ∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (x - z) ⬝ᵥ (f x - f z))
    {x s z t : n → ℝ} (hx : (x, s) ∈ ncpFeasibleSet f) (hz : (z, t) ∈ ncpFeasibleSet f) :
    x ⬝ᵥ t + z ⬝ᵥ s ≤ x ⬝ᵥ s + z ⬝ᵥ t := by
  have h := hm x z hx.2.1 hz.2.1
  rw [← hx.1, ← hz.1, sub_dotProduct, dotProduct_sub, dotProduct_sub] at h
  linarith only [h]

/-- In the monotone nonlinear extension of Corollary 2.19(i), the central
pairs at positive parameters bounded above form a bounded set. -/
theorem ncpCentral_isBounded {f : (n → ℝ) → n → ℝ}
    (hm : ∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (x - z) ⬝ᵥ (f x - f z))
    {x₀ : n → ℝ} (hx₀ : ∀ j, 0 < x₀ j) (hs₀ : ∀ j, 0 < f x₀ j) (μ₀ : ℝ) :
    Bornology.IsBounded {p : (n → ℝ) × (n → ℝ) |
      ∃ μ ≤ μ₀, IsNCPCentralPoint f μ p.1 p.2} := by
  let s₀ := f x₀
  let C : ℝ := max 0 (x₀ ⬝ᵥ s₀ + Fintype.card n * μ₀)
  have hC : 0 ≤ C := le_max_left _ _
  let Rx := ∑ j, C / s₀ j
  let Rs := ∑ j, C / x₀ j
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max Rx Rs, ?_⟩
  rintro ⟨x, s⟩ ⟨μ, hμ, h⟩
  have hbound := ncp_cross_dotProduct_le hm h.1
    (show (x₀, s₀) ∈ ncpFeasibleSet f from ⟨rfl, fun j ↦ (hx₀ j).le, fun j ↦ (hs₀ j).le⟩)
  rw [h.dotProduct_eq] at hbound
  have hcross : x ⬝ᵥ s₀ + x₀ ⬝ᵥ s ≤ C := by
    have hle := mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg' (α := ℝ) (Fintype.card n))
    calc
      x ⬝ᵥ s₀ + x₀ ⬝ᵥ s ≤ x₀ ⬝ᵥ s₀ + Fintype.card n * μ₀ := by
        linarith only [hbound, hle]
      _ ≤ C := le_max_right _ _
  have hxgap := (le_add_of_nonneg_right
    (dotProduct_nonneg_of_nonneg (fun j ↦ (hx₀ j).le) h.1.2.2)).trans hcross
  have hsgap : s ⬝ᵥ x₀ ≤ C := by
    rw [dotProduct_comm]
    exact (le_add_of_nonneg_left
      (dotProduct_nonneg_of_nonneg h.1.2.1 (fun j ↦ (hs₀ j).le))).trans hcross
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le_max (norm_le_sum_div_of_dotProduct_le hC h.1.2.1 hs₀ hxgap)
    (norm_le_sum_div_of_dotProduct_le hC h.1.2.2 hx₀ hsgap)

private theorem ncpSolution_coords_le_of_central {f : (n → ℝ) → n → ℝ}
    (hm : ∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (x - z) ⬝ᵥ (f x - f z))
    {x s z t : n → ℝ} {μ : ℝ} (h : IsNCPCentralPoint f μ x s)
    (h' : NonlinearComplementaritySolution f z t) (j : n) :
    z j ≤ Fintype.card n * x j ∧ t j ≤ Fintype.card n * s j := by
  have ha := nonlinearComplementaritySolution_iff_feasible_gap_zero.mp h'
  have hcross := ncp_cross_dotProduct_le hm h.1 ha.1
  rw [h.dotProduct_eq, show z ⬝ᵥ t = 0 from ha.2, add_zero] at hcross
  have hleft (i : n) : 0 ≤ x i * t i := mul_nonneg (h.2.1 i).le (h'.2.2.1 i)
  have hright (i : n) : 0 ≤ z i * s i := mul_nonneg (h'.2.1 i) (h.2.2.1 i).le
  have hz : z j * s j ≤ Fintype.card n * μ :=
    (Finset.single_le_sum (fun i _ ↦ hright i) (Finset.mem_univ j)).trans
      ((le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ hleft i)).trans hcross)
  have ht : x j * t j ≤ Fintype.card n * μ :=
    (Finset.single_le_sum (fun i _ ↦ hleft i) (Finset.mem_univ j)).trans
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hright i)).trans hcross)
  rw [← h.2.2.2.2 j, ← mul_assoc] at hz
  rw [← h.2.2.2.2 j, mul_left_comm] at ht
  exact ⟨le_of_mul_le_mul_right hz (h.2.2.1 j), le_of_mul_le_mul_left ht (h.2.1 j)⟩

/-- Every zero-parameter cluster point of the nonlinear central path is a
maximal complementarity solution.

**Correction.** This replaces the convergence that the paragraph after Corollary 2.19 claims
for monotone complementarity problems; `Ye.exists_ncpCentralPath_without_limit` is a central
path without a limit. -/
theorem ncpCentralPath_cluster_maximal {f : (n → ℝ) → n → ℝ}
    (hf : ContinuousOn f {x | 0 ≤ x})
    (hm : ∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (x - z) ⬝ᵥ (f x - f z))
    {p : ℝ → (n → ℝ) × (n → ℝ)}
    (hp : ∀ μ > 0, IsNCPCentralPoint f μ (p μ).1 (p μ).2)
    {a : (n → ℝ) × (n → ℝ)} (ha : MapClusterPt a (𝓝[>] (0 : ℝ)) p) :
    IsMaximalNCPSolution f a.1 a.2 := by
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp ha
  have hpos : ∀ᶠ μ : ℝ in 𝓝[>] (0 : ℝ), 0 < μ := self_mem_nhdsWithin
  have hc : ∀ᶠ μ : ℝ in (U : Filter ℝ), IsNCPCentralPoint f μ (p μ).1 (p μ).2 :=
    hU (hpos.mono hp)
  have hμlim : Tendsto id (U : Filter ℝ) (𝓝 (0 : ℝ)) :=
    (tendsto_id.mono_left hU).mono_right nhdsWithin_le_nhds
  have hlimx : Tendsto (fun μ ↦ (p μ).1) (U : Filter ℝ) (𝓝 a.1) :=
    continuousAt_fst.tendsto.comp hlim
  have hlims : Tendsto (fun μ ↦ (p μ).2) (U : Filter ℝ) (𝓝 a.2) :=
    continuousAt_snd.tendsto.comp hlim
  have hxc (j : n) : Tendsto (fun μ ↦ (p μ).1 j) (U : Filter ℝ) (𝓝 (a.1 j)) :=
    (continuous_apply j).continuousAt.tendsto.comp hlimx
  have hsc (j : n) : Tendsto (fun μ ↦ (p μ).2 j) (U : Filter ℝ) (𝓝 (a.2 j)) :=
    (continuous_apply j).continuousAt.tendsto.comp hlims
  have hxn : 0 ≤ a.1 := fun j ↦ ge_of_tendsto (hxc j) (hc.mono fun _ h ↦ h.1.2.1 j)
  have hsn : 0 ≤ a.2 := fun j ↦ ge_of_tendsto (hsc j) (hc.mono fun _ h ↦ h.1.2.2 j)
  have hflim := (hf a.1 hxn).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hlimx, hc.mono fun _ h ↦ h.1.2.1⟩)
  have hgraph : a.2 = f a.1 := tendsto_nhds_unique_of_eventuallyEq hlims hflim
    (hc.mono fun _ h ↦ h.1.1)
  refine ⟨⟨hgraph, hxn, hsn, fun j ↦ ?_⟩, fun z t h ↦ ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq ((hxc j).mul (hsc j)) hμlim
      (hc.mono fun _ h ↦ h.2.2.2.2 j)
  · constructor
    · intro j hj
      have hh := ge_of_tendsto ((hxc j).const_mul (Fintype.card n : ℝ))
        (hc.mono fun _ hμ ↦ (ncpSolution_coords_le_of_central hm hμ h j).1)
      exact pos_of_mul_pos_right (hj.trans_le hh) (Nat.cast_nonneg _)
    · intro j hj
      have hh := ge_of_tendsto ((hsc j).const_mul (Fintype.card n : ℝ))
        (hc.mono fun _ hμ ↦ (ncpSolution_coords_le_of_central hm hμ h j).2)
      exact pos_of_mul_pos_right (hj.trans_le hh) (Nat.cast_nonneg _)

/-- The nonlinear central path has a maximal complementary cluster point
as its positive parameter tends to zero. -/
theorem ncpCentralPath_exists_maximal_cluster {f : (n → ℝ) → n → ℝ}
    (hf : ContinuousOn f {x | 0 ≤ x})
    (hm : ∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (x - z) ⬝ᵥ (f x - f z))
    {p : ℝ → (n → ℝ) × (n → ℝ)}
    (hp : ∀ μ > 0, IsNCPCentralPoint f μ (p μ).1 (p μ).2) :
    ∃ a, MapClusterPt a (𝓝[>] (0 : ℝ)) p ∧ IsMaximalNCPSolution f a.1 a.2 := by
  let S : Set ((n → ℝ) × (n → ℝ)) :=
    {a | ∃ μ ≤ (1 : ℝ), IsNCPCentralPoint f μ a.1 a.2}
  have h₁ := hp 1 zero_lt_one
  have hS : IsCompact (closure S) :=
    (ncpCentral_isBounded hm h₁.2.1 (h₁.1.1 ▸ h₁.2.2.1) 1).isCompact_closure
  have hmem : ∀ᶠ μ : ℝ in 𝓝[>] (0 : ℝ), p μ ∈ closure S := by
    have hpos : ∀ᶠ μ : ℝ in 𝓝[>] (0 : ℝ), 0 < μ := self_mem_nhdsWithin
    have hlt : ∀ᶠ μ : ℝ in 𝓝[>] (0 : ℝ), μ < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hpos, hlt] with μ hμ hμ'
    exact subset_closure ⟨μ, hμ'.le, hp μ hμ⟩
  obtain ⟨a, _, ha⟩ := hS.exists_mapClusterPt
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr hmem))
  exact ⟨a, ha, ncpCentralPath_cluster_maximal hf hm hp ha⟩

private theorem ncpCentral_isSemianalytic {f : (n → ℝ) → n → ℝ}
    (hf : IsSemianalytic ({x | 0 ≤ x}.graphOn f)) :
    IsSemianalytic {q : ℝ × ((n → ℝ) × (n → ℝ)) |
      IsNCPCentralPoint f q.1 q.2.1 q.2.2} := by
  let E := ℝ × ((n → ℝ) × (n → ℝ))
  have hgraph : IsSemianalytic
      {q : E | q.2 ∈ {x | 0 ≤ x}.graphOn f} :=
    hf.preimage analyticOnNhd_snd
  have hμ : IsSemianalytic {q : E | 0 < q.1} :=
    isSemianalytic_setOf_lt analyticOnNhd_const analyticOnNhd_fst
  have hx (i : n) : AnalyticOnNhd ℝ (fun q : E ↦ q.2.1 i) univ :=
    analyticOnNhd_pi_iff.mp (analyticOnNhd_fst.comp analyticOnNhd_snd (mapsTo_univ _ _)) i
  have hs (i : n) : AnalyticOnNhd ℝ (fun q : E ↦ q.2.2 i) univ :=
    analyticOnNhd_pi_iff.mp (analyticOnNhd_snd.comp analyticOnNhd_snd (mapsTo_univ _ _)) i
  have hxp : IsSemianalytic (⋂ i : n, {q : E | 0 < q.2.1 i}) :=
    IsSemianalytic.iInter_finite fun i ↦ isSemianalytic_setOf_lt analyticOnNhd_const (hx i)
  have hsp : IsSemianalytic (⋂ i : n, {q : E | 0 < q.2.2 i}) :=
    IsSemianalytic.iInter_finite fun i ↦ isSemianalytic_setOf_lt analyticOnNhd_const (hs i)
  have hprod : IsSemianalytic (⋂ i : n, {q : E | q.2.1 i * q.2.2 i = q.1}) :=
    IsSemianalytic.iInter_finite fun i ↦
      isSemianalytic_setOf_eq ((hx i).mul (hs i)) analyticOnNhd_fst
  convert hgraph.inter (hxp.inter (hsp.inter (hμ.inter hprod))) using 1
  ext q
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_graphOn, IsNCPCentralPoint,
    mem_ncpFeasibleSet]
  constructor
  · rintro ⟨⟨he, hx', _⟩, hp, hs', hμ', hprod'⟩
    exact ⟨⟨hx', he.symm⟩, hp, hs', hμ', hprod'⟩
  · rintro ⟨⟨hx', he⟩, hp, hs', hμ', hprod'⟩
    exact ⟨⟨he.symm, hx', fun j ↦ (hs' j).le⟩, hp, hs', hμ', hprod'⟩

/-- With a semianalytic field graph, the nonlinear central path converges
to a maximal complementarity solution as the parameter tends down to zero.

**Correction.** The paragraph after Corollary 2.19 claims convergence for every continuous
monotone field. The statement assumes a semianalytic graph; `Ye.exists_ncpCentralPath_without_limit`
is a central path without a limit. -/
theorem ncpCentralPath_tendsto_of_isSemianalytic_graph {f : (n → ℝ) → n → ℝ}
    (hf : ContinuousOn f {x | 0 ≤ x})
    (hm : ∀ x z, 0 ≤ x → 0 ≤ z → 0 ≤ (x - z) ⬝ᵥ (f x - f z))
    (hF : IsSemianalytic ({x | 0 ≤ x}.graphOn f))
    {p : ℝ → (n → ℝ) × (n → ℝ)}
    (hp : ∀ μ > 0, IsNCPCentralPoint f μ (p μ).1 (p μ).2) :
    ∃ a, Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 a) ∧ IsMaximalNCPSolution f a.1 a.2 := by
  have h₁ := hp 1 zero_lt_one
  have hfeas : ∃ x₀, (∀ j, 0 < x₀ j) ∧ (∀ j, 0 < f x₀ j) :=
    ⟨(p 1).1, h₁.2.1, h₁.1.1 ▸ h₁.2.2.1⟩
  have hgraph : IsSemianalytic ((Ioi (0 : ℝ)).graphOn p) := by
    convert ncpCentral_isSemianalytic hF using 1
    ext q
    rw [mem_graphOn]
    change (0 < q.1 ∧ p q.1 = q.2) ↔ IsNCPCentralPoint f q.1 q.2.1 q.2.2
    constructor
    · rintro ⟨hμ, he⟩
      rw [← he]
      exact hp q.1 hμ
    · intro hq
      have hμ := hq.2.2.2.1
      exact ⟨hμ, (ncpCentral_existsUnique hf hm hfeas hμ).unique (hp _ hμ) hq⟩
  obtain ⟨a, ha, hmax⟩ := ncpCentralPath_exists_maximal_cluster hf hm hp
  exact ⟨a, hgraph.tendsto_of_mapClusterPt_graphOn_Ioi ha, hmax⟩

end Ye
