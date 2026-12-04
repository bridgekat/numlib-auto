/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Topology
import Numlib.Analysis.Analytic.OpenPreparedArcs
import Numlib.Analysis.Analytic.RegularLineFamily

/-!
# Analytic curve selection for planar semianalytic sets
-/

open Filter Metric Set Topology Polynomial
open scoped BigOperators Polynomial

namespace RealAnalyticGeometry

/-- A nonzero analytic unit in a Weierstrass preparation has constant local sign.
Therefore the strict positivity germ is determined by a signed prepared polynomial. -/
theorem _root_.AnalyticAt.exists_signed_prepared_plane_germ {f : ℝ × ℝ → ℝ}
    (hf : AnalyticAt ℝ f (0, 0)) (hfinite : analyticOrderAt (fun t : ℝ ↦ f (0, t)) 0 ≠ ⊤) :
    ∃ (d : ℕ) (a : ℕ → ℝ → ℝ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      (∀ j, AnalyticAt ℝ (a j) 0) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), 0 < f z ↔
        0 < σ * (monicWithLowerCoefficients d (a · z.1)).eval z.2 := by
  let d := analyticOrderNatAt (fun t : ℝ ↦ f (0, t)) 0
  have horder : analyticOrderAt (fun t : ℝ ↦ f (0, t)) 0 = d :=
    (Nat.cast_analyticOrderNatAt hfinite).symm
  obtain ⟨u, a, hu, hu₀, ha, _, he⟩ := hf.exists_weierstrass_preparation_plane horder
  have he' : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0),
      f z = u z * (monicWithLowerCoefficients d (a · z.1)).eval z.2 := by
    simpa only [eval_monicWithLowerCoefficients] using he
  rcases lt_or_gt_of_ne hu₀ with hneg | hpos
  · refine ⟨d, a, -1, Or.inr rfl, ha, ?_⟩
    have hn : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), u z < 0 :=
      hu.continuousAt.eventually_mem (Iio_mem_nhds hneg)
    filter_upwards [he', hn] with z hz hzu
    rw [hz, ← neg_mul_neg (u z), mul_pos_iff_of_pos_left (neg_pos.mpr hzu), neg_mul, one_mul]
  · refine ⟨d, a, 1, Or.inl rfl, ha, ?_⟩
    have hp : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), 0 < u z :=
      hu.continuousAt.eventually_mem (Ioi_mem_nhds hpos)
    filter_upwards [he', hp] with z hz hzu
    rw [hz, one_mul, mul_pos_iff_of_pos_left hzu]

/-- Every punctured semianalytic plane germ determined by finitely many strict
analytic inequalities admits an analytic arc. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_strict_analytic_germ
    {S : Set (ℝ × ℝ)} (hS : IsSemianalytic S) {x : ℝ × ℝ}
    (hcl : x ∈ closure S) (hmiss : x ∉ S) {ι : Type*} (I : Finset ι)
    (f : ι → ℝ × ℝ → ℝ) (hf : ∀ i ∈ I, AnalyticAt ℝ (f i) x)
    (hRep : ∀ᶠ z in 𝓝 x, z ∈ S ↔ ∀ i ∈ I, 0 < f i z) :
    HasAnalyticArcWithinAt S x := by
  classical
  let : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hNonzero (i : ι) (hi : i ∈ I) : ¬ f i =ᶠ[𝓝 x] 0 := by
    intro hzero
    have hmem : ∀ᶠ z in 𝓝[S] x, z ∈ S := self_mem_nhdsWithin
    obtain ⟨z, hzs, hP, h0⟩ := (hmem.and ((hRep.and hzero).filter_mono nhdsWithin_le_nhds)).exists
    exact ((hP.mp hzs) i hi).ne' h0
  obtain ⟨v, hv, ho⟩ := AnalyticAt.exists_line_finite_orders hf hNonzero
  obtain ⟨e, he⟩ := ContinuousLinearEquiv.exists_plane_chart_with_vertical hv
  let φ := e.toHomeomorph.trans (Homeomorph.addRight x)
  have hφ (z : ℝ × ℝ) : φ z = x + e z := add_comm _ _
  have hφ₀ : φ (0, 0) = x := by
    change φ 0 = x
    simp [hφ]
  have hφA : AnalyticOnNhd ℝ φ univ := by
    intro z _
    simp only [show (φ : ℝ × ℝ → ℝ × ℝ) = fun z ↦ x + e z from funext hφ]
    exact analyticAt_const.add (e.toContinuousLinearMap.analyticAt z)
  let T := φ ⁻¹' S
  have hT : IsSemianalytic T := hS.preimage hφA
  have hclT : (0, 0) ∈ closure T := by
    change (0, 0) ∈ closure (φ ⁻¹' S)
    rw [← φ.preimage_closure, mem_preimage, hφ₀]
    exact hcl
  have hmt : (0, 0) ∉ T := by
    change φ (0, 0) ∉ S
    rwa [hφ₀]
  let g (i : ι) (z : ℝ × ℝ) := f i (φ z)
  have hsign (i : ι) :
      ∃ (d : ℕ) (a : ℕ → ℝ → ℝ) (σ : ℝ), i ∈ I → (σ = 1 ∨ σ = -1) ∧
        (∀ j, AnalyticAt ℝ (a j) 0) ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), 0 < g i z ↔
          0 < σ * (monicWithLowerCoefficients d (a · z.1)).eval z.2 := by
    by_cases hi : i ∈ I
    · have hg : AnalyticAt ℝ (g i) (0, 0) := (hf i hi).fun_comp_of_eq (hφA _ (mem_univ _)) hφ₀
      have hVert : analyticOrderAt (fun t : ℝ ↦ g i (0, t)) 0 ≠ ⊤ := by
        simpa only [g, hφ, he] using ho i hi
      obtain ⟨d, a, σ, hs, ha, hp⟩ := hg.exists_signed_prepared_plane_germ hVert
      exact ⟨d, a, σ, fun _ ↦ ⟨hs, ha, hp⟩⟩
    · exact ⟨0, fun _ _ ↦ 0, 1, fun hh ↦ (hi hh).elim⟩
  choose d a σ hs using hsign
  have hφT : Tendsto φ (𝓝 ((0, 0) : ℝ × ℝ)) (𝓝 x) := by
    simpa only [hφ₀] using (φ.continuous.continuousAt (x := ((0, 0) : ℝ × ℝ))).tendsto
  have hP := (eventually_all_finset I).mpr (fun i hi ↦ (hs i hi).2.2)
  have hEq : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), z ∈ T ↔ ∀ i ∈ I,
      0 < σ i * (monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2 := by
    filter_upwards [hφT.eventually hRep, hP] with z hz hp
    exact hz.trans ⟨fun h i hi ↦ (hp i hi).mp (h i hi), fun h i hi ↦ (hp i hi).mpr (h i hi)⟩
  have hArc := hT.hasAnalyticArcWithinAt_of_prepared_inequalities hclT hmt I d a σ
    (fun i hi j _ ↦ (hs i hi).2.1 j)
    (fun i hi ↦ by rcases (hs i hi).1 with h | h <;> rw [h] <;> norm_num) hEq
  have hImg := hArc.mapsTo hφA (fun _ hz ↦ hz : MapsTo φ T S)
  rwa [hφ₀] at hImg

private theorem isSemianalytic_plane_closedBall (x : ℝ × ℝ) (r : ℝ) :
    IsSemianalytic (closedBall x r) := by
  rw [← closedBall_prod_same]
  exact (isSemianalytic_closedBall x.1 r).prod (isSemianalytic_closedBall x.2 r)

/-- At every missing closure point of a real planar semianalytic set there is an
analytic arc whose positive part stays in the set. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt
    {S : Set (ℝ × ℝ)} (hS : IsSemianalytic S) {x : ℝ × ℝ}
    (hcl : x ∈ closure S) (hmiss : x ∉ S) :
    HasAnalyticArcWithinAt S x := by
  classical
  obtain ⟨U, hU, hxU, pieces, hp, he⟩ := hS x
  have hclU : x ∈ closure (S ∩ U) := by
    have hmem : U ∈ 𝓝[S] x := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU)
    rw [mem_closure_iff_nhdsWithin_neBot, nhdsWithin_inter_of_mem' hmem]
    exact mem_closure_iff_nhdsWithin_neBot.mp hcl
  rw [he, Finset.closure_biUnion] at hclU
  obtain ⟨B, hB, hclB⟩ := mem_iUnion₂.mp hclU
  have hBS : B ⊆ S := fun y hy ↦
    (show y ∈ S ∩ U from he ▸ mem_iUnion₂.mpr ⟨B, hB, hy⟩).1
  have hbasic := hp B hB
  obtain ⟨eqs, ineqs, heqs, hiqs, hBE⟩ := hp B hB
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  let K := closedBall x (r / 2)
  have hKU : K ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hBall
  have hKO : K ⊆ ball x r := closedBall_subset_ball (half_lt_self hr)
  have hKm : K ∈ 𝓝 x := closedBall_mem_nhds _ (half_pos hr)
  let T := B ∩ K
  have hT : IsSemianalytic T :=
    IsBasicSemianalyticOn.inter_closed_patch hbasic hKU
      (isSemianalytic_plane_closedBall _ _) isClosed_closedBall
  have hclT : x ∈ closure T := by
    change x ∈ closure (B ∩ K)
    have hmem : K ∈ 𝓝[B] x := mem_nhdsWithin_of_mem_nhds hKm
    rw [mem_closure_iff_nhdsWithin_neBot, nhdsWithin_inter_of_mem' hmem]
    exact mem_closure_iff_nhdsWithin_neBot.mp hclB
  have hTS : T ⊆ S := inter_subset_left.trans hBS
  have hmissT : x ∉ T := fun h ↦ hmiss (hTS h)
  have hArc : HasAnalyticArcWithinAt T x := by
    by_cases hn : ∃ f ∈ eqs, ¬ f =ᶠ[𝓝 x] 0
    · obtain ⟨f, hf, hfn⟩ := hn
      have hThin : interior T = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        have hyO : y ∈ ball x r := hKO (interior_subset hy).2
        have hyF : f =ᶠ[𝓝 y] 0 :=
          (show ∀ᶠ z in 𝓝 y, z ∈ T from mem_interior_iff_mem_nhds.mp hy).mono
            fun _ hz ↦ (hBE ▸ hz.1).2.1 f hf
        have hfa : AnalyticOnNhd ℝ f (ball x r) := (heqs f hf).mono hBall
        have heq := hfa.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
          (convex_ball _ _).isPreconnected hyO hyF
        exact hfn ((show ∀ᶠ z in 𝓝 x, z ∈ ball x r from ball_mem_nhds _ hr).mono
          fun _ hz ↦ heq hz)
      exact hT.hasAnalyticArcWithinAt_of_emptyInterior hThin hclT hmissT
    · push Not at hn
      have hzero : ∀ᶠ z in 𝓝 x, ∀ f ∈ eqs, f z = 0 :=
        (eventually_all_finset eqs).mpr hn
      have hk : ∀ᶠ z in 𝓝 x, z ∈ K := hKm
      have hRep : ∀ᶠ z in 𝓝 x, z ∈ T ↔ ∀ f ∈ ineqs, 0 < f z := by
        filter_upwards [hzero, hk] with z hz hzK
        change z ∈ B ∩ K ↔ _
        rw [hBE]
        exact ⟨fun h ↦ h.1.2.2, fun h ↦ ⟨⟨hKU hzK, hz, h⟩, hzK⟩⟩
      exact hT.hasAnalyticArcWithinAt_of_strict_analytic_germ hclT hmissT ineqs id
        (fun f hf ↦ hiqs f hf x hxU) hRep
  exact hArc.mapsTo_of_analyticAt analyticAt_id hTS

end RealAnalyticGeometry
