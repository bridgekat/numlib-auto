/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.CurveSelectionReduction
import Numlib.Analysis.Analytic.PlanarWitnessReduction
import Numlib.Analysis.Analytic.PreparedSignCurveSelection
import Numlib.Analysis.Analytic.StrictCurveSelection
import Numlib.Analysis.Analytic.ThinPreparedFamily

/-!
# Analytic curve selection in finite dimensions
-/

open Filter Metric Polynomial Set SignType Topology

namespace RealAnalyticGeometry

universe u

private theorem IsSemianalytic.hasAnalyticArcWithinAt_of_thin_induction
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsSemianalytic S) (hInt : interior S = ∅)
    {x : E} (hx : x ∈ closure S) (hxS : x ∉ S)
    (hbase : ∀ {T : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)))},
      IsSemianalytic T → 0 ∈ closure T → 0 ∉ T → HasAnalyticArcWithinAt T 0) :
    HasAnalyticArcWithinAt S x := by
  classical
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
  obtain ⟨U, hU, hxU, pieces, hpieces, hcover⟩ := hS x
  have hxUcl : x ∈ closure (S ∩ U) := by
    rw [mem_closure_iff_nhdsWithin_neBot,
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU))]
    exact mem_closure_iff_nhdsWithin_neBot.mp hx
  rw [hcover, Finset.closure_biUnion] at hxUcl
  obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hxUcl
  have hBS : B ⊆ S := fun y hy =>
    (show y ∈ S ∩ U from hcover ▸ mem_iUnion₂.mpr ⟨B, hB, hy⟩).1
  have hBint : interior B = ∅ :=
    eq_empty_of_subset_empty ((interior_mono hBS).trans_eq hInt)
  have hbasic := hpieces B hB
  obtain ⟨e, J, I, i₀, d, a, σ, hi₀, hd, ha, _hσ, hchart⟩ :=
    hbasic.exists_prepared_chart_of_emptyInterior (hU.mem_nhds hxU) hxB
      (fun hb => hxS (hBS hb)) hBint
  obtain ⟨K, hK, hKU, hKcl, hKs⟩ :=
    exists_closed_semianalytic_nhds_subset (hU.mem_nhds hxU)
  have hBk : IsSemianalytic (B ∩ K) := hbasic.inter_closed_patch hKU hKs hKcl
  have hxBk : x ∈ closure (B ∩ K) := by
    rw [mem_closure_iff_nhdsWithin_neBot,
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hK)]
    exact mem_closure_iff_nhdsWithin_neBot.mp hxB
  let φ : H × ℝ ≃ₜ E := e.toHomeomorph.trans (Homeomorph.addRight x)
  let T := φ ⁻¹' (B ∩ K)
  have hφ (z : H × ℝ) : φ z = x + e z := add_comm _ _
  have hφ₀ : φ (0, 0) = x := by change φ 0 = x; simp [hφ]
  have hφA : AnalyticOnNhd ℝ φ univ := by
    intro z _
    simp only [show (φ : H × ℝ → E) = fun z => x + e z from funext hφ]
    exact analyticAt_const.add (e.toContinuousLinearMap.analyticAt z)
  have hφt : Tendsto φ (𝓝 ((0, 0) : H × ℝ)) (𝓝 x) := by
    simpa only [hφ₀] using (φ.continuous.continuousAt (x := ((0, 0) : H × ℝ))).tendsto
  have hT : IsSemianalytic T := hBk.preimage hφA
  have hTcl : (0, 0) ∈ closure T := by
    change (0, 0) ∈ closure (φ ⁻¹' (B ∩ K))
    rw [← φ.preimage_closure, mem_preimage, hφ₀]
    exact hxBk
  have hTmiss : (0, 0) ∉ T := by
    change φ (0, 0) ∉ B ∩ K
    rw [hφ₀]
    exact fun hx => hxS (hBS hx.1)
  let d' : J ⊕ I → ℕ := Sum.elim (fun i : J => d i) (fun i : I => d i)
  let a' : J ⊕ I → ℕ → H → ℝ := Sum.elim (fun i : J => a i) (fun i : I => a i)
  let P (s : J ⊕ I → SignType) : Prop :=
    (∀ i : J, s (Sum.inl i) = 0) ∧ ∀ i : I, sign (σ i) * s (Sum.inr i) = 1
  let m₀ : J ⊕ I := Sum.inl ⟨i₀, hi₀⟩
  have ha' (i : J ⊕ I) (j : ℕ) (hj : j < d' i) : AnalyticAt ℝ (a' i j) 0 := by
    rcases i with i | i
    · exact (ha i (Or.inl i.2) j hj).1
    · exact (ha i (Or.inr i.2) j hj).1
  have hRep : ∀ᶠ z in 𝓝 ((0, 0) : H × ℝ), z ∈ T ↔
      P (fun i => sign ((monicWithLowerCoefficients (d' i) (a' i · z.1)).eval z.2)) := by
    filter_upwards [hchart, hφt.eventually hK] with z hz hzK
    have hEq : z ∈ T ↔ x + e z ∈ B := by
      change φ z ∈ B ∩ K ↔ _
      exact ⟨fun h => hφ z ▸ h.1, fun h => ⟨(hφ z).symm ▸ h, hzK⟩⟩
    change x + e z ∈ B ↔
      (∀ i ∈ J, (monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2 = 0) ∧
        ∀ i ∈ I, 0 < σ i * (monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2 at hz
    rw [hEq, hz]
    constructor
    · intro h
      refine ⟨fun i => sign_eq_zero_iff.mpr (h.1 i i.2), fun i => ?_⟩
      change sign (σ i) * sign ((monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2) = 1
      rw [← sign_mul]
      exact sign_eq_one_iff.mpr (h.2 i i.2)
    · intro h
      refine ⟨fun i hi => sign_eq_zero_iff.mp (h.1 ⟨i, hi⟩), fun i hi => ?_⟩
      have hm := h.2 ⟨i, hi⟩
      change sign (σ i) * sign ((monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2) = 1 at hm
      rw [← sign_mul] at hm
      exact sign_eq_one_iff.mp hm
  have hArc := hT.hasAnalyticArcWithinAt_of_prepared_signs hTcl hTmiss d' a' ha' P m₀
    (hd i₀ hi₀) (fun j hj => (ha i₀ (Or.inl hi₀) j hj).2)
    (fun _ hp => hp.1 ⟨i₀, hi₀⟩) hRep hbase
  have hm : MapsTo φ T S := fun _ hz => hBS hz.1
  have hV := hArc.mapsTo hφA hm
  rwa [hφ₀] at hV

/-- At every missing closure point of a semianalytic set in a
finite-dimensional real normed space there is a real analytic arc
whose positive part stays in the set. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_finiteDimensional
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsSemianalytic S) {x : E} (hx : x ∈ closure S) (hxS : x ∉ S) :
    HasAnalyticArcWithinAt S x := by
  have hSelect : ∀ n : ℕ, ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [FiniteDimensional ℝ X], Module.finrank ℝ X = n →
      ∀ {T : Set X} {y : X}, IsSemianalytic T → y ∈ closure T → y ∉ T →
        HasAnalyticArcWithinAt T y := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X _ _ _ hn T y hT hy hyT
      by_cases h₂ : n ≤ 2
      · exact hT.hasAnalyticArcWithinAt_of_finrank_le_two (hn.symm ▸ h₂) hy hyT
      have hpos : 0 < Module.finrank ℝ X := by omega
      let _ : Nontrivial X := Module.finrank_pos_iff.mp hpos
      let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ X - 1))
      have hH : Module.finrank ℝ H = n - 1 := by simp [H, hn]
      have hbase {B : Set H} (hB : IsSemianalytic B) (hb : 0 ∈ closure B) (hbn : 0 ∉ B) :
          HasAnalyticArcWithinAt B 0 :=
        ih (n - 1) (by omega) H hH hB hb hbn
      have hthin {B : Set X} {b : X} (hB : IsSemianalytic B) (hBi : interior B = ∅)
          (hb : b ∈ closure B) (hbn : b ∉ B) : HasAnalyticArcWithinAt B b :=
        hB.hasAnalyticArcWithinAt_of_thin_induction hBi hb hbn hbase
      apply hT.hasAnalyticArcWithinAt_of_thin_and_strict hy hyT hthin
      intro B b hB hb hbn I hI hRep
      exact hB.hasAnalyticArcWithinAt_of_strict_analytic_germ_of_curve_selection
        hb hbn I id hI hRep hbase hthin
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : H ≃L[ℝ] E := (LinearEquiv.ofFinrankEq H E (by simp [H])).toContinuousLinearEquiv
  let T := e ⁻¹' S
  have hT := hS.preimage (e.toContinuousLinearMap.analyticOnNhd univ)
  have hTx : e.symm x ∈ closure T := by
    change e.symm x ∈ closure (e.toHomeomorph ⁻¹' S)
    rw [← e.toHomeomorph.preimage_closure, mem_preimage]
    change e (e.symm x) ∈ closure S
    rwa [e.apply_symm_apply]
  have hm : e.symm x ∉ T := by
    intro hm
    change e (e.symm x) ∈ S at hm
    exact hxS (e.apply_symm_apply x ▸ hm)
  have hLift := hSelect _ H rfl hT hTx hm
  have hImg := hLift.mapsTo (e.toContinuousLinearMap.analyticOnNhd univ)
    (fun _ hz => hz : MapsTo e T S)
  change HasAnalyticArcWithinAt S (e (e.symm x)) at hImg
  rwa [e.apply_symm_apply] at hImg

end RealAnalyticGeometry
