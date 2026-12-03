/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.PathConnected
import Numlib.Nonlinear.Newton.DampedPath
import Numlib.Topology.LocalHomeomorphism

/-!
# Initial intervals of Newton model lifts
-/

open Metric Set
open scoped NNReal

namespace Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : E → E} {g : E} {ρ b : ℝ} {K : ℝ≥0}

/-- A continuous lift of a scaled residual segment through local model charts.
The lift is expressed in directions from its base point. -/
def IsModelPathLiftOn (M : E → E) (g : E) (b : ℝ) (p : ℝ → E) : Prop :=
  ContinuousOn p (Icc 0 b) ∧ p 0 = 0 ∧
    ∀ t ∈ Icc 0 b, M (p t) = -(t • g) ∧ IsLocalHomeomorphAtOn univ M (p t)

/-- A time in the unit interval is attainable if a closed lift reaches it. -/
def modelPathDomain (M : E → E) (g : E) : Set ℝ :=
  {b ∈ Icc (0 : ℝ) 1 | ∃ p, IsModelPathLiftOn M g b p}

/-- The right endpoint of the maximal lift interval. An endpoint trial is
available precisely when the lift exists on the closed interval up to it. -/
noncomputable def modelPathCutoff (M : E → E) (g : E) : ℝ :=
  sSup (modelPathDomain M g)

/-- A lift can be restricted to any shorter closed initial interval. -/
private theorem IsModelPathLiftOn.mono {a : ℝ} {p : ℝ → E} (hp : IsModelPathLiftOn M g b p)
    (ha : a ≤ b) : IsModelPathLiftOn M g a p := by
  have hsub : Icc (0 : ℝ) a ⊆ Icc 0 b := Icc_subset_Icc_right ha
  exact ⟨hp.1.mono hsub, hp.2.1, fun t ht ↦ hp.2.2 t (hsub ht)⟩

/-- Two lifts on a common initial interval with the same model and residual
coincide. Local injectivity makes their closed coincidence set open. -/
theorem IsModelPathLiftOn.eqOn {p q : ℝ → E} (hp : IsModelPathLiftOn M g b p)
    (hq : IsModelPathLiftOn M g b q) : EqOn p q (Icc 0 b) := by
  by_cases hb : 0 ≤ b
  · let I := Icc (0 : ℝ) b
    let C : Set I := {t | p t = q t}
    have hpC : Continuous (fun t : I ↦ p t) := continuousOn_iff_continuous_domRestrict.mp hp.1
    have hqC : Continuous (fun t : I ↦ q t) := continuousOn_iff_continuous_domRestrict.mp hq.1
    have hc : IsClosed C := isClosed_eq hpC hqC
    have ho : IsOpen C := isOpen_iff_mem_nhds.mpr fun t ht ↦ by
      obtain ⟨U, -, hU, htU, hEmb⟩ := (hp.2.2 t t.2).2
      have hqU : q t ∈ U := (show p t = q t from ht) ▸ htU
      filter_upwards [hpC.continuousAt.eventually_mem (hU.mem_nhds htU),
        hqC.continuousAt.eventually_mem (hU.mem_nhds hqU)] with s hs₁ hs₂
      have he := (hp.2.2 s s.2).1.trans (hq.2.2 s s.2).1.symm
      exact congrArg Subtype.val (hEmb.injective (a₁ := ⟨p s, hs₁⟩) (a₂ := ⟨q s, hs₂⟩) he)
    let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp
      ((convex_Icc (𝕜 := ℝ) 0 b).isPreconnected)
    have he := (show IsClopen C from ⟨hc, ho⟩).eq_univ
      ⟨⟨0, le_rfl, hb⟩, hp.2.1.trans hq.2.1.symm⟩
    intro t ht
    exact show (⟨t, ht⟩ : I) ∈ C from he ▸ mem_univ _
  · intro t ht
    exact (hb (ht.1.trans ht.2)).elim

/-- A chart lifts a sufficiently short residual segment. Every direction in
this lift remains in the inner chart ball. -/
theorem exists_modelPathLiftOn_of_small (hρ : 0 < ρ) (hM : M 0 = 0) (hchart : HasModelChart M ρ K)
    (hb : b ∈ Icc (0 : ℝ) 1) (hs : b * ‖g‖ ≤ ρ / (2 * max 1 (K : ℝ))) :
    ∃ p, IsModelPathLiftOn M g b p ∧ ∀ t ∈ Icc 0 b, p t ∈ ball 0 ρ := by
  classical
  let L := max 1 (K : ℝ)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLp : 0 < L := zero_lt_one.trans_le hL1
  let I := Icc (0 : ℝ) b
  have hinv (t : I) : ∃ d ∈ ball 0 ρ, M d = -((t : ℝ) • g) := by
    have hnorm : ‖-((t : ℝ) • g)‖ = (t : ℝ) * ‖g‖ := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg t.2.1]
    have hsmall := (mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg g)).trans hs
    have hbnd : L * ‖-((t : ℝ) • g)‖ < ρ := by
      rw [hnorm]
      have h := (le_div_iff₀ (mul_pos zero_lt_two hLp)).mp hsmall
      linarith only [hρ, h]
    have hnorm' := (le_mul_of_one_le_left (norm_nonneg (-((t : ℝ) • g))) hL1).trans_lt hbnd
    have hKn := (mul_le_mul_of_nonneg_right (le_max_right 1 (K : ℝ))
      (norm_nonneg (-((t : ℝ) • g)))).trans_lt hbnd
    obtain ⟨d, ⟨hd, hMd⟩, _⟩ := hchart.existsUnique_of_norm_lt hM hρ le_rfl hnorm' hKn
    exact ⟨d, hd, hMd⟩
  choose d hd hEq using hinv
  let p (t : ℝ) := if ht : t ∈ I then d ⟨t, ht⟩ else 0
  have hLip : LipschitzWith (K * ‖g‖₊) d := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    have h := hchart.norm_sub_le (hd t) (hd s)
    rw [hEq t, hEq s, show -((t : ℝ) • g) - -((s : ℝ) • g) =
      ((s : ℝ) - (t : ℝ)) • g by rw [sub_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_sub_comm (s : ℝ) (t : ℝ)] at h
    rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, NNReal.coe_mul, coe_nnnorm]
    exact h.trans_eq (by ring)
  have hcont : ContinuousOn p I := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply hLip.continuous.congr
    intro t
    simp [p, t.2]
  have hzero : p 0 = 0 := by
    have ht : (0 : ℝ) ∈ I := ⟨le_rfl, hb.1⟩
    have h := hchart.norm_sub_le (hd ⟨0, ht⟩) (mem_ball_self hρ)
    rw [hEq ⟨0, ht⟩, hM] at h
    have hz : d ⟨0, ht⟩ = 0 := by simpa using h
    simpa [p, ht] using hz
  have hloc (t : I) : IsLocalHomeomorphAtOn univ M (d t) := by
    obtain ⟨U, _, hU, _, hball, _, _, ⟨J, hULip⟩, hAnti⟩ := hchart
    exact (show IsLocallyLipschitzHomeomorphAtOn univ M (d t) from
      ⟨U, subset_univ _, hU, hball (hd t), J, K, hULip, hAnti⟩).isLocalHomeomorphAtOn
  refine ⟨p, ⟨hcont, hzero, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · have htI : t ∈ I := ht
    simp only [p, dite_eq_left htI]
    exact ⟨hEq _, hloc _⟩
  · have htI : t ∈ I := ht
    simp only [p, dite_eq_left htI]
    exact hd _

/-- The maximal lift cutoff is at least the chart cutoff; both lie in the
positive unit interval when the residual is nonzero. -/
theorem modelPathCutoff_mem_Ioc (hρ : 0 < ρ) (hM : M 0 = 0) (hchart : HasModelChart M ρ K)
    (hg : g ≠ 0) : modelPathCutoff M g ∈ Ioc (0 : ℝ) 1 ∧
      dampedChartCutoff ρ K g ≤ modelPathCutoff M g := by
  let L := max 1 (K : ℝ)
  let c := dampedChartCutoff ρ K g
  have hc := dampedChartCutoff_mem_Ioc (K := K) hρ hg
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hs : c * ‖g‖ ≤ ρ / (2 * L) := by
    have h := mul_le_mul_of_nonneg_right (min_le_left (ρ / (2 * L * ‖g‖)) 1) hn.le
    exact h.trans_eq (by field_simp)
  obtain ⟨p, hp, _⟩ := exists_modelPathLiftOn_of_small hρ hM hchart ⟨hc.1.le, hc.2⟩ hs
  let B := modelPathDomain M g
  have hcB : c ∈ B := ⟨⟨hc.1.le, hc.2⟩, p, hp⟩
  have hb : BddAbove B := ⟨1, fun _ hs ↦ hs.1.2⟩
  have hcb := le_csSup hb hcB
  exact ⟨⟨hc.1.trans_le hcb, csSup_le ⟨c, hcB⟩ fun _ hs ↦ hs.1.2⟩, hcb⟩

/-- All times strictly below the cutoff are attainable. -/
theorem exists_modelPathLiftOn_of_lt_cutoff
    (hne : (modelPathDomain M g).Nonempty)
    (hb : b < modelPathCutoff M g) : ∃ p, IsModelPathLiftOn M g b p := by
  obtain ⟨c, hc, hbc⟩ := exists_lt_of_lt_csSup hne hb
  obtain ⟨p, hp⟩ := hc.2
  exact ⟨p, hp.mono hbc.le⟩

/-- The consistent closed lifts assemble into a continuous model path on
their maximal domain. -/
theorem exists_modelPath (hne : (modelPathDomain M g).Nonempty) :
    ∃ p : ℝ → E, ContinuousOn p (modelPathDomain M g) ∧ p 0 = 0 ∧
      ∀ t ∈ modelPathDomain M g, M (p t) = -(t • g) ∧ IsLocalHomeomorphAtOn univ M (p t) := by
  classical
  let T := modelPathDomain M g
  let a := modelPathCutoff M g
  have hTb : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hle {t : ℝ} (ht : t ∈ T) : t ≤ a := le_csSup hTb ht
  by_cases ha : a ∈ T
  · obtain ⟨p, hp⟩ := ha.2
    have hsub : T ⊆ Icc (0 : ℝ) a := fun _ ht ↦ ⟨ht.1.1, hle ht⟩
    exact ⟨p, hp.1.mono hsub, hp.2.1, fun _ ht ↦ hp.2.2 _ (hsub ht)⟩
  · have hgt (t : ℝ) (ht : t ∈ T) : ∃ s ∈ T, t < s := by
      have hne' : t ≠ a := by rintro rfl; exact ha ht
      exact exists_lt_of_lt_csSup hne (lt_of_le_of_ne (hle ht) hne')
    let q (s : ℝ) (hs : s ∈ T) : ℝ → E := hs.2.choose
    have hq (s : ℝ) (hs : s ∈ T) : IsModelPathLiftOn M g s (q s hs) := hs.2.choose_spec
    let p (t : ℝ) : E := if ht : t ∈ T then
      q (hgt t ht).choose (hgt t ht).choose_spec.1 t else 0
    have hp_eq {s : ℝ} (hs : s ∈ T) : EqOn p (q s hs) (T ∩ Icc 0 s) := by
      intro t ht
      rw [show p t = _ from dite_eq_left ht.1]
      let v := (hgt t ht.1).choose
      have hv : v ∈ T := (hgt t ht.1).choose_spec.1
      have ht' : t ≤ v := (hgt t ht.1).choose_spec.2.le
      exact ((hq v hv).mono (min_le_left v s)).eqOn
        ((hq s hs).mono (min_le_right v s)) ⟨ht.2.1, le_min ht' ht.2.2⟩
    have hp : ContinuousOn p T := by
      intro t ht
      obtain ⟨s, hs, hts⟩ := hgt t ht
      rw [← continuousWithinAt_inter (s := T) (Iio_mem_nhds hts)]
      have hsub : T ∩ Iio s ⊆ Icc (0 : ℝ) s := fun _ hw ↦ ⟨hw.1.1.1, hw.2.le⟩
      have he : EqOn p (q s hs) (T ∩ Iio s) := fun t ht ↦ hp_eq hs ⟨ht.1, hsub ht⟩
      exact (((hq s hs).1.mono hsub) t ⟨ht, hts⟩).congr he (he ⟨ht, hts⟩)
    have hp₀ : p 0 = 0 := by
      obtain ⟨s, hs⟩ := hne
      have h₀ : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, q s hs, (hq s hs).mono hs.1.1⟩
      exact (hp_eq hs ⟨h₀, le_rfl, hs.1.1⟩).trans (hq s hs).2.1
    refine ⟨p, hp, hp₀, fun t ht ↦ ?_⟩
    obtain ⟨s, hs, hts⟩ := hgt t ht
    have he : t ∈ Icc 0 s := ⟨ht.1.1, hts.le⟩
    simpa only [hp_eq hs ⟨ht, he⟩] using (hq s hs).2.2 t he

end Newton
