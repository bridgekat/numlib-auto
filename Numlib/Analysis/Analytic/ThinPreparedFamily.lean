/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.CenteredPolynomials
import Numlib.Analysis.Analytic.Division.NativeVerticalPreparation
import Numlib.Analysis.Analytic.RegularCoordinates
import Numlib.Analysis.Analytic.Subanalytic
import Mathlib.Tactic.Ring

/-!
# A common prepared family for a thin basic semianalytic germ
-/

open Filter Polynomial Set Topology

namespace RealAnalyticGeometry

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Discarding equations whose germs vanish preserves a finite basic
presentation. Accumulation excludes zero germs among the strict
inequalities, and empty interior forces an equation to remain. -/
theorem exists_nonzero_basic_germ_family {S : Set E} {x : E} {f : ι → E → ℝ}
    (eqs ineqs : Finset ι)
    (hfa : ∀ i, i ∈ eqs ∨ i ∈ ineqs → AnalyticAt ℝ (f i) x)
    (hgerm : ∀ᶠ y in 𝓝 x, y ∈ S ↔
      (∀ i ∈ eqs, f i y = 0) ∧ ∀ i ∈ ineqs, 0 < f i y)
    (hcl : x ∈ closure S) (hInt : interior S = ∅) :
    ∃ J : Finset ι, J ⊆ eqs ∧ J.Nonempty ∧ (∀ i ∈ J, f i x = 0) ∧
      (∀ i, i ∈ J ∨ i ∈ ineqs → ¬ f i =ᶠ[𝓝 x] 0) ∧
      ∀ᶠ y in 𝓝 x, y ∈ S ↔ (∀ i ∈ J, f i y = 0) ∧ ∀ i ∈ ineqs, 0 < f i y := by
  classical
  let J := eqs.filter fun i => ¬ f i =ᶠ[𝓝 x] 0
  have hJ : J ⊆ eqs := Finset.filter_subset _ _
  have hdiscard : ∀ᶠ y in 𝓝 x, ∀ i ∈ eqs, i ∉ J → f i y = 0 := by
    apply (eventually_all_finset eqs).mpr
    intro i hi
    by_cases hj : i ∈ J
    · exact Eventually.of_forall fun _ hn => (hn hj).elim
    · have he : f i =ᶠ[𝓝 x] 0 := by
        by_contra h
        exact hj (Finset.mem_filter.mpr ⟨hi, h⟩)
      exact he.mono fun _ h _ => h
  have hJgerm : ∀ᶠ y in 𝓝 x, y ∈ S ↔
      (∀ i ∈ J, f i y = 0) ∧ ∀ i ∈ ineqs, 0 < f i y := by
    filter_upwards [hgerm, hdiscard] with y hy hdis
    constructor
    · intro hyS
      exact ⟨fun i hi => (hy.mp hyS).1 i (hJ hi), (hy.mp hyS).2⟩
    · rintro ⟨he, hi⟩
      apply hy.mpr
      refine ⟨fun i hi' => ?_, hi⟩
      by_cases hj : i ∈ J
      · exact he i hj
      · exact hdis i hi' hj
  have hSwithin : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hSgerm : ∀ᶠ y in 𝓝[S] x, y ∈ S ↔
      (∀ i ∈ J, f i y = 0) ∧ ∀ i ∈ ineqs, 0 < f i y :=
    hJgerm.filter_mono nhdsWithin_le_nhds
  have hmem : ∀ᶠ y in 𝓝[S] x, y ∈ S := self_mem_nhdsWithin
  have hzero (i : ι) (hi : i ∈ J) : f i x = 0 := by
    have hf : Tendsto (f i) (𝓝[S] x) (𝓝 (f i x)) :=
      (hfa i (Or.inl (hJ hi))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have he : f i =ᶠ[𝓝[S] x] (fun _ => 0) := by
      filter_upwards [hSgerm, hmem] with y hy hyS
      exact (hy.mp hyS).1 i hi
    exact tendsto_nhds_unique hf (tendsto_const_nhds.congr' he.symm)
  have hin (i : ι) (hi : i ∈ ineqs) : ¬ f i =ᶠ[𝓝 x] 0 := by
    intro h
    have he : ∀ᶠ y in 𝓝[S] x, f i y = 0 := h.filter_mono nhdsWithin_le_nhds
    obtain ⟨y, hy, hyS, hyG⟩ := (he.and (hmem.and hSgerm)).exists
    exact ((hyG.mp hyS).2 i hi).ne' hy
  have hJne : J.Nonempty := by
    by_contra hn
    have hJe : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hcont : ∀ᶠ y in 𝓝 x, ∀ i ∈ ineqs, ContinuousAt (f i) y :=
      (eventually_all_finset ineqs).mpr fun i hi =>
        (hfa i (Or.inr hi)).eventually_analyticAt.mono fun _ hy => hy.continuousAt
    obtain ⟨W, hW, hWo, hxW⟩ := _root_.mem_nhds_iff.mp (hJgerm.and hcont)
    obtain ⟨y, hyW, hyS⟩ := (_root_.mem_closure_iff.mp hcl) W hWo hxW
    have hiy := ((hW hyW).1.mp hyS).2
    have hI : ∀ᶠ t in 𝓝 y, ∀ i ∈ ineqs, 0 < f i t :=
      (eventually_all_finset ineqs).mpr fun i hi =>
        ((hW hyW).2 i hi).eventually_mem (Ioi_mem_nhds (hiy i hi))
    have hSy : S ∈ 𝓝 y := by
      filter_upwards [hI, hWo.mem_nhds hyW] with t ht htW
      refine (hW htW).1.mpr ⟨?_, ht⟩
      simp only [hJe, Finset.notMem_empty, false_implies, implies_true]
    have hyt := mem_interior_iff_mem_nhds.mpr hSy
    simp only [hInt, mem_empty_iff_false] at hyt
  exact ⟨J, hJ, hJne, hzero, fun i hi => hi.elim
    (fun hj => (Finset.mem_filter.mp hj).2) (hin i), hJgerm⟩

variable [FiniteDimensional ℝ E]

local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))

/-- A thin finite basic semianalytic germ at a missing closure point has
one affine chart in which every remaining equation and strict inequality
is a monic polynomial test in the vertical coordinate. Each retained
equation has positive degree and all lower coefficients vanish at the center. -/
theorem exists_prepared_chart_of_basic_emptyInterior_germ
    {S : Set E} {x : E} {f : ι → E → ℝ} (eqs ineqs : Finset ι)
    (hfa : ∀ i, i ∈ eqs ∨ i ∈ ineqs → AnalyticAt ℝ (f i) x)
    (hgerm : ∀ᶠ y in 𝓝 x, y ∈ S ↔
      (∀ i ∈ eqs, f i y = 0) ∧ ∀ i ∈ ineqs, 0 < f i y)
    (hcl : x ∈ closure S) (hmiss : x ∉ S) (hInt : interior S = ∅) :
    ∃ (e : (H × ℝ) ≃L[ℝ] E) (J : Finset ι) (i₀ : ι)
      (d : ι → ℕ) (a : ι → ℕ → H → ℝ) (σ : ι → ℝ),
      J ⊆ eqs ∧ i₀ ∈ J ∧ (∀ i ∈ J, 0 < d i) ∧
      (∀ i, i ∈ J ∨ i ∈ ineqs → ∀ j < d i, AnalyticAt ℝ (a i j) 0 ∧ a i j 0 = 0) ∧
      (∀ i ∈ ineqs, σ i ≠ 0) ∧
      ∀ᶠ z : H × ℝ in 𝓝 (0, 0), x + e z ∈ S ↔
        (∀ i ∈ J, (monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2 = 0) ∧
          ∀ i ∈ ineqs, 0 < σ i * (monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2 := by
  classical
  obtain ⟨y, hy⟩ := closure_nonempty_iff.mp ⟨x, hcl⟩
  let _ : Nontrivial E := ⟨⟨x, y, fun h => hmiss (h.symm ▸ hy)⟩⟩
  obtain ⟨J, hJ, ⟨i₀, hi₀⟩, hzero, hn, hJgerm⟩ :=
    exists_nonzero_basic_germ_family eqs ineqs hfa hgerm hcl hInt
  have hf (i : ι) (hi : i ∈ J ∪ ineqs) : AnalyticAt ℝ (f i) x :=
    hfa i ((Finset.mem_union.mp hi).imp (fun h => hJ h) id)
  obtain ⟨e, he⟩ := AnalyticAt.exists_regular_vertical_chart hf
    (fun i hi => hn i (Finset.mem_union.mp hi))
  let φ (z : H × ℝ) := x + e z
  have hφ₀ : φ (0, 0) = x := by change x + e 0 = x; rw [map_zero, add_zero]
  have hφa : AnalyticAt ℝ φ (0, 0) :=
    analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)
  have hφT : Tendsto φ (𝓝 (0, 0)) (𝓝 x) := by
    simpa only [hφ₀] using hφa.continuousAt.tendsto
  have hp (i : ι) : ∃ (d : ℕ) (u : H × ℝ → ℝ) (a : ℕ → H → ℝ),
      i ∈ J ∪ ineqs →
        analyticOrderAt (fun t : ℝ => f i (φ (0, t))) 0 = d ∧
        AnalyticAt ℝ u (0, 0) ∧ u (0, 0) ≠ 0 ∧
        (∀ j, AnalyticAt ℝ (a j) 0) ∧ (∀ j < d, a j 0 = 0) ∧
        ∀ᶠ z : H × ℝ in 𝓝 (0, 0), f i (φ z) =
          u z * (monicWithLowerCoefficients d (a · z.1)).eval z.2 := by
    by_cases hi : i ∈ J ∪ ineqs
    · have hfφ : AnalyticAt ℝ (fun z => f i (φ z)) (0, 0) := (hf i hi).fun_comp_of_eq hφa hφ₀
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (he i hi)
      have hd' : analyticOrderAt (fun t : ℝ => f i (φ (0, t))) 0 = d := hd.symm
      obtain ⟨u, a, hu, hu₀, ha, ha₀, hprep⟩ := hfφ.exists_weierstrass_preparation_vertical hd'
      exact ⟨d, u, a, fun _ => ⟨hd', hu, hu₀, ha, ha₀, by
        simpa only [eval_monicWithLowerCoefficients] using hprep⟩⟩
    · exact ⟨0, 0, 0, fun h => (hi h).elim⟩
  choose d u a hp using hp
  let σ (i : ι) := u i (0, 0)
  have hd (i : ι) (hi : i ∈ J) : 0 < d i := by
    have hm : i ∈ J ∪ ineqs := Finset.mem_union_left _ hi
    by_contra! hz
    have hd₀ : d i = 0 := Nat.eq_zero_of_le_zero hz
    have h₀ := (hp i hm).2.2.2.2.2.self_of_nhds
    have he₀ : f i x = u i (0, 0) := by
      simpa [hφ₀, hd₀] using h₀
    exact (hp i hm).2.2.1 (he₀.symm.trans (hzero i hi))
  have htest : ∀ᶠ z : H × ℝ in 𝓝 (0, 0), ∀ i ∈ J ∪ ineqs,
      f i (φ z) = u i z * (monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2 ∧
        0 < u i z * σ i := by
    apply (eventually_all_finset (J ∪ ineqs)).mpr
    intro i hi
    have hc : ContinuousAt (fun z => u i z * σ i) (0, 0) :=
      (hp i hi).2.1.continuousAt.mul continuousAt_const
    have hpos : 0 < u i (0, 0) * σ i := mul_self_pos.mpr (hp i hi).2.2.1
    exact (hp i hi).2.2.2.2.2.and (hc.eventually_mem (Ioi_mem_nhds hpos))
  refine ⟨e, J, i₀, d, a, σ, hJ, hi₀, hd, fun i hi j hj => ?_, fun i hi => ?_, ?_⟩
  · have ht := hp i (Finset.mem_union.mpr hi)
    exact ⟨ht.2.2.2.1 j, ht.2.2.2.2.1 j hj⟩
  · exact (hp i (Finset.mem_union_right _ hi)).2.2.1
  filter_upwards [hφT.eventually hJgerm, htest] with z hz ht
  have heq (i : ι) (hi : i ∈ J) :
      f i (φ z) = 0 ↔ (monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2 = 0 := by
    obtain ⟨h, hpos⟩ := ht i (Finset.mem_union_left _ hi)
    rw [h, mul_eq_zero]
    exact or_iff_right (left_ne_zero_of_mul hpos.ne')
  have hin (i : ι) (hi : i ∈ ineqs) :
      0 < f i (φ z) ↔ 0 < σ i * (monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2 := by
    obtain ⟨h, hpos⟩ := ht i (Finset.mem_union_right _ hi)
    let v := (monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2
    have hs : 0 < σ i * σ i := mul_self_pos.mpr (hp i (Finset.mem_union_right _ hi)).2.2.1
    rw [h]
    change 0 < u i z * v ↔ 0 < σ i * v
    calc
      0 < u i z * v ↔ 0 < (u i z * v) * (σ i * σ i) :=
        (mul_pos_iff_of_pos_right hs).symm
      _ ↔ 0 < (σ i * v) * (u i z * σ i) := by
        rw [show (u i z * v) * (σ i * σ i) = (σ i * v) * (u i z * σ i) by ring]
      _ ↔ 0 < σ i * v := mul_pos_iff_of_pos_right hpos
  change φ z ∈ S ↔ _
  rw [hz]
  exact and_congr (forall_congr' fun i => forall_congr' fun hi => heq i hi)
    (forall_congr' fun i => forall_congr' fun hi => hin i hi)

/-- A thin basic semianalytic presentation on a neighborhood yields a finite
prepared family and a distinguished equation of positive degree. -/
theorem IsBasicSemianalyticOn.exists_prepared_chart_of_emptyInterior
    {U S : Set E} {x : E} (hS : IsBasicSemianalyticOn U S) (hUx : U ∈ 𝓝 x)
    (hcl : x ∈ closure S) (hmiss : x ∉ S) (hInt : interior S = ∅) :
    ∃ (e : (H × ℝ) ≃L[ℝ] E) (J I : Finset (E → ℝ)) (i₀ : E → ℝ)
      (d : (E → ℝ) → ℕ) (a : (E → ℝ) → ℕ → H → ℝ) (σ : (E → ℝ) → ℝ),
      i₀ ∈ J ∧ (∀ i ∈ J, 0 < d i) ∧
      (∀ i, i ∈ J ∨ i ∈ I → ∀ j < d i, AnalyticAt ℝ (a i j) 0 ∧ a i j 0 = 0) ∧
      (∀ i ∈ I, σ i ≠ 0) ∧
      ∀ᶠ z : H × ℝ in 𝓝 (0, 0), x + e z ∈ S ↔
        (∀ i ∈ J, (monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2 = 0) ∧
          ∀ i ∈ I, 0 < σ i * (monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2 := by
  obtain ⟨eqs, ineqs, heqs, hine, hrep⟩ := hS
  have hxU := mem_of_mem_nhds hUx
  have haf : ∀ i, i ∈ eqs ∨ i ∈ ineqs → AnalyticAt ℝ i x := fun i hi =>
    hi.elim (fun hi => heqs i hi x hxU) (fun hi => hine i hi x hxU)
  have hgerm : ∀ᶠ y in 𝓝 x, y ∈ S ↔
      (∀ i ∈ eqs, i y = 0) ∧ ∀ i ∈ ineqs, 0 < i y := by
    filter_upwards [hUx] with y hy
    rw [hrep]
    exact and_iff_right hy
  obtain ⟨e, J, i₀, d, a, σ, _, hi₀, hd, ha, hσ, hchart⟩ :=
    exists_prepared_chart_of_basic_emptyInterior_germ (f := id) eqs ineqs haf hgerm hcl hmiss hInt
  exact ⟨e, J, ineqs, i₀, d, a, σ, hi₀, hd, ha, hσ, hchart⟩

end RealAnalyticGeometry
