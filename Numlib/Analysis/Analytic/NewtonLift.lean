/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Numlib.Analysis.Analytic.CenteredPolynomials
import Numlib.Analysis.Analytic.SubanalyticGraphOperations

/-!
# Compact ramified lifts of analytic polynomial germs
-/

open Filter Metric Set Polynomial
open scoped BigOperators NNReal Topology

namespace RealAnalyticGeometry

private theorem eventually_roots_bounded (d : ℕ) (b : ℕ → ℝ → ℝ)
    (hb : ∀ j, AnalyticAt ℝ (b j) 0) :
    ∃ C > (0 : ℝ), ∀ᶠ t : ℝ in 𝓝 0, ∀ y : ℝ,
      (monicWithLowerCoefficients d (b · t)).eval y = 0 → |y| ≤ C := by
  let B : ℝ≥0 := (Finset.range d).sup (fun j ↦ ‖b j 0‖₊) + 1
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ j ∈ Finset.range d, ‖b j t‖₊ ≤ B := by
    apply (eventually_all_finset (Finset.range d)).mpr
    intro j hj
    have hB : ‖b j 0‖ < (B : ℝ) := by
      exact_mod_cast (Finset.le_sup (f := fun j ↦ ‖b j 0‖₊) hj).trans_lt
        (lt_add_of_pos_right _ (by norm_num : (0 : ℝ≥0) < 1))
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, ‖b j t‖ < (B : ℝ) :=
      ((hb j).continuousAt.norm.eventually_mem (Iio_mem_nhds hB))
    exact hmem.mono fun t ht ↦ by exact_mod_cast ht.le
  refine ⟨(B : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [he] with t ht y hy
  let p := monicWithLowerCoefficients d (b · t)
  have hp : p.Monic := monic_monicWithLowerCoefficients _ _
  have hpc : p.cauchyBound ≤ B + 1 := by
    rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one,
      natDegree_monicWithLowerCoefficients]
    apply add_le_add_left
    apply Finset.sup_le
    intro j hj
    have hlt : j < d := Finset.mem_range.mp hj
    change ‖(monicWithLowerCoefficients d (b · t)).coeff j‖₊ ≤ B
    rw [coeff_monicWithLowerCoefficients, ite_eq_left hlt]
    exact ht j hj
  have hy' : p.IsRoot y := hy
  have hn := (hy'.norm_lt_cauchyBound hp.ne_zero).le.trans hpc
  have hn' : (‖y‖₊ : ℝ) ≤ ((B + 1 : ℝ≥0) : ℝ) := by exact_mod_cast hn
  change ‖y‖ ≤ _ at hn'
  simpa only [Real.norm_eq_abs, NNReal.coe_add, NNReal.coe_one] using hn'

private theorem analyticAt_ramified_map (N k : ℕ) (ε : ℝ) {c : ℝ → ℝ}
    (w : ℝ × ℝ) (hc : AnalyticAt ℝ c (ε * w.1 ^ N)) :
    AnalyticAt ℝ
      (fun z : ℝ × ℝ ↦ (ε * z.1 ^ N, z.1 ^ k * z.2 + c (ε * z.1 ^ N))) w := by
  let τ (z : ℝ × ℝ) := ε * z.1 ^ N
  have hτ : AnalyticAt ℝ τ w := analyticAt_const.mul (analyticAt_fst.pow N)
  exact hτ.prod (((analyticAt_fst.pow k).mul analyticAt_snd).add (hc.fun_comp_of_eq hτ rfl))

/-- A punctured germ of real roots on one side of the horizontal origin lifts to a
compactly bounded residual branch of a Newton normalization. The limiting vertical
coordinate is a real root of the residual polynomial. -/
theorem IsSemianalytic.exists_ramified_polynomial_lift
    {S : Set (ℝ × ℝ)} (hS : IsSemianalytic S) (hcl : (0, 0) ∈ closure S)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hside : ∀ᶠ w in 𝓝[S] ((0, 0) : ℝ × ℝ), 0 < ε * w.1)
    (d N k : ℕ) (hN : 0 < N)
    {a b : ℕ → ℝ → ℝ} (hb : ∀ j, AnalyticAt ℝ (b j) 0)
    {c : ℝ → ℝ} (hc : AnalyticAt ℝ c 0)
    (hlevel : ∀ᶠ w in 𝓝[S] ((0, 0) : ℝ × ℝ),
      (monicWithLowerCoefficients d (a · w.1)).eval (w.2 - c w.1) = 0)
    (hnewton : ∀ᶠ t : ℝ in 𝓝 0, ∀ y : ℝ,
      (monicWithLowerCoefficients d (a · (ε * t ^ N))).eval (t ^ k * y) =
        t ^ (k * d) * (monicWithLowerCoefficients d (b · t)).eval y) :
    ∃ (u : ℝ) (T : Set (ℝ × ℝ)), IsSemianalytic T ∧ (0, u) ∈ closure T ∧ (0, u) ∉ T ∧
      (∀ᶠ w in 𝓝[T] (0, u), (monicWithLowerCoefficients d (b · w.1)).eval w.2 = 0) ∧
      let Φ := fun z : ℝ × ℝ ↦ (ε * z.1 ^ N, z.1 ^ k * z.2 + c (ε * z.1 ^ N))
      AnalyticAt ℝ Φ (0, u) ∧ Φ (0, u) = (0, 0) ∧ MapsTo Φ T S := by
  let τ (t : ℝ) := ε * t ^ N
  let Φ (z : ℝ × ℝ) := (τ z.1, z.1 ^ k * z.2 + c (τ z.1))
  have hε₀ : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hε₂ : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hτ : AnalyticAt ℝ τ 0 := analyticAt_const.mul (analyticAt_id.pow N)
  have hτ₀ : τ 0 = 0 := by simp [τ, zero_pow hN.ne']
  have hτT : Tendsto τ (𝓝 0) (𝓝 0) := by
    simpa only [hτ₀] using hτ.continuousAt.tendsto
  obtain ⟨C, hC, hbound⟩ := eventually_roots_bounded d b hb
  have hcommon := (hτT.eventually hc.eventually_analyticAt).and (hnewton.and hbound)
  obtain ⟨ρ, hρ, hρb⟩ := Metric.mem_nhds_iff.mp hcommon
  let B := closedBall (0 : ℝ) (ρ / 2) ×ˢ closedBall (0 : ℝ) C
  let T := (B ∩ Φ ⁻¹' S) ∩ {z : ℝ × ℝ | 0 < z.1}
  have hB : IsCompact B :=
    (isCompact_closedBall (0 : ℝ) (ρ / 2)).prod (isCompact_closedBall (0 : ℝ) C)
  have hBsa : IsSemianalytic B :=
    (isSemianalytic_closedBall _ _).prod (isSemianalytic_closedBall _ _)
  have hΦ : AnalyticOnNhd ℝ Φ B := by
    intro z hz
    have hz' := hρb (closedBall_subset_ball (half_lt_self hρ) hz.1)
    exact analyticAt_ramified_map N k ε z hz'.1
  have hpos : IsSemianalytic {z : ℝ × ℝ | 0 < z.1} :=
    isSemianalytic_setOf_lt (analyticOnNhd_const (v := (0 : ℝ))) analyticOnNhd_fst
  have hT : IsSemianalytic T := (hS.inter_preimage_of_isClosed hBsa hB.isClosed hΦ).inter hpos
  let root (z : ℝ × ℝ) := (ε * z.1) ^ ((N : ℝ)⁻¹)
  have hroot₀ : root (0, 0) = 0 := by
    dsimp [root]
    rw [mul_zero, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne'))]
  have hrootA : ContinuousAt root (0, 0) := by
    have h := Real.continuousAt_rpow_const (0 : ℝ) ((N : ℝ)⁻¹) (.inr (by positivity))
    exact h.comp_of_eq (continuous_const.mul continuous_fst).continuousAt (by simp)
  have hrootT : Tendsto root (𝓝 ((0, 0) : ℝ × ℝ)) (𝓝 0) := by
    simpa only [hroot₀] using hrootA.tendsto
  have hrootB : ∀ᶠ z in 𝓝[S] ((0, 0) : ℝ × ℝ), root z ∈ closedBall 0 (ρ / 2) :=
    (hrootT.eventually (show ∀ᶠ t : ℝ in 𝓝 0, t ∈ closedBall 0 (ρ / 2) from
      closedBall_mem_nhds _ (half_pos hρ))).filter_mono nhdsWithin_le_nhds
  have hSnear : ∀ᶠ z in 𝓝[S] ((0, 0) : ℝ × ℝ), z ∈ S := self_mem_nhdsWithin
  have hlift : ∀ᶠ z in 𝓝[S] ((0, 0) : ℝ × ℝ), z ∈ Φ '' T := by
    filter_upwards [hrootB, hside, hlevel, hSnear] with z hrz hzpos hzlevel hzS
    let t := root z
    have ht : 0 < t := Real.rpow_pos_of_pos hzpos _
    have hx : τ t = z.1 := by
      change ε * ((ε * z.1) ^ ((N : ℝ)⁻¹)) ^ N = z.1
      rw [Real.rpow_inv_natCast_pow hzpos.le hN.ne', ← mul_assoc, hε₂, one_mul]
    let y := (z.2 - c z.1) / t ^ k
    have hy : t ^ k * y = z.2 - c z.1 := by
      dsimp [y]
      field_simp [pow_ne_zero k ht.ne']
    have hR := hρb (closedBall_subset_ball (half_lt_self hρ) hrz)
    have he := hR.2.1 y
    change (monicWithLowerCoefficients d (a · (τ t))).eval (t ^ k * y) = _ at he
    rw [hx, hy, hzlevel] at he
    have hyroot := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ ht.ne')
    have hyB := hR.2.2 y hyroot
    have hyB' : y ∈ closedBall (0 : ℝ) C := by rwa [mem_closedBall_zero_iff, Real.norm_eq_abs]
    have hΦxy : Φ (t, y) = z := by
      refine Prod.ext hx ?_
      change t ^ k * y + c (τ t) = z.2
      rw [hy, hx, sub_add_cancel]
    have hmem : (t, y) ∈ Φ ⁻¹' S := by
      change Φ (t, y) ∈ S
      rwa [hΦxy]
    exact ⟨(t, y), ⟨⟨⟨hrz, hyB'⟩, hmem⟩, ht⟩, hΦxy⟩
  have hTB : closure T ⊆ B := closure_minimal (fun _ hz ↦ hz.1.1) hB.isClosed
  have hTC : IsCompact (closure T) := hB.of_isClosed_subset isClosed_closure hTB
  have hImg : IsClosed (Φ '' closure T) :=
    (hTC.image_of_continuousOn (hΦ.continuousOn.mono hTB)).isClosed
  let : NeBot (𝓝[S] ((0, 0) : ℝ × ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have h0Im : (0, 0) ∈ Φ '' closure T :=
    hImg.mem_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
      (hlift.mono fun _ hz ↦ image_mono subset_closure hz)
  obtain ⟨w, hw, hew⟩ := h0Im
  have hw₀ : w.1 = 0 :=
    (pow_eq_zero_iff hN.ne').mp ((mul_eq_zero.mp (congrArg Prod.fst hew)).resolve_left hε₀)
  obtain ⟨t, u⟩ := w
  change t = 0 at hw₀
  subst t
  have hΦA : AnalyticAt ℝ Φ (0, u) := hΦ _ (hTB hw)
  have hMap : MapsTo Φ T S := fun _ hz ↦ hz.1.2
  have hsource : (0, u) ∉ T := fun hz ↦ (lt_irrefl (0 : ℝ)) hz.2
  have htend : Tendsto Φ (𝓝[T] (0, u)) (𝓝[S] (0, 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [hew] using hΦA.continuousAt.continuousWithinAt.tendsto
    · exact (show ∀ᶠ w in 𝓝[T] (0, u), w ∈ T from self_mem_nhdsWithin).mono fun _ h ↦ hMap h
  refine ⟨u, T, hT, hw, hsource, ?_, hΦA, hew, hMap⟩
  have hTmem : ∀ᶠ w in 𝓝[T] (0, u), w ∈ T := self_mem_nhdsWithin
  filter_upwards [htend.eventually hlevel, hTmem] with z hzlevel hz
  have hzpos : 0 < z.1 := hz.2
  have hR := hρb (closedBall_subset_ball (half_lt_self hρ) hz.1.1.1)
  have he := hR.2.1 z.2
  change (monicWithLowerCoefficients d (a · (τ z.1))).eval
    (z.1 ^ k * z.2 + c (τ z.1) - c (τ z.1)) = 0 at hzlevel
  rw [add_sub_cancel_right] at hzlevel
  rw [hzlevel] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hzpos.ne')

end RealAnalyticGeometry
