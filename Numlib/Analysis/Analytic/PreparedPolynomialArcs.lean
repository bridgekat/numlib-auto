/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.Division.NativePreparation
import Numlib.Analysis.Analytic.NewtonRescaling
import Numlib.Analysis.Analytic.NewtonLift
import Numlib.Analysis.Analytic.PlaneSlopeBlowup

/-!
# Analytic curve selection on prepared polynomial plane germs
-/

open Filter Metric Set Polynomial
open scoped BigOperators Polynomial Topology

namespace RealAnalyticGeometry

/-- An analytic map at the origin of an arc carries the germ of the arc into its target set. -/
theorem HasAnalyticArcWithinAt.mapsTo_of_analyticAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : Set E} {T : Set F} {x : E} {f : E → F}
    (h : HasAnalyticArcWithinAt S x) (hf : AnalyticAt ℝ f x) (hm : MapsTo f S T) :
    HasAnalyticArcWithinAt T (f x) := by
  obtain ⟨ε, hε, γ, hγ, hγ₀, hγS⟩ := h
  have hΓ : AnalyticAt ℝ (fun t ↦ f (γ t)) 0 :=
    hf.fun_comp_of_eq (hγ 0 ⟨le_rfl, hε.le⟩) hγ₀
  have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 ε := Ioc_mem_nhdsGT hε
  exact HasAnalyticArcWithinAt.of_analyticAt_eventually_mem hΓ (congrArg f hγ₀)
    (hn.mono fun _ ht ↦ hm (hγS ht))

private theorem eventually_nonzero_horizontal_of_distinguished
    {S : Set (ℝ × ℝ)} (hmiss : (0, 0) ∉ S) {d : ℕ} (hd : 0 < d)
    {a : ℕ → ℝ → ℝ} (ha₀ : ∀ j < d, a j 0 = 0)
    (hP : ∀ᶠ z in 𝓝[S] ((0, 0) : ℝ × ℝ),
      (monicWithLowerCoefficients d (a · z.1)).eval z.2 = 0) :
    ∀ᶠ z in 𝓝[S] ((0, 0) : ℝ × ℝ), z.1 ≠ 0 := by
  have hmem : ∀ᶠ z in 𝓝[S] ((0, 0) : ℝ × ℝ), z ∈ S := self_mem_nhdsWithin
  filter_upwards [hP, hmem] with z hz hS hx
  rw [hx, eval_monicWithLowerCoefficients] at hz
  have hzero : ∑ j ∈ Finset.range d, a j 0 * z.2 ^ j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [ha₀ j (Finset.mem_range.mp hj), zero_mul]
  rw [hzero, add_zero] at hz
  have hy : z.2 = 0 := (pow_eq_zero_iff hd.ne').mp hz
  exact hmiss ((Prod.ext hx hy : z = (0, 0)) ▸ hS)

private theorem exists_accumulating_side {S : Set (ℝ × ℝ)}
    (hS : IsSemianalytic S) (hcl : (0, 0) ∈ closure S)
    (hNZ : ∀ᶠ z in 𝓝[S] ((0, 0) : ℝ × ℝ), z.1 ≠ 0) :
    ∃ (ε : ℝ) (W : Set (ℝ × ℝ)), (ε = 1 ∨ ε = -1) ∧
      IsSemianalytic W ∧ W ⊆ S ∧ (0, 0) ∈ closure W ∧
      (∀ᶠ z in 𝓝[W] ((0, 0) : ℝ × ℝ), 0 < ε * z.1) := by
  let T := S ∩ {z : ℝ × ℝ | z.1 ≠ 0}
  let P := S ∩ {z : ℝ × ℝ | 0 < z.1}
  let N := S ∩ {z : ℝ × ℝ | z.1 < 0}
  have hclT : (0, 0) ∈ closure T := by
    rw [mem_closure_iff_nhdsWithin_neBot, nhdsWithin_inter_of_mem' hNZ]
    exact mem_closure_iff_nhdsWithin_neBot.mp hcl
  have he : T = P ∪ N := by
    ext z
    simp only [T, P, N, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨hz, h⟩
      · exact Or.inl ⟨hz, h⟩
    · rintro (⟨hz, hp⟩ | ⟨hz, hn⟩)
      · exact ⟨hz, hp.ne'⟩
      · exact ⟨hz, hn.ne⟩
  rw [he, closure_union] at hclT
  rcases hclT with hP | hN
  · refine ⟨1, P, Or.inl rfl, hS.inter (isSemianalytic_setOf_lt analyticOnNhd_const
      analyticOnNhd_fst), inter_subset_left, hP, ?_⟩
    have h : ∀ᶠ z in 𝓝[P] ((0, 0) : ℝ × ℝ), z ∈ P := self_mem_nhdsWithin
    exact h.mono fun z hz ↦ by
      have hz' : 0 < z.1 := hz.2
      simpa only [one_mul] using hz'
  · refine ⟨-1, N, Or.inr rfl, hS.inter (isSemianalytic_setOf_lt analyticOnNhd_fst
      analyticOnNhd_const), inter_subset_left, hN, ?_⟩
    have h : ∀ᶠ z in 𝓝[N] ((0, 0) : ℝ × ℝ), z ∈ N := self_mem_nhdsWithin
    exact h.mono fun z hz ↦ by
      have hz' : z.1 < 0 := hz.2
      simpa only [neg_mul, one_mul, neg_pos] using hz'

private theorem analyticAt_monic_family_eval_translate (d : ℕ) (a : ℕ → ℝ → ℝ)
    (ha : ∀ j, AnalyticAt ℝ (a j) 0) (u : ℝ) :
    AnalyticAt ℝ (fun z : ℝ × ℝ ↦ (monicWithLowerCoefficients d (a · z.1)).eval (u + z.2))
      (0, 0) := by
  have hz : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ u + z.2) (0, 0) :=
    analyticAt_const.add analyticAt_snd
  simp only [eval_monicWithLowerCoefficients]
  refine (hz.pow d).add (Finset.analyticAt_fun_sum _ (fun j _ ↦ ?_))
  exact ((ha j).fun_comp_of_eq analyticAt_fst rfl).mul (hz.pow j)

private theorem arc_of_locally_pure_power {S : Set (ℝ × ℝ)}
    (hS : IsSemianalytic S) (hcl : (0, 0) ∈ closure S) (hmiss : (0, 0) ∉ S)
    {d : ℕ} (hd : 0 < d) {b : ℕ → ℝ → ℝ}
    (hb : ∀ j < d, analyticOrderAt (b j) 0 = ⊤) {c : ℝ → ℝ}
    (hc : AnalyticAt ℝ c 0) (hc₀ : c 0 = 0)
    (hP : ∀ᶠ z in 𝓝[S] ((0, 0) : ℝ × ℝ),
      (monicWithLowerCoefficients d (b · z.1)).eval (z.2 - c z.1) = 0) :
    HasAnalyticArcWithinAt S (0, 0) := by
  have hcoeff : ∀ᶠ t : ℝ in 𝓝 0, ∀ j ∈ Finset.range d, b j t = 0 :=
    (eventually_all_finset (Finset.range d)).mpr
      fun j hj ↦ analyticOrderAt_eq_top.mp (hb j (Finset.mem_range.mp hj))
  have htc : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝[S] ((0, 0) : ℝ × ℝ)) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let γ (t : ℝ) := (t, c t)
  have hγ : AnalyticAt ℝ γ 0 := analyticAt_id.prod hc
  have hγ₀ : γ 0 = (0, 0) := by simp [γ, hc₀]
  refine hS.hasAnalyticArcWithinAt_of_local_chart hcl hmiss hγ hγ₀
    continuous_fst.continuousAt rfl ?_
  filter_upwards [htc.eventually hcoeff, hP] with z hz hPz
  rw [eval_monicWithLowerCoefficients] at hPz
  have hzero : ∑ j ∈ Finset.range d, b j z.1 * (z.2 - c z.1) ^ j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hz j hj, zero_mul]
  rw [hzero, add_zero] at hPz
  exact Prod.ext rfl (sub_eq_zero.mp ((pow_eq_zero_iff hd.ne').mp hPz)).symm

/-- A punctured semianalytic plane germ carried by a distinguished monic analytic
polynomial admits an analytic arc. Repeated roots are allowed at every stage. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_prepared_polynomial
    {S : Set (ℝ × ℝ)} (hS : IsSemianalytic S) (hcl : (0, 0) ∈ closure S) (hmiss : (0, 0) ∉ S)
    (d : ℕ) (a : ℕ → ℝ → ℝ) (ha : ∀ j, AnalyticAt ℝ (a j) 0)
    (ha₀ : ∀ j < d, a j 0 = 0)
    (hP : ∀ᶠ z in 𝓝[S] ((0, 0) : ℝ × ℝ),
      z.2 ^ d + ∑ j ∈ Finset.range d, a j z.1 * z.2 ^ j = 0) :
    HasAnalyticArcWithinAt S (0, 0) := by
  induction d using Nat.strong_induction_on generalizing S a with
  | ind d ih =>
    by_cases hd : 0 < d
    swap
    · have hd₀ : d = 0 := Nat.eq_zero_of_not_pos hd
      let : NeBot (𝓝[S] ((0, 0) : ℝ × ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
      obtain ⟨z, hz⟩ := hP.exists
      simp [hd₀] at hz
    have hPoly : ∀ᶠ z in 𝓝[S] ((0, 0) : ℝ × ℝ),
        (monicWithLowerCoefficients d (a · z.1)).eval z.2 = 0 := by
      simpa only [eval_monicWithLowerCoefficients] using hP
    obtain ⟨c, b, hc, hc₀, hb, hb₀, hbc, htrans⟩ :=
      exists_centered_analytic_monic_family d hd a ha ha₀
    have hCent : ∀ᶠ z in 𝓝[S] ((0, 0) : ℝ × ℝ),
        (monicWithLowerCoefficients d (b · z.1)).eval (z.2 - c z.1) = 0 := by
      filter_upwards [hPoly] with z hz
      rw [← htrans z.1, sub_add_cancel]
      exact hz
    by_cases hn : ∃ j < d, analyticOrderAt (b j) 0 ≠ ⊤
    swap
    · push Not at hn
      exact arc_of_locally_pure_power hS hcl hmiss hd hn hc hc₀ hCent
    have hNZ := eventually_nonzero_horizontal_of_distinguished hmiss hd ha₀ hPoly
    obtain ⟨ε, W, hε, hW, hWS, hclW, hSide⟩ := exists_accumulating_side hS hcl hNZ
    have hε₀ : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    obtain ⟨N, k, b', hN, _, hb', _, hOrd, hNorm⟩ :=
      exists_newton_rescaling_of_centered_analytic_monic_family d hd b hb hb₀ hbc hn hε₀
    obtain ⟨u, T, hT, hclT, hmissT, hRem, hΦA, hΦ₀, hΦS⟩ :=
      hW.exists_ramified_polynomial_lift hclW hε hSide d N k hN hb' hc
        (hCent.filter_mono (nhdsWithin_mono _ hWS)) hNorm
    let Ψ := Homeomorph.addRight ((0, u) : ℝ × ℝ)
    let Z := Ψ ⁻¹' T
    have hΨ : AnalyticOnNhd ℝ Ψ univ := analyticOnNhd_id.add analyticOnNhd_const
    have hΨ₀ : Ψ (0, 0) = (0, u) := by simp [Ψ]
    have hZ : IsSemianalytic Z := hT.preimage hΨ
    have hclZ : (0, 0) ∈ closure Z :=
      Ψ.isOpenMap.preimage_closure_subset_closure_preimage
        (show Ψ (0, 0) ∈ closure T by rwa [hΨ₀])
    have hmissZ : (0, 0) ∉ Z := by
      change Ψ (0, 0) ∉ T
      rwa [hΨ₀]
    have htend : Tendsto Ψ (𝓝[Z] ((0, 0) : ℝ × ℝ)) (𝓝[T] (0, u)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, self_mem_nhdsWithin⟩
      simpa only [hΨ₀] using (Ψ.continuous.continuousWithinAt
        (s := Z) (x := ((0, 0) : ℝ × ℝ))).tendsto
    let f (z : ℝ × ℝ) := (monicWithLowerCoefficients d (b' · z.1)).eval (u + z.2)
    have hf : AnalyticAt ℝ f (0, 0) := analyticAt_monic_family_eval_translate d b' hb' u
    have hfZ : ∀ᶠ z in 𝓝[Z] ((0, 0) : ℝ × ℝ), f z = 0 := by
      filter_upwards [htend.eventually hRem] with z hz
      change (monicWithLowerCoefficients d (fun j ↦ b' j (z.1 + 0))).eval (z.2 + u) = 0 at hz
      simpa only [add_zero, add_comm z.2 u, f] using hz
    have hOrder : analyticOrderAt (fun t : ℝ ↦ f (0, t)) 0 < d := hOrd u
    have hFinite : analyticOrderAt (fun t : ℝ ↦ f (0, t)) 0 ≠ ⊤ :=
      ne_top_of_lt hOrder
    let e := analyticOrderNatAt (fun t : ℝ ↦ f (0, t)) 0
    have hCast : (e : ℕ∞) = analyticOrderAt (fun t : ℝ ↦ f (0, t)) 0 :=
      Nat.cast_analyticOrderNatAt hFinite
    have he : e < d := by exact_mod_cast (hCast.trans_lt hOrder)
    obtain ⟨U, A, hU, hU₀, hA, hA₀, hPrep⟩ :=
      hf.exists_weierstrass_preparation_plane hCast.symm
    have hUN : ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), U z ≠ 0 :=
      hU.continuousAt.eventually_mem
        (isClosed_singleton.isOpen_compl.mem_nhds hU₀)
    have hPrepared : ∀ᶠ z in 𝓝[Z] ((0, 0) : ℝ × ℝ),
        z.2 ^ e + ∑ j ∈ Finset.range e, A j z.1 * z.2 ^ j = 0 := by
      filter_upwards [hfZ, hPrep.filter_mono nhdsWithin_le_nhds,
        hUN.filter_mono nhdsWithin_le_nhds] with z hz hzP hzU
      rw [hz] at hzP
      exact (mul_eq_zero.mp hzP.symm).resolve_left hzU
    have hArc := ih e he hZ hclZ hmissZ A hA hA₀ hPrepared
    have hArcT : HasAnalyticArcWithinAt T (0, u) := by
      rw [← hΨ₀]
      exact hArc.mapsTo hΨ (fun _ hz ↦ hz)
    rw [← hΦ₀]
    exact hArcT.mapsTo_of_analyticAt hΦA (fun _ hz ↦ hWS (hΦS hz))

end RealAnalyticGeometry
