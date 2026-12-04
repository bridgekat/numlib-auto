import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Numlib.Analysis.Analytic.SemianalyticArcs
import Numlib.Analysis.Analytic.TransverseDivision

/-!
# Transverse quadratic normal form for analytic plane germs

An analytic function with a nondegenerate critical point along the vertical fiber splits
locally into a horizontal analytic function and a signed square in analytic coordinates.
-/

open Filter Set Topology

namespace AnalyticAt

private theorem fiberDeriv_eq_apply {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f (0, 0)) :
    deriv (fun y : ℝ ↦ f (0, y)) 0 = fderiv ℝ f (0, 0) (0, 1) := by
  have hline : HasDerivAt (fun y : ℝ ↦ ((0 : ℝ), y)) (0, 1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have h := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline rfl
  exact h.deriv

/-- In the nonzero vertical derivative case, replacing the vertical coordinate by the
value of an analytic function gives a local analytic chart. -/
theorem exists_analytic_fiber_chart {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f (0, 0))
    (hv : deriv (fun y : ℝ ↦ f (0, y)) 0 ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (0, 0) ∈ e.source ∧ AnalyticAt ℝ e (0, 0) ∧ AnalyticAt ℝ e.symm (0, f (0, 0)) ∧
      ∀ z, e z = (z.1, f z) := by
  let Φ (z : ℝ × ℝ) := (z.1, f z)
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ f (0, 0))
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr ?_
    intro z hz
    have hfirst : z.1 = 0 := congrArg Prod.fst hz
    have hlast : fderiv ℝ f (0, 0) z = 0 := congrArg Prod.snd hz
    have hcoord : z = z.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp [hfirst]
    rw [hcoord, map_smul, smul_eq_mul, ← fiberDeriv_eq_apply hf] at hlast
    exact Prod.ext hfirst ((mul_eq_zero.mp hlast).resolve_right hv)
  let eL := (LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv
  have hD : HasStrictFDerivAt Φ (eL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) :=
    hasStrictFDerivAt_fst.prodMk hf.hasStrictFDerivAt
  let e := hD.toOpenPartialHomeomorph Φ
  have he : (0, 0) ∈ e.source := hD.mem_toOpenPartialHomeomorph_source
  have hΦ : AnalyticAt ℝ e (0, 0) := analyticAt_fst.prod hf
  exact ⟨e, he, hΦ, e.analyticAt_symm' he hΦ hD.hasFDerivAt.fderiv, fun _ ↦ rfl⟩

/-- The constant-value fiber of an analytic plane germ with nonzero vertical derivative
has a local analytic graph over the horizontal coordinate. -/
theorem exists_analytic_implicit_fiber {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f (0, 0))
    (hv : deriv (fun y : ℝ ↦ f (0, y)) 0 ≠ 0) :
    ∃ c : ℝ → ℝ, AnalyticAt ℝ c 0 ∧ c 0 = 0 ∧ ∀ᶠ x in 𝓝 0, f (x, c x) = f (0, 0) := by
  obtain ⟨e, he, _, hinv, heval⟩ := hf.exists_analytic_fiber_chart hv
  let c (x : ℝ) := (e.symm (x, f (0, 0))).2
  have hchart : AnalyticAt ℝ (fun x : ℝ ↦ (x, f (0, 0))) 0 :=
    analyticAt_id.prod analyticAt_const
  have hComp : AnalyticAt ℝ (fun x : ℝ ↦ e.symm (x, f (0, 0))) 0 :=
    hinv.fun_comp_of_eq hchart rfl
  have hc : AnalyticAt ℝ c 0 := analyticAt_snd.fun_comp hComp
  have he₀ : e (0, 0) = (0, f (0, 0)) := heval _
  have hc₀ : c 0 = 0 := by
    change (e.symm (0, f (0, 0))).2 = 0
    rw [← he₀, e.left_inv he]
  have htarget : (0, f (0, 0)) ∈ e.target := he₀ ▸ e.map_source he
  refine ⟨c, hc, hc₀, ?_⟩
  filter_upwards [hchart.continuousAt.eventually_mem (e.open_target.mem_nhds htarget)] with x hx
  have hinv := e.right_inv hx
  rw [heval] at hinv
  have hfirst : (e.symm (x, f (0, 0))).1 = x := congrArg Prod.fst hinv
  exact (Prod.ext hfirst rfl : e.symm (x, f (0, 0)) = (x, c x)) ▸ congrArg Prod.snd hinv

private theorem analyticAt_sqrt_abs_unit {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f (0, 0))
    (hunit : f (0, 0) ≠ 0) : AnalyticAt ℝ (fun z ↦ Real.sqrt |f z|) (0, 0) := by
  have habs : AnalyticAt ℝ (fun z ↦ |f z|) (0, 0) := by
    rcases lt_or_gt_of_ne hunit with hn | hp
    · exact hf.fun_neg.congr ((hf.continuousAt.eventually_mem (Iio_mem_nhds hn)).mono
        fun _ ht ↦ (abs_of_neg ht).symm)
    · exact hf.congr ((hf.continuousAt.eventually_mem (Ioi_mem_nhds hp)).mono
        fun _ ht ↦ (abs_of_pos ht).symm)
  have hpos : 0 < |f (0, 0)| := abs_pos.mpr hunit
  have h : AnalyticAt ℝ (fun t ↦ Real.log t * (1 / 2 : ℝ)) |f (0, 0)| :=
    (analyticAt_log hpos).mul analyticAt_const
  have hs : AnalyticAt ℝ Real.sqrt |f (0, 0)| := by
    have hpos' : ∀ᶠ t in 𝓝 |f (0, 0)|, 0 < t := Ioi_mem_nhds hpos
    refine h.rexp'.congr (hpos'.mono fun t ht ↦ ?_)
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]
  exact hs.fun_comp_of_eq habs rfl

/-- The analytic splitting lemma in a single nondegenerate vertical direction. The chart
preserves the horizontal coordinate and turns the varying vertical part into a signed square. -/
theorem exists_transverse_quadratic_chart {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f (0, 0))
    (hcrit : deriv (fun y : ℝ ↦ f (0, y)) 0 = 0)
    (hsecond : deriv (fun y : ℝ ↦ deriv (fun t : ℝ ↦ f (0, t)) y) 0 ≠ 0) :
    ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (a : ℝ → ℝ) (σ : ℝ),
      (0, 0) ∈ e.source ∧ e (0, 0) = (0, 0) ∧
      AnalyticAt ℝ e (0, 0) ∧ AnalyticAt ℝ e.symm (0, 0) ∧
      AnalyticAt ℝ a 0 ∧ a 0 = f (0, 0) ∧ σ ^ 2 = 1 ∧
      (∀ z, (e z).1 = z.1) ∧
      ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), f z = a z.1 + σ * (e z).2 ^ 2 := by
  let d (z : ℝ × ℝ) := deriv (fun y : ℝ ↦ f (z.1, y)) z.2
  have hd : AnalyticAt ℝ d (0, 0) := hf.fiberDeriv
  obtain ⟨c, hc, hc₀, hcD⟩ := hd.exists_analytic_implicit_fiber hsecond
  let Φ (z : ℝ × ℝ) := (z.1, c z.1 + z.2)
  let Ψ (z : ℝ × ℝ) := (z.1, z.2 - c z.1)
  have hcF : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ c z.1) (0, 0) :=
    hc.fun_comp_of_eq analyticAt_fst rfl
  have hΦ : AnalyticAt ℝ Φ (0, 0) := analyticAt_fst.prod (hcF.add analyticAt_snd)
  have hΨ : AnalyticAt ℝ Ψ (0, 0) := analyticAt_fst.prod (analyticAt_snd.sub hcF)
  have hΨ₀ : Ψ (0, 0) = (0, 0) := by simp [Ψ, hc₀]
  have hΦΨ (z : ℝ × ℝ) : Φ (Ψ z) = z := by simp [Φ, Ψ]
  let F (z : ℝ × ℝ) := f (Φ z)
  have hF : AnalyticAt ℝ F (0, 0) := hf.fun_comp_of_eq hΦ (by simp [Φ, hc₀])
  obtain ⟨q, hq, hqexp, hqsecond⟩ := hF.exists_coordinate_quadratic_remainder
  have hq₀ : q (0, 0) ≠ 0 := by
    intro he
    apply hsecond
    have hEq : (fun y : ℝ ↦ F (0, y)) = (fun y : ℝ ↦ f (0, y)) := by
      funext y
      simp [F, Φ, hc₀]
    rwa [hEq, show q (0 : ℝ × ℝ) = 0 from he, smul_zero] at hqsecond
  let a (x : ℝ) := f (x, c x)
  have ha : AnalyticAt ℝ a 0 := hf.fun_comp_of_eq (analyticAt_id.prod hc) (by simp [hc₀])
  have ha₀ : a 0 = f (0, 0) := by simp [a, hc₀]
  have hderiv : ∀ᶠ x in 𝓝 (0 : ℝ), deriv (fun y : ℝ ↦ F (x, y)) 0 = 0 := by
    filter_upwards [hcD] with x hx
    change deriv (fun y : ℝ ↦ f (x, c x + y)) 0 = 0
    rw [deriv_comp_const_add (fun t : ℝ ↦ f (x, t)) (c x) 0, add_zero]
    exact hx.trans hcrit
  have hP : Tendsto Ψ (𝓝 ((0, 0) : ℝ × ℝ)) (𝓝 ((0, 0) : ℝ × ℝ)) :=
    by simpa only [hΨ₀] using hΨ.continuousAt.tendsto
  have hfst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_fst.continuousAt
  have hE : ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), f z = a z.1 + (Ψ z).2 ^ 2 * q (Ψ z) := by
    filter_upwards [hP.eventually hqexp, hfst.eventually hderiv] with z hz hd
    change F (Ψ z) = F (z.1, 0) + (Ψ z).2 • deriv (fun y : ℝ ↦ F (z.1, y)) 0 +
      (Ψ z).2 ^ 2 • q (Ψ z) at hz
    simpa [F, Φ, a, hΦΨ z, hd, smul_eq_mul] using hz
  let u (z : ℝ × ℝ) := Real.sqrt |q (Ψ z)|
  have hu : AnalyticAt ℝ u (0, 0) :=
    (hq.analyticAt_sqrt_abs_unit hq₀).fun_comp_of_eq hΨ hΨ₀
  have hu₀ : 0 < u (0, 0) := by
    simpa only [u, hΨ₀] using Real.sqrt_pos.2 (abs_pos.mpr hq₀)
  let v (z : ℝ × ℝ) := (Ψ z).2 * u z
  have hΨ₂ : AnalyticAt ℝ (fun z ↦ (Ψ z).2) (0, 0) := analyticAt_snd.fun_comp hΨ
  have hv : AnalyticAt ℝ v (0, 0) := hΨ₂.mul hu
  have hv₀ : v (0, 0) = 0 := by simp [v, hΨ₀]
  have hvD : deriv (fun y : ℝ ↦ v (0, y)) 0 ≠ 0 := by
    have hline : AnalyticAt ℝ (fun y : ℝ ↦ u (0, y)) 0 :=
      hu.fun_comp (analyticAt_const.prod analyticAt_id)
    have hdV : HasDerivAt (fun y : ℝ ↦ y * u (0, y)) (u (0, 0)) 0 := by
      change HasDerivAt ((fun y : ℝ ↦ y) * fun y ↦ u (0, y)) (u (0, 0)) 0
      simpa using (hasDerivAt_id' (0 : ℝ)).mul hline.differentiableAt.hasDerivAt
    have hEq : (fun y : ℝ ↦ v (0, y)) = (fun y : ℝ ↦ y * u (0, y)) := by
      funext y
      simp [v, Ψ, hc₀]
    rw [hEq, hdV.deriv]
    exact hu₀.ne'
  obtain ⟨e, he, heA, heInv, heval⟩ := hv.exists_analytic_fiber_chart hvD
  have he₀ : e (0, 0) = (0, 0) := by rw [heval, hv₀]
  rw [hv₀] at heInv
  let σ : ℝ := if 0 < q (0, 0) then 1 else -1
  have hσ : σ ^ 2 = 1 := by
    dsimp [σ]
    split_ifs <;> norm_num
  have hunit : ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), q (Ψ z) = σ * |q (Ψ z)| := by
    rcases lt_or_gt_of_ne hq₀ with hn | hp
    · filter_upwards [hP.eventually (hq.continuousAt.eventually_mem (Iio_mem_nhds hn))] with z hz
      simp [σ, not_lt_of_ge hn.le, abs_of_neg (show q (Ψ z) < 0 from hz)]
    · filter_upwards [hP.eventually (hq.continuousAt.eventually_mem (Ioi_mem_nhds hp))] with z hz
      simp [σ, hp, abs_of_pos (show 0 < q (Ψ z) from hz)]
  have hfstE (z : ℝ × ℝ) : (e z).1 = z.1 := by
    rw [heval]
  refine ⟨e, a, σ, he, he₀, heA, heInv, ha, ha₀, hσ, hfstE, ?_⟩
  filter_upwards [hE, hunit] with z hz hzu
  rw [hz, heval]
  change a z.1 + (Ψ z).2 ^ 2 * q (Ψ z) = a z.1 + σ * ((Ψ z).2 * u z) ^ 2
  rw [hzu, mul_pow, show u z ^ 2 = |q (Ψ z)| from Real.sq_sqrt (abs_nonneg _)]
  ring

end AnalyticAt
