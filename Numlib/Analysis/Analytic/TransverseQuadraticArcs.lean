import Numlib.Analysis.Analytic.QuadraticCurveArcs
import Numlib.Analysis.Analytic.SubanalyticGraphOperations
import Numlib.Analysis.Analytic.TransverseMorse

/-!
# Analytic arcs on unprepared transverse quadratic plane germs
-/

open Filter Metric Set Topology

namespace RealAnalyticGeometry

private theorem isSemianalytic_plane_closedBall (r : ℝ) :
    IsSemianalytic (closedBall ((0, 0) : ℝ × ℝ) r) := by
  rw [← closedBall_prod_same]
  exact (isSemianalytic_closedBall (0 : ℝ) r).prod (isSemianalytic_closedBall (0 : ℝ) r)

/-- Every punctured semianalytic germ in an analytic level set with a nondegenerate
vertical critical point admits an analytic arc through the missing closure point. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_transverse_second_deriv
    {S : Set (ℝ × ℝ)} (hS : IsSemianalytic S) (hcl : (0, 0) ∈ closure S) (hmiss : (0, 0) ∉ S)
    {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f (0, 0))
    (hlevel : ∀ᶠ z in 𝓝[S] ((0, 0) : ℝ × ℝ), f z = f (0, 0))
    (hcrit : deriv (fun y : ℝ ↦ f (0, y)) 0 = 0)
    (hsecond : deriv (fun y : ℝ ↦ deriv (fun t : ℝ ↦ f (0, t)) y) 0 ≠ 0) :
    HasAnalyticArcWithinAt S (0, 0) := by
  obtain ⟨e, a, σ, he, he₀, hA, hInv, ha, ha₀, hσ, hfirst, hform⟩ :=
    hf.exists_transverse_quadratic_chart hcrit hsecond
  have heT : (0, 0) ∈ e.target := he₀ ▸ e.map_source he
  have hInv₀ : e.symm (0, 0) = (0, 0) :=
    (congrArg (fun z ↦ e.symm z) he₀.symm).trans (e.left_inv he)
  have hAT : Tendsto e (𝓝 ((0, 0) : ℝ × ℝ)) (𝓝 (0, 0)) := by
    simpa only [he₀] using hA.continuousAt.tendsto
  have hIT : Tendsto e.symm (𝓝 ((0, 0) : ℝ × ℝ)) (𝓝 (0, 0)) := by
    simpa only [hInv₀] using hInv.continuousAt.tendsto
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hInv.eventually_analyticAt
  let K := closedBall ((0, 0) : ℝ × ℝ) (r / 2)
  let T := K ∩ e.symm ⁻¹' S
  have hK : ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), z ∈ K :=
    closedBall_mem_nhds _ (half_pos hr)
  have hTK : IsSemianalytic T := hS.inter_preimage_of_isClosed
    (isSemianalytic_plane_closedBall _) isClosed_closedBall
    (fun _ hz ↦ hball (closedBall_subset_ball (half_lt_self hr) hz))
  have hmissT : (0, 0) ∉ T := fun hz ↦ hmiss (hInv₀ ▸ hz.2)
  let : NeBot (𝓝[S] ((0, 0) : ℝ × ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hmaps : Tendsto e (𝓝[S] ((0, 0) : ℝ × ℝ)) (𝓝[T] (0, 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hAT.mono_left nhdsWithin_le_nhds, ?_⟩
    have hSource₀ : ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), z ∈ e.source :=
      e.open_source.mem_nhds he
    have hSource : ∀ᶠ z in 𝓝[S] ((0, 0) : ℝ × ℝ), z ∈ e.source :=
      hSource₀.filter_mono nhdsWithin_le_nhds
    filter_upwards [(hAT.eventually hK).filter_mono nhdsWithin_le_nhds,
      hSource, self_mem_nhdsWithin (a := ((0, 0) : ℝ × ℝ)) (s := S)] with z hzK hzE hzS
    refine ⟨hzK, ?_⟩
    change e.symm (e z) ∈ S
    rwa [e.left_inv hzE]
  have hclT : (0, 0) ∈ closure T := mem_closure_iff_nhdsWithin_neBot.mpr hmaps.neBot
  have hmInv : Tendsto e.symm (𝓝[T] ((0, 0) : ℝ × ℝ)) (𝓝[S] (0, 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hIT.mono_left nhdsWithin_le_nhds, ?_⟩
    have hT : ∀ᶠ z in 𝓝[T] ((0, 0) : ℝ × ℝ), z ∈ T := self_mem_nhdsWithin
    exact hT.mono fun _ hz ↦ hz.2
  let g (x : ℝ) : ℝ := σ * (f (0, 0) - a x)
  have hg : AnalyticAt ℝ g 0 := analyticAt_const.mul (analyticAt_const.sub ha)
  have hg₀ : g 0 = 0 := by simp [g, ha₀]
  have hEq : ∀ᶠ z in 𝓝[T] ((0, 0) : ℝ × ℝ), (z.2 - (0 : ℝ)) ^ 2 = g z.1 := by
    have ht₀ : ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), z ∈ e.target := e.open_target.mem_nhds heT
    have ht : ∀ᶠ z in 𝓝[T] ((0, 0) : ℝ × ℝ), z ∈ e.target :=
      ht₀.filter_mono nhdsWithin_le_nhds
    filter_upwards [hmInv.eventually hlevel, hIT.eventually hform |>.filter_mono
      nhdsWithin_le_nhds, ht] with z hz heq hzt
    have hfst : (e.symm z).1 = z.1 := by rw [← hfirst (e.symm z), e.right_inv hzt]
    rw [e.right_inv hzt, hfst] at heq
    have heq' : σ * z.2 ^ 2 = f (0, 0) - a z.1 := by rw [← hz, heq]; ring
    simp only [g, sub_zero, ← heq', ← mul_assoc, ← pow_two, hσ, one_mul]
  obtain ⟨ε, hε, γ, hγ, hγ₀, hγT⟩ := hTK.hasAnalyticArcWithinAt_of_square_analytic_curve
    hclT hmissT (c := fun _ ↦ 0) analyticAt_const hg rfl hg₀ hEq
  have hΓ : AnalyticAt ℝ (fun t ↦ e.symm (γ t)) 0 :=
    hInv.fun_comp_of_eq (hγ 0 ⟨le_rfl, hε.le⟩) hγ₀
  have hRight : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 ε := Ioc_mem_nhdsGT hε
  exact HasAnalyticArcWithinAt.of_analyticAt_eventually_mem hΓ (by rw [hγ₀, hInv₀])
    (hRight.mono fun _ ht ↦ (hγT ht).2)

/-- Planar level-set germs whose vertical restriction has order at most two admit
analytic curve selection on every punctured semianalytic subset. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_transverse_order_le_two
    {S : Set (ℝ × ℝ)} (hS : IsSemianalytic S) (hcl : (0, 0) ∈ closure S) (hmiss : (0, 0) ∉ S)
    {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f (0, 0))
    (hlevel : ∀ᶠ z in 𝓝[S] ((0, 0) : ℝ × ℝ), f z = f (0, 0))
    (horder : deriv (fun y : ℝ ↦ f (0, y)) 0 ≠ 0 ∨
      deriv (fun y : ℝ ↦ deriv (fun t : ℝ ↦ f (0, t)) y) 0 ≠ 0) :
    HasAnalyticArcWithinAt S (0, 0) := by
  by_cases hcrit : deriv (fun y : ℝ ↦ f (0, y)) 0 = 0
  · exact hS.hasAnalyticArcWithinAt_of_transverse_second_deriv hcl hmiss hf hlevel hcrit
      (horder.resolve_left (not_not.mpr hcrit))
  · refine hS.hasAnalyticArcWithinAt_of_regular_fiber hcl hmiss hf hlevel ?_
    have hline : HasDerivAt (fun y : ℝ ↦ ((0 : ℝ), y)) (0, 1) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    have hD := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline rfl
    have hv : fderiv ℝ f (0, 0) (0, 1) ≠ 0 := hD.deriv ▸ hcrit
    let L := (fderiv ℝ f (0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
    refine (injective_iff_map_eq_zero L).mpr ?_
    intro y hy
    change fderiv ℝ f (0, 0) (0, y) = 0 at hy
    have he : ((0, y) : ℝ × ℝ) = y • ((0, 1) : ℝ × ℝ) := by simp
    rw [he, map_smul, smul_eq_mul] at hy
    exact (mul_eq_zero.mp hy).resolve_right hv

end RealAnalyticGeometry
