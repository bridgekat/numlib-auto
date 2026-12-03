import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Division by a coordinate in analytic germs

The divided difference across a scalar coordinate has an analytic extension through the
vanishing coordinate, even when other coordinates are parameters.
-/

open Filter Metric
open scoped BigOperators ENNReal NNReal Topology

namespace AnalyticAt

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def horizontalProjection : E × ℝ →L[ℝ] E × ℝ :=
  (ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ)

private theorem horizontalProjection_apply (z : E × ℝ) :
    horizontalProjection z = (z.1, 0) :=
  rfl

private theorem norm_horizontalProjection :
    ‖(horizontalProjection : E × ℝ →L[ℝ] E × ℝ)‖ ≤ 1 := by
  calc
    _ ≤ ‖ContinuousLinearMap.inl ℝ E ℝ‖ * ‖ContinuousLinearMap.fst ℝ E ℝ‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul (ContinuousLinearMap.norm_inl_le_one ℝ E ℝ)
      (ContinuousLinearMap.norm_fst_le ℝ E ℝ) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul _

private noncomputable def coordinateDivisionTerm (p : FormalMultilinearSeries ℝ (E × ℝ) F)
    {n : ℕ} (k : Fin (n + 1)) : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E × ℝ) F :=
  ((p (n + 1)).curryMid k (0, 1)).compContinuousLinearMap
    (fun j ↦ if k.succAbove j < k then ContinuousLinearMap.id ℝ (E × ℝ)
      else horizontalProjection)

private noncomputable def coordinateDivisionSeries (p : FormalMultilinearSeries ℝ (E × ℝ) F) :
    FormalMultilinearSeries ℝ (E × ℝ) F :=
  fun n ↦ ∑ k : Fin (n + 1), coordinateDivisionTerm p k

private theorem norm_coordinateDivisionTerm (p : FormalMultilinearSeries ℝ (E × ℝ) F)
    {n : ℕ} (k : Fin (n + 1)) :
    ‖coordinateDivisionTerm p k‖ ≤ ‖p (n + 1)‖ := by
  have hentry (j : Fin n) :
      ‖if k.succAbove j < k then ContinuousLinearMap.id ℝ (E × ℝ)
        else horizontalProjection‖ ≤ 1 := by
    split_ifs
    · exact ContinuousLinearMap.norm_id_le
    · exact norm_horizontalProjection
  have hprod : (∏ j : Fin n, ‖if k.succAbove j < k then ContinuousLinearMap.id ℝ (E × ℝ)
      else horizontalProjection‖) ≤ 1 := by
    calc
      _ ≤ ∏ _j : Fin n, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hentry j)
      _ = 1 := by simp
  calc
    _ ≤ ‖(p (n + 1)).curryMid k (0, 1)‖ *
        (∏ j : Fin n, ‖if k.succAbove j < k then ContinuousLinearMap.id ℝ (E × ℝ)
          else horizontalProjection‖) :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖(p (n + 1)).curryMid k (0, 1)‖ :=
      mul_le_of_le_one_right (norm_nonneg _) hprod
    _ ≤ ‖(p (n + 1)).curryMid k‖ * ‖((0, 1) : E × ℝ)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖p (n + 1)‖ := by simp [Prod.norm_def]

private theorem norm_coordinateDivisionSeries (p : FormalMultilinearSeries ℝ (E × ℝ) F)
    (n : ℕ) :
    ‖coordinateDivisionSeries p n‖ ≤ ((n : ℝ) + 1) * ‖p (n + 1)‖ := by
  calc
    _ ≤ ∑ k : Fin (n + 1), ‖coordinateDivisionTerm p k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin (n + 1), ‖p (n + 1)‖ :=
      Finset.sum_le_sum fun k _ ↦ norm_coordinateDivisionTerm p k
    _ = _ := by simp [nsmul_eq_mul]

private theorem coordinateDivisionSeries_radius_pos (p : FormalMultilinearSeries ℝ (E × ℝ) F)
    (hp : 0 < p.radius) : 0 < (coordinateDivisionSeries p).radius := by
  obtain ⟨r, hr₀, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have hr₀' : 0 < r := by exact_mod_cast hr₀
  obtain ⟨C, _, hC⟩ := p.shift.norm_mul_pow_le_of_lt_radius (by simpa using hr)
  have hbound (n : ℕ) : ‖p (n + 1)‖ * (r : ℝ) ^ n ≤ C := by
    simpa [FormalMultilinearSeries.shift] using hC n
  have htwo (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
    have hn : n + 1 ≤ 2 ^ n := by
      simpa using Nat.choose_succ_le_two_pow n 1
    exact_mod_cast hn
  have h : ((r / 2 : ℝ≥0) : ℝ≥0∞) ≤ (coordinateDivisionSeries p).radius := by
    refine (coordinateDivisionSeries p).le_radius_of_bound C fun n ↦ ?_
    rw [NNReal.coe_div, NNReal.coe_ofNat, div_pow]
    calc
      _ ≤ (((n : ℝ) + 1) * ‖p (n + 1)‖) * ((r : ℝ) ^ n / 2 ^ n) :=
        mul_le_mul_of_nonneg_right (norm_coordinateDivisionSeries p n) (by positivity)
      _ ≤ ((2 : ℝ) ^ n * ‖p (n + 1)‖) * ((r : ℝ) ^ n / 2 ^ n) := by
        gcongr
        exact htwo n
      _ = ‖p (n + 1)‖ * (r : ℝ) ^ n := by
        field_simp
      _ ≤ C := hbound n
  exact (ENNReal.coe_pos.mpr (div_pos hr₀' (by norm_num))).trans_le h

private theorem coordinateDivisionSeries_apply (p : FormalMultilinearSeries ℝ (E × ℝ) F)
    (n : ℕ) (z : E × ℝ) :
    z.2 • coordinateDivisionSeries p n (fun _ ↦ z) =
      p (n + 1) (fun _ ↦ z) - p (n + 1) (fun _ ↦ horizontalProjection z) := by
  classical
  have hz : z.2 • ((0, 1) : E × ℝ) = z - horizontalProjection z := by
    ext <;> simp [horizontalProjection_apply]
  rw [coordinateDivisionSeries, sum_apply, Finset.smul_sum]
  have ht := (p (n + 1)).toMultilinearMap.map_sub_map_piecewise
    (fun _ ↦ z) (fun _ ↦ horizontalProjection z) Finset.univ
  simp only [Finset.piecewise_univ, Finset.mem_univ, true_implies] at ht
  change p (n + 1) (fun _ ↦ z) - p (n + 1) (fun _ ↦ horizontalProjection z) = _ at ht
  rw [ht]
  apply Finset.sum_congr rfl
  intro k _
  rw [coordinateDivisionTerm, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ← smul_apply, ← map_smul, hz,
    ContinuousMultilinearMap.curryMid_apply]
  apply congrArg (p (n + 1))
  funext j
  refine Fin.succAboveCases k ?_ (fun i ↦ ?_) j
  · simp
  · rw [Fin.insertNth_apply_succAbove]
    have hne := Fin.succAbove_ne k i
    by_cases hi : k.succAbove i < k
    · simp [hi]
    · simp [hi, hne.symm]

/-- An analytic germ on a product with the reals admits analytic division of its change across the
scalar coordinate, with all coordinates of the first factor treated as parameters. -/
theorem exists_coordinate_divided_difference [CompleteSpace F] {f : E × ℝ → F}
    (hf : AnalyticAt ℝ f (0 : E × ℝ)) :
    ∃ g : E × ℝ → F, AnalyticAt ℝ g 0 ∧
      ∀ᶠ z in 𝓝 0, f z - f (z.1, 0) = z.2 • g z := by
  obtain ⟨p, r, hp⟩ := hf
  let q := coordinateDivisionSeries p
  have hq : 0 < q.radius := coordinateDivisionSeries_radius_pos p (hp.r_pos.trans_le hp.r_le)
  refine ⟨q.sum, (q.hasFPowerSeriesOnBall hq).analyticAt, ?_⟩
  have hproj : Tendsto (horizontalProjection : E × ℝ →L[ℝ] E × ℝ) (𝓝 0) (𝓝 0) := by
    have hc :=
      (horizontalProjection : E × ℝ →L[ℝ] E × ℝ).continuous.continuousAt (x := 0)
    simpa only [map_zero] using hc.tendsto
  have hpball : ∀ᶠ z in 𝓝 (0 : E × ℝ), z ∈ eball 0 r := eball_mem_nhds _ hp.r_pos
  have hqball : ∀ᶠ z in 𝓝 (0 : E × ℝ), z ∈ eball 0 q.radius := eball_mem_nhds _ hq
  filter_upwards [hpball, hproj.eventually hpball, hqball] with z hz hPz hqz
  change f z - f (horizontalProjection z) = z.2 • q.sum z
  have hs := (p.hasSum (eball_subset_eball hp.r_le hz)).sub
    (p.hasSum (eball_subset_eball hp.r_le hPz))
  have hs' := (hasSum_nat_add_iff' 1).2 hs
  have hzero : p 0 (fun _ ↦ z) - p 0 (fun _ ↦ horizontalProjection z) = 0 := by
    rw [show (fun _ : Fin 0 ↦ z) = (fun _ : Fin 0 ↦ horizontalProjection z) from
      Subsingleton.elim _ _, sub_self]
  simp only [Finset.sum_range_one, hzero, sub_zero] at hs'
  have hqs := (q.hasSum hqz).const_smul z.2
  simp_rw [show ∀ n : ℕ, z.2 • q n (fun _ ↦ z) =
      p (n + 1) (fun _ ↦ z) - p (n + 1) (fun _ ↦ horizontalProjection z) from
    fun n ↦ coordinateDivisionSeries_apply p n z] at hqs
  have hsum := hs'.unique hqs
  have he := hp.sum hz
  have hPe := hp.sum hPz
  rw [zero_add] at he hPe
  rwa [he, hPe]

/-- The derivative in a scalar coordinate of an analytic family is analytic in all the
coordinates. -/
theorem fiberDeriv [CompleteSpace F] {f : E × ℝ → F} {z : E × ℝ}
    (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun w ↦ deriv (fun y ↦ f (w.1, y)) w.2) z := by
  let L := ContinuousLinearMap.apply ℝ F ((0, 1) : E × ℝ)
  have hL : AnalyticAt ℝ (fun u ↦ L u) (fderiv ℝ f z) := L.analyticAt _
  refine (hL.fun_comp hf.fderiv).congr ?_
  filter_upwards [hf.eventually_analyticAt] with w hw
  have hline : HasDerivAt (fun y : ℝ ↦ (w.1, y)) ((0, 1) : E × ℝ) w.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hd := hw.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq w.2 hline rfl
  exact hd.deriv.symm

/-- The analytic divided difference takes the fiber derivative as its value on the parameter
hyperplane. -/
theorem exists_coordinate_divided_difference_with_deriv [CompleteSpace F] {f : E × ℝ → F}
    (hf : AnalyticAt ℝ f (0 : E × ℝ)) :
    ∃ g : E × ℝ → F, AnalyticAt ℝ g 0 ∧
      (∀ᶠ z in 𝓝 0, f z - f (z.1, 0) = z.2 • g z) ∧
      ∀ᶠ x in 𝓝 (0 : E), HasDerivAt (fun y ↦ f (x, y)) (g (x, 0)) 0 := by
  obtain ⟨g, hg, hdiv⟩ := hf.exists_coordinate_divided_difference
  refine ⟨g, hg, hdiv, ?_⟩
  have hzero : Tendsto (fun x : E ↦ (x, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [hzero.eventually hg.eventually_analyticAt,
    hzero.eventually hdiv.eventually_nhds] with x hx hxdiv
  have hline : AnalyticAt ℝ (fun y : ℝ ↦ (x, y)) 0 :=
    analyticAt_const.prod analyticAt_id
  have hgx : AnalyticAt ℝ (fun y : ℝ ↦ g (x, y)) 0 := hx.fun_comp hline
  have hDx : HasDerivAt (fun y : ℝ ↦ f (x, 0) + y • g (x, y)) (g (x, 0)) 0 := by
    change HasDerivAt ((fun _ : ℝ ↦ f (x, 0)) + (fun y : ℝ ↦ y) • fun y ↦ g (x, y))
      (g (x, 0)) 0
    simpa only [zero_add, one_smul, zero_smul, add_zero] using
      HasDerivAt.add (hasDerivAt_const 0 (f (x, 0)))
        ((hasDerivAt_id' (0 : ℝ)).smul hgx.differentiableAt.hasDerivAt)
  apply hDx.congr_of_eventuallyEq
  filter_upwards [hline.continuousAt.tendsto.eventually hxdiv] with y hy
  exact eq_add_of_sub_eq' hy

/-- Subtracting the constant and linear fiber terms from an analytic germ leaves a quadratic
multiple with an analytic coefficient. -/
theorem exists_coordinate_quadratic_remainder [CompleteSpace F] {f : E × ℝ → F}
    (hf : AnalyticAt ℝ f (0 : E × ℝ)) :
    ∃ q : E × ℝ → F, AnalyticAt ℝ q 0 ∧
      (∀ᶠ z in 𝓝 0, f z = f (z.1, 0) +
        z.2 • deriv (fun y ↦ f (z.1, y)) 0 + z.2 ^ 2 • q z) ∧
      deriv (fun y : ℝ ↦ deriv (fun t : ℝ ↦ f (0, t)) y) 0 = (2 : ℝ) • q 0 := by
  obtain ⟨g, hg, hdiv, hgderiv⟩ := hf.exists_coordinate_divided_difference_with_deriv
  obtain ⟨q, hq, hqdiv, hqderiv⟩ := hg.exists_coordinate_divided_difference_with_deriv
  refine ⟨q, hq, ?_, ?_⟩
  · have hfst : Tendsto (Prod.fst : E × ℝ → E) (𝓝 0) (𝓝 0) :=
      continuous_fst.continuousAt
    filter_upwards [hdiv, hqdiv, hfst.eventually hgderiv] with z hz hzq hzg
    have he := eq_add_of_sub_eq' hz
    have heq := eq_add_of_sub_eq' hzq
    rw [he, hzg.deriv, heq, smul_add, pow_two, mul_smul, add_assoc]
  · let f₀ (y : ℝ) := f (0, y)
    let g₀ (y : ℝ) := g (0, y)
    have hline : AnalyticAt ℝ (fun y : ℝ ↦ ((0 : E), y)) 0 :=
      analyticAt_const.prod analyticAt_id
    have hg₀ : AnalyticAt ℝ g₀ 0 := hg.fun_comp_of_eq hline rfl
    have hf₀ : f₀ =ᶠ[𝓝 0] fun y ↦ f₀ 0 + y • g₀ y := by
      filter_upwards [hline.continuousAt.tendsto.eventually hdiv] with y hy
      exact eq_add_of_sub_eq' hy
    have hd : deriv f₀ =ᶠ[𝓝 0] fun y ↦ g₀ y + y • deriv g₀ y := by
      filter_upwards [hf₀.eventually_nhds, hg₀.eventually_analyticAt] with y hy hgy
      have hd : HasDerivAt (fun t ↦ f₀ 0 + t • g₀ t)
          (g₀ y + y • deriv g₀ y) y := by
        change HasDerivAt ((fun _ : ℝ ↦ f₀ 0) + (fun t : ℝ ↦ t) • g₀)
          (g₀ y + y • deriv g₀ y) y
        simpa only [zero_add, one_smul, add_comm (y • deriv g₀ y) (g₀ y)] using
          HasDerivAt.add (hasDerivAt_const y (f₀ 0))
            ((hasDerivAt_id' y).smul hgy.differentiableAt.hasDerivAt)
      exact (hd.congr_of_eventuallyEq hy).deriv
    have hq₀ := hqderiv.self_of_nhds
    have hd₀ : HasDerivAt g₀ (q 0) 0 := hq₀
    have hgd := hg₀.deriv.differentiableAt.hasDerivAt
    have hm : HasDerivAt (fun y ↦ g₀ y + y • deriv g₀ y) ((2 : ℝ) • q 0) 0 := by
      change HasDerivAt (g₀ + (fun y : ℝ ↦ y) • deriv g₀) ((2 : ℝ) • q 0) 0
      simpa only [two_smul, one_smul, zero_smul, zero_add, hd₀.deriv] using
        HasDerivAt.add hd₀ ((hasDerivAt_id' (0 : ℝ)).smul hgd)
    exact (hm.congr_of_eventuallyEq hd).deriv

end AnalyticAt
