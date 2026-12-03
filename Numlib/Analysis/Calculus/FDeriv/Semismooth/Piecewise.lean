/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Separation.Connected
import Numlib.Analysis.Calculus.FDeriv.Bouligand.LowerBound
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Calculus
import Numlib.Analysis.Calculus.PiecewiseAffine.Bouligand

/-!
# Semismooth finite selections
-/

open Asymptotics Filter Metric Set Topology
open scoped NNReal

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {P : ι → E → F}
  {U : Set E} {a : E}

private theorem eventually_bouligandSelection [Finite ι]
    (hf : IsFiniteSelectionOn f P U) (hU : IsOpen U) (ha : a ∈ U)
    (hp : ∀ i, ∀ᶠ y in 𝓝 a, BouligandDifferentiableAt (P i) y) :
    ∀ᶠ y in 𝓝 a, BouligandDifferentiableAt f y ∧
      ∀ d, ∃ i ∈ activePieces f P y,
        bouligandDerivative f y d = bouligandDerivative (P i) y d := by
  classical
  let := Fintype.ofFinite ι
  choose K V hV hL using fun i ↦ ((hp i).self_of_nhds.hasBouligandDerivativeAt).1
  have hU' : ∀ᶠ x in 𝓝 a, x ∈ U := hU.mem_nhds ha
  have hV' : ∀ᶠ x in 𝓝 a, ∀ i, x ∈ V i := Filter.eventually_all.mpr hV
  have hnear := hU'.and hV'
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let W := ball a r
  have hW : IsOpen W := isOpen_ball
  have hWU : W ⊆ U := fun x hx ↦ (hball hx).1
  have hf' : IsFiniteSelectionOn f P W :=
    ⟨hf.1.mono hWU, fun x hx ↦ hf.2 x (hWU hx)⟩
  let K₀ := Finset.univ.sup K
  have hpLip (i : ι) : LipschitzOnWith K₀ (P i) W :=
    ((hL i).mono (fun x hx ↦ (hball hx).2 i)).weaken (Finset.le_sup (Finset.mem_univ i))
  have hLip := hf'.lipschitzOnWith (convex_ball _ _) hpLip
  filter_upwards [ball_mem_nhds a hr, Filter.eventually_all.mpr hp] with y hy hpy
  have hder (d : E) : ∃ i ∈ activePieces f P y,
      HasRightLineDerivAt f (bouligandDerivative (P i) y d) y d :=
    hf'.exists_hasRightLineDerivAt_of_hasRightLineDerivAt hW hy
      (fun i ↦ (hpLip i).continuousOn) (fun i ↦ (hpy i).hasBouligandDerivativeAt.2 d)
  have hB : HasBouligandDerivativeAt f (bouligandDerivative f y) y := by
    refine ⟨⟨K₀, W, hW.mem_nhds hy, hLip⟩, fun d ↦ ?_⟩
    obtain ⟨i, _, hi⟩ := hder d
    exact hi.bouligandDerivative_eq ▸ hi
  refine ⟨⟨_, hB⟩, fun d ↦ ?_⟩
  obtain ⟨i, hi, hi'⟩ := hder d
  exact ⟨i, hi, hi'.bouligandDerivative_eq⟩

/-- A continuous finite selection of semismooth pieces is semismooth. -/
theorem IsFiniteSelectionOn.isSemismoothAt [Finite ι] [FiniteDimensional ℝ E]
    (hf : IsFiniteSelectionOn f P U) (hU : IsOpen U) (ha : a ∈ U)
    (hp : ∀ i, IsSemismoothAt (P i) a) :
    IsSemismoothAt f a := by
  have hSel := eventually_bouligandSelection hf hU ha (fun i ↦ (hp i).1)
  refine ⟨hSel.mono fun _ h ↦ h.1, IsLittleO.of_bound fun ε hε ↦ ?_⟩
  have hB := hSel.self_of_nhds.1.hasBouligandDerivativeAt
  have hε' : 0 < ε / 3 := by positivity
  have hRad : ∀ᶠ y in 𝓝 a, ∀ i,
      ‖radialDerivativeError (P i) a y‖ ≤ ε / 3 * ‖y - a‖ :=
    Filter.eventually_all.mpr fun i ↦ (hp i).2.bound hε'
  have hFun : ∀ᶠ y in 𝓝 a, ∀ i,
      ‖radialFunctionError (P i) a y‖ ≤ ε / 3 * ‖y - a‖ :=
    Filter.eventually_all.mpr fun i ↦
      ((hp i).1.self_of_nhds.hasBouligandDerivativeAt.isLittleO_error).bound hε'
  have hActive : ∀ᶠ y in 𝓝 a, activePieces f P y ⊆ activePieces f P a := by
    classical
    change ∀ᶠ y in 𝓝 a, ∀ i, f y = P i y → f a = P i a
    refine Filter.eventually_all.mpr fun i ↦ ?_
    by_cases hi : f a = P i a
    · exact Eventually.of_forall fun _ _ ↦ hi
    · have hpcont := (hp i).1.self_of_nhds.hasBouligandDerivativeAt.continuousAt
      have hne : ∀ᶠ y in 𝓝 a, f y ≠ P i y :=
        (hB.continuousAt.prodMk hpcont).tendsto.eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
            (show (f a, P i a) ∈ {p : F × F | p.1 ≠ p.2} from hi))
      exact hne.mono fun _ hn he ↦ (hn he).elim
  filter_upwards [hSel, hB.isLittleO_error.bound hε', hRad, hFun, hActive]
    with y hy hyB hyD hyF hyAct
  obtain ⟨i, hi, hiD⟩ := hy.2 (y - a)
  have hey : f y = P i y := hi
  have hea : f a = P i a := hyAct hi
  have hsplit : radialDerivativeError f a y =
      (radialDerivativeError (P i) a y + radialFunctionError f a y) -
        radialFunctionError (P i) a y := by
    simp only [radialDerivativeError, radialFunctionError, hiD, hey, hea]
    abel
  rw [hsplit]
  calc
    _ ≤ ‖radialDerivativeError (P i) a y + radialFunctionError f a y‖ +
        ‖radialFunctionError (P i) a y‖ := norm_sub_le _ _
    _ ≤ (‖radialDerivativeError (P i) a y‖ + ‖radialFunctionError f a y‖) +
        ‖radialFunctionError (P i) a y‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := (add_le_add (add_le_add (hyD i) hyB) (hyF i)).trans_eq (by ring)

private theorem affine_sub_eq_linear (p : E →ᴬ[ℝ] F) (x y : E) :
    p x - p y = p.linear (x - y) := by
  have he := p.toAffineMap.map_vadd y (x - y)
  simp only [vadd_eq_add, sub_add_cancel] at he
  exact sub_eq_iff_eq_add.mpr he

private theorem affine_hasFDerivAt (p : E →ᴬ[ℝ] F) (x : E) :
    HasFDerivAt p p.contLinear x := by
  have h : (p : E → F) = fun y ↦ p.contLinear y + p 0 := by
    funext y
    have e := affine_sub_eq_linear p y 0
    change p y = p.toAffineMap.linear y + p 0
    simpa only [sub_zero, sub_eq_iff_eq_add] using e
  rw [h]
  exact p.contLinear.hasFDerivAt.add_const (p 0)

/-- A piecewise affine function agrees with its Bouligand model on a neighborhood. -/
theorem IsPiecewiseAffine.eventuallyEq_firstOrderModel [FiniteDimensional ℝ E]
    (hf : IsPiecewiseAffine f) (a : E) :
    f =ᶠ[𝓝 a] fun y ↦ f a + bouligandDerivative f a (y - a) := by
  classical
  obtain ⟨hcont, S, hpick⟩ := hf
  let P (i : S) : E → F := i.val
  have hSel : IsFiniteSelectionOn f P univ := by
    refine ⟨hcont.continuousOn, fun x _ ↦ ?_⟩
    obtain ⟨p, hp, he⟩ := hpick x
    exact ⟨⟨p, hp⟩, he⟩
  have hAct := hSel.eventually_activePieces_subset
    (fun i ↦ i.val.continuous.continuousOn) (mem_univ a)
  rw [nhdsWithin_univ] at hAct
  obtain ⟨r, hr, hrA⟩ := Metric.eventually_nhds_iff_ball.mp hAct
  filter_upwards [ball_mem_nhds a hr] with y hy
  let d := y - a
  let Q (t : ℝ) := rightLineSlope f a t d
  have hQcont : ContinuousOn Q (Ioc 0 1) := by
    have hRay : Continuous (fun t : ℝ ↦ f (a + t • d)) :=
      hcont.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Ioc 0 1) :=
      continuousOn_inv₀.mono fun t ht ↦ ne_of_gt ht.1
    exact hinv.smul
      (hRay.sub continuous_const).continuousOn
  have hFinite : (Q '' Ioc 0 1).Finite := by
    refine (finite_range (fun i : S ↦ i.val.linear d)).subset ?_
    rintro u ⟨t, ht, rfl⟩
    have hyt : a + t • d ∈ ball a r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
        (by simpa only [mem_ball, dist_eq_norm] using hy)
    obtain ⟨i, hi⟩ := hSel.2 _ (mem_univ _)
    have hai : f a = P i a := hrA _ hyt hi
    have hti : f (a + t • d) = P i (a + t • d) := hi
    refine ⟨i, ?_⟩
    change i.val.linear d = t⁻¹ • (f (a + t • d) - f a)
    rw [hti, hai, show P i (a + t • d) - P i a = i.val.linear (t • d) by
      simpa only [add_sub_cancel_left] using affine_sub_eq_linear i.val (a + t • d) a,
      map_smul, inv_smul_smul₀ ht.1.ne']
  have hsub : (Q '' Ioc (0 : ℝ) 1).Subsingleton := by
    rw [← Set.not_nontrivial_iff]
    intro h
    exact hFinite.not_infinite ((isPreconnected_Ioc.image Q hQcont).infinite_of_nontrivial h)
  have hlim : Tendsto Q (𝓝[>] 0) (𝓝 (Q 1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
    exact hsub ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  have hB := (show IsPiecewiseAffine f from ⟨hcont, S, hpick⟩).bouligandDifferentiableAt a
  have hder := hasRightLineDerivAt_iff_tendsto.mp (hB.hasBouligandDerivativeAt.2 d)
  have he := tendsto_nhds_unique hder hlim
  have hQ1 : Q 1 = f y - f a := by simp [Q, d, rightLineSlope]
  rw [he, hQ1, add_sub_cancel]

/-- A piecewise affine function is strongly semismooth at every point. -/
theorem IsPiecewiseAffine.isStronglySemismoothAt [FiniteDimensional ℝ E]
    (hf : IsPiecewiseAffine f) (a : E) : IsStronglySemismoothAt f a := by
  refine ⟨Eventually.of_forall hf.bouligandDifferentiableAt, 0, le_rfl, ?_⟩
  have hModel := hf.eventuallyEq_firstOrderModel a
  obtain ⟨hcont, S, hpick⟩ := hf
  let P (i : S) : E → F := i.val
  have hSel : IsFiniteSelectionOn f P univ := by
    refine ⟨hcont.continuousOn, fun x _ ↦ ?_⟩
    obtain ⟨p, hp, he⟩ := hpick x
    exact ⟨⟨p, hp⟩, he⟩
  have hAct := hSel.eventually_activePieces_subset
    (fun i ↦ i.val.continuous.continuousOn) (mem_univ a)
  rw [nhdsWithin_univ] at hAct
  filter_upwards [hAct, hModel] with y hy hyM
  obtain ⟨i, hi, hiD⟩ := hSel.exists_hasRightLineDerivAt isOpen_univ (mem_univ y)
    (fun i ↦ i.val.continuous.continuousOn) (J := fun i _ ↦ i.val.contLinear)
    (fun i ↦ affine_hasFDerivAt i.val y) (y - a)
  have hea : f a = P i a := hy hi
  have hey : f y = P i y := hi
  have he : bouligandDerivative f y (y - a) = f y - f a :=
    hiD.bouligandDerivative_eq.trans (by
      rw [hey, hea]
      exact (affine_sub_eq_linear i.val y a).symm)
  have hyM' : f y = f a + bouligandDerivative f a (y - a) := hyM
  rw [radialDerivativeError, he, hyM', add_sub_cancel_left, sub_self, norm_zero, zero_mul]
