/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.LinearizedStationarity
import Numlib.Analysis.Calculus.FDeriv.PiecewiseSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Sequences

/-!
# The directional envelope of the linearized variational inequality gap
-/

open Filter RegularizedGap Set Topology
open scoped BigOperators

namespace LinearizedGap

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [Fintype ι]
  {g : ι → E → ℝ} {A : E →ₗ[ℝ] E} {F : E → E} {x y d : E}

private noncomputable def slack (g : ι → E → ℝ) (p z : E) (i : ι) : ℝ :=
  g i p + fderiv ℝ (g i) p (z - p)

private noncomputable def lagrangian (g : ι → E → ℝ) (A : E →ₗ[ℝ] E) (F : E → E)
    (p z : E) (l : ι → ℝ) : ℝ :=
  objective A F p z - ∑ i, l i * slack g p z i

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem objective_le_lagrangian {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i)
    (hy : y ∈ linearizedFeasible g x) :
    objective A F x y ≤ lagrangian g A F x y l := by
  unfold lagrangian
  have hh : (∑ i, l i * slack g x y i) ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hl i) (hy i)
  linarith only [hh]

omit [FiniteDimensional ℝ E] in
private theorem lagrangian_le_objective_at_multiplier (hA : A.IsSymmetricCoercive) {l : ι → ℝ}
    (hl : l ∈ multiplierSet g A F x y) (z : E) :
    lagrangian g A F x z l ≤ objective A F x y := by
  have hstat := congrArg (fun v => inner ℝ v (z - y)) hl.2.1
  simp only [inner_zero_left, sum_inner, inner_add_left, real_inner_smul_left,
    inner_gradient_left] at hstat
  have hnonneg : 0 ≤ inner ℝ (A (z - y)) (z - y) := by
    by_cases he : z - y = 0
    · simp [he]
    · exact (hA.isCoercive.inner_self_pos he).le
  have hdiff (i : ι) : slack g x z i = slack g x y i + fderiv ℝ (g i) x (z - y) := by
    unfold slack
    rw [show z - x = (y - x) + (z - y) by abel, map_add]
    ring
  let u := x - y
  let w := z - y
  have hsym : inner ℝ (A w) u = inner ℝ (A u) w :=
    (hA.isSymmetric w u).trans (real_inner_comm _ _)
  have hobj : objective A F x z = objective A F x y -
      inner ℝ (F x + A (y - x)) w - (1 / 2 : ℝ) * inner ℝ (A w) w := by
    unfold objective
    rw [show x - z = u - w by dsimp [u, w]; abel, show y - x = -u by simp [u]]
    change inner ℝ (F x) (u - w) - (1 / 2 : ℝ) * inner ℝ (A (u - w)) (u - w) =
      inner ℝ (F x) u - (1 / 2 : ℝ) * inner ℝ (A u) u -
        inner ℝ (F x + A (-u)) w - (1 / 2 : ℝ) * inner ℝ (A w) w
    simp only [map_sub, map_neg, inner_sub_left, inner_sub_right, inner_add_left, inner_neg_left]
    linarith only [hsym]
  have hzero : (∑ i, l i * slack g x y i) = 0 :=
    Finset.sum_eq_zero fun i _ => hl.2.2 i
  unfold lagrangian
  rw [hobj]
  simp only [hdiff, mul_add, Finset.sum_add_distrib, hzero, zero_add, w, inner_add_left]
  linarith only [hstat, hnonneg]

omit [CompleteSpace E] in
private theorem hasRightLineDerivAt_objective (hA : A.IsSymmetric)
    (hF : DifferentiableAt ℝ F x) :
    HasRightLineDerivAt (fun p => objective A F p y) (baseVariation A F x y d) x d := by
  let B := A.toContinuousLinearMap
  have hu : HasFDerivAt (fun z => z - y) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const y
  have hw : HasFDerivAt (fun z => A (z - y)) B x := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, B,
      LinearMap.coe_toContinuousLinearMap'] using B.hasFDerivAt.comp x hu
  have h₀ := (HasFDerivAt.inner (𝕜 := ℝ) hF.hasFDerivAt hu).sub
    ((HasFDerivAt.inner (𝕜 := ℝ) hw hu).const_mul (1 / 2 : ℝ))
  convert h₀.hasRightLineDerivAt d using 1
  · rfl
  · simp only [baseVariation, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      sub_apply, smul_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, B, LinearMap.coe_toContinuousLinearMap', map_sub,
      inner_add_left, inner_sub_left]
    have he := (hA d (x - y)).trans (real_inner_comm _ _)
    simp only [map_sub, inner_sub_left, inner_sub_right] at he ⊢
    have hf := real_inner_comm (x - y) (fderiv ℝ F x d)
    simp only [inner_sub_left, inner_sub_right] at hf
    rw [smul_eq_mul]
    linarith only [he, hf]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [Fintype ι] in
private theorem hasRightLineDerivAt_slack (i : ι) (hg : DifferentiableAt ℝ (g i) x)
    (hgg : DifferentiableAt ℝ (fderiv ℝ (g i)) x) :
    HasRightLineDerivAt (fun p => slack g p y i) (constraintVariation g x y i d) x d := by
  have hu : HasFDerivAt (fun z => y - z) (-(ContinuousLinearMap.id ℝ E)) x :=
    (hasFDerivAt_id x).const_sub y
  have h := hg.hasFDerivAt.add (hgg.hasFDerivAt.clm_apply hu)
  convert h.hasRightLineDerivAt d using 1
  · rfl
  · simp only [constraintVariation, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, neg_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, map_neg]
    abel

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem tendsto_apply {L : Filter κ} {u : κ → E →L[ℝ] ℝ} {w : κ → E}
    {u₀ : E →L[ℝ] ℝ} {w₀ : E} (hu : Tendsto u L (𝓝 u₀)) (hw : Tendsto w L (𝓝 w₀)) :
    Tendsto (fun k => u k (w k)) L (𝓝 (u₀ w₀)) := by
  have h : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) := by fun_prop
  exact h.continuousAt.tendsto.comp (hu.prodMk_nhds hw)

omit [CompleteSpace E] in
private theorem tendsto_lagrangian_variation (hA : A.IsSymmetric)
    (hF : DifferentiableAt ℝ F x) (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hgg : ∀ i, DifferentiableAt ℝ (fderiv ℝ (g i)) x)
    {L : Filter κ} {t : κ → ℝ} {Y : κ → E} {M : κ → ι → ℝ} {l : ι → ℝ}
    (ht : Tendsto t L (𝓝[>] (0 : ℝ))) (hY : Tendsto Y L (𝓝 y)) (hM : Tendsto M L (𝓝 l)) :
    Tendsto (fun k => (t k)⁻¹ *
      (lagrangian g A F (x + t k • d) (Y k) (M k) - lagrangian g A F x (Y k) (M k))) L
      (𝓝 (lagrangianVariation g A F x y l d)) := by
  let B := A.toContinuousLinearMap
  have hBd : DifferentiableAt ℝ (fun p => A p - F p) x := B.differentiableAt.sub hF
  have hB := ((hasRightLineDerivAt_iff_tendsto.mp
    (hBd.hasFDerivAt.hasRightLineDerivAt d)).comp ht).inner (𝕜 := ℝ) (hY.sub_const y)
  rw [sub_self, inner_zero_right] at hB
  have hO := (hasRightLineDerivAt_iff_tendsto.mp
    (hasRightLineDerivAt_objective (y := y) (d := d) hA hF)).comp ht
  have hobj : Tendsto (fun k => (t k)⁻¹ *
      (objective A F (x + t k • d) (Y k) - objective A F x (Y k))) L
      (𝓝 (baseVariation A F x y d)) := by
    have hsum := hO.add hB
    rw [add_zero] at hsum
    refine hsum.congr fun k => ?_
    simp only [Function.comp_apply, rightLineSlope, smul_eq_mul, real_inner_smul_left]
    simp only [objective_decomp hA, inner_sub_left, inner_sub_right]
    ring
  have hslack (i : ι) : Tendsto (fun k => (t k)⁻¹ *
      (slack g (x + t k • d) (Y k) i - slack g x (Y k) i)) L
      (𝓝 (constraintVariation g x y i d)) := by
    have h₁ := (hasRightLineDerivAt_iff_tendsto.mp
      (hasRightLineDerivAt_slack (y := y) (d := d) i (hg i) (hgg i))).comp ht
    have h₂ := (hasRightLineDerivAt_iff_tendsto.mp
      ((hgg i).hasFDerivAt.hasRightLineDerivAt d)).comp ht
    have h₃ := (tendsto_apply h₂ (hY.sub_const y))
    rw [sub_self, map_zero] at h₃
    have hadd := h₁.add h₃
    rw [add_zero] at hadd
    refine hadd.congr fun k => ?_
    simp only [Function.comp_apply, rightLineSlope, smul_eq_mul, sub_apply,
      smul_apply, slack, map_sub]
    ring
  have hsums := tendsto_finsetSum Finset.univ fun i _ =>
    ((tendsto_pi_nhds.mp hM) i).mul (hslack i)
  have hsub := hobj.sub hsums
  simp only [lagrangianVariation, sub_apply, sum_apply, smul_apply, smul_eq_mul]
  refine hsub.congr fun k => ?_
  simp only [lagrangian, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have hsum (z : E) :
      (∑ i, M k i * ((t k)⁻¹ * slack g z (Y k) i)) =
        (∑ i, (t k)⁻¹ * (M k i * slack g z (Y k) i)) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, hsum]
  ring


omit [FiniteDimensional ℝ E] in
private theorem multiplier_coord_le {s : E} (hs : ∀ i, slack g x s i ≤ g i s)
    (hneg : ∀ i, g i s < 0) {l : ι → ℝ} (hl : l ∈ multiplierSet g A F x y) (i : ι) :
    l i ≤ ‖F x + A (y - x)‖ * ‖s - y‖ / (-g i s) := by
  have he (j : ι) : slack g x s j - slack g x y j = fderiv ℝ (g j) x (s - y) := by
    calc
      _ = fderiv ℝ (g j) x (s - x) - fderiv ℝ (g j) x (y - x) := by
        unfold slack
        ring
      _ = _ := by rw [← map_sub, show (s - x) - (y - x) = s - y by abel]
  have hstat := congrArg (fun v => inner ℝ v (s - y)) hl.2.1
  simp only [inner_zero_left, sum_inner, inner_add_left, real_inner_smul_left,
    inner_gradient_left] at hstat
  simp only [← he, mul_sub, Finset.sum_sub_distrib] at hstat
  have ht : (∑ j, l j * slack g x y j) = 0 := Finset.sum_eq_zero fun j _ => hl.2.2 j
  rw [ht, sub_zero] at hstat
  have hnonneg (j : ι) : 0 ≤ l j * (-slack g x s j) :=
    mul_nonneg (hl.1 j) (neg_nonneg.mpr ((hs j).trans (hneg j).le))
  have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hnonneg j) (Finset.mem_univ i)
  simp only [mul_neg, Finset.sum_neg_distrib] at hi
  apply (le_div_iff₀ (neg_pos.mpr (hneg i))).mpr
  have hineq := mul_le_mul_of_nonneg_left (neg_le_neg (hs i)) (hl.1 i)
  have hiNorm := real_inner_le_norm (F x + A (y - x)) (s - y)
  rw [inner_add_left] at hiNorm
  linarith only [hineq, hi, hstat, hiNorm]

omit [FiniteDimensional ℝ E] in
private theorem isClosed_multiplierSet : IsClosed (multiplierSet g A F x y) := by
  have he : multiplierSet g A F x y =
      (⋂ i, {l : ι → ℝ | 0 ≤ l i}) ∩
        ({l : ι → ℝ | 0 = F x + A (y - x) + ∑ i, l i • gradient (g i) x} ∩
          ⋂ i, {l : ι → ℝ | l i * slack g x y i = 0}) := by
    ext l
    simp only [multiplierSet, mem_inter_iff, mem_iInter, mem_ofPred_eq, slack]
  rw [he]
  refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    ((isClosed_eq continuous_const ?_).inter
      (isClosed_iInter fun i => isClosed_eq ((continuous_apply i).mul continuous_const)
        continuous_const))
  exact continuous_const.add (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).smul continuous_const)

private theorem multiplier_mem_of_tendsto {L : Filter κ} [L.NeBot]
    {P Y : κ → E} {M : κ → ι → ℝ} {l : ι → ℝ}
    (hP : Tendsto P L (𝓝 x)) (hY : Tendsto Y L (𝓝 y)) (hM : Tendsto M L (𝓝 l))
    (hF : Tendsto (fun k => F (P k)) L (𝓝 (F x)))
    (hg : ∀ i, Tendsto (fun k => g i (P k)) L (𝓝 (g i x)))
    (hD : ∀ i, Tendsto (fun k => fderiv ℝ (g i) (P k)) L (𝓝 (fderiv ℝ (g i) x)))
    (hmem : ∀ᶠ k in L, M k ∈ multiplierSet g A F (P k) (Y k)) :
    l ∈ multiplierSet g A F x y := by
  have hl (i : ι) := (tendsto_pi_nhds.mp hM) i
  have hgrad (i : ι) : Tendsto (fun k => gradient (g i) (P k)) L (𝓝 (gradient (g i) x)) :=
    ((InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.tendsto.comp (hD i))
  have hsum := tendsto_finsetSum Finset.univ fun i _ => (hl i).smul (hgrad i)
  have hAy := A.continuous_of_finiteDimensional.continuousAt.tendsto.comp (hY.sub hP)
  have hstat := (hF.add hAy).add hsum
  refine ⟨fun i => ge_of_tendsto (hl i) (hmem.mono fun _ hk => hk.1 i), ?_, fun i => ?_⟩
  · exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hmem.mono fun _ hk => hk.2.1)) hstat
  · have hc := (hl i).mul ((hg i).add (tendsto_apply (hD i) (hY.sub hP)))
    exact tendsto_nhds_unique hc (tendsto_const_nhds.congr' (hmem.mono fun _ hk => (hk.2.2 i).symm))

/-- The directional derivative of the linearized gap is the smallest
Lagrangian variation over its optimal multipliers. Slater bounds the
multipliers of the nearby affine subproblems. -/
theorem hasMultiplierDerivative_of_slater {U : Set E} (hU : IsOpen U) (hx : x ∈ U)
    (hF : ContDiffOn ℝ 1 F U) (hg : ∀ i, ContDiffOn ℝ 2 (g i) U)
    (hcv : ∀ i, ConvexOn ℝ U (g i)) {s : E} (hs : s ∈ U) (hslater : ∀ i, g i s < 0)
    (hA : A.IsSymmetricCoercive) {hne : (linearizedFeasible g x).Nonempty}
    (hy : y = maximizer hne (isClosed_linearizedFeasible g x) (convex_linearizedFeasible g x)
      hA.isCoercive F x) : HasMultiplierDerivative g A F x y := by
  classical
  have hg₁ (i : ι) : ContDiffOn ℝ 1 (g i) U := (hg i).of_le (by norm_num)
  have hDcont (i : ι) := (hg₁ i).continuousOn_fderiv_of_isOpen hU le_rfl
  have hgd (i : ι) : DifferentiableAt ℝ (g i) x :=
    ((hg₁ i).differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  have hgg (i : ι) : DifferentiableAt ℝ (fderiv ℝ (g i)) x := by
    exact (((hg i).fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
      one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  have hFd : DifferentiableAt ℝ F x :=
    (hF.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  have hslack {p : E} (hp : p ∈ U) (i : ι) : slack g p s i ≤ g i s :=
    affine_le_of_convexOn (hcv i) hp hs
      (((hg₁ i).differentiableOn one_ne_zero p hp).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  obtain ⟨hn, hcont, _⟩ := continuous_maximizer_and_value_of_slater hA hU hg₁ hcv
    hF.continuousOn hs hslater
  let Y (p : E) : E := if hp : p ∈ U then
    maximizer (hn ⟨p, hp⟩) (isClosed_linearizedFeasible g p) (convex_linearizedFeasible g p)
      hA.isCoercive F p else y
  have hY (p : E) (hp : p ∈ U) : Y p =
      maximizer (hn ⟨p, hp⟩) (isClosed_linearizedFeasible g p) (convex_linearizedFeasible g p)
        hA.isCoercive F p := dite_eq_left hp
  have hYx : Y x = y := (hY x hx).trans hy.symm
  have hYc : ContinuousOn Y U :=
    continuousOn_iff_continuous_domRestrict.mpr (hcont.congr fun p => (hY p p.2).symm)
  have hfeas (p : E) (hp : p ∈ U) : Y p ∈ linearizedFeasible g p := by
    rw [hY p hp]
    exact (maximizer_spec (hn ⟨p, hp⟩) (isClosed_linearizedFeasible g p)
      (convex_linearizedFeasible g p) hA.isCoercive F p).1
  have hval (p : E) (hp : p ∈ U) : value g A F p = objective A F p (Y p) := by
    rw [hY p hp]
    exact value_eq_objective_maximizer (hn ⟨p, hp⟩) (isClosed_linearizedFeasible g p)
      (convex_linearizedFeasible g p) hA.isCoercive hA.isSymmetric F p
  have hyL : y ∈ linearizedFeasible g x := hYx ▸ hfeas x hx
  have hyval : value g A F x = objective A F x y := hYx ▸ hval x hx
  have hK : IsCompact (multiplierSet g A F x y) := by
    let box (i : ι) : Set ℝ := Icc 0 (‖F x + A (y - x)‖ * ‖s - y‖ / (-g i s))
    have hc : IsCompact (Set.pi univ box) := isCompact_univ_pi fun _ => isCompact_Icc
    refine hc.of_isClosed_subset isClosed_multiplierSet ?_
    intro l hl i _
    exact ⟨hl.1 i, multiplier_coord_le (hslack hx) hslater hl i⟩
  intro d
  obtain ⟨l, hl, hmin⟩ := hK.exists_isMinOn
    (multiplierSet_nonempty hne hA.isCoercive hy) (f := fun l => lagrangianVariation g A F x y l d)
    (by
      apply Continuous.continuousOn
      simp only [lagrangianVariation, sub_apply, sum_apply, smul_apply, smul_eq_mul]
      exact continuous_const.sub (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul continuous_const))
  refine ⟨l, hl, ?_, fun m hm => hmin hm⟩
  let P (t : ℝ) := x + t • d
  let v := lagrangianVariation g A F x y l d
  have hP₀ : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hcont : Continuous P := by unfold P; fun_prop
    simpa [P] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hPU : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t ∈ U := hP₀.eventually (hU.mem_nhds hx)
  have hP : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝[U] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hP₀, hPU⟩
  have hYt : Tendsto (Y ∘ P) (𝓝[>] (0 : ℝ)) (𝓝 y) :=
    hYx ▸ (hYc x hx).tendsto.comp hP
  rw [hasRightLineDerivAt_iff_tendsto, tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · by_contra! hbad
    have hbad₀ : ∃ᶠ t in 𝓝[>] (0 : ℝ),
        P t ∈ U ∧ 0 < t ∧ rightLineSlope (value g A F) x t d ≤ a := by
      exact hbad.and_eventually (hPU.and self_mem_nhdsWithin) |>.mono
        (fun t ht => ⟨ht.2.1, ht.2.2, ht.1⟩)
    obtain ⟨t, ht, htbad⟩ := exists_seq_forall_of_frequently hbad₀
    let X := P ∘ t
    let Z := Y ∘ X
    have hX : Tendsto X atTop (𝓝[U] x) := hP.comp ht
    have hZ : Tendsto Z atTop (𝓝 y) := hYt.comp ht
    have hFU : Tendsto (F ∘ X) atTop (𝓝 (F x)) := (hF.continuousOn x hx).tendsto.comp hX
    have hGU (i : ι) : Tendsto (g i ∘ X) atTop (𝓝 (g i x)) :=
      ((hg i).continuousOn x hx).tendsto.comp hX
    have hDU (i : ι) : Tendsto ((fderiv ℝ (g i)) ∘ X) atTop (𝓝 (fderiv ℝ (g i) x)) :=
      (hDcont i x hx).tendsto.comp hX
    choose M hM using fun k =>
      multiplierSet_nonempty (hn ⟨X k, (htbad k).1⟩) hA.isCoercive (hY (X k) (htbad k).1)
    have hB := hFU.add (A.continuous_of_finiteDimensional.continuousAt.tendsto.comp
      (hZ.sub (hP₀.comp ht)))
    obtain ⟨B, hBp, hBn⟩ := (Metric.isBounded_range_of_tendsto _ hB).exists_pos_norm_le
    obtain ⟨C, hCp, hCn⟩ :=
      (Metric.isBounded_range_of_tendsto _ (tendsto_const_nhds.sub hZ)).exists_pos_norm_le
    let box (i : ι) : Set ℝ := Icc 0 (B * C / (-g i s))
    have hc : IsCompact (Set.pi univ box) := isCompact_univ_pi fun _ => isCompact_Icc
    have hbox (k : ℕ) : M k ∈ Set.pi univ box := by
      intro i _
      refine ⟨(hM k).1 i, (multiplier_coord_le (hslack (htbad k).1) hslater (hM k) i).trans ?_⟩
      apply div_le_div_of_nonneg_right _ (neg_nonneg.mpr (hslater i).le)
      exact mul_le_mul (hBn _ (mem_range_self k)) (hCn _ (mem_range_self k))
        (norm_nonneg _) hBp.le
    obtain ⟨m, _, η, hη, hm⟩ := hc.isSeqCompact (x := M) hbox
    have hz := hZ.comp hη.tendsto_atTop
    have ht' := ht.comp hη.tendsto_atTop
    have hmK : m ∈ multiplierSet g A F x y := multiplier_mem_of_tendsto
      (hP₀.comp ht') hz hm (hFU.comp hη.tendsto_atTop) (fun i => (hGU i).comp hη.tendsto_atTop)
      (fun i => (hDU i).comp hη.tendsto_atTop) (Eventually.of_forall fun k => hM (η k))
    have hvariation := tendsto_lagrangian_variation (d := d) hA.isSymmetric hFd hgd hgg
      ht' (tendsto_const_nhds (x := y)) hm
    have hle : lagrangianVariation g A F x y m d ≤ a := by
      refine le_of_tendsto' hvariation fun k => ?_
      have hka := htbad (η k)
      have hm' := hM (η k)
      have hnew := lagrangian_le_objective_at_multiplier hA hm' y
      rw [← hval (X (η k)) hka.1] at hnew
      have hold := objective_le_lagrangian (A := A) (F := F) hm'.1 hyL
      rw [← hyval] at hold
      exact (mul_le_mul_of_nonneg_left (sub_le_sub hnew hold) (inv_nonneg.mpr hka.2.1.le)).trans
        hka.2.2
    exact (not_le_of_gt ha) ((hmin hmK).trans hle)
  · have hvariation := tendsto_lagrangian_variation (d := d) hA.isSymmetric hFd hgd hgg
      (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝[>] 0) from le_rfl) hYt (tendsto_const_nhds (x := l))
    filter_upwards [hPU, self_mem_nhdsWithin, hvariation.eventually_lt_const hb] with t ht ht0 hlt
    have hnew := objective_le_lagrangian (A := A) (F := F) hl.1 (hfeas (P t) ht)
    rw [← hval (P t) ht] at hnew
    have hold := lagrangian_le_objective_at_multiplier hA hl (Y (P t))
    rw [← hyval] at hold
    exact (mul_le_mul_of_nonneg_left (sub_le_sub hnew hold) (inv_nonneg.mpr ht0.le)).trans_lt hlt

end LinearizedGap
