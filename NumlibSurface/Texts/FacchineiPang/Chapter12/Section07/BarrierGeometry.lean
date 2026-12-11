/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Function
import Numlib.Analysis.Convex.Function.Gateaux
import Numlib.Analysis.Variational.Inequality.Recession
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.BarrierBoundedness

/-!
# Domain geometry for the interior/exterior barrier method

The effective domain is an open convex set. On that domain the
real-valued representative of the penalty is convex and continuously
differentiable.
-/

open Set ConvexAnalysis InnerProductSpace
open scoped Topology

namespace FacchineiPang.Chapter12

set_option linter.unusedFintypeInType false

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [Fintype ι] {g : ι → E → ℝ} {r : ℝ → EReal} {η : EReal} {F : E → E}

/-- The hypotheses shared by the barrier existence and convergence
theorems in §12.7.4 of [facchinei2003finite]. -/
structure HasEquationReductionBarrierSetting (g : ι → E → ℝ) (r : ℝ → EReal)
    (η : EReal) (F : E → E) : Prop where
  barrier : IsEquationReductionBarrier r η
  constraints_convex : ∀ i, ConvexOn ℝ univ (g i)
  constraints_smooth : ∀ i, ContDiff ℝ 1 (g i)
  continuousOn : ContinuousOn F (equationReductionRegion g)
  monotoneOn : IsMonotoneOperatorOn F (equationReductionRegion g)
  solution_nonempty :
    {x | IsVariationalInequalitySolution F 0 0 (equationReductionRegion g) x}.Nonempty
  solution_compact : IsCompact {x | IsVariationalInequalitySolution F 0 0
    (equationReductionRegion g) x}
  slater : η = 0 → ∃ x, ∀ i, g i x < 0
  ambient : 0 < η → Continuous F ∧ IsMonotoneOperatorOn F univ

private theorem barrierReal_mono (h : IsEquationReductionBarrier r η) :
    MonotoneOn (fun t => (r t).toReal) (convexDom r) :=
  fun _ _hx _ hy hxy => EReal.toReal_le_toReal (h.monotone hxy)
    (h.closedProper.proper.ne_bot _) (mem_convexDom.mp hy).ne

private theorem barrierReal_convex (h : IsEquationReductionBarrier r η) :
    ConvexOn ℝ (convexDom r) (fun t => (r t).toReal) := by
  have hc := h.closedProper.convex
  refine ⟨hc.convex_convexDom, fun x hx y hy a b ha hb hab => ?_⟩
  have he (t : ℝ) (ht : t ∈ convexDom r) : ((r t).toReal : EReal) = r t :=
    EReal.coe_toReal (mem_convexDom.mp ht).ne (h.closedProper.proper.ne_bot _)
  have hh := hc.epi_combo (he x hx).ge (he y hy).ge ha hb hab
  exact (EReal.toReal_le_toReal hh (h.closedProper.proper.ne_bot _)
    (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)

omit [CompleteSpace E] in
/-- The effective domain of the scaled barrier is open and convex. -/
theorem IsEquationReductionBarrier.domain_isOpen_convex (h : IsEquationReductionBarrier r η)
    (hcv : ∀ i, ConvexOn ℝ univ (g i)) (hcont : ∀ i, Continuous (g i))
    {ε : ℝ} (hε : 0 < ε) :
    IsOpen (equationReductionBarrierDomain r g ε) ∧
      Convex ℝ (equationReductionBarrierDomain r g ε) := by
  by_cases ht : η = ⊤
  · have he : equationReductionBarrierDomain r g ε = univ := by
      ext x
      simp [equationReductionBarrierDomain, h.dom, ht]
    rw [he]
    exact ⟨isOpen_univ, convex_univ⟩
  · have hb : η ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) h.cutoff_nonneg
    have hdom' (t : ℝ) : t ∈ convexDom r ↔ t < η.toReal := by
      rw [h.dom]
      change (t : EReal) < η ↔ _
      nth_rw 1 [← EReal.coe_toReal ht hb]
      exact EReal.coe_lt_coe_iff
    have he : equationReductionBarrierDomain r g ε = ⋂ i, {x ∈ (univ : Set E) |
        g i x < ε * η.toReal} := by
      ext x
      simp only [equationReductionBarrierDomain, mem_ofPred_eq, hdom', mem_iInter,
        mem_univ, true_and, div_lt_iff₀ hε]
      simp only [mul_comm]
    rw [he]
    refine ⟨isOpen_iInter_of_finite fun i => ?_, convex_iInter fun i => (hcv i).convex_lt _⟩
    simpa only [mem_univ, true_and] using isOpen_lt (hcont i) continuous_const

omit [CompleteSpace E] in
/-- The real barrier penalty is convex and continuously differentiable
where all scaled constraint values belong to the effective domain. -/
theorem IsEquationReductionBarrier.convexOn_contDiffOn_penalty
    (h : IsEquationReductionBarrier r η) (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hg : ∀ i, ContDiff ℝ 1 (g i)) {ε : ℝ} (hε : 0 < ε) :
    let D := equationReductionBarrierDomain r g ε
    let P := equationReductionBarrierPenalty r g ε
    ConvexOn ℝ D P ∧ ContDiffOn ℝ 1 P D := by
  let D := equationReductionBarrierDomain r g ε
  let f (i : ι) (x : E) := g i x / ε
  have hD := (h.domain_isOpen_convex hcv (fun i => (hg i).continuous) hε).2
  have hmaps (i : ι) : MapsTo (f i) D (convexDom r) := fun x hx => hx i
  have hc (i : ι) : ConvexOn ℝ D (f i) :=
    (((hcv i).smul (inv_nonneg.mpr hε.le)).subset (subset_univ _) hD).congr
      (fun x _ => by simp only [f, smul_eq_mul, div_eq_inv_mul])
  have hd (i : ι) : ContDiff ℝ 1 (f i) := (hg i).div_const ε
  refine ⟨?_, ?_⟩
  · apply ConvexOn.sum hD
    intro i _
    have hrc := barrierReal_convex h
    refine ⟨hD, fun x hx y hy a b ha hb hab => ?_⟩
    have hz := hD hx hy ha hb hab
    have hy' := hrc.1 (hmaps i hx) (hmaps i hy) ha hb hab
    exact ((barrierReal_mono h) (hmaps i hz) hy' ((hc i).2 hx hy ha hb hab)).trans
      (hrc.2 (hmaps i hx) (hmaps i hy) ha hb hab)
  · exact ContDiffOn.sum fun i _ => h.contDiffOn.comp (hd i).contDiffOn (hmaps i)

/-- A variational inequality for the residual shifted by a fixed error
vector implies the barrier Minty inequality. -/
theorem barrier_minty_of_variationalInequality (h : IsEquationReductionBarrier r η)
    (hcv : ∀ i, ConvexOn ℝ univ (g i)) (hg : ∀ i, ContDiff ℝ 1 (g i))
    {ε : ℝ} (hε : 0 < ε) {C : Set E} (hsub : C ⊆ equationReductionBarrierDomain r g ε)
    (hmono : IsMonotoneOperatorOn F C) {x e : E}
    (hx : IsVariationalInequalitySolution
      (fun y => equationReductionBarrierError r g F ε y - e) 0 0 C x) {y : E} (hy : y ∈ C) :
    inner ℝ (F y - e) (x - y) + ε * equationReductionBarrierPenalty r g ε x ≤
      ε * equationReductionBarrierPenalty r g ε y := by
  have ⟨hxC, hVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  let P := equationReductionBarrierPenalty r g ε
  let D := equationReductionBarrierDomain r g ε
  have ⟨hopen, _⟩ := h.domain_isOpen_convex hcv (fun i => (hg i).continuous) hε
  have ⟨hpc, hpd⟩ := h.convexOn_contDiffOn_penalty hcv hg hε
  have hdiff : DifferentiableAt ℝ P x :=
    (hpd.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds (hsub hxC))
  have hgrad := hpc.add_lineDeriv_le (hsub hxC) (hsub hy)
    (fun d => hdiff.hasFDerivAt.hasLineDerivAt d)
  rw [← inner_gradient_left] at hgrad
  have hpair := hVI y hy
  change 0 ≤ inner ℝ (F x + ε • gradient P x - e) (y - x) at hpair
  rw [inner_sub_left, inner_add_left, real_inner_smul_left] at hpair
  have hm := (isMonotoneOperatorOn_iff.mp hmono) hy hxC
  rw [inner_sub_left] at hm
  rw [← neg_sub y x, inner_neg_right, inner_sub_left]
  nlinarith only [hpair, hm, mul_le_mul_of_nonneg_left hgrad hε.le]


/-- The fixed test set used in the barrier Minty argument. At cutoff
zero, it consists of points with every constraint strict. -/
def barrierTestSet (g : ι → E → ℝ) (η : EReal) : Set E :=
  {x ∈ equationReductionRegion g | η = 0 → ∀ i, g i x < 0}

omit [CompleteSpace E] [Fintype ι] in
/-- The original feasible region is the closure of the barrier test set. -/
theorem HasEquationReductionBarrierSetting.closure_barrierTestSet
    (h : HasEquationReductionBarrierSetting g r η F) :
    closure (barrierTestSet g η) = equationReductionRegion g := by
  let K := equationReductionRegion g
  let S := barrierTestSet g η
  have hS : S ⊆ K := fun _ hx => hx.1
  have hK : IsClosed K := by
    have he : K = ⋂ i, {x | g i x ≤ 0} := by ext x; simp [K, equationReductionRegion]
    rw [he]
    exact isClosed_iInter fun i => isClosed_le (h.constraints_smooth i).continuous continuous_const
  apply subset_antisymm (closure_minimal hS hK)
  by_cases he : η = 0
  · obtain ⟨a, ha⟩ := h.slater he
    intro x hx
    have hseg : openSegment ℝ a x ⊆ S := by
      rintro z ⟨u, v, hu, hv, huv, rfl⟩
      have hstrict (i : ι) : g i (u • a + v • x) < 0 := by
        have hcv := (h.constraints_convex i).2 (mem_univ a) (mem_univ x) hu.le hv.le huv
        simp only [smul_eq_mul] at hcv
        have h₁ := mul_neg_of_pos_of_neg hu (ha i)
        have h₂ := mul_nonpos_of_nonneg_of_nonpos hv.le (hx i)
        linarith only [hcv, h₁, h₂]
      exact ⟨fun i => (hstrict i).le, fun _ => hstrict⟩
    exact (closure_mono hseg) (segment_subset_closure_openSegment (right_mem_segment ℝ a x))
  · intro x hx
    exact subset_closure (show x ∈ S from ⟨hx, fun hzero => (he hzero).elim⟩)

omit [CompleteSpace E] [Fintype ι] in
/-- The barrier test set is nonempty by Slater at cutoff zero and
solvability at a positive cutoff. -/
theorem HasEquationReductionBarrierSetting.barrierTestSet_nonempty
    (h : HasEquationReductionBarrierSetting g r η F) : (barrierTestSet g η).Nonempty := by
  by_cases he : η = 0
  · obtain ⟨x, hx⟩ := h.slater he
    exact ⟨x, fun i => (hx i).le, fun _ => hx⟩
  · obtain ⟨x, hx⟩ := h.solution_nonempty
    change IsVariationalInequalitySolution F 0 0 (equationReductionRegion g) x at hx
    exact ⟨x, (isVariationalInequalitySolution_zero_zero_iff.mp hx).1, fun hzero => (he hzero).elim⟩

omit [CompleteSpace E] [Fintype ι] in
/-- At any positive parameter, all test points belong to the
effective domain of the barrier penalty. -/
theorem HasEquationReductionBarrierSetting.barrierTestSet_subset_domain
    (h : HasEquationReductionBarrierSetting g r η F) {ε : ℝ} (hε : 0 < ε) :
    barrierTestSet g η ⊆ equationReductionBarrierDomain r g ε := by
  intro y hy i
  rw [h.barrier.dom]
  change ((g i y / ε : ℝ) : EReal) < η
  by_cases he : η = 0
  · rw [he, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    exact div_neg_of_neg_of_pos (hy.2 he i) hε
  · apply lt_of_le_of_lt _ (lt_of_le_of_ne h.barrier.cutoff_nonneg (Ne.symm he))
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact div_nonpos_of_nonpos_of_nonneg (hy.1 i) hε.le

omit [CompleteSpace E] [Fintype ι] in
/-- The common field assumptions give continuity and monotonicity
on every positive-parameter barrier domain. -/
theorem HasEquationReductionBarrierSetting.field_on_domain
    (h : HasEquationReductionBarrierSetting g r η F) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn F (equationReductionBarrierDomain r g ε) ∧
      IsMonotoneOperatorOn F (equationReductionBarrierDomain r g ε) := by
  by_cases he : η = 0
  · have hsub : equationReductionBarrierDomain r g ε ⊆ equationReductionRegion g := by
      intro x hx i
      have hi := hx i
      rw [h.barrier.dom, he] at hi
      change ((g i x / ε : ℝ) : EReal) < 0 at hi
      rw [← EReal.coe_zero, EReal.coe_lt_coe_iff, div_lt_iff₀ hε, zero_mul] at hi
      exact hi.le
    exact ⟨h.continuousOn.mono hsub, isMonotoneOperatorOn_iff.mpr fun {_} hx {_} hy =>
      isMonotoneOperatorOn_iff.mp h.monotoneOn (hsub hx) (hsub hy)⟩
  · obtain ⟨hct, hm⟩ := h.ambient (lt_of_le_of_ne h.barrier.cutoff_nonneg (Ne.symm he))
    exact ⟨hct.continuousOn, isMonotoneOperatorOn_iff.mpr fun {_} _ {_} _ =>
      isMonotoneOperatorOn_iff.mp hm (mem_univ _) (mem_univ _)⟩

variable [FiniteDimensional ℝ E]

/-- Compact solvability rules out any nonzero feasible recession
direction with nonpositive pairings at all fixed test points. -/
theorem HasEquationReductionBarrierSetting.recession_eq_zero
    (h : HasEquationReductionBarrierSetting g r η F) {d : E}
    (hd : d ∈ recessionCone (equationReductionRegion g))
    (hpair : ∀ y ∈ barrierTestSet g η, inner ℝ (F y) d ≤ 0) : d = 0 := by
  let K := equationReductionRegion g
  obtain ⟨hcl, hcv⟩ := equationReductionRegion_closed_convex h.constraints_convex
    (fun i => (h.constraints_smooth i).continuous)
  have hsK : barrierTestSet g η ⊆ K := fun _ hy => hy.1
  have hkn : K.Nonempty := h.barrierTestSet_nonempty.mono hsK
  apply (compact_nonempty_setOf_isVariationalInequalitySolution_iff_recession hkn hcl hcv
    h.continuousOn h.monotoneOn.isPseudoMonotoneOn).mp
      ⟨h.solution_nonempty, h.solution_compact⟩ d hd
  let C := K ∩ (fun y => inner ℝ (F y) d) ⁻¹' Iic (0 : ℝ)
  have hc : IsClosed C :=
    (h.continuousOn.inner continuousOn_const).preimage_isClosed_of_isClosed hcl isClosed_Iic
  have htest : barrierTestSet g η ⊆ C := fun y hy => ⟨hy.1, hpair y hy⟩
  have hcK := closure_minimal htest hc
  rw [h.closure_barrierTestSet] at hcK
  exact fun y hy => (hcK hy).2

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- At a test point, decreasing the positive barrier parameter can only
decrease the corresponding unscaled real penalty. -/
theorem HasEquationReductionBarrierSetting.penalty_le_of_parameter_le
    (h : HasEquationReductionBarrierSetting g r η F) {ε M : ℝ} (hε : 0 < ε) (hM : ε ≤ M)
    {y : E} (hy : y ∈ barrierTestSet g η) :
    equationReductionBarrierPenalty r g ε y ≤ equationReductionBarrierPenalty r g M y := by
  have hM₀ := hε.trans_le hM
  apply Finset.sum_le_sum
  intro i _
  exact barrierReal_mono h.barrier (h.barrierTestSet_subset_domain hε hy i)
    (h.barrierTestSet_subset_domain hM₀ hy i)
    ((div_le_div_iff₀ hε hM₀).mpr (mul_le_mul_of_nonpos_left hM (hy.1 i)))

end FacchineiPang.Chapter12
