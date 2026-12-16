/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FiniteSelection
import Numlib.Analysis.InnerProductSpace.Projection.ParametricSupport
import Numlib.Analysis.InnerProductSpace.Projection.ParametricChartDerivative
import Numlib.Topology.Maps.BoundedFiberLocalization

/-!
# The parametric projector is a finite smooth selection

Independent support blocks at nearby points persist at the reference point.
Compactness confines each supported multiplier to a neighborhood of the
unique base multiplier on its block, where a smooth implicit branch applies.
-/

open ContinuousLinearMap Filter Metric Set
open scoped ContDiff Topology

namespace Constrained

variable {ι κ : Type*} [Finite ι] [Fintype κ]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "E" => EuclideanSpace ℝ κ

local notation "Y" => parametricInequalityProjector

private def supportFiber (g : ι → E × P → ℝ) (J : Finset ι) (w : E × P) :
    Set (EuclideanSpace ℝ J) :=
  {l | (∀ j : J, g j (Y g w, w.2) = 0) ∧ (∀ j, 0 ≤ l j) ∧
    parametricSupportedProjectionResidual g J (w, (Y g w, l)) = 0}

/-- A base support block has independent primal gradients and admits a
nonnegative multiplier for the parametric projector. -/
def parametricSupportedProjectionBlocks (g : ι → E × P → ℝ) (q : E × P) :
    Set (Finset ι) :=
  {J | LinearIndependent ℝ (fun j : J => partialGradient (g j) (Y g q, q.2)) ∧
    (supportFiber g J q).Nonempty}

omit [Finite ι] [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem supportFiber_iff (g : ι → E × P → ℝ) (J : Finset ι) (w : E × P)
    (l : EuclideanSpace ℝ J) :
    l ∈ supportFiber g J w ↔
      (∀ j : J, g j (Y g w, w.2) = 0) ∧ (∀ j, 0 ≤ l j) ∧
      (∑ j : J, l j • partialGradient (g j) (Y g w, w.2)) = w.1 - Y g w := by
  constructor
  · rintro ⟨hl, hn, he⟩
    have h₁ := congrArg Prod.fst he
    change Y g w - w.1 + ∑ j : J, l j • partialGradient (g j) (Y g w, w.2) = 0 at h₁
    exact ⟨hl, hn, (eq_neg_of_add_eq_zero_right h₁).trans (neg_sub _ _)⟩
  · rintro ⟨ha, hn, hs⟩
    refine ⟨ha, hn, Prod.ext ?_ ?_⟩
    · change Y g w - w.1 + ∑ j : J, l j • partialGradient (g j) (Y g w, w.2) = 0
      rw [hs]
      abel
    · apply PiLp.ext
      intro j
      change -g j (Y g w, w.2) = 0
      rw [ha j, neg_zero]

private theorem eventually_supportFiber_subset_closedBall_of_injective
    {X L V : Type*} [TopologicalSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ L]
    (S : X → Set L) (q : X) (u : X → V) (T : X → L →L[ℝ] V)
    (hu : ContinuousAt u q) (hT : ContinuousAt T q) (hi : Function.Injective (T q))
    (hsub : ∀ w l, l ∈ S w → T w l = u w) :
    ∃ r : ℝ, ∀ᶠ w in 𝓝 q, S w ⊆ closedBall 0 r := by
  obtain ⟨C, hC, hAnti⟩ := (T q).toLinearMap.injective_iff_antilipschitz.mp hi
  have he : ∀ᶠ w in 𝓝 q, ‖T w - T q‖ < (2 * (C : ℝ))⁻¹ := by
    refine ((hT.sub continuousAt_const).norm.tendsto).eventually_lt_const ?_
    change ‖T q - T q‖ < _
    rw [sub_self, norm_zero]
    positivity
  have hUn : ∀ᶠ w in 𝓝 q, ‖u w‖ < ‖u q‖ + 1 :=
    hu.norm.tendsto.eventually_lt_const (by linarith)
  refine ⟨2 * (C : ℝ) * (‖u q‖ + 1), ?_⟩
  filter_upwards [he, hUn] with w hw huw l hl
  have h0 : ‖l‖ ≤ (C : ℝ) * ‖T q l‖ := (T q).bound_of_antilipschitz hAnti l
  have h1 := (T w - T q).le_opNorm l
  rw [sub_apply, hsub w l hl] at h1
  have h2 : ‖T q l‖ ≤ ‖u w‖ + ‖u w - T q l‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (u w) (u w - T q l)
  have hCd : 0 < (C : ℝ) := hC
  have hCN : (C : ℝ) * ‖T w - T q‖ ≤ 1 / 2 := by
    have hEq : (C : ℝ) * (2 * (C : ℝ))⁻¹ = 1 / 2 := by field_simp
    rw [← hEq]
    exact mul_le_mul_of_nonneg_left hw.le hCd.le
  have hL := mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl h1)) hCd.le
  have hN := mul_le_mul_of_nonneg_right hCN (norm_nonneg l)
  have hU := mul_le_mul_of_nonneg_left huw.le hCd.le
  apply mem_closedBall_zero_iff.mpr
  nlinarith only [h0, hL, hN, hU]

private theorem apply_eq_of_tendsto_of_eventuallyEq
    {X L V : Type*} [TopologicalSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {q : X}
    {u : X → V} {T : X → L →L[ℝ] V} (hu : ContinuousAt u q) (hT : ContinuousAt T q)
    {a : ℕ → X} {b : ℕ → L} {l : L}
    (ha : Tendsto a atTop (𝓝 q)) (hb : Tendsto b atTop (𝓝 l))
    (he : ∀ᶠ n in atTop, T (a n) (b n) = u (a n)) : T q l = u q := by
  have hp : ContinuousAt (fun w : X × L => w.1) (q, l) := continuous_fst.continuousAt
  have hmap : ContinuousAt (fun w : X × L => T w.1) (q, l) := hT.tendsto.comp hp.tendsto
  have heval : ContinuousAt (fun w : X × L => T w.1 w.2) (q, l) :=
    hmap.clm_apply continuous_snd.continuousAt
  have ht : Tendsto (fun n => T (a n) (b n)) atTop (𝓝 (T q l)) :=
    heval.tendsto.comp (ha.prodMk_nhds hb)
  exact tendsto_nhds_unique_of_eventuallyEq ht (hu.tendsto.comp ha) he

set_option maxHeartbeats 2000000 in
-- The block-dependent multiplier space lengthens elaboration of the graph limits.
private theorem exists_piece_for_block [CompleteSpace P] (g : ι → E × P → ℝ)
    (q : E × P) (hc : ContinuousAt (Y g) q)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (Y g q, q.2))
    (hcv : ∀ j, ConvexOn ℝ univ (fun y => g j (y, q.2))) (J : Finset ι) :
    ∃ ψ : E × P → E × EuclideanSpace ℝ J, ContDiffAt ℝ 1 ψ q ∧
      (J ∈ parametricSupportedProjectionBlocks g q →
        (ψ q).1 = Y g q ∧ (ψ q).2 ∈ supportFiber g J q ∧
        ∀ᶠ w in 𝓝 q, parametricSupportedProjectionResidual g J (w, ψ w) = 0) ∧
      ∀ᶠ w in 𝓝 q,
        LinearIndependent ℝ (fun j : J => partialGradient (g j) (Y g q, q.2)) →
        (supportFiber g J w).Nonempty →
        J ∈ parametricSupportedProjectionBlocks g q ∧ (ψ w).1 = Y g w := by
  classical
  by_cases hi : LinearIndependent ℝ (fun j : J => partialGradient (g j) (Y g q, q.2))
  · let T (w : E × P) :=
      supportedGradientMap (fun j y => g j (y, w.2)) J (Y g w)
    let L := EuclideanSpace ℝ J
    let u (w : E × P) := w.1 - Y g w
    have hsub (w : E × P) (l : L) (hl : l ∈ supportFiber g J w) : T w l = u w := by
      change supportedGradientMap (fun j y => g j (y, w.2)) J (Y g w) l = u w
      rw [supportedGradientMap_apply]
      exact ((supportFiber_iff g J w l).mp hl).2.2
    have hTi : Function.Injective (T q) := (supportedGradientMap_injective_iff _ _ _).mpr hi
    have hTc : ContinuousAt T q := by
      have hV : ContinuousAt (fun w : E × P => (Y g w, w.2)) q :=
        hc.prodMk continuous_snd.continuousAt
      let D (j : J) (w : E × P) :=
        (smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ J) E (PiLp.proj 2 (fun _ : J => ℝ) j))
          (partialGradient (g j) (Y g w, w.2))
      have hd (j : J) : ContinuousAt (D j) q := by
        let A := smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ J) E (PiLp.proj 2 (fun _ : J => ℝ) j)
        have hGrad : ContinuousAt (fun w : E × P => partialGradient (g j) (Y g w, w.2)) q :=
          (contDiffAt_partialGradient_one (hg j)).continuousAt.tendsto.comp hV.tendsto
        exact A.continuous.continuousAt.tendsto.comp hGrad.tendsto
      change ContinuousAt (fun w => ∑ j : J, D j w) q
      generalize (Finset.univ : Finset J) = A
      induction A using Finset.induction_on with
      | empty =>
          simp only [Finset.sum_empty]
          exact continuousAt_const
      | insert j A hj ih =>
          simp only [Finset.sum_insert hj]
          exact (hd j).add ih
    obtain ⟨r, hbd⟩ := eventually_supportFiber_subset_closedBall_of_injective
      (supportFiber g J) q u T (continuous_fst.continuousAt.sub hc) hTc hTi hsub
    have hcl {a : ℕ → E × P} {b : ℕ → L} {l : L}
        (ha : Tendsto a atTop (𝓝 q)) (hb : Tendsto b atTop (𝓝 l))
        (h : ∀ᶠ n in atTop, b n ∈ supportFiber g J (a n)) :
        l ∈ supportFiber g J q := by
      apply (supportFiber_iff g J q l).mpr
      refine ⟨fun j => ?_, fun j => ?_, ?_⟩
      · have hV := (hc.tendsto.comp ha).prodMk_nhds (continuous_snd.continuousAt.tendsto.comp ha)
        exact (show IsClosed ({0} : Set ℝ) from isClosed_singleton).mem_of_tendsto
          ((hg j).continuousAt.tendsto.comp hV) (h.mono fun _ hn => hn.1 j)
      · exact isClosed_Ici.mem_of_tendsto
          (((PiLp.continuous_apply 2 (fun _ : J => ℝ) j).tendsto _).comp hb)
          (h.mono fun _ hn => hn.2.1 j)
      · have hu : ContinuousAt u q := continuous_fst.continuousAt.sub hc
        have he : T q l = u q :=
          apply_eq_of_tendsto_of_eventuallyEq hu hTc ha hb
            (h.mono fun n hn => hsub (a n) (b n) hn)
        have hT_eq : T q l = ∑ j : J, l j • partialGradient (g j) (Y g q, q.2) :=
          supportedGradientMap_apply (fun j y => g j (y, q.2)) J (Y g q) l
        exact hT_eq.symm.trans he
    by_cases hQ : (supportFiber g J q).Nonempty
    · obtain ⟨l₀, hl₀⟩ := hQ
      have hW₀ := parametricSupportedProjectionResidual_partial_isInvertible
        g J q (Y g q, l₀) hg hcv hl₀.2.1 hi
      obtain ⟨ψ, hψ₀, hψ, hroot, huniq⟩ :=
        exists_contDiffAt_parametricSupportedProjectionBranch g J q (Y g q, l₀) hg hl₀.2.2 hW₀
      let W : Set ((E × P) × L) :=
        {p | p.2 ∈ supportFiber g J p.1 → (ψ p.1).1 = Y g p.1}
      have hW (l : L) (hl : l ∈ supportFiber g J q) : W ∈ 𝓝 (q, l) := by
        have he : l = l₀ := hTi ((hsub q l hl).trans (hsub q l₀ hl₀).symm)
        subst l
        have hp : Tendsto (fun p : (E × P) × L => (p.1, (Y g p.1, p.2)))
            (𝓝 (q, l₀)) (𝓝 (q, (Y g q, l₀))) := by
          exact continuous_fst.continuousAt.tendsto.prodMk_nhds
            ((hc.tendsto.comp continuous_fst.continuousAt.tendsto).prodMk_nhds
              continuous_snd.continuousAt.tendsto)
        exact (hp.eventually huniq).mono fun _ hu hs => congrArg Prod.fst (hu.mp hs.2.2)
      have hev := eventually_graph_subset_of_compact_fibers (supportFiber g J)
        (isCompact_closedBall 0 r) hbd hcl hW
      refine ⟨ψ, hψ, fun _ => ⟨congrArg Prod.fst hψ₀, ?_, hroot⟩,
        hev.mono fun w hw _ ⟨l, hl⟩ => ⟨⟨hi, l₀, hl₀⟩, hw l hl hl⟩⟩
      rw [hψ₀]
      exact hl₀
    · have hev := eventually_graph_subset_of_compact_fibers (supportFiber g J)
        (isCompact_closedBall 0 r) hbd hcl (W := ∅) fun l hl => (hQ ⟨l, hl⟩).elim
      exact ⟨fun _ => (Y g q, 0), contDiffAt_const, fun h => (hQ h.2).elim,
        hev.mono fun _ hw _ ⟨l, hl⟩ => (hw l hl).elim⟩
  · exact ⟨fun _ => (Y g q, 0), contDiffAt_const, fun h => (hi h.1).elim,
      Eventually.of_forall fun _ h _ => (hi h).elim⟩

set_option maxHeartbeats 2000000 in
-- The finite support family has block-dependent multiplier spaces and derivatives.
/-- The jointly parametric projector is a selection of actual supported
base charts. With the parameter held fixed, the derivative of each
selected chart is the corresponding primal Schur projection operator.
Every nearby supported block with independent reference gradients selects
its own chart. -/
theorem exists_supportedParametricProjectionSelection_with_derivative_for_blocks
    [FiniteDimensional ℝ P]
    (g : ι → E × P → ℝ) (hcs : ∀ p j, Continuous (fun y => g j (y, p)))
    (hcv : ∀ p j, ConvexOn ℝ univ (fun y => g j (y, p))) (q : E × P)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (Y g q, q.2))
    (hM : IsMFCQPoint (fun (i : Fin 0) _ => i.elim0) (fun j y => g j (y, q.2)) (Y g q))
    (hC : IsJointInequalityCRCQPoint g (Y g q, q.2)) :
    let I := parametricSupportedProjectionBlocks g q
    let g₀ (i : ι) (y : E) := g i (y, q.2)
    let y₀ := Y g q
    ∃ (l₀ : ∀ j : I, EuclideanSpace ℝ j.1) (f : I → E × P → E),
      (∃ hl₀ : ∀ j : I, IsSupportedProjectionMultiplier g₀ j.1 q.1 (l₀ j),
        ∀ j : I, ContDiffAt ℝ 1 (f j) q ∧ f j q = y₀ ∧
          HasFDerivAt (fun z => f j (z, q.2))
            (schurProjectionOperator (projectionNewtonMetric g₀ j.1 y₀ (l₀ j))
              ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt (hcv q.2)
                j.1 y₀ (fun i => (hg i).comp y₀ (contDiffAt_id.prodMk contDiffAt_const))
                (l₀ j) (hl₀ j).2.1⟩
              (supportedGradientMap g₀ j.1 y₀).toLinearMap
              ((supportedGradientMap_injective_iff g₀ j.1 y₀).mpr j.2.1)) q.1) ∧
      ∀ᶠ w in 𝓝 q,
        (∃ j : I, j.1 ∈ parametricSupportedProjectionBlocks g w ∧ Y g w = f j w) ∧
        ∀ J ∈ parametricSupportedProjectionBlocks g w,
          LinearIndependent ℝ (fun j : J => partialGradient (g j) (y₀, q.2)) →
          ∃ j : I, j.1 = J ∧ Y g w = f j w := by
  classical
  let _ := FiniteDimensional.completeSpace ℝ P
  let I := parametricSupportedProjectionBlocks g q
  let g₀ (i : ι) (y : E) := g i (y, q.2)
  let y₀ := Y g q
  have hg₁ (i : ι) := (hg i).of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  have hc := continuousAt_parametricInequalityProjector g hcs hcv q hg₁ hM
  have hs := eventually_parametricProjector_independent_supportedMultiplier_both
    g hcs hcv q hg₁ hM hC
  choose ψ hdiff hbase hpiece using exists_piece_for_block g q hc hg (hcv q.2)
  let l₀ (j : I) := (ψ j.1 q).2
  let f (j : I) (w : E × P) := (ψ j.1 w).1
  have hl₀ (j : I) : IsSupportedProjectionMultiplier g₀ j.1 q.1 (l₀ j) := by
    have h := (supportFiber_iff g j.1 q (l₀ j)).mp (hbase j.1 j.2).2.1
    refine ⟨fun i hi => h.1 ⟨i, hi⟩, h.2.1, ?_⟩
    rw [supportedGradientMap_apply]
    exact h.2.2
  refine ⟨l₀, f, ⟨hl₀, fun j => ?_⟩, ?_⟩
  · have hb := (hbase j.1 j.2).1
    refine ⟨(hdiff j.1).fst, hb, ?_⟩
    have hj : ψ j.1 q = (y₀, l₀ j) := Prod.ext hb rfl
    exact hasFDerivAt_fixed_slice_of_parametricSupportedProjectionBranch g j.1 q
      (s := (y₀, l₀ j)) (ψ := ψ j.1)
      hg (hcv q.2) (hl₀ j).2.1 j.2.1 (hdiff j.1) hj (hbase j.1 j.2).2.2
  · filter_upwards [hs, eventually_all.mpr hpiece] with w ⟨J, l, hact, hl, hsum, hi, hiw⟩ hw
    have hnon : (supportFiber g J w).Nonempty :=
      ⟨WithLp.toLp 2 l, (supportFiber_iff _ _ _ _).mpr ⟨hact, fun j => (hl j).le, hsum⟩⟩
    obtain ⟨hJ, he⟩ := hw J hi hnon
    refine ⟨⟨⟨J, hJ⟩, ⟨hiw, hnon⟩, he.symm⟩, ?_⟩
    intro K hK hKi
    obtain ⟨hKb, hKe⟩ := hw K hKi hK.2
    exact ⟨⟨K, hKb⟩, rfl, hKe.symm⟩

/-- The jointly parametric projector is a selection of supported charts with the
primal Schur derivative on each fixed parameter slice. -/
theorem exists_supportedParametricProjectionSelection_with_derivative [FiniteDimensional ℝ P]
    (g : ι → E × P → ℝ) (hcs : ∀ p j, Continuous (fun y => g j (y, p)))
    (hcv : ∀ p j, ConvexOn ℝ univ (fun y => g j (y, p))) (q : E × P)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (Y g q, q.2))
    (hM : IsMFCQPoint (fun (i : Fin 0) _ => i.elim0) (fun j y => g j (y, q.2)) (Y g q))
    (hC : IsJointInequalityCRCQPoint g (Y g q, q.2)) :
    let I := parametricSupportedProjectionBlocks g q
    let g₀ (i : ι) (y : E) := g i (y, q.2)
    let y₀ := Y g q
    ∃ (l₀ : ∀ j : I, EuclideanSpace ℝ j.1) (f : I → E × P → E),
      (∃ hl₀ : ∀ j : I, IsSupportedProjectionMultiplier g₀ j.1 q.1 (l₀ j),
        ∀ j : I, ContDiffAt ℝ 1 (f j) q ∧ f j q = y₀ ∧
          HasFDerivAt (fun z => f j (z, q.2))
            (schurProjectionOperator (projectionNewtonMetric g₀ j.1 y₀ (l₀ j))
              ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt (hcv q.2)
                j.1 y₀ (fun i => (hg i).comp y₀ (contDiffAt_id.prodMk contDiffAt_const))
                (l₀ j) (hl₀ j).2.1⟩
              (supportedGradientMap g₀ j.1 y₀).toLinearMap
              ((supportedGradientMap_injective_iff g₀ j.1 y₀).mpr j.2.1)) q.1) ∧
      ∀ᶠ w in 𝓝 q, ∃ j : I, Y g w = f j w := by
  obtain ⟨l, f, hf, hsel⟩ :=
    exists_supportedParametricProjectionSelection_with_derivative_for_blocks g hcs hcv q hg hM hC
  refine ⟨l, f, hf, hsel.mono fun _ hw => ?_⟩
  obtain ⟨j, _, hj⟩ := hw.1
  exact ⟨j, hj⟩

/-- A jointly parametric projector is a finite C¹ selection under MFCQ
and joint CRCQ at the reference projection. -/
theorem exists_open_piecewiseC1_parametricInequalityProjector [FiniteDimensional ℝ P]
    (g : ι → E × P → ℝ) (hcs : ∀ p j, Continuous (fun y => g j (y, p)))
    (hcv : ∀ p j, ConvexOn ℝ univ (fun y => g j (y, p))) (q : E × P)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) (Y g q, q.2))
    (hM : IsMFCQPoint (fun (i : Fin 0) _ => i.elim0) (fun j y => g j (y, q.2)) (Y g q))
    (hC : IsJointInequalityCRCQPoint g (Y g q, q.2)) :
    ∃ (U : Set (E × P)) (h : Finset ι → E × P → E),
      IsOpen U ∧ q ∈ U ∧ IsPiecewiseC1WithOn (Y g) h U := by
  classical
  let I := parametricSupportedProjectionBlocks g q
  obtain ⟨_, f, ⟨_, hf⟩, hsel⟩ :=
    exists_supportedParametricProjectionSelection_with_derivative g hcs hcv q hg hM hC
  let h (J : Finset ι) : E × P → E := if hJ : J ∈ I then f ⟨J, hJ⟩ else fun _ => Y g q
  have hdiff (J : Finset ι) : ContDiffAt ℝ 1 (h J) q := by
    by_cases hJ : J ∈ I
    · simpa only [h, dite_eq_left hJ] using (hf ⟨J, hJ⟩).1
    · simpa only [h, dite_eq_right hJ] using
        (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : E × P => Y g q) q)
  have hselected : ∀ᶠ w in 𝓝 q, ∃ J, Y g w = h J w := by
    filter_upwards [hsel] with w ⟨j, hj⟩
    refine ⟨j.1, ?_⟩
    have hjI : j.1 ∈ I := j.2
    change Y g w = (if hJ : j.1 ∈ I then f ⟨j.1, hJ⟩ else fun _ => Y g q) w
    rw [dite_eq_left hjI]
    exact hj
  have hcont := eventually_continuousAt_parametricInequalityProjector g hcs hcv q
    (fun j => (hg j).of_le (by decide)) hM
  have hd := eventually_all.mpr fun J => (hdiff J).eventually (by decide)
  let W := {w | (∃ J, Y g w = h J w) ∧ ContinuousAt (Y g) w ∧
      ∀ J, ContDiffAt ℝ 1 (h J) w}
  obtain ⟨U, hU, ho, hq⟩ := _root_.mem_nhds_iff.mp
    (show W ∈ 𝓝 q from hselected.and (hcont.and hd))
  exact ⟨U, h, ho, hq, ⟨⟨fun w hw => (hU hw).2.1.continuousWithinAt,
    fun w hw => (hU hw).1⟩, fun J w hw => ((hU hw).2.2 J).contDiffWithinAt⟩⟩

end Constrained
