/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Set.Caratheodory
import Numlib.Analysis.InnerProductSpace.Projection.ParametricLocal
import Numlib.Analysis.InnerProductSpace.Projection.MultiplierStability
import Numlib.Optimization.Constrained.ParametricMultiplierStability

/-!
# Independent multiplier blocks for the parametric metric projector

MFCQ provides nearby multipliers. Joint constant rank promotes each independent
nearby support block to an independent support at the reference projection.
-/

open Constrained Filter Metric Set
open scoped ContDiff Topology

namespace Constrained

variable {ι κ : Type*} [Finite ι] [Fintype κ]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
local notation "E" => EuclideanSpace ℝ κ

/-- Joint CRCQ for an inequality system, with derivatives taken in the
primal variable and rank held constant as both variables range over a
feasible neighborhood. -/
def IsJointInequalityCRCQPoint (g : ι → E × P → ℝ) (q : E × P) : Prop :=
  (∀ j, g j q ≤ 0) ∧
    ∀ᶠ w in 𝓝[{u | ∀ j, g j u ≤ 0}] q,
      ∀ J : Finset ι, (J : Set ι) ⊆ {j | g j q = 0} →
        Module.finrank ℝ (Submodule.span ℝ (range fun j : J => partialGradient (g j) w)) =
          Module.finrank ℝ (Submodule.span ℝ (range fun j : J => partialGradient (g j) q))

omit [Finite ι] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- Joint constant rank implies constant rank on the fixed feasible slice. -/
theorem IsJointInequalityCRCQPoint.fixed_slice {g : ι → E × P → ℝ} {q : E × P}
    (h : IsJointInequalityCRCQPoint g q) :
    IsInequalityCRCQPoint (fun i y => g i (y, q.2)) q.1 := by
  refine ⟨h.1, ?_⟩
  have hs : Tendsto (fun y : E => (y, q.2))
      (𝓝[inequalityFeasible (fun i y => g i (y, q.2))] q.1)
      (𝓝[{w | ∀ i, g i w ≤ 0}] q) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_id.prodMk continuous_const).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    · exact self_mem_nhdsWithin
  exact hs.eventually h.2

/-- The feasible slice of a parametric inequality system. -/
abbrev parametricInequalityFeasible (g : ι → E × P → ℝ) (p : P) : Set E :=
  {y | ∀ j, g j (y, p) ≤ 0}

/-- The metric projector with the input and the set parameter varying jointly. -/
noncomputable abbrev parametricInequalityProjector (g : ι → E × P → ℝ) (w : E × P) : E :=
  bestApprox (parametricInequalityFeasible g w.2) w.1

local notation "K" => parametricInequalityFeasible
local notation "Y" => parametricInequalityProjector

omit [Finite ι] [Fintype κ] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
private theorem isClosed_parametricInequalityFeasible (g : ι → E × P → ℝ)
    (hcs : ∀ p j, Continuous (fun y => g j (y, p))) (p : P) : IsClosed (K g p) := by
  have he : K g p = ⋂ j, {y | g j (y, p) ≤ 0} := by
    ext y
    simp [parametricInequalityFeasible]
  rw [he]
  exact isClosed_iInter fun j => isClosed_le (hcs p j) continuous_const

omit [Finite ι] [Fintype κ] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
private theorem convex_parametricInequalityFeasible (g : ι → E × P → ℝ)
    (hcv : ∀ p j, ConvexOn ℝ univ (fun y => g j (y, p))) (p : P) : Convex ℝ (K g p) := by
  intro a ha b hb s t hs ht hst j
  refine ((hcv p j).2 (mem_univ a) (mem_univ b) hs ht hst).trans ?_
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (ha j))
    (mul_nonpos_of_nonneg_of_nonpos ht (hb j))

private theorem innerLimit_of_mfcq (g : ι → E × P → ℝ) (p : P) (y : E)
    (hg : ∀ j, ContDiffAt ℝ 1 (g j) (y, p))
    (hM : IsMFCQPoint (fun (i : Fin 0) _ => i.elim0) (fun j w => g j (w, p)) y) :
    y ∈ Multifunction.innerLimit (K g) p := by
  have h := mem_innerLimit_of_isMFCQPoint
    (h := fun (i : Fin 0) (_ : E × P) => i.elim0) (fun i => i.elim0) hg hM
  intro ε hε
  exact (h ε hε).mono fun q ⟨z, hz, hb⟩ => ⟨z, hz.2, hb⟩

/-- The projection onto parametric convex inequalities is jointly continuous
at a point satisfying MFCQ and local C¹ smoothness. -/
theorem continuousAt_parametricInequalityProjector (g : ι → E × P → ℝ)
    (hcs : ∀ p j, Continuous (fun y => g j (y, p)))
    (hcv : ∀ p j, ConvexOn ℝ univ (fun y => g j (y, p))) (q : E × P)
    (hg : ∀ j, ContDiffAt ℝ 1 (g j) (Y g q, q.2))
    (hM : IsMFCQPoint (fun (i : Fin 0) _ => i.elim0) (fun j y => g j (y, q.2)) (Y g q)) :
    ContinuousAt (Y g) q := by
  have hK : (K g q.2).Nonempty := ⟨Y g q, ((isMFCQPoint_iff_direction.mp hM).1).2⟩
  have h := continuousAt_bestApprox_parametricInequalities_of_local_innerLimit
    g q.2 q.1 (isClosed_parametricInequalityFeasible g hcs)
    (convex_parametricInequalityFeasible g hcv)
    hK (innerLimit_of_mfcq g q.2 (Y g q) hg hM) (by
      have hs : Tendsto (fun y : E => (y, q.2)) (𝓝 (Y g q)) (𝓝 (Y g q, q.2)) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      filter_upwards [hs.eventually (eventually_all.mpr fun j => (hg j).eventually (by decide))]
        with y hy j
      exact (hy j).continuousAt)
  have hswap : Tendsto (fun w : E × P => w.swap) (𝓝 q) (𝓝 (q.2, q.1)) :=
    continuous_swap.continuousAt.tendsto
  exact h.tendsto.comp hswap

/-- Under MFCQ the nearby projection problems have nonempty feasible
sets and their projections solve the corresponding linear-field VIs. -/
theorem eventually_parametricInequalityProjector_feasible (g : ι → E × P → ℝ)
    (hcs : ∀ p j, Continuous (fun y => g j (y, p)))
    (hcv : ∀ p j, ConvexOn ℝ univ (fun y => g j (y, p))) (q : E × P)
    (hg : ∀ j, ContDiffAt ℝ 1 (g j) (Y g q, q.2))
    (hM : IsMFCQPoint (fun (i : Fin 0) _ => i.elim0) (fun j y => g j (y, q.2)) (Y g q)) :
    ∀ᶠ w in 𝓝 q, Y g w ∈ K g w.2 ∧
      IsVariationalInequalitySolution (fun y => y - w.1) 0 0 (K g w.2) (Y g w) := by
  have hin := innerLimit_of_mfcq g q.2 (Y g q) hg hM
  have hev : ∀ᶠ w in 𝓝 q, (K g w.2).Nonempty :=
    (continuous_snd.continuousAt.tendsto.eventually (hin 1 zero_lt_one)).mono
      fun _ ⟨y, hy, _⟩ => ⟨y, hy⟩
  filter_upwards [hev] with w hne
  have hcl := isClosed_parametricInequalityFeasible g hcs w.2
  have hco := convex_parametricInequalityFeasible g hcv w.2
  have hp := bestApprox_mem hne hcl hco w.1
  refine ⟨hp, isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hp, fun z hz => ?_⟩⟩
  have hi := inner_sub_bestApprox_le_zero hne hcl hco w.1 z hz
  rw [show Y g w - w.1 = -(w.1 - Y g w) from (neg_sub _ _).symm, inner_neg_left, neg_nonneg]
  exact hi

/-- MFCQ persists for the nearby projections, giving continuity on a
neighborhood of the reference input and parameter. -/
theorem eventually_continuousAt_parametricInequalityProjector (g : ι → E × P → ℝ)
    (hcs : ∀ p j, Continuous (fun y => g j (y, p)))
    (hcv : ∀ p j, ConvexOn ℝ univ (fun y => g j (y, p))) (q : E × P)
    (hg : ∀ j, ContDiffAt ℝ 1 (g j) (Y g q, q.2))
    (hM : IsMFCQPoint (fun (i : Fin 0) _ => i.elim0) (fun j y => g j (y, q.2)) (Y g q)) :
    ∀ᶠ w in 𝓝 q, ContinuousAt (Y g) w := by
  let V (w : E × P) := (Y g w, w.2)
  have hc := continuousAt_parametricInequalityProjector g hcs hcv q hg hM
  have hV : Tendsto V (𝓝 q) (𝓝 (V q)) := hc.tendsto.prodMk_nhds continuous_snd.continuousAt.tendsto
  have hfeas := eventually_parametricInequalityProjector_feasible g hcs hcv q hg hM
  obtain ⟨hqf, _, d, _, hd⟩ := isMFCQPoint_iff_direction.mp hM
  have hn (j : ι) (hj : g j (V q) = 0) : inner ℝ (partialGradient (g j) (V q)) d < 0 := by
    change inner ℝ (gradient (fun y => g j (y, q.2)) (Y g q)) d < 0
    rw [inner_gradient_left]
    exact hd j hj
  have hev : ∀ᶠ w in 𝓝 q, ∀ j, g j (V w) = 0 →
      inner ℝ (partialGradient (g j) (V w)) d < 0 := by
    rw [eventually_all]
    intro j
    by_cases hj : g j (V q) = 0
    · have hconst : ContinuousAt (fun _ : E × P => d) (V q) := continuousAt_const
      have hgr : ContinuousAt (fun w : E × P => inner ℝ (partialGradient (g j) w) d) (V q) :=
        (continuousAt_partialGradient (hg j)).inner hconst
      exact (hV.eventually (hgr.eventually_lt continuousAt_const (hn j hj))).mono fun _ hw _ => hw
    · have hs := lt_of_le_of_ne (hqf.2 j) hj
      exact (hV.eventually ((hg j).continuousAt.eventually_lt continuousAt_const hs)).mono
        fun _ h he => (h.ne he).elim
  have hnear := hV.eventually (eventually_all.mpr fun j => (hg j).eventually (by decide))
  filter_upwards [hfeas, hev, hnear] with w hw hd' hgd
  apply continuousAt_parametricInequalityProjector g hcs hcv w hgd
  apply isMFCQPoint_iff_direction.mpr
  refine ⟨⟨fun i => i.elim0, hw.1⟩, linearIndependent_empty_type, d, fun i => i.elim0, ?_⟩
  intro i hi
  rw [← inner_gradient_left]
  exact hd' i hi

/-- Nearby projection problems admit a multiplier on a block of active
gradients that is independent both nearby and at the reference point. -/
theorem eventually_parametricProjector_independent_supportedMultiplier_both
    (g : ι → E × P → ℝ) (hcs : ∀ p j, Continuous (fun y => g j (y, p)))
    (hcv : ∀ p j, ConvexOn ℝ univ (fun y => g j (y, p))) (q : E × P)
    (hg : ∀ j, ContDiffAt ℝ 1 (g j) (Y g q, q.2))
    (hM : IsMFCQPoint (fun (i : Fin 0) _ => i.elim0) (fun j y => g j (y, q.2)) (Y g q))
    (hC : IsJointInequalityCRCQPoint g (Y g q, q.2)) :
    ∀ᶠ w in 𝓝 q, ∃ J : Finset ι, ∃ l : J → ℝ,
      (∀ j : J, g j (Y g w, w.2) = 0) ∧ (∀ j, 0 < l j) ∧
      (∑ j : J, l j • partialGradient (g j) (Y g w, w.2)) = w.1 - Y g w ∧
      LinearIndependent ℝ (fun j : J => partialGradient (g j) (Y g q, q.2)) ∧
      LinearIndependent ℝ (fun j : J => partialGradient (g j) (Y g w, w.2)) := by
  classical
  let _ := Fintype.ofFinite ι
  let G (j : ι) (v : E × (E × P)) := g j (v.1, v.2.2)
  let F (v : E × (E × P)) := v.1 - v.2.1
  have hG : ∀ j, ContDiffAt ℝ 1 (G j) (Y g q, q) := by
    intro j
    have he : ContDiffAt ℝ 1 (fun w : E × (E × P) => (w.1, w.2.2)) (Y g q, q) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.comp _ contDiffAt_snd)
    exact (hg j).comp (Y g q, q) he
  have hF : ContinuousAt F (Y g q, q) :=
    (continuous_fst.sub (continuous_fst.comp continuous_snd)).continuousAt
  have hD : ∃ d : E, ∀ i, G i (Y g q, q) = 0 →
      inner ℝ (partialGradient (G i) (Y g q, q)) d < 0 := by
    obtain ⟨_, _, d, _, hd⟩ := isMFCQPoint_iff_direction.mp hM
    exact ⟨d, fun i hi => by rw [show partialGradient (G i) (Y g q, q) =
      gradient (fun y => g i (y, q.2)) (Y g q) from rfl, inner_gradient_left]; exact hd i hi⟩
  have hfeas := eventually_parametricInequalityProjector_feasible g hcs hcv q hg hM
  have hBase : IsVariationalInequalitySolution (fun y => F (y, q)) 0 0 (K g q.2) (Y g q) :=
    hfeas.self_of_nhds.2
  obtain ⟨_, _, hmul⟩ := eventually_parametric_viInequalityMultipliers_close
    (g := G) (F := F) hBase hG hF hD
  let V (w : E × P) := (Y g w, w.2)
  have hc := continuousAt_parametricInequalityProjector g hcs hcv q hg hM
  have hV : Tendsto V (𝓝 q) (𝓝 (V q)) := hc.tendsto.prodMk_nhds continuous_snd.continuousAt.tendsto
  have hVR : Tendsto V (𝓝 q) (𝓝[{v | ∀ j, g j v ≤ 0}] V q) :=
    tendsto_nhdsWithin_iff.mpr ⟨hV, hfeas.mono fun _ hw => hw.1⟩
  have hact : ∀ᶠ w in 𝓝 q, ∀ j, g j (V w) = 0 → g j (V q) = 0 := by
    rw [eventually_all]
    intro j
    by_cases hj : g j (V q) = 0
    · exact Eventually.of_forall fun _ _ => hj
    · have hstrict := lt_of_le_of_ne (hC.1 j) hj
      exact (hV.eventually ((hg j).continuousAt.eventually_lt continuousAt_const hstrict)).mono
        fun _ hw h => (hw.ne h).elim
  have hpair : Tendsto (fun w => (Y g w, w)) (𝓝 q) (𝓝 (Y g q, q)) :=
    hc.tendsto.prodMk_nhds tendsto_id
  filter_upwards [hfeas, hpair.eventually hmul, hVR.eventually hC.2, hact]
    with w hw hmult hrank hact'
  obtain ⟨l₀, hl₀, hzero, hsum⟩ := (hmult hw.2).1
  let S := Finset.univ.filter fun j => 0 < l₀ j
  have hS (i : ι) (hi : i ∈ S) : 0 < l₀ i := (Finset.mem_filter.mp hi).2
  obtain ⟨J, l, hJ, hl, hli, hsum'⟩ :=
    ConvexAnalysis.exists_subset_linearIndepOn_of_sum
      (fun i => partialGradient (g i) (V w)) S (fun i => l₀ i) hS
  have hactJ (i : ι) (hi : i ∈ J) : g i (V w) = 0 := by
    by_contra h
    exact (hS i (hJ hi)).ne' (hzero i h)
  refine ⟨J, (fun j => l j), fun j => hactJ j j.2, fun j => hl j j.2, ?_, ?_, hli⟩
  · have hfilter : ∑ i ∈ S, l₀ i • partialGradient (g i) (V w) =
        ∑ i, l₀ i • partialGradient (g i) (V w) := by
      dsimp only [S]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · rw [le_antisymm (le_of_not_gt h) (hl₀ i), zero_smul]
    have he := Finset.sum_coe_sort J (fun i : ι => l i • partialGradient (g i) (V w))
    have h : Y g w - w.1 + ∑ i, l₀ i • partialGradient (g i) (V w) = 0 := hsum
    exact he.trans (hsum'.trans (hfilter.trans
      ((eq_neg_of_add_eq_zero_right h).trans (neg_sub _ _))))
  · change LinearIndependent ℝ (fun j : J => partialGradient (g j) (V w)) at hli
    rw [linearIndependent_iff_card_eq_finrank_span] at hli ⊢
    exact hli.trans (hrank J (fun i hi => hact' i (hactJ i hi)))

/-- Nearby projection problems admit a multiplier on a block of active
gradients that is independent at the reference point. -/
theorem eventually_parametricProjector_independent_supportedMultiplier
    (g : ι → E × P → ℝ) (hcs : ∀ p j, Continuous (fun y => g j (y, p)))
    (hcv : ∀ p j, ConvexOn ℝ univ (fun y => g j (y, p))) (q : E × P)
    (hg : ∀ j, ContDiffAt ℝ 1 (g j) (Y g q, q.2))
    (hM : IsMFCQPoint (fun (i : Fin 0) _ => i.elim0) (fun j y => g j (y, q.2)) (Y g q))
    (hC : IsJointInequalityCRCQPoint g (Y g q, q.2)) :
    ∀ᶠ w in 𝓝 q, ∃ J : Finset ι, ∃ l : J → ℝ,
      (∀ j : J, g j (Y g w, w.2) = 0) ∧ (∀ j, 0 < l j) ∧
      (∑ j : J, l j • partialGradient (g j) (Y g w, w.2)) = w.1 - Y g w ∧
      LinearIndependent ℝ (fun j : J => partialGradient (g j) (Y g q, q.2)) := by
  filter_upwards [eventually_parametricProjector_independent_supportedMultiplier_both
    g hcs hcv q hg hM hC] with w ⟨J, l, hact, hpos, hsum, hbase, _⟩
  exact ⟨J, l, hact, hpos, hsum, hbase⟩


end Constrained
