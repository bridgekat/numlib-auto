/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.ActiveRays
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Homogeneous
import Numlib.Analysis.InnerProductSpace.Projection.FullActiveBlocks
import Numlib.Analysis.InnerProductSpace.Projection.WeightedNormalCell
import Numlib.Optimization.Constrained.CRCQActiveDirections
import Numlib.Optimization.Constrained.LagrangianJacobian
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.LocalWeightedProjection

/-!
# Limiting Jacobians of the smooth-inequality projector under MFCQ
-/

open Constrained Filter InnerProductSpace Metric Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter04

variable {m n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "K" => inequalityFeasible

set_option maxHeartbeats 1100000 in
-- The halfspace presentation must carry the support-dependent Schur operator.
private theorem exists_open_directional_piece_of_supported_face
    {g : Fin m → E → ℝ} {z : E}
    (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (bestApprox (K g) z))
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g (bestApprox (K g) z))
    {J : Finset (Fin m)} (hJ : J ∈ supportedProjectionBlocks g z)
    {l : EuclideanSpace ℝ J} (hl : IsSupportedProjectionMultiplier g J z l)
    {T : Set (Fin m)} (hTA : T ⊆ activeSet g (bestApprox (K g) z))
    (hspan :
      Submodule.span ℝ ((fun i => gradient (g i) (bestApprox (K g) z)) '' (J : Set (Fin m))) =
        Submodule.span ℝ ((fun i => gradient (g i) (bestApprox (K g) z)) '' T))
    {p : E} (hp : ∀ i ∈ T, fderiv ℝ (g i) (bestApprox (K g) z) p = 0)
    (hstrict : ∀ i ∈ activeSet g (bestApprox (K g) z), i ∉ T →
      fderiv ℝ (g i) (bestApprox (K g) z) p < 0)
    (hD : ∀ w ∈ projectionMultiplierSet g z, ∀ d,
      IsVariationalInequalitySolution
        (fun u => projectionNewtonMetric g Finset.univ (bestApprox (K g) z)
          (WithLp.toLp 2 fun i => w i) u - d)
        0 0 (projectionCriticalCone (K g) z) (bouligandDerivative (bestApprox (K g)) z d)) :
    let x := bestApprox (K g) z
    let G := projectionNewtonMetric g J x l
    let R := schurProjectionOperator G
      ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt hcv J x hg l hl.2.1⟩
      (supportedGradientMap g J x).toLinearMap
      ((supportedGradientMap_injective_iff g J x).mpr hJ.1)
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧ EqOn (bouligandDerivative (bestApprox (K g)) z) R W := by
  classical
  dsimp only
  let x := bestApprox (K g) z
  let a (i : Fin m) := gradient (g i) x
  let Jmap := (supportedGradientMap g J x).toLinearMap
  let S := Jmap.range
  let G := projectionNewtonMetric g J x l
  have hG : G.IsCoercive :=
    ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt hcv J x hg l hl.2.1⟩
  have hJmap : Function.Injective Jmap := (supportedGradientMap_injective_iff g J x).mpr hJ.1
  have hrow : Set.range (fun j : J => a j) = a '' (J : Set (Fin m)) := by
    ext v
    exact ⟨fun ⟨j, hj⟩ => ⟨j, j.2, hj⟩, fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩⟩
  have hsSpan : S = Submodule.span ℝ (a '' T) :=
    (range_supportedGradientMap g J x).trans (by rw [hrow]; exact hspan)
  have hnS : z - x ∈ S := ⟨l, hl.2.2⟩
  have hpS : p ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal']
    have hle : S ≤ LinearMap.ker (innerₗ E p) := by
      rw [hsSpan]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      change ⟪p, a i⟫ = 0
      rw [real_inner_comm, inner_gradient_left]
      exact hp i hi
    exact fun _ h => hle h
  have hpn : ⟪p, z - x⟫ = 0 := by
    rw [Submodule.mem_orthogonal'] at hpS
    exact hpS _ hnS
  let α := (activeSet g x) ⊕ Bool
  let b : α → E := Sum.elim (fun i : activeSet g x => a i) fun sign =>
    if sign then z - x else -(z - x)
  let C := {v : E | ∀ i : α, ⟪v, b i⟫ ≤ 0}
  have hC : projectionCriticalCone (K g) z = C := by
    change posTangentConeAt (K g) x ∩ {v | ⟪v, z - x⟫ = 0} = C
    rw [posTangentConeAt_inequalityFeasible_eq_of_isMFCQPoint
      (fun i => (hg i).differentiableAt (by decide)) hM]
    ext v
    change ((∀ i ∈ activeSet g x, fderiv ℝ (g i) x v ≤ 0) ∧ ⟪v, z - x⟫ = 0) ↔
      ∀ i : α, ⟪v, b i⟫ ≤ 0
    constructor
    · intro ⟨hv, he⟩ i
      rcases i with i | i
      · change ⟪v, a i⟫ ≤ 0
        rw [real_inner_comm, inner_gradient_left]
        exact hv i i.2
      · cases i
        · change ⟪v, -(z - x)⟫ ≤ 0
          rw [inner_neg_right, he, neg_zero]
        · exact he.le
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have hi' : ⟪v, a i⟫ ≤ 0 := h (.inl ⟨i, hi⟩)
        rw [real_inner_comm, inner_gradient_left] at hi'
        exact hi'
      · have h₁ : ⟪v, z - x⟫ ≤ 0 := h (.inr true)
        have h₂ : ⟪v, -(z - x)⟫ ≤ 0 := h (.inr false)
        rw [inner_neg_right, neg_nonpos] at h₂
        exact le_antisymm h₁ h₂
  have hpC : ∀ i : α, ⟪p, b i⟫ ≤ 0 := by
    rintro (i | i)
    · change ⟪p, a i⟫ ≤ 0
      rw [real_inner_comm, inner_gradient_left]
      by_cases hi : (i : Fin m) ∈ T
      · exact (hp i hi).le
      · exact (hstrict i i.2 hi).le
    · cases i
      · change ⟪p, -(z - x)⟫ ≤ 0
        rw [inner_neg_right, hpn, neg_zero]
      · exact hpn.le
  have htight : S = Submodule.span ℝ (b '' {i | ⟪p, b i⟫ = 0}) := by
    apply le_antisymm
    · rw [hsSpan]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      apply Submodule.subset_span
      refine ⟨.inl ⟨i, hTA hi⟩, ?_, rfl⟩
      change ⟪p, a i⟫ = 0
      rw [real_inner_comm, inner_gradient_left]
      exact hp i hi
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      rcases i with i | i
      · change ⟪p, a i⟫ = 0 at hi
        have hiT : (i : Fin m) ∈ T := by
          by_contra hn
          rw [real_inner_comm, inner_gradient_left] at hi
          exact (hstrict i i.2 hn).ne hi
        change a i ∈ S
        rw [hsSpan]
        exact Submodule.subset_span ⟨i, hiT, rfl⟩
      · cases i
        · exact S.neg_mem hnS
        · exact hnS
  let w (i : Fin m) : ℝ := if hi : i ∈ J then l ⟨i, hi⟩ else 0
  have hwJ (j : J) : w j = l j := dite_eq_left j.2
  have hw₀ (i : Fin m) (hi : i ∉ J) : w i = 0 := dite_eq_right hi
  have hw : w ∈ projectionMultiplierSet g z := by
    refine ⟨fun i => ?_, fun i hi => hw₀ i (fun h => hi (hl.1 h)), ?_⟩
    · by_cases hi : i ∈ J
      · simpa only [w, dite_eq_left hi] using hl.2.1 ⟨i, hi⟩
      · rw [hw₀ i hi]
    · change (∑ i, w i • a i) = z - x
      rw [← Finset.sum_subset (Finset.subset_univ J)
        (f := fun i => w i • a i) (fun i _ hi => by rw [hw₀ i hi, zero_smul]),
        ← Finset.sum_coe_sort J]
      have hs := hl.2.2
      rw [supportedGradientMap_apply] at hs
      change (∑ j : J, l j • a j) = z - x at hs
      simpa only [hwJ] using hs
  have hMetric := projectionNewtonMetric_univ_eq_supported g x l w hwJ hw₀
  have hVI (d : E) : IsVariationalInequalitySolution G 0 d C
      (bouligandDerivative (bestApprox (K g)) z d) := by
    have hh := hD w hw d
    rw [isVariationalInequalitySolution_zero_zero_iff, hMetric, hC] at hh
    refine ⟨hh.1, fun y hy => ?_⟩
    have hij := hh.2 y hy
    rw [inner_sub_left, sub_nonneg] at hij
    simpa only [Pi.zero_apply, add_zero, sub_zero] using hij
  exact exists_isOpen_eqOn_schurProjectionOperator_of_homogeneousHalfspaces
    b hpC G hG Jmap hJmap htight _ hVI

set_option maxHeartbeats 1000000 in
-- The selection retains only blocks with a realizable full active span.
/-- Under MFCQ and feasible-relative CRCQ, each limiting projector Jacobian
agrees with the directional projector on a nonempty open set. -/
theorem exists_open_directional_piece_of_mem_limitingJacobian {g : Fin m → E → ℝ} {z : E}
    (hgc : ∀ i, Continuous (g i)) (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (bestApprox (K g) z))
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g (bestApprox (K g) z))
    (hCRC : IsInequalityCRCQPoint g (bestApprox (K g) z)) :
    let P := bestApprox (K g)
    ∀ A ∈ limitingJacobianWithin P univ z,
      ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧ EqOn (bouligandDerivative P z) A W := by
  classical
  dsimp only
  let P := bestApprox (K g)
  let x := P z
  let a (i : Fin m) := gradient (g i) x
  have hK : K g = ⋂ i, {q | g i q ≤ 0} := by ext q; simp [inequalityFeasible]
  have hKcl : IsClosed (K g) := hK ▸ isClosed_iInter fun i => isClosed_le (hgc i) continuous_const
  have hKcv : Convex ℝ (K g) := hK ▸ convex_iInter fun i => by simpa using (hcv i).convex_le 0
  have hne : (K g).Nonempty := ⟨x, hCRC.1⟩
  have hPc := (lipschitzWith_bestApprox hne hKcl hKcv).continuous
  have hPt : Tendsto P (𝓝 z) (𝓝[K g] x) := tendsto_nhdsWithin_iff.mpr
    ⟨hPc.continuousAt, Eventually.of_forall (bestApprox_mem hne hKcl hKcv)⟩
  have hM' : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) g x := by
    rw [show (fun (i : Fin 0) (_ : E) => i.elim0 : Fin 0 → E → ℝ) = fun _ _ => 0
      from funext fun i => i.elim0]
    exact hM
  obtain ⟨_, _, hVI⟩ :=
    Chapter05.hasBouligandDerivativeAt_bestApprox_and_weighted_vi_of_local_c2 hgc hcv hg hM' hCRC
  obtain ⟨l, f, ⟨hl, hf⟩, hsel⟩ :=
    exists_supportedProjectionSelection_with_derivative_of_local_c2_for_blocks hgc hcv hg hM' hCRC
  let I := supportedProjectionBlocks g z
  let Good : Set I := {j | ∃ T : Set (Fin m), T ⊆ activeSet g x ∧
    Submodule.span ℝ (a '' (j.1 : Set (Fin m))) = Submodule.span ℝ (a '' T) ∧
    ∃ p : E, (∀ i ∈ T, fderiv ℝ (g i) x p = 0) ∧
      (∀ i ∈ activeSet g x, i ∉ T → fderiv ℝ (g i) x p < 0)}
  have hselect : ∀ᶠ y in 𝓝 z, ∃ j : Good, P y = f j.1 y := by
    filter_upwards [hsel, hPt.eventually (hCRC.eventually_active_basis
      (fun i => (hgc i).continuousAt)),
      hPt.eventually (hCRC.eventually_exists_exact_active_direction hgc hg hcv hM)]
      with y ⟨⟨j, hj, _⟩, hcharts⟩ hrank ⟨ha, p, hzero, hstrict⟩
    obtain ⟨B, _, hB, hspan⟩ := exists_supportedProjectionBlock_spanning_active hj
    have hBA : (B : Set (Fin m)) ⊆ activeSet g (P y) := (Classical.choose_spec hB.2).1
    obtain ⟨_, hInd, hSpan⟩ := hrank B hBA hB.1 hspan
    obtain ⟨k, hk, hky⟩ := hcharts B hB hInd
    have hG : k ∈ Good := by
      change ∃ T : Set (Fin m), _
      exact ⟨activeSet g (P y), ha, hk.symm ▸ hSpan, p, hzero, hstrict⟩
    exact ⟨⟨k, hG⟩, hky⟩
  have hnear : ∀ᶠ y in 𝓝 z, ∀ j : Good, ContDiffAt ℝ 1 (f j.1) y :=
    eventually_all.mpr fun j => (hf j.1).1.eventually (by decide)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hnear.and hselect)
  let U := ball z r
  have hP : IsPiecewiseC1WithOn P (fun j : Good => f j.1) U :=
    ⟨⟨hPc.continuousOn, fun y hy => (hball hy).2⟩, fun j y hy => ((hball hy).1 j).contDiffWithinAt⟩
  rw [← limitingJacobianWithin_eq_univ_of_mem_nhds (ball_mem_nhds z hr),
    hP.limitingJacobianWithin_eq isOpen_ball (mem_ball_self hr)]
  rintro A ⟨j, _, rfl⟩
  obtain ⟨T, hTA, hspan, p, hp, hstrict⟩ := j.2
  change ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
    EqOn (bouligandDerivative P z) (fderiv ℝ (f j.1) z) W
  rw [(hf j.1).2.2.fderiv]
  exact exists_open_directional_piece_of_supported_face
    hcv hg hM j.1.2 (hl j.1) hTA hspan hp hstrict hVI

/-- **Lemma 4.6.6** of [facchinei2003finite] under MFCQ and feasible-relative
CRCQ. The directional projector contains every limiting Jacobian of the
original projector in its limiting Jacobian at zero. -/
theorem lemma_4_6_6_of_mfcq_crcq {g : Fin m → E → ℝ} {z : E}
    (hgc : ∀ i, Continuous (g i)) (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (bestApprox (K g) z))
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g (bestApprox (K g) z))
    (hCRC : IsInequalityCRCQPoint g (bestApprox (K g) z)) :
    let P := bestApprox (K g)
    limitingJacobianWithin P univ z ⊆ limitingJacobianWithin (bouligandDerivative P z) univ 0 := by
  dsimp only
  intro A hA
  obtain ⟨W, hW, hneW, hEq⟩ :=
    exists_open_directional_piece_of_mem_limitingJacobian hgc hcv hg hM hCRC A hA
  have hM' : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) g (bestApprox (K g) z) := by
    rw [show (fun (i : Fin 0) (_ : E) => i.elim0 : Fin 0 → E → ℝ) = fun _ _ => 0
      from funext fun i => i.elim0]
    exact hM
  have hD := hasBouligandDerivativeAt_bestApprox_of_mfcq_crcq_local_c2 hgc hcv hg hM' hCRC
  exact mem_limitingJacobianWithin_zero_of_eqOn_open_of_nonneg_homogeneous hW hneW hEq
    (fun t ht d => hD.map_nonneg_smul ht d)

end FacchineiPang.Chapter04
