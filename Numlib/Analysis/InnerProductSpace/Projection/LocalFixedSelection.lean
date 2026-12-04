/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.PiecewiseSmooth
import Numlib.Analysis.InnerProductSpace.Projection.ParametricSelection

/-!
# Supported projector charts under local smoothness on a fixed feasible set
-/

open Filter Set Topology

namespace Constrained

variable {ι κ : Type*} [Finite ι] [Fintype κ]
local notation "E" => EuclideanSpace ℝ κ
local notation "K" => inequalityFeasible

omit [Finite ι] in
/-- An independent parameter leaves joint CRCQ equivalent to fixed-slice CRCQ. -/
theorem IsInequalityCRCQPoint.constant_parameter {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {g : ι → E → ℝ} {x : E}
    (h : IsInequalityCRCQPoint g x) (p : P) :
    IsJointInequalityCRCQPoint (fun (i : ι) (q : E × P) => g i q.1) (x, p) := by
  refine ⟨h.1, ?_⟩
  have hf : Tendsto (Prod.fst : E × P → E) (𝓝[{w : E × P | w.1 ∈ K g}] (x, p))
      (𝓝[K g] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousWithinAt, ?_⟩
    exact self_mem_nhdsWithin
  exact hf.eventually h.2

/-- A fixed projector has the supported smooth charts and their Schur
derivatives when the constraints are C² near the reference projection.
The parametric construction is specialized to an independent parameter.
Each nearby supported block with independent reference gradients selects
its corresponding reference chart. -/
theorem exists_supportedProjectionSelection_with_derivative_of_local_c2_for_blocks
    {g : ι → E → ℝ} {z : E}
    (hgc : ∀ i, Continuous (g i)) (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (bestApprox (K g) z))
    (hM : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) g (bestApprox (K g) z))
    (hC : IsInequalityCRCQPoint g (bestApprox (K g) z)) :
    let I := supportedProjectionBlocks g z
    let x := bestApprox (K g) z
    ∃ (l : ∀ j : I, EuclideanSpace ℝ j.1) (f : I → E → E),
      (∃ hl : ∀ j : I, IsSupportedProjectionMultiplier g j.1 z (l j),
        ∀ j : I, ContDiffAt ℝ 1 (f j) z ∧ f j z = x ∧
          HasFDerivAt (f j) (schurProjectionOperator
            (projectionNewtonMetric g j.1 x (l j))
            ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt
              hcv j.1 x hg (l j) (hl j).2.1⟩
            (supportedGradientMap g j.1 x).toLinearMap
            ((supportedGradientMap_injective_iff g j.1 x).mpr j.2.1)) z) ∧
      ∀ᶠ y in 𝓝 z,
        (∃ j : I, j.1 ∈ supportedProjectionBlocks g y ∧ bestApprox (K g) y = f j y) ∧
        ∀ J ∈ supportedProjectionBlocks g y, LinearIndependent ℝ (fun j : J => gradient (g j) x) →
          ∃ j : I, j.1 = J ∧ bestApprox (K g) y = f j y := by
  classical
  let G (i : ι) (q : E × ℝ) := g i q.1
  let x := bestApprox (K g) z
  let q₀ := (z, (0 : ℝ))
  have hG (i : ι) : ContDiffAt ℝ 2 (G i) (x, (0 : ℝ)) :=
    (hg i).comp (x, (0 : ℝ)) contDiffAt_fst
  have hblocks (y : E) :
      parametricSupportedProjectionBlocks G (y, 0) = supportedProjectionBlocks g y := by
    let p := bestApprox (K g) y
    ext J
    constructor
    · rintro ⟨hi, l, ha, hn, he⟩
      refine ⟨hi, l, fun i h => ha ⟨i, h⟩, hn, ?_⟩
      rw [supportedGradientMap_apply]
      have hEq := congrArg Prod.fst he
      change p - y + ∑ j : J, l j • gradient (g j) p = 0 at hEq
      exact (eq_neg_of_add_eq_zero_right hEq).trans (neg_sub _ _)
    · rintro ⟨hi, l, ha, hn, he⟩
      refine ⟨hi, l, fun j => ha j.2, hn, Prod.ext ?_ ?_⟩
      · change p - y + ∑ j : J, l j • gradient (g j) p = 0
        rw [supportedGradientMap_apply] at he
        change (∑ j : J, l j • gradient (g j) p) = y - p at he
        rw [he]
        abel
      · apply PiLp.ext
        intro j
        change -g j p = 0
        rw [show g j p = 0 from ha j.2, neg_zero]
  have h := exists_supportedParametricProjectionSelection_with_derivative_for_blocks G
    (fun _ => hgc)
    (fun _ => hcv) q₀ hG hM (hC.constant_parameter 0)
  dsimp only at h
  obtain ⟨l, f, ⟨hl, hf⟩, hsel⟩ := h
  let lift (j : supportedProjectionBlocks g z) : parametricSupportedProjectionBlocks G q₀ :=
    ⟨j.1, by rw [hblocks z]; exact j.2⟩
  have ht : Tendsto (fun y : E => (y, (0 : ℝ))) (𝓝 z) (𝓝 q₀) :=
    (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨fun j => l (lift j), fun j y => f (lift j) (y, 0),
    ⟨fun j => hl (lift j), fun j => ?_⟩, ?_⟩
  · have hj := hf (lift j)
    exact ⟨hj.1.comp z (contDiffAt_id.prodMk contDiffAt_const), hj.2.1, hj.2.2⟩
  · filter_upwards [ht.eventually hsel] with y ⟨⟨j, hjSupp, hj⟩, hJ⟩
    let unlift (k : parametricSupportedProjectionBlocks G q₀) :
        supportedProjectionBlocks g z := ⟨k.1, hblocks z ▸ k.2⟩
    have he (k : parametricSupportedProjectionBlocks G q₀) : lift (unlift k) = k :=
      Subtype.ext rfl
    refine ⟨⟨unlift j, hblocks y ▸ hjSupp, (he j).symm ▸ hj⟩, ?_⟩
    intro J hJy hJi
    obtain ⟨k, hk, hky⟩ := hJ J ((hblocks y).symm ▸ hJy) hJi
    exact ⟨unlift k, hk, (he k).symm ▸ hky⟩

/-- A fixed projector has the supported smooth charts and their Schur
derivatives when the constraints are C² near the reference projection.
The parametric construction is specialized to an independent parameter. -/
theorem exists_supportedProjectionSelection_with_derivative_of_local_c2
    {g : ι → E → ℝ} {z : E}
    (hgc : ∀ i, Continuous (g i)) (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (bestApprox (K g) z))
    (hM : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) g (bestApprox (K g) z))
    (hC : IsInequalityCRCQPoint g (bestApprox (K g) z)) :
    let I := supportedProjectionBlocks g z
    let x := bestApprox (K g) z
    ∃ (l : ∀ j : I, EuclideanSpace ℝ j.1) (f : I → E → E),
      (∃ hl : ∀ j : I, IsSupportedProjectionMultiplier g j.1 z (l j),
        ∀ j : I, ContDiffAt ℝ 1 (f j) z ∧ f j z = x ∧
          HasFDerivAt (f j) (schurProjectionOperator
            (projectionNewtonMetric g j.1 x (l j))
            ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt
              hcv j.1 x hg (l j) (hl j).2.1⟩
            (supportedGradientMap g j.1 x).toLinearMap
            ((supportedGradientMap_injective_iff g j.1 x).mpr j.2.1)) z) ∧
      ∀ᶠ y in 𝓝 z, ∃ j : I, bestApprox (K g) y = f j y := by
  obtain ⟨l, f, hf, hsel⟩ :=
    exists_supportedProjectionSelection_with_derivative_of_local_c2_for_blocks hgc hcv hg hM hC
  refine ⟨l, f, hf, hsel.mono fun _ hy => ?_⟩
  obtain ⟨j, _, hj⟩ := hy.1
  exact ⟨j, hj⟩

/-- With MFCQ, CRCQ and local C² constraints, the fixed metric projector has
a Bouligand derivative. -/
theorem hasBouligandDerivativeAt_bestApprox_of_mfcq_crcq_local_c2
    {g : ι → E → ℝ} {z : E}
    (hgc : ∀ i, Continuous (g i)) (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (bestApprox (K g) z))
    (hM : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) g (bestApprox (K g) z))
    (hC : IsInequalityCRCQPoint g (bestApprox (K g) z)) :
    HasBouligandDerivativeAt (bestApprox (K g)) (bouligandDerivative (bestApprox (K g)) z) z := by
  classical
  let S := K g
  let P := bestApprox S
  let I := supportedProjectionBlocks g z
  obtain ⟨_, f, ⟨_, hf⟩, hsel⟩ :=
    exists_supportedProjectionSelection_with_derivative_of_local_c2 hgc hcv hg hM hC
  have hS : S = ⋂ i, {y | g i y ≤ 0} := by ext y; simp [S, inequalityFeasible]
  have hcl : IsClosed S := hS ▸ isClosed_iInter fun i => isClosed_le (hgc i) continuous_const
  have hconv : Convex ℝ S := hS ▸ convex_iInter fun i => by simpa using (hcv i).convex_le 0
  have hP := (lipschitzWith_bestApprox ⟨P z, hC.1⟩ hcl hconv).continuous
  have hs : ∀ᶠ y in 𝓝 z, (∃ j : I, P y = f j y) ∧ ∀ j : I, ContDiffAt ℝ 1 (f j) y :=
    hsel.and (eventually_all.mpr fun j => (hf j).1.eventually (by decide))
  obtain ⟨r, hr, hnear⟩ := Metric.mem_nhds_iff.mp hs
  have hpc : IsPiecewiseC1WithOn P f (Metric.ball z r) :=
    ⟨⟨hP.continuousOn, fun _ hy => (hnear hy).1⟩,
      fun j _ hy => ((hnear hy).2 j).contDiffWithinAt⟩
  exact (hpc.hasBouligandDerivativeAt (J := fun j y => fderiv ℝ (f j) y) Metric.isOpen_ball
    (Metric.mem_ball_self hr) fun j => (hf j).1.differentiableAt_one.hasFDerivAt).1

end Constrained
