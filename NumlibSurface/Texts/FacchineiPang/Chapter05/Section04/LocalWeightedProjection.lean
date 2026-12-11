/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.DirectionalCriticalCone
import Numlib.Analysis.InnerProductSpace.Projection.LocalFixedSelection
import Numlib.Analysis.InnerProductSpace.Projection.MFCQMultipliers
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCParametricDerivative

/-!
# The weighted projection VI under local smoothness
-/

open Constrained ContinuousLinearMap ConvexAnalysis Filter InnerProductSpace Optimization
  Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {ι : Type*} [Fintype ι] {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "K" => inequalityFeasible

set_option maxHeartbeats 1000000 in
-- The full projection derivative is compared to the restricted Hessian metric.
private theorem derivative_projectionLagrangian {g : ι → E → ℝ} {x z : E}
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) (l : EuclideanSpace ℝ ι) (u d : E) :
    fderiv ℝ (fun q : E × E => q.1 - q.2 + ∑ i, l i • gradient (g i) q.1) (x, z) (u, d) =
      projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 fun j => l j) u - d := by
  classical
  let H := ContinuousLinearMap.id ℝ E + ∑ i, l i • hessianOperator (g i) x
  have hH : HasFDerivAt (fun y : E => y + ∑ i, l i • gradient (g i) y) H x :=
    (hasFDerivAt_id x).add (HasFDerivAt.fun_sum fun i _ =>
      (hasFDerivAt_gradient_hessianOperator (hg i)).const_smul (l i))
  have hD : HasFDerivAt (fun q : E × E => q.1 - q.2 + ∑ i, l i • gradient (g i) q.1)
      (H.comp (fst ℝ E E) - snd ℝ E E) (x, z) := by
    have hfst : HasFDerivAt (Prod.fst : E × E → E) (fst ℝ E E) (x, z) := hasFDerivAt_fst
    have hsnd : HasFDerivAt (Prod.snd : E × E → E) (snd ℝ E E) (x, z) := hasFDerivAt_snd
    convert (hH.comp (x, z) hfst).sub hsnd using 1
    funext q
    simp only [Function.comp_apply, Pi.sub_apply]
    abel
  rw [hD.fderiv]
  change H u - d = _
  simp only [H, add_apply, id_apply, sum_apply, smul_apply, projectionNewtonMetric,
    LinearMap.add_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smul_apply, coe_coe]
  congr 2
  exact (Finset.sum_coe_sort Finset.univ (fun i => l i • hessianOperator (g i) x u)).symm

set_option maxHeartbeats 1000000 in
-- MFCQ identifies the primal critical cone while the parameterized projection gives the field.
/-- For a locally C² convex inequality system with MFCQ and CRCQ, the
Bouligand derivative of the projector solves the weighted projection VI
for every base multiplier. -/
theorem hasBouligandDerivativeAt_bestApprox_and_weighted_vi_of_local_c2
    {g : ι → E → ℝ} {z : E}
    (hgc : ∀ i, Continuous (g i)) (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (bestApprox (K g) z))
    (hM : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) g (bestApprox (K g) z))
    (hC : IsInequalityCRCQPoint g (bestApprox (K g) z)) :
    let P := bestApprox (K g)
    let x := P z
    HasBouligandDerivativeAt P (bouligandDerivative P z) z ∧
    (projectionMultiplierSet g z).Nonempty ∧
    ∀ l ∈ projectionMultiplierSet g z, ∀ d,
      IsVariationalInequalitySolution
        (fun u => projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 fun i => l i) u - d)
        0 0 (projectionCriticalCone (K g) z) (bouligandDerivative P z d) := by
  classical
  dsimp only
  let S := K g
  let P := bestApprox S
  let x := P z
  let G (i : ι) (q : E × E) := g i q.1
  let F (q : E × E) := q.1 - q.2
  let I := activeSet g x
  let a (i : ι) := gradient (g i) x
  have hS : S = ⋂ i, {y | g i y ≤ 0} := by ext y; simp [S, inequalityFeasible]
  have hcl : IsClosed S := hS ▸ isClosed_iInter fun i => isClosed_le (hgc i) continuous_const
  have hconv : Convex ℝ S := hS ▸ convex_iInter fun i => by simpa using (hcv i).convex_le 0
  have hne : S.Nonempty := ⟨x, hC.1⟩
  have hsol (p : E) : IsVariationalInequalitySolution (fun y => F (y, p)) 0 0 S (P p) := by
    rw [isVariationalInequalitySolution_zero_zero_iff]
    refine ⟨bestApprox_mem hne hcl hconv p, fun y hy => ?_⟩
    have h := inner_sub_bestApprox_le_zero hne hcl hconv p y hy
    change 0 ≤ ⟪P p - p, y - P p⟫
    rwa [show P p - p = -(p - P p) from (neg_sub _ _).symm, inner_neg_left, neg_nonneg]
  have hF : ContDiffAt ℝ 1 F (x, z) := contDiffAt_fst.sub contDiffAt_snd
  have hG (i : ι) : ContDiffAt ℝ 2 (G i) (x, z) := (hg i).comp (x, z) contDiffAt_fst
  have hd : ∃ d : E, ∀ i, G i (x, z) = 0 → ⟪partialGradient (G i) (x, z), d⟫ < 0 := by
    obtain ⟨_, _, d, _, hd⟩ := isMFCQPoint_iff_direction.mp hM
    exact ⟨d, fun i hi => by simpa only [partialGradient, inner_gradient_left] using hd i hi⟩
  have hMemb (l : EuclideanSpace ℝ ι) :
      l ∈ inequalityMultiplierSet I a (x - z) ↔ (fun i => l i) ∈ projectionMultiplierSet g z := by
    change ((∀ i, 0 ≤ l i) ∧ (∀ i ∉ I, l i = 0) ∧ x - z + ∑ i, l i • a i = 0) ↔
      ((∀ i, 0 ≤ l i) ∧ (∀ i ∉ I, l i = 0) ∧ ∑ i, l i • a i = z - x)
    rw [add_eq_zero_iff_eq_neg', neg_sub]
  have hG₁ : ∀ i, ContDiffAt ℝ 1 (G i) (x, z) := fun i => (hG i).of_le (by decide)
  obtain ⟨_, _, hμ⟩ := eventually_parametric_viInequalityMultipliers_close
    (g := G) (F := F) (hsol z) hG₁ hF.continuousAt hd
  have hn : (projectionMultiplierSet g z).Nonempty := by
    obtain ⟨l, hl⟩ := (hμ.self_of_nhds (hsol z)).1
    exact ⟨fun i => l i, (hMemb l).mp hl⟩
  have hD := hasBouligandDerivativeAt_bestApprox_of_mfcq_crcq_local_c2 hgc hcv hg hM hC
  refine ⟨hD, hn, fun l hl d => ?_⟩
  let l' : EuclideanSpace ℝ ι := WithLp.toLp 2 l
  have hParam (i : ι) : fderiv ℝ (G i) (x, z) (0, d) = 0 := by
    have hG' : HasFDerivAt (G i) ((fderiv ℝ (g i) x).comp (fst ℝ E E)) (x, z) := by
      change HasFDerivAt (g i ∘ Prod.fst) _ _
      exact ((hg i).differentiableAt (by decide)).hasFDerivAt.comp (x, z) hasFDerivAt_fst
    rw [hG'.fderiv]
    exact map_zero (fderiv ℝ (g i) x)
  have hOpt : l' ∈ directionalCriticalMultipliers I a
      (fun i => fderiv ℝ (G i) (x, z) (0, d)) (x - z) := by
    refine ⟨(hMemb l').mpr hl, ?_⟩
    intro μ _
    change ∑ i, μ i * fderiv ℝ (G i) (x, z) (0, d) ≤
      ∑ i, l' i * fderiv ℝ (G i) (x, z) (0, d)
    simp only [hParam, mul_zero, Finset.sum_const_zero, le_rfl]
  have hVI := theorem_5_4_10_all_optimal_multipliers_of_joint_crcq hF hG hd
    (hC.constant_parameter z) (hD.2 d) (Eventually.of_forall hsol) l' hOpt
  have hM₀ : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x := by
    have he : (fun (i : Fin 0) (_ : E) => i.elim0 : Fin 0 → E → ℝ) = fun _ _ => 0 :=
      funext fun i => i.elim0
    rwa [he] at hM
  have hT : directionalLinearizedFeasible I a (fun _ => 0) = posTangentConeAt S x := by
    rw [posTangentConeAt_inequalityFeasible_eq_of_isMFCQPoint (x := x)
      (fun i => (hg i).differentiableAt (by decide)) hM₀]
    ext u
    simp only [directionalLinearizedFeasible, I, a, mem_ofPred_eq, add_zero, inner_gradient_left]
  have hproj :
      directionalCriticalPrimalSet I a (fun _ => 0) (x - z) = projectionCriticalCone S z := by
    have hmin (u : E) (hu : u ∈ posTangentConeAt S x) : 0 ≤ ⟪x - z, u⟫ :=
      inner_nonneg_on_posTangentConeAt (fun y hy => by
        rw [show x - z = -(z - x) from (neg_sub _ _).symm, inner_neg_left, neg_nonneg]
        exact inner_sub_bestApprox_le_zero hne hcl hconv z y hy) hu
    have h0 : (0 : E) ∈ posTangentConeAt S x := by
      rw [← hT]
      intro i _
      simp
    unfold directionalCriticalPrimalSet projectionCriticalCone criticalConeAt
    rw [hT]
    ext u
    refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
    · have hh : ⟪x - z, u⟫ ≤ ⟪x - z, (0 : E)⟫ := h.2 h0
      change ⟪u, z - x⟫ = 0
      rw [real_inner_comm, show z - x = -(x - z) from (neg_sub _ _).symm,
        inner_neg_left, neg_eq_zero]
      exact le_antisymm (by simpa only [inner_zero_right] using hh) (hmin u h.1)
    · have hu : ⟪x - z, u⟫ = 0 := by
        have hh : ⟪u, z - x⟫ = 0 := h.2
        rwa [real_inner_comm, ← neg_sub, inner_neg_left, neg_eq_zero] at hh
      intro y hy
      change ⟪x - z, u⟫ ≤ ⟪x - z, y⟫
      exact hu ▸ hmin y hy
  have hField : (fun u : E => fderiv ℝ
      (fun q : E × E => F q + ∑ i, l' i • partialGradient (G i) q) (x, z) (u, d)) =
      fun u => projectionNewtonMetric g Finset.univ x (WithLp.toLp 2 fun i => l i) u - d :=
    funext fun u => derivative_projectionLagrangian hg l' u d
  change IsVariationalInequalitySolution (fun u : E => fderiv ℝ
      (fun q : E × E => F q + ∑ i, l' i • partialGradient (G i) q) (x, z) (u, d))
      0 0 (directionalCriticalPrimalSet I a (fun i => fderiv ℝ (G i) (x, z) (0, d)) (x - z))
      (bouligandDerivative P z d) at hVI
  rwa [hField, funext hParam, hproj] at hVI

end FacchineiPang.Chapter05
