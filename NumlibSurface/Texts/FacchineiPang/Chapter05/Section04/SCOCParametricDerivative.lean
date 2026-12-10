/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.ParametricBranch
import Numlib.Analysis.InnerProductSpace.Projection.ParametricSupport
import Numlib.Optimization.Constrained.DirectionalMultiplierInvariance
import Numlib.Topology.Degree.FiniteDimensional
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.ImplicitDirectionalAVI
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCNormalMap
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.StrongCoherentOrientation

/-!
# Directional derivatives under joint CRCQ and SCOC
-/

open Constrained Filter InnerProductSpace Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {ι : Type*} [Fintype ι] {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "Q" => E × P
local notation "M" => EuclideanSpace ℝ ι

set_option maxHeartbeats 1000000 in
-- Gradient ranges are compared on both the feasible neighborhood and the solution curve.
/-- Under joint CRCQ on feasible points, the directional AVI of **Theorem
5.4.10** of [facchinei2003finite] holds for every optimal directional
multiplier. The solution curve supplies the direction along which gradient
rank is used. -/
theorem theorem_5_4_10_all_optimal_multipliers_of_joint_crcq
    {g : ι → Q → ℝ} {F : Q → E} {u : P → E} {v : E} {p₀ dp : P}
    (hF : ContDiffAt ℝ 1 F (u p₀, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (u p₀, p₀))
    (hd : ∃ d : E, ∀ i, g i (u p₀, p₀) = 0 → ⟪partialGradient (g i) (u p₀, p₀), d⟫ < 0)
    (hC : IsJointInequalityCRCQPoint g (u p₀, p₀)) (hD : HasRightLineDerivAt u v p₀ dp)
    (hbranch : ∀ᶠ p in 𝓝 p₀, IsVariationalInequalitySolution (fun y => F (y, p)) 0 0
      (parametricInequalityFeasible g p) (u p)) :
    let I := {i | g i (u p₀, p₀) = 0}
    let a := fun i => partialGradient (g i) (u p₀, p₀)
    let b := fun i => fderiv ℝ (g i) (u p₀, p₀) (0, dp)
    ∀ μ ∈ directionalCriticalMultipliers I a b (F (u p₀, p₀)),
      IsVariationalInequalitySolution (fun z =>
        fderiv ℝ (fun q => F q + ∑ i, μ i • partialGradient (g i) q) (u p₀, p₀) (z, dp))
        0 0 (directionalCriticalPrimalSet I a b (F (u p₀, p₀))) v := by
  classical
  let q₀ : Q := (u p₀, p₀)
  let a (i : ι) := partialGradient (g i)
  let S : Set Q := {q | ∀ i, g i q ≤ 0}
  let p (t : ℝ) := p₀ + t • dp
  let q (t : ℝ) := (u (p t), p t)
  have hsol := hbranch.self_of_nhds
  have hdiff (i : ι) : DifferentiableAt ℝ (a i) q₀ :=
    (contDiffAt_partialGradient_one (hg i)).differentiableAt one_ne_zero
  have hp₀ : p 0 = p₀ := by simp [p]
  have hq₀ : q 0 = q₀ := by simp [q, hp₀, q₀]
  have hdp : HasDerivWithinAt p dp (Ici 0) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const dp).const_add p₀
    simpa only [id_eq, one_smul] using h.hasDerivWithinAt
  have hq : HasDerivWithinAt q (v, dp) (Ici 0) 0 := hD.prodMk hdp
  have hpt : Tendsto p (𝓝[≥] 0) (𝓝 p₀) := hp₀ ▸ hdp.continuousWithinAt.tendsto
  have hqt : Tendsto q (𝓝[≥] 0) (𝓝[S] q₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hq₀ ▸ hq.continuousWithinAt.tendsto, ?_⟩
    exact (hpt.eventually hbranch).mono fun t ht => ht.1
  dsimp only
  intro μ hμ
  obtain ⟨ell, hell, hVI⟩ := theorem_5_4_10_exists_optimal_multiplier hsol hF hg hd hD hbranch
  let I : Set ι := {i | 0 < ell i ∨ 0 < μ i}
  have hI : I ⊆ {i | g i q₀ = 0} := by
    intro i hi
    by_contra hn
    rcases hi with hi | hi
    · exact hi.ne' (hell.1.2.1 i hn)
    · exact hi.ne' (hμ.1.2.1 i hn)
  have hsub : (I.toFinset : Set ι) = I := Set.coe_toFinset I
  have hrank : ∀ᶠ w in 𝓝[S] q₀,
      Module.finrank ℝ (Submodule.span ℝ (range fun i : I => a i w)) =
      Module.finrank ℝ (Submodule.span ℝ (range fun i : I => a i q₀)) := by
    filter_upwards [hC.2] with w hw
    have hI' : (I.toFinset : Set ι) ⊆ {i | g i q₀ = 0} := by rwa [hsub]
    have hr := hw I.toFinset hI'
    change Module.finrank ℝ (Submodule.span ℝ (range fun i : (I.toFinset : Set ι) => a i w)) =
      Module.finrank ℝ (Submodule.span ℝ (range fun i : (I.toFinset : Set ι) => a i q₀)) at hr
    rwa [hsub] at hr
  obtain ⟨J, hJ, hind, hspan⟩ := exists_persistentGradientBasis_of_eventually_finrank_eq
    (l := 𝓝[S] q₀) nhdsWithin_le_nhds (fun i _ => (hdiff i).continuousAt) hrank
  exact (isDirectionalAVI_iff_of_persistentGradientBasis_along_curve
    (hF.differentiableAt one_ne_zero) hdiff hell hμ hq₀ hq
    ⟨J, hJ, hind, hqt.eventually hspan⟩).mp hVI

set_option maxHeartbeats 1000000 in
-- The joint Lagrangian Jacobian is restricted to the frozen primal slice.
/-- **Theorem 5.4.12(b)** of [facchinei2003finite]. Along a local solution
branch under joint CRCQ and SCOC, its directional derivative is the unique
solution of the sensitivity AVI of every extreme optimal multiplier. -/
theorem theorem_5_4_12_parametric_derivative_of_joint_crcq_scoc [DecidableEq ι]
    {g : ι → Q → ℝ} {F : Q → E} {u : P → E} {v : E} {p₀ dp : P}
    (hF : ContDiffAt ℝ 1 F (u p₀, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (u p₀, p₀))
    (hd : ∃ d : E, ∀ i, g i (u p₀, p₀) = 0 → ⟪partialGradient (g i) (u p₀, p₀), d⟫ < 0)
    (hC : IsJointInequalityCRCQPoint g (u p₀, p₀))
    (hS : definition_5_4_11 g F (u p₀) p₀) (hD : HasRightLineDerivAt u v p₀ dp)
    (hbranch : ∀ᶠ p in 𝓝 p₀, IsVariationalInequalitySolution (fun y => F (y, p)) 0 0
      (parametricInequalityFeasible g p) (u p)) :
    let I := {i | g i (u p₀, p₀) = 0}
    let a := fun i => partialGradient (g i) (u p₀, p₀)
    let b := fun i => fderiv ℝ (g i) (u p₀, p₀) (0, dp)
    ∀ μ ∈ directionalCriticalMultipliers I a b (F (u p₀, p₀)),
      μ ∈ extremePoints ℝ (inequalityMultiplierSet I a (F (u p₀, p₀))) → ∀ y,
        IsVariationalInequalitySolution (fun z =>
          fderiv ℝ (fun q => F q + ∑ i, μ i • partialGradient (g i) q) (u p₀, p₀) (z, dp))
          0 0 (directionalCriticalPrimalSet I a b (F (u p₀, p₀))) y ↔ y = v := by
  classical
  dsimp only
  intro μ hμ hμext y
  have hv := theorem_5_4_10_all_optimal_multipliers_of_joint_crcq hF hg hd hC hD hbranch μ hμ
  let x := u p₀
  let q₀ : Q := (x, p₀)
  let I := {i | g i q₀ = 0}
  let A := I.toFinset
  have hA : (A : Set ι) = I := Set.coe_toFinset I
  let a (i : ι) := partialGradient (g i) q₀
  let b (i : ι) := fderiv ℝ (g i) q₀ (0, dp)
  let L (l : M) (q : Q) := F q + ∑ i, l i • partialGradient (g i) q
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let B (l : M) := LinearMap.toMatrix e e (fderiv ℝ (fun z => L l (z, p₀)) x).toLinearMap
  have hS' : HasStrongCoherentOrientation I a (F q₀) B := hS
  have hJac (z : E) :
      (B μ).toEuclideanLin z = fderiv ℝ (L μ) q₀ (z, 0) := by
    have hL : DifferentiableAt ℝ (L μ) q₀ :=
      (hF.differentiableAt one_ne_zero).add (DifferentiableAt.fun_sum fun i _ =>
        ((contDiffAt_partialGradient_one (hg i)).differentiableAt one_ne_zero).const_smul (μ i))
    have hIn : HasFDerivAt (fun z : E => (z, p₀)) (ContinuousLinearMap.inl ℝ E P) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const p₀ x)
    have hSlice : HasFDerivAt (fun z => L μ (z, p₀))
        ((fderiv ℝ (L μ) q₀).comp (ContinuousLinearMap.inl ℝ E P)) x := by
      change HasFDerivAt (L μ ∘ fun z : E => (z, p₀)) _ x
      exact hL.hasFDerivAt.comp x hIn
    change (LinearMap.toMatrix e e (fderiv ℝ (fun z => L μ (z, p₀)) x).toLinearMap
      ).toEuclideanLin z = _
    rw [hSlice.fderiv, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
    rfl
  have he : (fun z => fderiv ℝ (L μ) q₀ (z, dp)) =
      fun z => fderiv ℝ (L μ) q₀ (0, dp) + (B μ).toEuclideanLin z := by
    funext z
    rw [hJac, ← map_add, Prod.mk_add_mk, zero_add, add_zero]
  have hn := theorem_5_4_12_directional_avi_unique_of_degree
    (BrouwerDegree.finiteDimensional E) A a b (F q₀) B μ
    (by rwa [hA]) (by rwa [hA]) (by rwa [hA]) (fderiv ℝ (L μ) q₀ (0, dp))
  rw [hA, ← he] at hn
  obtain ⟨w, _, huniq⟩ := hn
  exact ⟨fun hy => (huniq y hy).trans (huniq v hv).symm, fun h => h.symm ▸ hv⟩

end FacchineiPang.Chapter05
