/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.DirectionalVIConvergence
import Numlib.Optimization.Constrained.VICriticalCone
import Numlib.Analysis.Variational.Inequality.Complementarity

/-!
# Directional convergence for parameter-independent constraints
-/

open Complementarity Constrained ConvexAnalysis Filter InnerProductSpace Set Topology
open scoped RealInnerProductSpace Topology

namespace FacchineiPang.Chapter05

variable {ι : Type*} [Fintype ι] {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "M" => EuclideanSpace ℝ ι

set_option maxHeartbeats 800000 in
-- The proof identifies the geometric critical cone and rewrites the parameter derivatives.
/-- The first-order remainder limit of **Corollary 5.4.9(c)** of
[facchinei2003finite] for a constraint representation independent of
the parameter. The base parameter is used in the Lagrangian derivatives. -/
theorem corollary_5_4_9_fixed_constraints
    {g : ι → E → ℝ} {F : E × P → E} {x v : E} {p₀ dp : P} {N : Set E}
    {c : ℝ} (hc : 0 < c)
    (hsol : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 {y | ∀ i, g i y ≤ 0} x)
    (hF : ContDiffAt ℝ 1 F (x, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hd : ∃ d : E, ∀ i, g i x = 0 → ⟪gradient (g i) x, d⟫ < 0)
    (hex : ∀ᶠ t in 𝓝[>] (0 : ℝ), {y ∈ N |
      IsVariationalInequalitySolution (fun z => F (z, p₀ + t • dp)) 0 0
        {y | ∀ i, g i y ≤ 0} y}.Nonempty)
    (hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ N,
      IsVariationalInequalitySolution (fun z => F (z, p₀ + t • dp)) 0 0
        {y | ∀ i, g i y ≤ 0} y → ‖y - x‖ ≤ c * t)
    (huniq : ∀ ell ∈ inequalityMultiplierSet {i | g i x = 0}
        (fun i => gradient (g i) x) (F (x, p₀)), ∀ w,
      Complementarity.IsSolution (criticalConeAt {y | ∀ i, g i y ≤ 0} x (-F (x, p₀)))
        (fun z => fderiv ℝ F (x, p₀) (0, dp) +
          fderiv ℝ (fun q => F (q, p₀) + ∑ i, ell i • gradient (g i) q) x z) w → w = v) :
    Tendsto (fun t => sSup ((fun y => ‖y - x - t • v‖ / t) '' {y ∈ N |
      IsVariationalInequalitySolution (fun z => F (z, p₀ + t • dp)) 0 0
        {y | ∀ i, g i y ≤ 0} y})) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let G (i : ι) (q : E × P) := g i q.1
  let K := {y : E | ∀ i, g i y ≤ 0}
  let C := criticalConeAt K x (-F (x, p₀))
  let I := {i | g i x = 0}
  let a := fun i => gradient (g i) x
  have hG (i : ι) : ContDiffAt ℝ 2 (G i) (x, p₀) := (hg i).comp _ contDiffAt_fst
  have hgrad (i : ι) (q : E × P) : partialGradient (G i) q = gradient (g i) q.1 := rfl
  have hb (i : ι) : fderiv ℝ (G i) (x, p₀) (0, dp) = 0 := by
    have hg' : HasFDerivAt (G i)
        ((fderiv ℝ (g i) x).comp (ContinuousLinearMap.fst ℝ E P)) (x, p₀) :=
      ((hg i).differentiableAt (by norm_num)).hasFDerivAt.comp (x, p₀) hasFDerivAt_fst
    rw [hg'.fderiv]
    change (fderiv ℝ (g i) x) 0 = 0
    exact map_zero _
  have hgd (i : ι) := (hg i).differentiableAt (by norm_num)
  let h : Fin 0 → E → ℝ := Fin.elim0
  have hK : Constrained.feasible h g = K := by
    ext y
    rw [Constrained.mem_feasible]
    exact ⟨And.right, fun h => ⟨fun i => Fin.elim0 i, h⟩⟩
  have hM : IsMFCQPoint h g x := by
    obtain ⟨d, hd⟩ := hd
    refine isMFCQPoint_iff_direction.mpr
      ⟨hK.symm ▸ hsol.1, linearIndependent_empty_type, d, fun i => Fin.elim0 i, ?_⟩
    intro i hi
    rw [← inner_gradient_left]
    exact hd i hi
  have hA := hM.isAbadiePoint (fun i => Fin.elim0 i) hgd
  have hTan : ∀ w : E, w ∈ posTangentConeAt K x ↔ ∀ i ∈ I, ⟪a i, w⟫ ≤ 0 := by
    intro w
    rw [← hK, hA.2, mem_linearizationCone_iff]
    simp [a, I, activeSet, ← inner_gradient_left]
  refine corollary_5_4_9_of_unique_directional_avi (g := G) hc hsol hF hG hd hex
    (hbound.mono fun _ hh y hy => hh y hy.1 hy.2) ?_
  dsimp only
  intro ell hell w hw
  have hell' : ell ∈ inequalityMultiplierSet I a (F (x, p₀)) := hell.1
  have hC : directionalCriticalPrimalSet I a (fun _ => 0) (F (x, p₀)) = C := by
    let S := directionalLinearizedFeasible I a (fun _ => 0)
    have hS (y : E) : y ∈ S ↔ ∀ i ∈ I, ⟪a i, y⟫ ≤ 0 := by
      simp [S, directionalLinearizedFeasible]
    have hnonneg (y : E) (hy : y ∈ S) : 0 ≤ ⟪F (x, p₀), y⟫ := by
      have hs := congrArg (fun z : E => ⟪z, y⟫) hell'.2.2
      simp only [inner_add_left, sum_inner, real_inner_smul_left, inner_zero_left] at hs
      have hb : ∑ i, ell i * ⟪a i, y⟫ ≤ 0 := Finset.sum_nonpos fun i _ => by
        by_cases hi : i ∈ I
        · exact mul_nonpos_of_nonneg_of_nonpos (hell'.1 i) ((hS y).mp hy i hi)
        · simp [hell'.2.1 i hi]
      linarith
    ext y
    change (y ∈ S ∧ IsMinOn (fun z => ⟪F (x, p₀), z⟫) S y) ↔ y ∈ C
    rw [show y ∈ C ↔ (∀ i ∈ I, ⟪a i, y⟫ ≤ 0) ∧ ⟪F (x, p₀), y⟫ = 0 by
      dsimp only [C]
      rw [mem_criticalConeAt, hTan, inner_neg_right, neg_eq_zero, real_inner_comm]]
    rw [← hS y]
    refine and_congr_right fun hy => ⟨fun ht => ?_, fun hh => ?_⟩
    · have hz : (0 : E) ∈ S := (hS 0).mpr (by simp)
      exact le_antisymm (by simpa using isMinOn_iff.mp ht 0 hz) (hnonneg y hy)
    · exact isMinOn_iff.mpr fun z hz => hh.trans_le (hnonneg z hz)
  have hzero : (0 : E) ∈ C := by
    dsimp only [C]
    rw [mem_criticalConeAt, hTan]
    simp
  have hCone : ConvexAnalysis.IsCone C := by
    intro r hr z hz
    dsimp only [C] at hz ⊢
    rw [mem_criticalConeAt, hTan] at hz ⊢
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos hr.le (hz.1 i hi)
    · rw [real_inner_smul_left, hz.2, mul_zero]
  let L (q : E) := ∑ i, ell i • gradient (g i) q
  have hLd : DifferentiableAt ℝ L x := by
    apply DifferentiableAt.fun_sum
    intro i _
    exact ((toDual ℝ E).symm.differentiableAt.comp x
      (((hg i).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)).const_smul (ell i)
  have hDeriv : fderiv ℝ (fun q => F q + ∑ i, ell i • partialGradient (G i) q) (x, p₀) =
      fderiv ℝ F (x, p₀) + (fderiv ℝ L x).comp (ContinuousLinearMap.fst ℝ E P) := by
    have hLcomp : HasFDerivAt (L ∘ Prod.fst)
        ((fderiv ℝ L x).comp (ContinuousLinearMap.fst ℝ E P)) (x, p₀) :=
      hLd.hasFDerivAt.comp (x, p₀) hasFDerivAt_fst
    have he : (fun q => F q + ∑ i, ell i • partialGradient (G i) q) =
        F + L ∘ Prod.fst := by
      funext q
      exact rfl
    rw [he]
    exact ((hF.differentiableAt one_ne_zero).hasFDerivAt.add hLcomp).fderiv
  have hPrimalDeriv : fderiv ℝ (fun q => F (q, p₀) + L q) x =
      (fderiv ℝ F (x, p₀)).comp (ContinuousLinearMap.inl ℝ E P) + fderiv ℝ L x :=
    ((((hF.differentiableAt one_ne_zero).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const p₀ x))).add hLd.hasFDerivAt).fderiv)
  have hEq : (fun z : E =>
      fderiv ℝ (fun q => F q + ∑ i, ell i • partialGradient (G i) q) (x, p₀) (z, dp)) =
      (fun z : E => fderiv ℝ F (x, p₀) (0, dp) + fderiv ℝ (fun q => F (q, p₀) + L q) x z) := by
    funext z
    rw [hDeriv, hPrimalDeriv, add_apply, add_apply]
    have he : (fderiv ℝ F (x, p₀)) (z, dp) =
        (fderiv ℝ F (x, p₀)) (z, 0) + (fderiv ℝ F (x, p₀)) (0, dp) := by
      rw [← map_add]
      simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    change (fderiv ℝ F (x, p₀)) (z, dp) + (fderiv ℝ L x) z =
      (fderiv ℝ F (x, p₀)) (0, dp) +
        ((fderiv ℝ F (x, p₀)) (z, 0) + (fderiv ℝ L x) z)
    rw [he]
    abel
  apply huniq ell hell' w
  apply (isVariationalInequalitySolution_iff hCone hzero).mp
  rw [hEq] at hw
  simp only [hb] at hw
  change IsVariationalInequalitySolution _ 0 0 (directionalCriticalPrimalSet I a
    (fun _ => 0) (F (x, p₀))) w at hw
  rw [hC] at hw
  exact hw

end FacchineiPang.Chapter05
