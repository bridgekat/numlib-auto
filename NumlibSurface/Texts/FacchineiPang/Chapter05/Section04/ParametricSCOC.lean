/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCParametricSensitivity

/-!
# Parametric strong stability and sensitivity with local smoothness
-/

open Constrained Filter InnerProductSpace Metric Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {n m k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "Q" => E × P
local notation "K" => parametricInequalityFeasible

/-- **Theorem 5.4.12** of [facchinei2003finite] under joint CRCQ, with
differentiability assumed only near the reference primal and parameter
pair. A continuous extension is used only for the fixed-slice stability
proof. -/
theorem theorem_5_4_12
    {g : Fin k → Q → ℝ} {F : Q → E} {x : E} {p₀ : P}
    (hcv : ∀ p j, ConvexOn ℝ univ (fun y => g j (y, p)))
    (hF : ContDiffAt ℝ 1 F (x, p₀))
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K g p₀) x)
    (hM : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) (fun i y => g i (y, p₀)) x)
    (hC : IsJointInequalityCRCQPoint g (x, p₀)) (hS : definition_5_4_11 g F x p₀) :
    IsVIStronglyStableSolution (K g p₀) (fun y => F (y, p₀)) x ∧
    ∃ (u : P → E) (W : Set P) (k' : ℕ) (B : Fin k' → P → E),
      IsOpen W ∧ p₀ ∈ W ∧ u p₀ = x ∧ IsPiecewiseC1WithOn u B W ∧
      (∀ᶠ p in 𝓝 p₀, IsVariationalInequalitySolution (fun y => F (y, p)) 0 0 (K g p) (u p)) ∧
      (∀ᶠ q : Q in 𝓝 (x, p₀),
        IsVariationalInequalitySolution (fun y => F (y, q.2)) 0 0 (K g q.2) q.1 ↔ q.1 = u q.2) ∧
      HasBouligandDerivativeAt u (bouligandDerivative u p₀) p₀ ∧
      ∀ dp : P,
        let I := {i | g i (x, p₀) = 0}
        let a := fun i => partialGradient (g i) (x, p₀)
        let b := fun i => fderiv ℝ (g i) (x, p₀) (0, dp)
        ∀ μ ∈ directionalCriticalMultipliers I a b (F (x, p₀)),
          μ ∈ extremePoints ℝ (inequalityMultiplierSet I a (F (x, p₀))) → ∀ y,
            IsVariationalInequalitySolution (fun z =>
              fderiv ℝ (fun q => F q + ∑ i, μ i • partialGradient (g i) q) (x, p₀) (z, dp))
              0 0 (directionalCriticalPrimalSet I a b (F (x, p₀))) y ↔
                y = bouligandDerivative u p₀ dp := by
  let F₀ (y : E) := F (y, p₀)
  have hF₀ : ContDiffAt ℝ 1 F₀ x :=
    hF.comp x (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hF₀.eventually (by decide))
  let C := closedBall x (r / 2)
  let R := bestApprox C
  have hCc : Convex ℝ C := convex_closedBall _ _
  have hCn : C.Nonempty := ⟨x, mem_closedBall_self (half_pos hr).le⟩
  have hCcl : IsClosed C := isClosed_closedBall
  have hRC (y : E) : R y ∈ C := bestApprox_mem hCn hCcl hCc y
  have hRx {y : E} (hy : y ∈ C) : R y = y := bestApprox_eq_self_of_mem hCc hy
  have hRc : Continuous R := (lipschitzWith_bestApprox hCn hCcl hCc).continuous
  let F' (w : Q) := F (R w.1, w.2)
  have hFc : ContinuousOn F₀ C := by
    intro y hy
    have hdiff : ContDiffAt ℝ 1 F₀ y := hball (closedBall_subset_ball (half_lt_self hr) hy)
    exact hdiff.continuousAt.continuousWithinAt
  have hFc' : Continuous (fun y : E => F' (y, p₀)) := hFc.comp_continuous hRc hRC
  have hCN : ∀ᶠ y : E in 𝓝 x, y ∈ C := closedBall_mem_nhds x (half_pos hr)
  have hEq₀ : (fun y : E => F' (y, p₀)) =ᶠ[𝓝 x] F₀ :=
    hCN.mono fun y hy => by simp only [F', F₀, hRx hy]
  have hfst : Tendsto (Prod.fst : Q → E) (𝓝 (x, p₀)) (𝓝 x) := continuous_fst.continuousAt
  have hEq : F' =ᶠ[𝓝 (x, p₀)] F :=
    (hfst.eventually hCN).mono fun w hw => by simp only [F', hRx hw, Prod.eta]
  have hbase : F' (x, p₀) = F (x, p₀) := hEq.self_of_nhds
  have hConcept (w : Q) (hw : F' w = F w) :
      IsVariationalInequalitySolution (fun y => F' (y, w.2)) 0 0 (K g w.2) w.1 ↔
        IsVariationalInequalitySolution (fun y => F (y, w.2)) 0 0 (K g w.2) w.1 := by
    simp only [isVariationalInequalitySolution_zero_zero_iff]
    change (w.1 ∈ K g w.2 ∧ ∀ y ∈ K g w.2, 0 ≤ ⟪F' w, y - w.1⟫) ↔
      (w.1 ∈ K g w.2 ∧ ∀ y ∈ K g w.2, 0 ≤ ⟪F w, y - w.1⟫)
    rw [hw]
  have hl (μ : EuclideanSpace ℝ (Fin k)) :
      (fun y : E => F' (y, p₀) + ∑ i, μ i • partialGradient (g i) (y, p₀)) =ᶠ[𝓝 x]
        (fun y : E => F (y, p₀) + ∑ i, μ i • partialGradient (g i) (y, p₀)) :=
    hEq₀.mono fun y hy => congrArg (fun v : E => v + ∑ i, μ i • partialGradient (g i) (y, p₀)) hy
  have hS' : definition_5_4_11 g F' x p₀ := by
    unfold definition_5_4_11 at hS ⊢
    have he (μ : EuclideanSpace ℝ (Fin k)) := (hl μ).fderiv_eq (𝕜 := ℝ)
    simpa only [hbase, he] using hS
  obtain ⟨hs, u, W, s, B, hW, hpW, hu₀, huPC, hbranch, huniq, hD, hAvi⟩ :=
    theorem_5_4_12_of_joint_crcq_scoc hcv hFc' (hF.congr_of_eventuallyEq hEq) hg
      ((hConcept (x, p₀) hbase).mpr hx) hM hC hS'
  have hStable := (hs.isVIStronglyRegularSolution hFc'
    ).isVIStronglyStableSolution_of_eventuallyEq hFc' hEq₀
  have huC := (huPC.1.1 p₀ hpW).continuousAt (hW.mem_nhds hpW)
  have huT : Tendsto (fun p : P => (u p, p)) (𝓝 p₀) (𝓝 (x, p₀)) := by
    simpa only [hu₀, id_eq] using (huC.prodMk continuous_id.continuousAt).tendsto
  have hbranch' : ∀ᶠ p in 𝓝 p₀,
      IsVariationalInequalitySolution (fun y => F (y, p)) 0 0 (K g p) (u p) := by
    filter_upwards [hbranch, huT.eventually hEq] with p hp he
    exact (hConcept (u p, p) he).mp hp
  have huniq' : ∀ᶠ q : Q in 𝓝 (x, p₀),
      IsVariationalInequalitySolution (fun y => F (y, q.2)) 0 0 (K g q.2) q.1 ↔ q.1 = u q.2 := by
    filter_upwards [huniq, hEq] with q hq he
    exact (hConcept q he).symm.trans hq
  have hDer (μ : EuclideanSpace ℝ (Fin k)) :
      fderiv ℝ (fun w : Q => F' w + ∑ i, μ i • partialGradient (g i) w) (x, p₀) =
        fderiv ℝ (fun w : Q => F w + ∑ i, μ i • partialGradient (g i) w) (x, p₀) :=
    (hEq.add (EventuallyEq.refl _ _)).fderiv_eq
  exact ⟨hStable, u, W, s, B, hW, hpW, hu₀, huPC, hbranch', huniq', hD,
    by simpa only [hbase, hDer] using hAvi⟩

end FacchineiPang.Chapter05
