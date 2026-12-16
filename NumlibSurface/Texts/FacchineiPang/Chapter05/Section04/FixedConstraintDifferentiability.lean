/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.FixedConstraintCriticalSet
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.ConeDirectionalDifferentiability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.ParametricSCOC

/-!
# Differentiability of the SCOC solution branch with fixed constraints
-/

open Constrained ContinuousLinearMap ConvexAnalysis Filter Set Topology

namespace FacchineiPang.Chapter05

variable {n m k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "Q" => E × P
local notation "M" => EuclideanSpace ℝ (Fin k)

/-- Corollary 5.4.14 with the range condition on the primal Lagrangian
Jacobian of an extreme base multiplier. Under this condition the actual
locally unique PC¹ branch is Fréchet differentiable precisely when its
critical cone is a subspace, equivalently when the base solution is
nondegenerate. -/
theorem corollary_5_4_14_fixed_constraints_of_lagrangian_range
    {g : Fin k → E → ℝ} {F : Q → E} {x : E} {p₀ : P}
    (hcv : ∀ i, ConvexOn ℝ univ (g i)) (hF : ContDiffAt ℝ 1 F (x, p₀))
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hx : IsVariationalInequalitySolution (fun y ↦ F (y, p₀)) 0 0 (inequalityFeasible g) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) ↦ 0) g x)
    (hC : IsInequalityCRCQPoint g x)
    (hS : definition_5_4_11 (fun i (q : Q) ↦ g i q.1) F x p₀)
    (ell : M)
    (hell : ell ∈ extremePoints ℝ (inequalityMultiplierSet (activeSet g x)
      (fun i ↦ gradient (g i) x) (F (x, p₀))))
    (hRange : ∀ w ∈ criticalConeAt (inequalityFeasible g) x (-F (x, p₀)),
      fderiv ℝ (fun y ↦ F (y, p₀) + ∑ i, ell i • gradient (g i) y) x w ∈
        Set.range (fderiv ℝ (fun p ↦ F (x, p)) p₀)) :
    ∃ (u : P → E) (W : Set P) (q : ℕ) (branches : Fin q → P → E),
      IsOpen W ∧ p₀ ∈ W ∧ u p₀ = x ∧ IsPiecewiseC1WithOn u branches W ∧
      (∀ᶠ p in 𝓝 p₀,
        IsVariationalInequalitySolution (fun y ↦ F (y, p)) 0 0 (inequalityFeasible g) (u p)) ∧
      (∀ᶠ z : Q in 𝓝 (x, p₀),
        IsVariationalInequalitySolution (fun y ↦ F (y, z.2)) 0 0 (inequalityFeasible g) z.1 ↔
          z.1 = u z.2) ∧
      (DifferentiableAt ℝ u p₀ ↔ ∃ S : Submodule ℝ E,
        criticalConeAt (inequalityFeasible g) x (-F (x, p₀)) = (S : Set E)) ∧
      (DifferentiableAt ℝ u p₀ ↔
        IsNondegenerateVISolution (inequalityFeasible g) (fun y ↦ F (y, p₀)) x) := by
  let G (i : Fin k) (z : Q) := g i z.1
  let H (z : Q) := F z + ∑ i, ell i • partialGradient (G i) z
  let L := fderiv ℝ (fun y ↦ F (y, p₀) + ∑ i, ell i • gradient (g i) y) x
  let B := fderiv ℝ (fun p ↦ F (x, p)) p₀
  have hG (i : Fin k) : ContDiffAt ℝ 2 (G i) (x, p₀) :=
    (hg i).comp (x, p₀) contDiffAt_fst
  have hM' : IsMFCQPoint (fun (i : Fin 0) (_ : E) ↦ i.elim0) g x := by
    have he : (fun (i : Fin 0) (_ : E) ↦ i.elim0 : Fin 0 → E → ℝ) = fun _ _ ↦ 0 :=
      funext fun i ↦ i.elim0
    rwa [he]
  obtain ⟨_, u, W, s, charts, hW, hpW, hu₀, huPC, hbranch, huniq, huB, hAVI⟩ :=
    theorem_5_4_12 (g := G) (fun _ i ↦ hcv i) hF hG hx hM'
      (hC.constant_parameter p₀) hS
  have hK : Convex ℝ (inequalityFeasible g) := by
    have he : inequalityFeasible g = ⋂ i, {y | g i y ≤ 0} := by
      ext y
      simp [inequalityFeasible]
    rw [he]
    exact convex_iInter fun i ↦ by simpa using (hcv i).convex_le 0
  have hGparam (i : Fin k) (d : P) : fderiv ℝ (G i) (x, p₀) (0, d) = 0 := by
    have h : HasFDerivAt (G i)
        ((fderiv ℝ (g i) x).comp (ContinuousLinearMap.fst ℝ E P)) (x, p₀) :=
      ((hg i).differentiableAt (by norm_num)).hasFDerivAt.comp (x, p₀)
        (ContinuousLinearMap.fst ℝ E P).hasFDerivAt
    rw [h.fderiv]
    change fderiv ℝ (g i) x 0 = 0
    exact map_zero _
  have hH : HasFDerivAt H (fderiv ℝ H (x, p₀)) (x, p₀) := by
    exact ((hF.differentiableAt_one).fun_add (DifferentiableAt.fun_sum fun i _ ↦
      ((contDiffAt_partialGradient_one (hG i)).differentiableAt one_ne_zero).const_smul
        (ell i))).hasFDerivAt
  have hprimal (w : E) : fderiv ℝ H (x, p₀) (w, 0) = L w := by
    have hIn : HasFDerivAt (fun y : E ↦ (y, p₀)) (ContinuousLinearMap.inl ℝ E P) x :=
      hasFDerivAt_prodMk_left x p₀
    have hd : HasFDerivAt (H ∘ (fun y : E ↦ (y, p₀)))
        ((fderiv ℝ H (x, p₀)).comp (ContinuousLinearMap.inl ℝ E P)) x :=
      HasFDerivAt.comp (f := fun y : E ↦ (y, p₀)) (g := H) x hH hIn
    exact congrArg (fun D : E →L[ℝ] E ↦ D w) hd.fderiv.symm
  have hparam (d : P) : fderiv ℝ H (x, p₀) (0, d) = B d := by
    have hf₀ : HasFDerivAt (fun p ↦ F (x, p))
        ((fderiv ℝ F (x, p₀)).comp (ContinuousLinearMap.inr ℝ E P)) p₀ :=
      hF.differentiableAt_one.hasFDerivAt.comp p₀ (hasFDerivAt_prodMk_right x p₀)
    have hd : HasFDerivAt (fun p ↦ H (x, p)) B p₀ :=
      hf₀.differentiableAt.hasFDerivAt.add_const (∑ i, ell i • gradient (g i) x)
    have he : HasFDerivAt (fun p ↦ H (x, p))
        ((fderiv ℝ H (x, p₀)).comp (ContinuousLinearMap.inr ℝ E P)) p₀ :=
      hH.comp p₀ (hasFDerivAt_prodMk_right x p₀)
    exact congrArg (fun D : P →L[ℝ] E ↦ D d) (he.fderiv.symm.trans hd.fderiv)
  have hSplit (w : E) (d : P) : fderiv ℝ H (x, p₀) (w, d) = B d + L w := by
    have he : (w, d) = ((0, d) : Q) + (w, 0) := by simp
    rw [he, map_add, hparam, hprimal]
  let I := activeSet g x
  let a := fun i ↦ gradient (g i) x
  let C₀ := criticalConeAt (inequalityFeasible g) x (-F (x, p₀))
  obtain ⟨C, hC₀⟩ := exists_pointedCone_eq_criticalConeAt hK hx.1 (-F (x, p₀))
  have hCrit : directionalCriticalPrimalSet I a (fun _ ↦ 0) (F (x, p₀)) = C₀ :=
    directionalCriticalPrimalSet_zero_eq_criticalConeAt (g := g) (F := fun y ↦ F (y, p₀))
      (x := x) (fun i ↦ (hg i).differentiableAt (by norm_num)) hM hx
  have hOpt : ell ∈ directionalCriticalMultipliers I a (fun _ ↦ 0) (F (x, p₀)) := by
    refine ⟨extremePoints_subset hell, fun μ _ ↦ ?_⟩
    simp
  have hModel (d : P) (w : E) :
      IsVariationalInequalitySolution (fun z ↦ B d + L z) 0 0 (C : Set E) w ↔
        w = bouligandDerivative u p₀ d := by
    specialize hAVI d
    dsimp only at hAVI
    change ∀ μ ∈ directionalCriticalMultipliers I a
      (fun i ↦ fderiv ℝ (G i) (x, p₀) (0, d)) (F (x, p₀)),
      μ ∈ extremePoints ℝ (inequalityMultiplierSet I a (F (x, p₀))) →
      ∀ y, IsVariationalInequalitySolution
        (fun z ↦ fderiv ℝ (fun q ↦ F q + ∑ i, μ i • partialGradient (G i) q) (x, p₀) (z, d))
        0 0 (directionalCriticalPrimalSet I a (fun i ↦ fderiv ℝ (G i) (x, p₀) (0, d))
          (F (x, p₀))) y ↔ y = bouligandDerivative u p₀ d at hAVI
    simp only [hGparam] at hAVI
    have hm := hAVI ell hOpt hell w
    change IsVariationalInequalitySolution (fun z ↦ fderiv ℝ H (x, p₀) (z, d))
      0 0 (directionalCriticalPrimalSet I a (fun _ ↦ 0) (F (x, p₀))) w ↔ _ at hm
    rw [funext (fun z ↦ hSplit z d), hCrit] at hm
    change IsVariationalInequalitySolution (fun z ↦ B d + L z) 0 0
      (criticalConeAt (inequalityFeasible g) x (-F (x, p₀))) w ↔ _ at hm
    rwa [hC₀] at hm
  refine ⟨u, W, s, charts, hW, hpW, hu₀, huPC, hbranch, huniq, ?_⟩
  exact corollary_5_4_14_of_lagrangian_range (K := inequalityFeasible g)
    (F := fun y ↦ F (y, p₀)) (x := x) (p := p₀) (u := u) (D := bouligandDerivative u p₀)
    hK hx huB C hC₀.symm L.toLinearMap B.toLinearMap
    (fun w hw ↦ hRange w (hC₀.symm ▸ hw)) (fun d ↦
      ⟨(hModel d _).mpr rfl, fun w ↦ (hModel d w).mp⟩)

end FacchineiPang.Chapter05
