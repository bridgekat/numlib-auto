/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.ContDiff.LocalExtension
import Numlib.Analysis.Variational.Inequality.Sensitivity.NormalStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.CriticalBasisStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCSmoothStability

/-!
# The directional strong stability criterion under LICQ
-/

open AffineVI Constrained ConvexAnalysis Filter Optimization Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => EuclideanSpace ℝ (Fin m)
local notation "h0" => (fun (_ : Fin 0) (_ : E) => (0 : ℝ))

private theorem activeGradients_linearIndependent
    {g : Fin m → E → ℝ} {x : E} (h : IsLICQPoint h0 g x) :
    LinearIndependent ℝ (fun i : activeSet g x => gradient (g i) x) :=
  h.2.comp Sum.inr Sum.inr_injective

private theorem inequalityCRCQ_of_licq {g : Fin m → E → ℝ} {x : E}
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) (hL : IsLICQPoint h0 g x) :
    IsInequalityCRCQPoint g x := by
  have hFeas : x ∈ inequalityFeasible g := (mem_feasible.mp hL.1).2
  have hn : Tendsto (fun y (i : activeSet g x) => gradient (g i) y)
      (𝓝[inequalityFeasible g] x) (𝓝 (fun i => gradient (g i) x)) := by
    exact tendsto_pi_nhds.mpr fun i =>
      (hasFDerivAt_gradient_hessianOperator (hg i)).continuousAt.continuousWithinAt
  refine ⟨hFeas, ?_⟩
  filter_upwards [hn.eventually (activeGradients_linearIndependent hL).eventually] with y hy J hJ
  let e (i : J) : activeSet g x := ⟨i, hJ i.2⟩
  have he : Function.Injective e := fun _ _ h =>
    Subtype.ext (congrArg (fun i : activeSet g x => (i : Fin m)) h)
  have hy' : LinearIndependent ℝ (fun i : J => gradient (g i) y) := hy.comp e he
  have hx' : LinearIndependent ℝ (fun i : J => gradient (g i) x) :=
    (activeGradients_linearIndependent hL).comp e he
  rw [finrank_span_eq_card hy', finrank_span_eq_card hx']

private theorem exists_activeGradient_values {g : Fin m → E → ℝ} {x : E}
    (h : LinearIndependent ℝ (fun i : activeSet g x => gradient (g i) x))
    (b : activeSet g x → ℝ) : ∃ d : E, ∀ i : activeSet g x, ⟪d, gradient (g i) x⟫ = b i := by
  classical
  let := Fintype.ofFinite (activeSet g x)
  let U := EuclideanSpace ℝ (activeSet g x)
  let a (i : activeSet g x) := gradient (g i) x
  let T : U →ₗ[ℝ] E := ∑ i, (EuclideanSpace.proj i).toLinearMap.smulRight (a i)
  have hT (l : U) : T l = ∑ i, l i • a i := by
    simp [T]
    rfl
  have hi : Function.Injective T := by
    intro l l' he
    apply PiLp.ext
    intro j
    rw [hT, hT] at he
    have hs : ∑ i : activeSet g x, (l i - l' i) • a i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, he, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h _ hs j)
  have hR : T.adjoint.range = ⊤ := by
    rw [← LinearMap.orthogonal_ker, LinearMap.ker_eq_bot.mpr hi]
    exact Submodule.bot_orthogonal_eq_top
  obtain ⟨d, hd⟩ := LinearMap.range_eq_top.mp hR (WithLp.toLp 2 b)
  refine ⟨d, fun i => ?_⟩
  have hsingle : T (EuclideanSpace.single i 1) = a i := by
    rw [hT, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [EuclideanSpace.single, hj]
    · simp
  have he := T.adjoint_inner_left (EuclideanSpace.single i 1) d
  have hcoord : ⟪(WithLp.toLp 2 b : U), (EuclideanSpace.single i 1 : U)⟫ = b i := by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [hd, hsingle, hcoord] at he
  exact he.symm

private theorem inequalityMultiplierSet_eq_of_licq {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (h : LinearIndependent ℝ (fun i : activeSet g x => gradient (g i) x))
    {ell μ : M}
    (hEll : ell ∈ inequalityMultiplierSet (activeSet g x) (fun i => gradient (g i) x) (F x))
    (hMu : μ ∈ inequalityMultiplierSet (activeSet g x) (fun i => gradient (g i) x) (F x)) :
    ell = μ := by
  classical
  let := Fintype.ofFinite (activeSet g x)
  have he := hEll.2.2.trans hMu.2.2.symm
  have hsum : (∑ i, (ell i - μ i) • gradient (g i) x) = 0 := by
    rw [add_right_inj] at he
    simp only [sub_smul, Finset.sum_sub_distrib, he, sub_self]
  have hrestrict :
      ∑ i : activeSet g x, (ell i - μ i) • gradient (g i) x = 0 := by
    let I := Finset.univ.filter fun i => i ∈ activeSet g x
    have hI : (I : Set (Fin m)) = activeSet g x := by ext i; simp [I]
    let e : I ≃ activeSet g x := Equiv.subtypeEquiv (Equiv.refl (Fin m)) fun i => by
      change i ∈ (I : Set (Fin m)) ↔ i ∈ activeSet g x
      rw [hI]
    rw [← e.bijective.sum_comp (fun i : activeSet g x => (ell i - μ i) • gradient (g i) x)]
    change (∑ i : I, (ell i - μ i) • gradient (g i) x) = 0
    rw [Finset.sum_coe_sort I (fun i => (ell i - μ i) • gradient (g i) x)]
    rw [Finset.sum_subset (Finset.subset_univ I) (f := fun i => (ell i - μ i) • gradient (g i) x)
      (fun i _ hi => by
        have hi' : i ∉ activeSet g x := by simpa [I] using hi
        rw [hEll.2.1 i hi', hMu.2.1 i hi', sub_self, zero_smul])]
    exact hsum
  apply PiLp.ext
  intro i
  by_cases hi : i ∈ activeSet g x
  · exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h _ hrestrict ⟨i, hi⟩)
  · rw [hEll.2.1 i hi, hMu.2.1 i hi]

private theorem isCriticalConeGradientBasis_of_isSCOCBlock_of_licq
    {F : E → E} {g : Fin m → E → ℝ} {x : E} {ell : M} {J : Finset (Fin m)}
    (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hL : IsLICQPoint h0 g x)
    (hJ : isSCOCBlock (activeSet g x) (fun i => gradient (g i) x) (F x) J ell) :
    IsCriticalConeGradientBasis g x (criticalConeAt (inequalityFeasible g) x (-F x)) J := by
  classical
  have hFset : feasible h0 g = inequalityFeasible g := by
    ext y
    simp [mem_feasible, inequalityFeasible]
  have hKKT : IsVIKKTPoint F h0 g x 0 (fun i => ell i) := by
    rw [isVIKKTPoint_iff]
    refine ⟨hL.1, ?_, hJ.2.2.1.1, fun i => ?_⟩
    · simpa [vectorLagrangian] using hJ.2.2.1.2.2
    · by_cases hi : i ∈ activeSet g x
      · rw [mem_activeSet.mp hi, mul_zero]
      · rw [hJ.2.2.1.2.1 i hi, zero_mul]
  have hc := criticalConeAt_eq_criticalCone_of_isVIKKTPoint
    (hL.isMFCQPoint.isAbadiePoint (fun i => i.elim0) hg) hKKT
  rw [hFset] at hc
  let b (i : activeSet g x) : ℝ := if (i : Fin m) ∈ J then 0 else -1
  obtain ⟨v, hv⟩ := exists_activeGradient_values (activeGradients_linearIndependent hL) b
  have hgrad (i : Fin m) (hi : i ∈ activeSet g x) :
      fderiv ℝ (g i) x v = if i ∈ J then 0 else -1 := by
    rw [← inner_gradient_left, real_inner_comm]
    exact hv ⟨i, hi⟩
  have hvC : v ∈ criticalConeAt (inequalityFeasible g) x (-F x) := by
    rw [hc, Constrained.mem_criticalCone]
    refine ⟨fun i => i.elim0, fun i hi hl => ?_, fun i hi _ => ?_⟩
    · have hiJ : i ∈ J := by
        by_contra hn
        exact hl.ne' (hJ.2.2.2 i hn)
      rw [hgrad i hi, ite_eq_left hiJ]
    · rw [hgrad i hi]
      split_ifs <;> norm_num
  have hT : {i ∈ activeSet g x | ⟪v, gradient (g i) x⟫ = 0} = J := by
    ext i
    constructor
    · rintro ⟨hi, he⟩
      have hv' := hv ⟨i, hi⟩
      change ⟪v, gradient (g i) x⟫ = if i ∈ J then 0 else -1 at hv'
      by_contra hn
      rw [he, ite_eq_right (show i ∉ J from hn)] at hv'
      norm_num at hv'
    · intro hi
      have hi' := hJ.1 hi
      refine ⟨hi', ?_⟩
      have hv' := hv ⟨i, hi'⟩
      change ⟪v, gradient (g i) x⟫ = if i ∈ J then 0 else -1 at hv'
      exact hv'.trans (ite_eq_left hi)
  refine ⟨v, hvC, ?_, hJ.2.1, ?_⟩
  · change (J : Set (Fin m)) ⊆ {i ∈ activeSet g x | ⟪v, gradient (g i) x⟫ = 0}
    rw [hT]
  · change _ = Submodule.span ℝ
      ((fun i => gradient (g i) x) '' {i ∈ activeSet g x | ⟪v, gradient (g i) x⟫ = 0})
    rw [hT]

/-- Under LICQ, the directional inverse criterion of **Theorem 5.3.24**
of [facchinei2003finite] is equivalent to strong stability of the original
VI. Every supported projection block is a realized critical face basis. -/
theorem theorem_5_3_24_a_iff_d_of_licq
    (d : BrouwerDegree E) {F : E → E} {g : Fin m → E → ℝ} {x : E}
    (hFc : ContinuousOn F (inequalityFeasible g)) (hF : ContDiffAt ℝ 1 F x)
    (hgc : ∀ i, Continuous (g i)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hL : IsLICQPoint h0 g x) :
    IsVIStronglyStableSolution (inequalityFeasible g) F x ↔ Function.Injective
      (bouligandDerivative (variationalInequalityNormalMap (inequalityFeasible g) F)
        (x - F x)) := by
  have hM := hL.isMFCQPoint
  have hCRC := inequalityCRCQ_of_licq hg hL
  obtain ⟨hab, hbc, hcd⟩ := theorem_5_3_24_of_mfcq_crcq d hFc hF hgc hg hcv hx hM hCRC
  refine ⟨fun h => (hcd.mp (hbc.mp (hab.mp h))).1, fun hi => ?_⟩
  obtain ⟨ell, hell, σ, hσ, hsign⟩ :=
    (theorem_5_3_24_i_iff_injective_directional_model d hF hgc hg hcv hx hM hCRC).mp hi
  have hgd (i : Fin m) := (hg i).differentiableAt (by decide)
  have hSCOC : HasStrongCoherentOrientation (activeSet g x) (fun i => gradient (g i) x)
      (F x) (fixedInequalityLagrangianJacobian F g x) := by
    refine ⟨σ, hσ, fun J μ hJ => ?_⟩
    have he := inequalityMultiplierSet_eq_of_licq (activeGradients_linearIndependent hL)
      hell hJ.2.2.1
    subst μ
    exact hsign J (isCriticalConeGradientBasis_of_isSCOCBlock_of_licq hgd hL hJ)
  obtain ⟨F', hF', hEq⟩ := hF.exists_contDiff_eventuallyEq
  have hEx := hEq.eq_of_nhds
  have hx' : IsVariationalInequalitySolution F' 0 0 (inequalityFeasible g) x := by
    have h := isVariationalInequalitySolution_zero_zero_iff.mp hx
    exact isVariationalInequalitySolution_zero_zero_iff.mpr
      ⟨h.1, fun y hy => hEx.symm ▸ h.2 y hy⟩
  have hJac : fixedInequalityLagrangianJacobian F' g x =
      fixedInequalityLagrangianJacobian F g x := by
    funext μ
    unfold fixedInequalityLagrangianJacobian
    have he : (fun y => F' y + ∑ j, μ j • gradient (g j) y) =ᶠ[𝓝 x]
        (fun y => F y + ∑ j, μ j • gradient (g j) y) := by
      filter_upwards [hEq] with y hy
      rw [hy]
    rw [he.fderiv_eq]
  have hSCOC' : HasStrongCoherentOrientation (activeSet g x) (fun i => gradient (g i) x)
      (F' x) (fixedInequalityLagrangianJacobian F' g x) := by rw [hEx, hJac]; exact hSCOC
  have hs := theorem_5_4_12_strongly_stable_of_mfcq_crcq_scoc_of_local_c2 d hF'.continuous
    hF'.contDiffAt hgc hg hcv hx' hM hCRC hSCOC'
  exact IsVIStronglyRegularSolution.isVIStronglyStableSolution_of_eventuallyEq hF'.continuous
    (hs.isVIStronglyRegularSolution hF'.continuous) hEq

end FacchineiPang.Chapter05
