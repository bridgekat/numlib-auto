/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedQ1Velocity
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedNavierStokesExistence
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesRectanglePoissonCorrection
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PlanarSolenoidalTests
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StabilizedGalerkinForms
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StokesHomogeneousFirstOrder

/-! # Failure of the estimator-only bound for unresolved rectangular forcing -/

namespace ElmanSilvesterWathen.Chapter08

section UnresolvedVolumeForce

open Chapter01 Chapter03 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D

variable {D : Opens V} {I : Type*}
  (M : PoissonRectangleQ1Mesh D I) (B : Finset (I × Fin 4))
  (hI : M.triangulation.InteriorEdgesSubset)
  (X : Submodule ℝ (StokesVelocity D))

local notation "U" => StokesVelocity D
local notation "P" => StokesPressure D
local notation "Γ" => stokesBoundaryTrace D (M.triangulation.traceFamily hI) univ
local notation "S" => solenoidalVelocitySpace D Γ
local notation "C°[" i "]" => PoissonRectangle.cell (M.cells i)
local notation "Q[" i "]" =>
  poissonRectangleBubbleSpace (M.cells i) (poissonRectangleActiveBubbleSides B i)

private abbrev bodyForceComponent (j : Fin 2) : U →L[ℝ] P :=
  (SobolevMultiIndex.fnL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 D volume).comp
    (PiLp.proj 2 (fun _ : Fin 2 => H[1,D]) j)

private theorem bodyForceComponent_eq (u : U) (j : Fin 2) :
    bodyForceComponent j u = weakDeriv (u j) 0 := rfl

private def restrictedMomentumLoad (j : Fin 2) : P →L[ℝ] X →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ X P ℝ).flip ((bodyForceComponent j).comp X.subtypeL)).comp
    (innerSL ℝ)


/-- Arbitrarily small volume forces can annihilate all discrete velocity
tests and all cell Poisson bubble tests, while doing positive work on a
homogeneous weakly solenoidal velocity. -/
theorem exists_small_force_vanishing_on_rectangle_tests [Finite I] [FiniteDimensional ℝ X]
    (hD : (D : Set V).Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : Fin 2 → P, (∀ j, ‖f j‖ < δ) ∧
      (∀ v : X, navierStokesLoad D f v = 0) ∧
      (∀ i j (v : Q[i]), Elliptic.load C°[i] (poissonRectangleCellResidual M (f j) i) v = 0) ∧
      ∃ z : S, 0 < navierStokesLoad D f z := by
  let : Fintype I := Fintype.ofFinite I
  let global (j : Fin 2) : S →L[ℝ] X →L[ℝ] ℝ :=
    (restrictedMomentumLoad X j).comp ((bodyForceComponent j).comp (Submodule.subtypeL S))
  let localLoad (i : I) (j : Fin 2) : S →L[ℝ] Q[i] →L[ℝ] ℝ :=
    (Elliptic.loadL C°[i] Q[i]).comp
      ((Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl)).comp
        ((bodyForceComponent j).comp (Submodule.subtypeL S)))
  let L₀ : S →ₗ[ℝ] (X →L[ℝ] ℝ) := (∑ j, global j).toLinearMap
  let L₁ : S →ₗ[ℝ] (∀ i, Fin 2 → Q[i] →L[ℝ] ℝ) :=
    LinearMap.pi fun i => LinearMap.pi fun j => (localLoad i j).toLinearMap
  let L := L₀.prod L₁
  obtain ⟨z, hz, hsmall, hL⟩ :=
    exists_small_solenoidalVelocity_mem_ker M.triangulation hI hD L hδ
  let f (j : Fin 2) := bodyForceComponent j (z : U)
  have hL₀ : L₀ z = 0 := congrArg Prod.fst hL
  have hL₁ : L₁ z = 0 := congrArg Prod.snd hL
  refine ⟨f, ?_, ?_, ?_, z, ?_⟩
  · intro j
    rw [show f j = weakDeriv ((z : U) j) 0 from bodyForceComponent_eq (z : U) j]
    exact ((norm_weakDeriv_le _ _).trans (PiLp.norm_apply_le (z : U) j)).trans_lt hsmall
  · intro v
    have hv : (∑ j, global j) z v = 0 :=
      congrArg (fun a : X →L[ℝ] ℝ => a v) hL₀
    have he (j : Fin 2) : global j z v = Elliptic.load D (f j) ((v : U) j) := rfl
    simpa only [navierStokesLoad, sum_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, he] using hv
  · intro i j v
    have hv := congrArg (fun a : ∀ i, Fin 2 → Q[i] →L[ℝ] ℝ => a i j v) hL₁
    change Elliptic.load C°[i] (poissonRectangleCellResidual M (f j) i) v = 0 at hv
    exact hv
  · have hform : navierStokesLoad D f z = ∑ j, ‖f j‖ ^ 2 := by
      simp only [navierStokesLoad, sum_apply, ContinuousLinearMap.comp_apply,
        PiLp.proj_apply, Elliptic.load_apply_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ⟪f j, f j⟫_ℝ = ‖f j‖ ^ 2
      exact real_inner_self_eq_norm_sq _
    rw [hform]
    apply lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    intro h
    have hf (j : Fin 2) : f j = 0 := by
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖f j‖)).1 h.symm j
        (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
    apply hz
    apply Subtype.ext
    apply PiLp.ext
    intro j
    apply SobolevMultiIndex.fnL_injective
    exact hf j

/-- Nonzero work on a homogeneous solenoidal test excludes zero velocity
from the solutions of the continuous momentum equation for this force. -/
theorem weakNavierStokes_velocity_ne_zero_of_positive_solenoidal_load
    (E : NavierStokesL4Embedding D) {ν : ℝ} {f : Fin 2 → P}
    {u : U} {p : P}
    (hu : IsWeakNavierStokes D E Γ 0 ν f u p)
    (h : ∃ z : S, 0 < navierStokesLoad D f z) : u ≠ 0 := by
  rintro rfl
  obtain ⟨z, hz⟩ := h
  have hzero := hu.momentum_on_solenoidal D E z
  simp [hzero.symm] at hz

end
end UnresolvedVolumeForce

section FittedMeshCounterexample

open Chapter01 Chapter03 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D

variable {D : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh D I)
  (R : PoissonRectangleSideRefinement M)

local notation "U" => StokesVelocity D
local notation "P" => StokesPressure D
local notation "C°[" i "]" => PoissonRectangle.cell (M.cells i)
local notation "Q[" B "," i "]" =>
  poissonRectangleBubbleSpace (M.cells i) (poissonRectangleActiveBubbleSides B i)

omit [Fintype I] in
private theorem cellResiduals_zero_fields (ν : ℝ) (f : Fin 2 → P) (i : I) :
    (navierStokesRectangleCellResiduals M ν f 0 0 i).1 =
        (fun j => poissonRectangleCellResidual M (f j) i) ∧
      (navierStokesRectangleCellResiduals M ν f 0 0 i).2 = 0 := by
  unfold navierStokesRectangleCellResiduals
  have hv : stokesVelocityOfH2 C°[i] 0 = 0 := by
    apply PiLp.ext
    intro j
    change (toLowerOrderL ℝ (basisFun (Fin 2) ℝ).toBasis 2 C°[i] volume
      (by decide : (1 : ℕ) ≤ 2)) 0 = (0 : H[1,C°[i]])
    exact map_zero _
  constructor
  · funext j
    apply Lp.ext
    refine (navierStokesCellResiduals_momentum_ae _ _ _ _ _ _).trans ?_
    have hfn (j : Fin 2) : fn ((0 : Fin 2 → H[2,C°[i]]) j) =ᵐ[volume.restrict (C°[i] : Set V)] 0 :=
      SobolevMultiIndex.fn_zero
    have hL : (sobolevLaplacianL C°[i] ((0 : Fin 2 → H[2,C°[i]]) j) : V → ℝ)
        =ᵐ[volume.restrict (C°[i] : Set V)] 0 := by
      rw [Pi.zero_apply, map_zero]
      exact Lp.coeFn_zero ℝ 2 _
    have hp : (weakDeriv (0 : H[1,C°[i]]) (MultiIndexLE.single j) : V → ℝ)
        =ᵐ[volume.restrict (C°[i] : Set V)] 0 := by
      change ((weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 C°[i] volume
        (MultiIndexLE.single j) 0 : StokesPressure C°[i]) : V → ℝ) =ᵐ[_] _
      rw [map_zero]
      exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [ae_all_iff.2 hfn, hL, hp] with x hx hLx hpx
    simp only [Pi.zero_apply] at hLx hpx
    have hfnx : fn (0 : H[2,C°[i]]) x = 0 := hx 0
    simp only [Pi.zero_apply, hfnx, hLx, zero_mul, mul_zero, Finset.sum_const_zero,
      sub_zero, add_zero, hpx]
  · change stokesDivergence C°[i] (stokesVelocityOfH2 C°[i] 0) = 0
    rw [hv, map_zero]

/-- The physical rectangular implicit estimator vanishes at zero discrete
velocity and pressure once the force annihilates the local Poisson tests. -/
theorem navierStokesRectangleImplicitEstimator_zero_of_load_annihilation
    (B : Finset (I × Fin 4)) {ν : ℝ} (hν : 0 < ν) (f : Fin 2 → P)
    (hf : ∀ i j (v : Q[B,i]), Elliptic.load C°[i] (poissonRectangleCellResidual M (f j) i) v = 0) :
    navierStokesRectangleImplicitEstimator M R B hν f 0 0 0 = 0 := by
  have hcorr (i : I) (j : Fin 2) :
      navierStokesRectangleLocalPoissonCorrection M R B hν f 0 0 0 i j = 0 := by
    have hload (j : Fin 2) (v : Q[B,i]) :
        navierStokesLocalPoissonLoad (navierStokesRectangleTraceFamily M i) ((M.cells i).edge)
          (navierStokesRectangleCellResiduals M ν f 0 0 i).1
          (navierStokesRectangleLocalPoissonSideData M R B ν 0 0 0 i) j v = 0 := by
      rw [navierStokesRectangleLocalPoissonLoad_apply M R B]
      rw [(cellResiduals_zero_fields M ν f i).1]
      have hzero (a : Fin 4) : (∫ x,
          navierStokesRectangleSideResidual M R ν (M.measurableSet_essentialSides B)
            0 0 0 j (i, a) x * poissonRectangleBubbleRep (M.cells i)
              (poissonRectangleActiveBubbleSides B i) v x ∂poissonRectangleSideMeasure M (i, a)) =
          0 := by
        rw [navierStokesRectangleSideResidual_zero_fields M R ν
          (M.measurableSet_essentialSides B) j (i, a)]
        apply integral_eq_zero_of_ae
        filter_upwards [Lp.coeFn_zero ℝ 2 (poissonRectangleSideMeasure M (i, a))] with x hx
        change ((0 : Lp ℝ 2 (poissonRectangleSideMeasure M (i, a))) : V → ℝ) x * _ = 0
        rw [show ((0 : Lp ℝ 2 (poissonRectangleSideMeasure M (i, a))) : V → ℝ) x =
          0 from hx, zero_mul]
      simp only [hzero, Finset.sum_const_zero, sub_zero]
      rw [← hf i j v, Elliptic.load_apply]
      exact integral_congr_ae ((fn_poissonRectangleBubbleRep (M.cells i)
        (poissonRectangleActiveBubbleSides B i) v).symm.mono (fun x hx =>
          congrArg (poissonRectangleCellResidual M (f j) i x * ·) hx))
    obtain ⟨e, he, heuniq⟩ := existsUnique_navierStokesRectangleLocalPoissonCorrection M R B hν
      f 0 0 0 i
    have he0 : IsLocalNavierStokesPoissonCorrection (navierStokesRectangleTraceFamily M i)
        ((M.cells i).edge) (navierStokesRectangleCellResiduals M ν f 0 0 i).1
        (navierStokesRectangleLocalPoissonSideData M R B ν 0 0 0 i) ν _ (0 : Fin 2 → Q[B,i]) := by
      intro k v
      rw [hload]
      simp only [Pi.zero_apply, Submodule.coe_zero, map_zero, zero_apply, mul_zero]
    have hu := heuniq _ (navierStokesRectangleLocalPoissonCorrection_spec M R B hν f 0 0 0 i)
    exact congrFun (hu.trans (heuniq _ he0).symm) j
  apply sq_eq_zero_iff.mp
  rw [navierStokesRectangleImplicitEstimator, navierStokesPoissonEstimator_sq]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [hcorr, (cellResiduals_zero_fields M ν f i).2, Submodule.coe_zero, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  have hg : gradNorm (0 : H[1,C°[i]]) = 0 :=
    le_antisymm ((gradNorm_le_norm _).trans_eq norm_zero) (gradNorm_nonneg _)
  simp [hg]

variable (hI : M.triangulation.InteriorEdgesSubset)

local notation "Γ" => stokesBoundaryTrace D (M.triangulation.traceFamily hI) univ
local notation "KΓ" => LinearMap.ker (ContinuousLinearMap.toLinearMap Γ)
local notation "X" => stokesRectangleQ1VelocityTestSpace M R hI
local notation "B" => poissonRectangleDirichletSides M R

set_option maxHeartbeats 4500000 in
-- The three physical formulations use distinct global and local Sobolev carriers.
/-- On a fitted rectangular enclosure, arbitrarily small physical volume
forces can give zero stabilized discrete velocity, pressure, and implicit
estimator, with strictly positive physical error for every continuous weak
solution. The continuous existence assumption specifies the class of flows
to which the counterexample is applied. -/
theorem proposition_8_9_estimator_only_counterexample {J : Type*} [Fintype J]
    [IsFiniteMeasure (volume.restrict (D : Set V))]
    (A : StokesRectangleMacroelementPartition (J := J) M R)
    (E : NavierStokesL4Embedding D) (hD : (D : Set V).Nonempty)
    (hzero : KΓ ≤ stokesZeroBoundaryVelocity D) {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ)
    (hsolve : ∀ f : Fin 2 → P, (∀ j, ‖f j‖ < δ) →
      ∃ u : U, ∃ p : stokesMeanZeroPressure D, IsWeakNavierStokes D E Γ 0 ν f u p) :
    ∃ f : Fin 2 → P, ∃ u : U, ∃ p : stokesMeanZeroPressure D, (∀ j, ‖f j‖ < δ) ∧
      IsWeakNavierStokes D E Γ 0 ν f u p ∧
      IsIdeallyStabilizedNavierStokes D E X (stokesRectanglePZeroMeanZero M) A ν 0
        (navierStokesLoad D f) 0 0 ∧
      navierStokesRectangleImplicitEstimator M R B hν f 0 0 0 = 0 ∧
      0 < stokesVelocityGradientNorm u + ‖p‖ := by
  let : FiniteDimensional ℝ X := finiteDimensional_stokesRectangleQ1VelocityTestSpace M R hI
  obtain ⟨f, hf, hdisc, hlocal, hwork⟩ :=
    exists_small_force_vanishing_on_rectangle_tests M B hI X hD hδ
  obtain ⟨u, p, hweak⟩ := hsolve f hf
  refine ⟨f, u, p, hf, hweak, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v
    simp [hdisc v]
  · intro q
    simp
  · exact navierStokesRectangleImplicitEstimator_zero_of_load_annihilation M R B hν f hlocal
  · have hu := weakNavierStokes_velocity_ne_zero_of_positive_solenoidal_load M hI E hweak hwork
    have hmem : u ∈ KΓ := hweak.1
    have hn : ‖(⟨u, hmem⟩ : KΓ)‖ ≠ 0 :=
      norm_ne_zero_iff.2 (fun h => hu (congrArg Subtype.val h))
    obtain ⟨c, hc, hform⟩ :=
      stokesVelocityForm_coercive_of_zeroTraceComponents M.triangulation.isBounded KΓ
        (fun v => hzero v.property)
    have hp : 0 < stokesVelocityForm D u u :=
      (mul_pos hc (sq_pos_of_ne_zero hn)).trans_le (hform ⟨u, hmem⟩)
    have hg : 0 < stokesVelocityGradientNorm u := by
      rw [stokesVelocityGradientNorm, Real.sqrt_pos]
      simpa only [stokesVelocityForm_apply, Elliptic.dirichletForm_self_eq_gradNorm_sq] using hp
    exact hg.trans_le (le_add_of_nonneg_right (norm_nonneg _))

end
end FittedMeshCounterexample

section SmallDataCounterexample

open Chapter01 Chapter03 MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "V" => FlowSpace 2

private theorem navierStokesLoad_norm_le_sum {D : Opens V} (f : Fin 2 → StokesPressure D) :
    ‖navierStokesLoad D f‖ ≤ ∑ j, ‖f j‖ := by
  apply (navierStokesLoad D f).opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  simp only [navierStokesLoad, sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Elliptic.load_apply_inner]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (norm_weakDeriv_le _ _).trans (PiLp.norm_apply_le v j)

variable {D : Opens V} {I J : Type*} [Fintype I] [Fintype J]
  [IsFiniteMeasure (volume.restrict (D : Set V))]
  (M : PoissonRectangleQ1Mesh D I) (R : PoissonRectangleSideRefinement M)
  (hI : M.triangulation.InteriorEdgesSubset)

local notation "U" => StokesVelocity D
local notation "P" => StokesPressure D
local notation "Γ" => stokesBoundaryTrace D (M.triangulation.traceFamily hI) univ
local notation "KΓ" => LinearMap.ker (ContinuousLinearMap.toLinearMap Γ)
local notation "S" => solenoidalVelocitySpace D Γ
local notation "X" => stokesRectangleQ1VelocityTestSpace M R hI
local notation "B" => poissonRectangleDirichletSides M R

set_option maxHeartbeats 5000000 in
-- The force norm uses the gradient energy on the closed solenoidal space.
/-- **Proposition 8.9** needs a force resolution hypothesis for its estimator-only
bound. On a fitted rectangular enclosure with compact embedding and a bounded
divergence lift, arbitrarily small data in the norm of Eq. (8.17) give positive
continuous error with a zero stabilized discrete pair and a zero implicit
estimator. -/
theorem proposition_8_9_estimator_only_counterexample_of_divergenceLift
    (A : StokesRectangleMacroelementPartition (J := J) M R)
    (E : NavierStokesL4Embedding D) (hE : IsCompactOperator E.toL4)
    (hD : (D : Set V).Nonempty)
    (hzero : KΓ ≤ stokesZeroBoundaryVelocity D)
    {L : ℝ} (hL : 0 < L)
    (hlift : ∀ q : stokesMeanZeroPressure D, ∃ v : stokesZeroBoundaryVelocity D,
      stokesDivergence D v = q ∧ ‖v‖ ≤ L * ‖q‖)
    {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    ∃ f : Fin 2 → P, ∃ u : U, ∃ p : stokesMeanZeroPressure D,
      solenoidalForceNorm D Γ (navierStokesLoad D f) < ε ∧
      IsWeakNavierStokes D E Γ 0 ν f u p ∧
      IsIdeallyStabilizedNavierStokes D E X (stokesRectanglePZeroMeanZero M) A ν 0
        (navierStokesLoad D f) 0 0 ∧
      navierStokesRectangleImplicitEstimator M R B hν f 0 0 0 = 0 ∧
      0 < stokesVelocityGradientNorm u + ‖p‖ := by
  obtain ⟨α, hα, ha⟩ :=
    stokesVelocityForm_coercive_of_zeroTraceComponents M.triangulation.isBounded
      KΓ (fun v => hzero v.property)
  let C := (Real.sqrt α)⁻¹
  have hC : 0 < C := inv_pos.2 (Real.sqrt_pos.2 hα)
  let δ := ε / (2 * C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hsolve (f : Fin 2 → P) (_hf : ∀ j, ‖f j‖ < δ) :
      ∃ u : U, ∃ p : stokesMeanZeroPressure D, IsWeakNavierStokes D E Γ 0 ν f u p := by
    obtain ⟨u, p, hu, _⟩ := enclosedNavierStokes_exists_of_divergenceLift
      (M.triangulation.traceFamily hI) E hE M.triangulation.isBounded hzero hL hlift hν
      (navierStokesLoad D f)
    exact ⟨u, p, hu⟩
  obtain ⟨f, u, p, hf, hweak, hdisc, hη, he⟩ :=
    proposition_8_9_estimator_only_counterexample M R hI A E hD hzero hν hδ hsolve
  refine ⟨f, u, p, ?_, hweak, hdisc, hη, he⟩
  let ℓ := navierStokesLoad D f
  have hα' (v : S) : α * ‖v‖ ^ 2 ≤ stokesVelocityForm D v v := ha ⟨v, v.property.1⟩
  have hF := (solenoidalForceNorm_isLeast D Γ ℓ hα hα').2
  have hCG (v : S) : ‖v‖ ≤ C * navierStokesVelocityGradientNorm D v := by
    have hsq : α * ‖v‖ ^ 2 ≤ navierStokesVelocityGradientNorm D v ^ 2 := by
      have heq := hα' v
      rw [navierStokesVelocityGradientNorm,
        Real.sq_sqrt (stokesVelocityForm_self_nonneg D v)]
      exact heq
    have hG : 0 ≤ navierStokesVelocityGradientNorm D v := Real.sqrt_nonneg _
    have h := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg α) (norm_nonneg v)) hG).mp (by
      simpa only [mul_pow, Real.sq_sqrt hα.le] using hsq)
    change ‖v‖ ≤ (Real.sqrt α)⁻¹ * navierStokesVelocityGradientNorm D v
    rw [← div_eq_inv_mul, le_div_iff₀ (Real.sqrt_pos.2 hα), mul_comm]
    exact h
  have hF' : solenoidalForceNorm D Γ ℓ ≤ ‖ℓ‖ * C := hF ⟨by positivity, fun v => by
    calc
      |ℓ v| ≤ ‖ℓ‖ * ‖v‖ := by
        simpa only [Real.norm_eq_abs, Submodule.norm_coe] using ℓ.le_opNorm (v : U)
      _ ≤ ‖ℓ‖ * (C * navierStokesVelocityGradientNorm D v) :=
        mul_le_mul_of_nonneg_left (hCG v) (norm_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm⟩
  have hℓ : ‖ℓ‖ < 2 * δ := (navierStokesLoad_norm_le_sum f).trans_lt (by
    rw [Fin.sum_univ_two, two_mul]
    exact add_lt_add (hf 0) (hf 1))
  refine hF'.trans_lt ((mul_lt_mul_of_pos_right hℓ hC).trans_eq ?_)
  dsimp [δ]
  field_simp

end
end SmallDataCounterexample

end ElmanSilvesterWathen.Chapter08
