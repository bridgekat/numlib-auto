/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.PoiseuilleReproduction
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.RectangularQ2Q1Approximation

/-!
# Elman, Silvester and Wathen, Chapter 3: Exact Taylor–Hood reproduction of square Poiseuille flow

This module accompanies Chapter 3 of [elman2014finite]. On the square with the Poiseuille inlet and
wall data and zero outlet traction, exact tensor interpolation gives the physical velocity lift. The
continuous bilinear pressure takes the outlet-determined constant, and the mixed Galerkin velocity
correction is zero. Every discrete solve with positive B-stability gives this pair.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal ContDiff

noncomputable section

local notation "V" => FlowSpace 2
local notation "S" => squareStokesDomain
local notation "U" => StokesVelocity S
local notation "P" => StokesPressure S
local notation "μS" => volume.restrict (S : Set V)
local notation "Γ" => poiseuilleOutletᶜ
local notation "tr" => stokesBoundaryTrace S squareStokesTraceFamily Γ
local notation "Q1L2" =>
  ContinuousLinearMap.toLinearMap
    (fnL ℝ (OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)) 1 2 S volume)
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

set_option maxHeartbeats 9000000 in
-- Exact reproduction uses both the physical trace and the assembled tensor class.
/-- **Remark 3.9** of [elman2014finite]. On the square with the Poiseuille
inlet and wall data and zero outlet traction, exact tensor interpolation
gives the physical velocity lift. The continuous bilinear pressure takes
the outlet-determined constant, and the mixed Galerkin velocity correction
is zero. Every discrete solve with positive B-stability gives this pair. -/
theorem remark_3_9 {I : Type*} [Finite I] (M : PoissonRectangleQ1Mesh S I)
    (X : Submodule ℝ U) [FiniteDimensional ℝ X] (hX : X ≤ (tr).ker) :
    let Q := M.q1Space.map Q1L2
    let u := stokesRectangleQ2VelocityInterpolant M (fun j x => poiseuilleVelocity x j)
    ∃ p : Q, (∀ j : Fin 2, fn (u j) =ᵐ[μS] fun x => poiseuilleVelocity x j) ∧
      ((p : P) : V → ℝ) =ᵐ[μS] poiseuillePressure ∧
      (∀ j : Fin 2, (tr u j : V → ℝ) =ᵐ[squareStokesArclength.restrict Γ]
        fun x => poiseuilleData.wallVelocity x j) ∧
      mixedStokesGalerkin S 0 u (0 : X) p ∧
      ∀ {γ : ℝ}, 0 < γ → stokesBStability S X Q γ →
        ∀ z : StokesDiscretePair S X Q, mixedStokesGalerkin S 0 u z.fst z.snd →
          z.fst = 0 ∧ z.snd = p := by
  intro Q u
  have hclass : IsClassicalStokesSolution (StokesSurface.ofBoundaryData squareStokesBoundaryData)
      poiseuilleOutlet poiseuilleData.wallVelocity poiseuilleData.traction
      poiseuilleVelocity poiseuillePressure := by
    rw [squareStokesBoundaryData_surface]
    exact example_3_1_1
  have hUreg : ∀ j : Fin 2, ContDiff ℝ ∞ (fun x : V => poiseuilleVelocity x j) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have h : ContDiff ℝ ∞ (fun x : V => 1 - (x 1) ^ 2) :=
        contDiff_const.sub ((EuclideanSpace.proj (1 : Fin 2) : V →L[ℝ] ℝ).contDiff.pow 2)
      simpa only [poiseuilleVelocity, planeVector_zero_coord] using h
    · simpa only [poiseuilleVelocity, planeVector_one_coord] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : V => (0 : ℝ)))
  have hPreg : ContDiff ℝ ∞ poiseuillePressure := by
    unfold poiseuillePressure
    fun_prop
  obtain ⟨p₁, hp₁⟩ := SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 1) (p := 2)
    squareStokesBoundaryData.isBounded hPreg
  have hU (j : Fin 2) := SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 2) (p := 2)
    squareStokesBoundaryData.isBounded (hUreg j)
  choose u₂ hu₂ using hU
  let u₁ := stokesVelocityOfH2 S u₂
  let p := weakDeriv p₁ 0
  have hu₁ (j : Fin 2) : fn (u₁ j) =ᵐ[μS] fun x => poiseuilleVelocity x j := hu₂ j
  have htrace (j : Fin 2) : (tr u₁ j : V → ℝ) =ᵐ[squareStokesArclength.restrict Γ]
      fun x => poiseuilleData.wallVelocity x j := by
    rw [stokesBoundaryTrace_apply]
    refine (poissonBoundaryTrace_ae_eq squareStokesTraceFamily Γ (u₁ j)).trans ?_
    refine Filter.EventuallyEq.trans (ae_restrict_of_ae
      (squareStokesTraceFamily.traceL_ae_eq 2 ENNReal.ofNat_ne_top
        (u₁ j) _ (hu₁ j) (hUreg j).continuous.continuousOn)) ?_
    exact hclass.essential.mono fun x hx => congrArg (fun v : V => v j) hx
  let s : StokesBoundaryValues (squareStokesArclength.restrict Γᶜ) := 0
  have hs (j : Fin 2) : (s j : V → ℝ) =ᵐ[squareStokesArclength.restrict poiseuilleOutlet]
      fun x => poiseuilleData.traction x j := by
    have he : squareStokesArclength.restrict Γᶜ =
        squareStokesArclength.restrict poiseuilleOutlet := by rw [compl_compl]
    rw [← he]
    change ((0 : Lp ℝ 2 (squareStokesArclength.restrict Γᶜ)) : V → ℝ) =ᵐ[
      squareStokesArclength.restrict Γᶜ] (0 : V → ℝ)
    exact Lp.coeFn_zero ℝ 2 _
  have hweak := stokesClassicalSolutionImpliesWeak S squareStokesTraceFamily
    hclass hu₂ hp₁ (wD := tr u₁) (sN := s) htrace hs
  have hu : u₁ = u := by
    apply PiLp.ext
    intro j
    apply ext_of_fn_ae_eq
    let f : V → ℝ := fun x => poiseuilleVelocity x j
    have hglued : M.tensorGlued G₂ f =ᵐ[μS] f := by
      filter_upwards [ae_restrict_mem (S).isOpen.measurableSet] with x hx
      obtain ⟨t, ht⟩ := mem_iUnion.mp (M.triangulation.subset_iUnion_closedK hx)
      rw [M.tensorGlued_on_cell G₂ f (M.owner t) (M.triangle_in_cell t ht),
        PoissonRectangleNodalGrid.evenlySpaced_two_axis, poiseuilleVelocity_q2]
    exact (hu₁ j).trans (hglued.symm.trans (M.fn_tensorInterp G₂ f).symm)
  have hpFlow : (p : V → ℝ) =ᵐ[μS] (poiseuilleFlow 1 (2 * 1)).2 := by
    change fn p₁ =ᵐ[μS] (poiseuilleFlow 1 (2 * 1)).2
    have hpressure : (poiseuilleFlow 1 (2 * 1)).2 = poiseuillePressure := by
      funext x
      unfold poiseuilleFlow poiseuillePressure
      ring
    rwa [hpressure]
  have hpQ : p ∈ Q := (poiseuille_representable_q2q1 M 1 u₁ p hu₁ hpFlow).2
  let q : Q := ⟨p, hpQ⟩
  have hsolve : mixedStokesGalerkin S 0 u (0 : X) q := by
    rw [← hu]
    refine ⟨fun v => ?_, fun z => ?_⟩
    · have hm := hweak.2.1 (⟨v, hX v.property⟩ : (tr).ker)
      change stokesVelocityForm S u₁ v - stokesPressureForm S p v =
        stokesWeakLoad S (stokesBoundaryTrace S squareStokesTraceFamily Γᶜ) 0 (v : U) at hm
      rw [stokesWeakLoad_zero, zero_apply] at hm
      simpa only [Submodule.coe_zero, add_zero, zero_apply] using hm
    · simpa only [Submodule.coe_zero, add_zero] using
        hweak.2.2 (⟨z, Submodule.mem_top⟩ : (⊤ : Submodule ℝ P))
  refine ⟨q, (hu ▸ hu₁), hp₁, (hu ▸ htrace), hsolve, ?_⟩
  intro γ hγ hB z hz
  let : Fintype I := Fintype.ofFinite I
  let : Fintype M.Vertex := M.vertexFintype
  let : FiniteDimensional ℝ M.q1Space := M.q1NodalInterpolation.finiteDimensional
  let : FiniteDimensional ℝ Q := inferInstanceAs (FiniteDimensional ℝ (M.q1Space.map Q1L2))
  have huni := (mixedStokes_existsUnique_of_BStability S X Q 0 u hγ hB).unique
    hz (show mixedStokesGalerkin S 0 u (WithLp.toLp 1 (0, q) : StokesDiscretePair S X Q).fst
      (WithLp.toLp 1 (0, q) : StokesDiscretePair S X Q).snd from hsolve)
  exact ⟨congrArg WithLp.fst huni, congrArg WithLp.snd huni⟩

end
end ElmanSilvesterWathen.Chapter03
