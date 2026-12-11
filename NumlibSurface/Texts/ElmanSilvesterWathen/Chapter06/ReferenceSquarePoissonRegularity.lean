/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Polygon.SegmentDomainKernel
import Numlib.Analysis.Sobolev.Boundary.Trace.ZeroExtension
import Numlib.Analysis.Sobolev.Density.Dilation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PoiseuilleSquareTrace
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.SquarePoissonRegularity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.RectangularTraceValues

/-!
# Elman, Silvester and Wathen, Chapter 6: Dirichlet Poisson regularity on the reference square

This module accompanies Chapter 6 of [elman2014finite]. The homogeneous Dirichlet Poisson solution
on the physical square $(-1,1)^2$ with an $L^2$ load belongs to $H^2$. It has a continuous
representative that vanishes pointwise on the boundary.
-/

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 Chapter03 Chapter07 Chapter11 Filter MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "S" => squareStokesDomain
local notation "G" => rectangularCavity 1 1
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "Z[" D "]" => SobolevEuclideanZero 2 1 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "β" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 2) ℝ)

private def squareLinear : V ≃L[ℝ] V :=
  EuclideanSpace.dilationEquiv (by norm_num : (2 : ℝ) ≠ 0)

private def squareShift : V := planeVector (-1) (-1)

private def squareChart : V ≃ₜ V := squareLinear.affineHomeomorph squareShift

private theorem squareChart_preimage : squareChart ⁻¹' (S : Set V) = (G : Set V) := by
  ext x
  have hc (i : Fin 2) : squareChart x i = 2 * x i - 1 := by
    change ((2 : ℝ) • x + planeVector (-1) (-1) : V) i = _
    fin_cases i <;> simp [planeVector, sub_eq_add_neg]
  change (squareChart x 0 ∈ Ioo (-1 : ℝ) 1 ∧ squareChart x 1 ∈ Ioo (-1 : ℝ) 1) ↔
    (x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1)
  simp only [hc, mem_Ioo]
  constructor <;> rintro ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem squareAffinePreimage : affinePreimage squareLinear squareShift S = G :=
  TopologicalSpace.Opens.ext_iff.mpr squareChart_preimage

private theorem squareChart_diffeo :
    IsDiffeoOnWithBoundedJacobian squareChart squareChart.symm (G : Set V) S
      (max ‖(squareLinear : V →L[ℝ] V)‖ ‖(squareLinear.symm : V →L[ℝ] V)‖) := by
  have h := isDiffeoOnWithBoundedJacobian_affine squareLinear squareShift S
  change IsDiffeoOnWithBoundedJacobian squareChart squareChart.symm
    (squareChart ⁻¹' (S : Set V)) S _ at h
  rwa [squareChart_preimage] at h

private def squarePull (u : H[S]) : H[G] := compDiffeo squareChart_diffeo u

private theorem squarePull_deriv (u : H[S]) (i : Fin 2) :
    ⇑(weakDeriv (squarePull u) (MultiIndexLE.single i)) =ᵐ[μ[G]]
      fun x ↦ 2 * weakDeriv u (MultiIndexLE.single i) (squareChart x) := by
  obtain ⟨D, hD, _, hDi, _⟩ := exists_hasWeakFDerivOn_fn u
  have h₁ := weakDeriv_compDiffeo_single squareChart_diffeo u hD i
  have h₂ := squareChart_diffeo.ae_comp_restrict (hDi i)
  have hd (x : V) : fderiv ℝ squareChart x = (squareLinear : V →L[ℝ] V) :=
    (((squareLinear : V →L[ℝ] V).hasFDerivAt).add_const squareShift).fderiv
  filter_upwards [h₁, h₂] with x hx hy
  change weakDeriv (squarePull u) (MultiIndexLE.single i) x = _ at hx
  rw [hx, hd, show (squareLinear : V →L[ℝ] V) (β i) = (2 : ℝ) • β i from rfl, map_smul,
    hy, smul_eq_mul]

private theorem squareChart_integral (f : V → ℝ) :
    (∫ x in (G : Set V), f (squareChart x)) = 4⁻¹ * ∫ x in (S : Set V), f x := by
  have h := setIntegral_comp_affine (μ := (volume : Measure V))
    squareLinear squareShift f (S : Set V)
  change (∫ x in squareChart ⁻¹' (S : Set V), f (squareChart x)) = _ at h
  rw [squareChart_preimage] at h
  rw [h]
  norm_num [squareLinear, EuclideanSpace.det_dilationEquiv, smul_eq_mul]

private theorem squarePull_dirichlet (u v : H[S]) :
    Elliptic.dirichletForm G (squarePull u) (squarePull v) = Elliptic.dirichletForm S u v := by
  rw [Elliptic.dirichletForm_apply, Elliptic.dirichletForm_apply]
  let g (x : V) := ∑ i : Fin 2, weakDeriv u (MultiIndexLE.single i) x *
    weakDeriv v (MultiIndexLE.single i) x
  have h : (fun x ↦ ∑ i : Fin 2, weakDeriv (squarePull u) (MultiIndexLE.single i) x *
      weakDeriv (squarePull v) (MultiIndexLE.single i) x) =ᵐ[μ[G]]
      fun x ↦ 4 * g (squareChart x) := by
    filter_upwards [ae_all_iff.2 (squarePull_deriv u), ae_all_iff.2 (squarePull_deriv v)]
      with x hu hv
    change _ = 4 * ∑ i : Fin 2, _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hu i, hv i]
    ring
  rw [integral_congr_ae h, integral_const_mul, squareChart_integral]
  change 4 * (4⁻¹ * ∫ x in (S : Set V), g x) = _
  ring

private def squarePullLoad (f : poissonL2 S) : poissonL2 G :=
  MemLp.toLp (fun x ↦ 4 * f (squareChart x)) (by
    have h := memLp_comp_affine squareLinear squareShift (S).isOpen.measurableSet (Lp.memLp f)
    change MemLp (fun x ↦ f (squareChart x)) 2 (μ[affinePreimage squareLinear squareShift S]) at h
    rw [squareAffinePreimage] at h
    exact h.const_mul 4)

private theorem squarePull_load (f : poissonL2 S) (v : H[S]) :
    Elliptic.load G (squarePullLoad f) (squarePull v) = Elliptic.load S f v := by
  rw [Elliptic.load_apply, Elliptic.load_apply]
  have h : (fun x ↦ squarePullLoad f x * fn (squarePull v) x) =ᵐ[μ[G]]
      fun x ↦ 4 * (f (squareChart x) * fn v (squareChart x)) := by
    have hf : (squarePullLoad f : V → ℝ) =ᵐ[μ[G]] fun x ↦ 4 * f (squareChart x) :=
      MemLp.coeFn_toLp _
    filter_upwards [hf, fn_compDiffeo squareChart_diffeo v] with x hx hy
    change fn (squarePull v) x = _ at hy
    rw [hx, hy]
    ring
  rw [integral_congr_ae h, integral_const_mul, squareChart_integral (fun x ↦ f x * fn v x)]
  ring

private theorem squarePull_zero_test {v : H[G]} (hv : v ∈ Z[G]) :
    ∃ w : H[S], w ∈ Z[S] ∧ squarePull w = v := by
  let w : H[S] := compDiffeo squareChart_diffeo.symm v
  have hw := fn_compDiffeo squareChart_diffeo.symm v
  have hw' := squareChart_diffeo.ae_comp_restrict hw
  refine ⟨w, SobolevMultiIndexZero.compDiffeoL_mem ENNReal.ofNat_ne_top
    squareChart_diffeo.symm hv, ext_of_fn_ae_eq ?_⟩
  filter_upwards [fn_compDiffeo squareChart_diffeo w, hw'] with x hx hy
  change fn (squarePull w) x = _ at hx
  rw [hx, hy, Homeomorph.symm_apply_apply]

private theorem unitSquareH2_zero_rep (u : SobolevEuclidean 2 2 2 G)
    (hu : (rectangularCavity_traceFamily zero_lt_one zero_lt_one).traceL 2 ENNReal.ofNat_ne_top
      (poissonH2ToH1 u) = 0) :
    ∃ v : V → ℝ, Continuous v ∧ fn u =ᵐ[μ[G]] v ∧ EqOn v 0 (frontier (G : Set V)) := by
  obtain ⟨_, _, _, _, _, _, hrep⟩ :=
    SobolevEuclidean.exists_forall_continuous_ae_eq_of_order_of_hasSobolevExtension
      (m := 2) (p := 2) (rectangularCavity_isSobolevExtensionDomainAll zero_lt_one zero_lt_one)
      (Or.inl (le_refl (2 : ℕ))) (by norm_num)
  obtain ⟨v, hvc, hvae, _, _⟩ := hrep u
  refine ⟨v, hvc, hvae,
    rectangularCavity_eqOn_frontier_of_ae_eq_zero zero_lt_one zero_lt_one hvc ?_⟩
  have ht := (rectangularCavity_traceFamily zero_lt_one zero_lt_one).traceL_ae_eq 2
    ENNReal.ofNat_ne_top (poissonH2ToH1 u) v hvae hvc.continuousOn
  rw [hu] at ht
  exact ht.symm.trans (Lp.coeFn_zero ℝ 2 (rectangularCavityArclength 1 1))

/-- The homogeneous Dirichlet Poisson solution on the physical square $(-1,1)^2$
with an $L^2$ load belongs to $H^2$. It has a continuous representative that
vanishes pointwise on the boundary. -/
theorem squareStokes_poissonH2_of_weak (u : H[S]) (hu : u ∈ Z[S]) (f : poissonL2 S)
    (heq : ∀ v ∈ Z[S], Elliptic.dirichletForm S u v = Elliptic.load S f v) :
    MemSobolevMultiIndex β (fn u) 2 2 S volume ∧
      ∃ v : V → ℝ, Continuous v ∧ fn u =ᵐ[μ[S]] v ∧ EqOn v 0 (frontier (S : Set V)) := by
  let T := rectangularCavity_traceFamily zero_lt_one zero_lt_one
  obtain ⟨U, htr, hU, -⟩ :=
    poissonUnitSquare_shiftedDirichletH2 (τ := 0) le_rfl (squarePullLoad f)
  obtain ⟨v, hvc, hv, hv₀⟩ := unitSquareH2_zero_rep U htr
  have hp₀ : squarePull u ∈ Z[G] :=
    SobolevMultiIndexZero.compDiffeoL_mem ENNReal.ofNat_ne_top squareChart_diffeo hu
  have hU₀ : poissonH2ToH1 U ∈ Z[G] :=
    SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier ENNReal.ofNat_ne_top
      (poissonH2ToH1 U) hv hvc.continuousOn hv₀
  have hp (z : H[G]) (hz : z ∈ Z[G]) :
      Elliptic.dirichletForm G (squarePull u) z = Elliptic.load G (squarePullLoad f) z := by
    obtain ⟨w, hw, rfl⟩ := squarePull_zero_test hz
    rw [squarePull_dirichlet, squarePull_load, heq w hw]
  let d := squarePull u - poissonH2ToH1 U
  have hd : d ∈ Z[G] := (Z[G]).sub_mem hp₀ hU₀
  have htrace : T.traceL 2 ENNReal.ofNat_ne_top d = 0 :=
    T.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top hd
  have hUd := hU ⟨d, htrace⟩
  have hdd : Elliptic.dirichletForm G d d = 0 := by
    simp only [zero_mul, add_zero] at hUd
    change Elliptic.dirichletForm G (_ - _) d = 0
    rw [map_sub (Elliptic.dirichletForm G), sub_apply, hp d hd]
    exact sub_eq_zero.mpr hUd.symm
  obtain ⟨R, hR, hball⟩ :=
    (rectangularCavityBoundaryData zero_lt_one zero_lt_one).isBounded.subset_ball_lt 0 (0 : V)
  have hnorm := Elliptic.norm_sq_le_dirichletForm_self hR.le hball hd
  rw [hdd, mul_zero] at hnorm
  have hzero : d = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg d])
  have hPu : squarePull u = poissonH2ToH1 U := sub_eq_zero.mp hzero
  have hFn : (fun x ↦ fn u (squareChart x)) =ᵐ[μ[G]] fn U := by
    rw [← show fn (poissonH2ToH1 U) = fn U from rfl, ← hPu]
    exact (fn_compDiffeo squareChart_diffeo u).symm
  refine ⟨?_, fun x ↦ v (squareChart.symm x), hvc.comp squareChart.symm.continuous, ?_, ?_⟩
  · have hm := (memSobolevMultiIndex U).memSobolev
    have hm' := hm.congr_ae hFn.symm
    have hm'' : MemSobolev (fun x ↦ fn u (squareLinear x + squareShift)) (2 : ℕ) 2
        (affinePreimage squareLinear squareShift S) volume := by
      rw [squareAffinePreimage]
      exact hm'
    exact ((memSobolev_comp_affine_iff squareLinear squareShift).mpr hm'').memSobolevMultiIndex
  · have h := squareChart_diffeo.symm.ae_comp_restrict (hFn.trans hv)
    filter_upwards [h] with x hx
    simpa only [Homeomorph.apply_symm_apply] using hx
  · intro x hx
    have hfront := squareChart.preimage_frontier (S : Set V)
    rw [squareChart_preimage] at hfront
    have hy : squareChart.symm x ∈ squareChart ⁻¹' frontier (S : Set V) := by simpa using hx
    exact hv₀ (hfront ▸ hy)

end

end ElmanSilvesterWathen.Chapter06
