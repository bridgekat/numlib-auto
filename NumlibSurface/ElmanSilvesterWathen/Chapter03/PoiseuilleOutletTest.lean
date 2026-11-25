/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularMixedTaylorHood
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PoiseuilleSquareTrace

/-! # A uniformly bounded nodal test for the square Poiseuille outlet -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace Polynomial

noncomputable section

local notation "V" => FlowSpace 2
local notation "S" => squareStokesDomain
local notation "Γ" => poiseuilleOutletᶜ
local notation "μS" => volume.restrict (S : Set V)
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)
local notation "T" => squareStokesTraceFamily
local notation "B" => squareStokesBoundaryData

local instance : IsFiniteMeasure μS := squareStokesBoundaryData.isFiniteMeasure_volume_restrict

/-- A biquadratic velocity component that is zero on the inlet and walls
and has strictly positive outward trace on the open right edge. -/
def poiseuilleOutletProfile (x : V) : ℝ := (x 0 + 1) * (1 - (x 1) ^ 2)

private theorem profile_contDiff : ContDiff ℝ ∞ poiseuilleOutletProfile := by
  unfold poiseuilleOutletProfile
  fun_prop

private theorem affine_natDegree_le (a b : ℝ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b : ℝ[X]).natDegree ≤ 1 := by
  have h : (Polynomial.C a * Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
    simpa using
      (Polynomial.natDegree_mul_le (p := Polynomial.C a) (q := (Polynomial.X : ℝ[X])))
  exact Polynomial.natDegree_add_le_of_degree_le h (by simp)

/-- Every physical rectangular nine-node interpolant reproduces the
outlet test. Its reference coordinate degrees are at most one and two. -/
theorem poiseuilleOutletProfile_q2 (R : PoissonRectangle) :
    R.tensorInterpolate q2Axis poiseuilleOutletProfile = poiseuilleOutletProfile := by
  let p₀ : ℝ[X] := Polynomial.C (R.width / 2) * Polynomial.X + Polynomial.C (R.center 0 + 1)
  let q₁ : ℝ[X] := Polynomial.C (R.height / 2) * Polynomial.X + Polynomial.C (R.center 1)
  let p₁ : ℝ[X] := 1 - q₁ ^ 2
  let p : Fin 2 → ℝ[X] := ![p₀, p₁]
  have h₀ : p₀.natDegree ≤ 1 := affine_natDegree_le _ _
  have h₁ : p₁.natDegree ≤ 2 := by
    have hq : q₁.natDegree ≤ 1 := affine_natDegree_le _ _
    have hpw : (q₁ ^ 2).natDegree ≤ 2 := by
      simpa only [mul_one] using Polynomial.natDegree_pow_le_of_le 2 hq
    change (1 - q₁ ^ 2).natDegree ≤ 2
    exact Polynomial.natDegree_sub_le_of_le (show (1 : ℝ[X]).natDegree ≤ 2 by simp) hpw
  have hp (i : Fin 2) : (p i).degree < (Fintype.card (Fin 3) : ℕ) := by
    have hd (q : ℝ[X]) (hq : q.natDegree ≤ 2) : q.degree < (Fintype.card (Fin 3) : ℕ) :=
      (Polynomial.degree_le_of_natDegree_le hq).trans_lt (by norm_num)
    fin_cases i
    · exact hd p₀ (h₀.trans (by norm_num))
    · exact hd p₁ h₁
  have hrep : R.pullback poiseuilleOutletProfile =
      fun x : V => ∏ i, (p i).eval (x i) := by
    funext x
    simp only [PoissonRectangle.pullback, poiseuilleOutletProfile, PiLp.add_apply,
      PoissonRectangle.linearPart_apply, Fin.prod_univ_two]
    change _ = p₀.eval (x 0) * p₁.eval (x 1)
    simp only [p₀, p₁, q₁, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hmem : (fun z : Fin 2 → ℝ => ∏ i, (p i).eval (z i)) ∈
      TensorLagrange.space ℝ (Fin 2) (Fintype.card (Fin 3)) :=
    Submodule.subset_span ⟨p, hp, rfl⟩
  have hcard := TensorLagrange.nodalInterp_eq q2Axis_injective hmem
  funext x
  let ξ := R.linearPart.symm (x - R.center)
  change poissonReferenceTensor q2Axis (R.pullback poiseuilleOutletProfile) ξ = _
  rw [hrep]
  change nodalInterp (TensorLagrange.node q2Axis) (TensorLagrange.shape q2Axis)
    (fun z : Fin 2 → ℝ => ∏ i, (p i).eval (z i)) (WithLp.ofLp ξ) = _
  rw [congrFun hcard (WithLp.ofLp ξ), ← congrFun hrep ξ]
  simp [ξ, PoissonRectangle.pullback]

private theorem profile_eq_zero_on_essential {x : V}
    (hx : x ∈ frontier (S : Set V)) (he : x ∈ Γ) :
    poiseuilleOutletProfile x = 0 := by
  rw [squareStokesDomain.isOpen.frontier_eq] at hx
  have hbox := (mem_closure_squareDomain_iff x).mp hx.1
  by_cases hl : x 0 = -1
  · norm_num [poiseuilleOutletProfile, hl]
  by_cases hb : x 1 = -1
  · norm_num [poiseuilleOutletProfile, hb]
  by_cases ht : x 1 = 1
  · norm_num [poiseuilleOutletProfile, ht]
  have hy : x 1 ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hbox.2.1 (fun h => hb h.symm), lt_of_le_of_ne hbox.2.2 ht⟩
  have hr : x 0 = 1 := by
    by_contra hn
    exact hx.2 ⟨⟨lt_of_le_of_ne hbox.1.1 (fun h => hl h.symm), lt_of_le_of_ne hbox.1.2 hn⟩, hy⟩
  exact False.elim (he ⟨hr, hy⟩)

private theorem profile_fderiv (x : V) :
    fderiv ℝ poiseuilleOutletProfile x (EuclideanSpace.single 0 1) = 1 - (x 1) ^ 2 := by
  unfold poiseuilleOutletProfile
  have hx := (EuclideanSpace.proj (0 : Fin 2) : V →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hy := (EuclideanSpace.proj (1 : Fin 2) : V →L[ℝ] ℝ).hasFDerivAt (x := x)
  have h := (hx.add_const 1).mul ((hy.pow 2).const_sub 1)
  change (fderiv ℝ ((fun y : V => (EuclideanSpace.proj 0) y + 1) *
    (fun y : V => 1 - ((EuclideanSpace.proj 1) y) ^ 2)) x) _ = _
  rw [h.fderiv]
  simp [EuclideanSpace.single, smul_eq_mul]

private theorem integral_profile_partial_pos :
    0 < ∫ x in (S : Set V), 1 - (x 1) ^ 2 := by
  let f : V → ℝ := fun x => 1 - (x 1) ^ 2
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hi : Integrable f μS :=
    memLp_one_iff_integrable.1 (hf.memLp_restrict_of_isBounded squareStokesBoundaryData.isBounded 1)
  have hpos (x : V) (hx : x ∈ (S : Set V)) : 0 < f x := by
    change x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1 at hx
    have h₀ : 0 < 1 - x 1 := sub_pos.mpr hx.2.2
    have h₁ : 0 < 1 + x 1 := by linarith only [hx.2.1]
    dsimp only [f]
    nlinarith only [mul_pos h₀ h₁]
  have hnonneg : 0 ≤ᵐ[μS] f :=
    (ae_restrict_mem squareStokesDomain.isOpen.measurableSet).mono fun x hx => (hpos x hx).le
  change 0 < ∫ x, f x ∂μS
  apply (integral_pos_iff_support_of_nonneg_ae hnonneg hi).2
  have hs : (S : Set V).Nonempty := ⟨0, by
    change (0 : ℝ) ∈ Ioo (-1) 1 ∧ (0 : ℝ) ∈ Ioo (-1) 1
    norm_num [mem_Ioo]⟩
  have hm : 0 < μS (S : Set V) := by
    rw [Measure.restrict_apply_self]
    exact squareStokesDomain.isOpen.measure_pos volume hs
  exact hm.trans_le (measure_mono fun x hx => (hpos x hx).ne')

private theorem profile_trace_zero {u : SobolevEuclidean 2 1 2 S}
    (hu : fn u =ᵐ[μS] poiseuilleOutletProfile) :
    poissonBoundaryTrace T Γ u = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  refine (poissonBoundaryTrace_ae_eq T Γ u).trans ?_
  have htrace := squareStokesTraceFamily.traceL_ae_eq 2 ENNReal.ofNat_ne_top u
    poiseuilleOutletProfile hu profile_contDiff.continuous.continuousOn
  refine Filter.EventuallyEq.trans (ae_restrict_of_ae htrace) ?_
  have hright : MeasurableSet {x : V | x 0 = 1} :=
    measurableSet_eq_fun (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurable_const
  have hvert : MeasurableSet {x : V | x 1 ∈ Ioo (-1 : ℝ) 1} :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable measurableSet_Ioo
  have hΓ : MeasurableSet Γ := (hright.inter hvert).compl
  filter_upwards [ae_restrict_of_ae squareStokesBoundaryData.ae_mem_frontier,
    ae_restrict_mem hΓ] with x hx hΓ
  exact profile_eq_zero_on_essential hx hΓ

private theorem profile_outwardFlux_pos {u : SobolevEuclidean 2 1 2 S}
    (hu : fn u =ᵐ[μS] poiseuilleOutletProfile) :
    0 < stokesBoundaryFlux S B T (PiLp.single 2 (0 : Fin 2) u) := by
  let v : StokesVelocity S := PiLp.single 2 (0 : Fin 2) u
  have hflux := stokesPressureForm_one_eq_boundaryFlux S B T (stokesConstantPressure S)
    (memLp_const (1 : ℝ)).coeFn_toLp v
  change 0 < stokesBoundaryFlux S B T v
  rw [← hflux]
  change 0 < ⟪stokesConstantPressure S, stokesDivergence S v⟫_ℝ
  rw [stokesConstantPressure_inner, show stokesDivergence S v =
    weakDeriv u (MultiIndexLE.single 0) from stokesDivergence_single S 0 u]
  have hh := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn S
    (profile_contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn hu 0
  exact (integral_congr_ae (hh.trans (.of_forall profile_fderiv))).symm ▸
    integral_profile_partial_pos

set_option maxHeartbeats 3500000 in
-- Identify the global Sobolev class with every conforming mesh interpolant.
/-- A single Sobolev velocity gives an outward flux on the open right
edge, has zero essential trace, and belongs to the actual assembled
Q₂ test space of every square mesh through exact nodal interpolation. -/
theorem poiseuilleOutlet_exists_nodalTest :
    ∃ v : StokesVelocity S, 0 < stokesBoundaryFlux S B T v ∧
      ∀ {I : Type*} (M : PoissonRectangleQ1Mesh S I),
        v ∈ stokesRectangleQ2MixedTestSpace M T Γ ∧
          v = PiLp.single 2 (0 : Fin 2) (M.tensorInterp G₂ poiseuilleOutletProfile) := by
  obtain ⟨u, hu⟩ := SobolevEuclidean.exists_fn_ae_eq_of_contDiff (k := 1) (p := 2)
    squareStokesBoundaryData.isBounded profile_contDiff
  let v : StokesVelocity S := PiLp.single 2 (0 : Fin 2) u
  have hz : stokesBoundaryTrace S T Γ v = 0 := by
    apply PiLp.ext
    intro a
    rw [stokesBoundaryTrace_apply, PiLp.zero_apply]
    fin_cases a
    · change poissonBoundaryTrace T Γ ((PiLp.single 2 (0 : Fin 2) u : StokesVelocity S) 0) = 0
      rw [PiLp.single_eq_same]
      exact profile_trace_zero hu
    · change poissonBoundaryTrace T Γ (v 1) = 0
      rw [show v 1 = 0 from PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 2) ≠ 0) u, map_zero]
  refine ⟨v, profile_outwardFlux_pos hu, ?_⟩
  intro I M
  have hglued : M.tensorGlued G₂ poiseuilleOutletProfile =ᵐ[μS] poiseuilleOutletProfile := by
    filter_upwards [ae_restrict_mem squareStokesDomain.isOpen.measurableSet] with x hx
    obtain ⟨t, ht⟩ := mem_iUnion.mp (M.triangulation.subset_iUnion_closedK hx)
    rw [M.tensorGlued_on_cell G₂ _ (M.owner t) (M.triangle_in_cell t ht),
      PoissonRectangleNodalGrid.evenlySpaced_two_axis, poiseuilleOutletProfile_q2]
  have huM : u = M.tensorInterp G₂ poiseuilleOutletProfile :=
    ext_of_fn_ae_eq (hu.trans (hglued.symm.trans (M.fn_tensorInterp G₂ _).symm))
  have hvM : v = PiLp.single 2 (0 : Fin 2) (M.tensorInterp G₂ poiseuilleOutletProfile) :=
    congrArg (PiLp.single 2 (0 : Fin 2)) huM
  refine ⟨⟨fun a => ?_, hz⟩, hvM⟩
  rw [hvM]
  fin_cases a
  · change (PiLp.single 2 (0 : Fin 2) (M.tensorInterp G₂ poiseuilleOutletProfile) :
      StokesVelocity S) 0 ∈ M.tensorSpace G₂
    rw [PiLp.single_eq_same]
    exact M.tensorInterp_mem G₂ poiseuilleOutletProfile
  · change (PiLp.single 2 (0 : Fin 2) (M.tensorInterp G₂ poiseuilleOutletProfile) :
      StokesVelocity S) 1 ∈ M.tensorSpace G₂
    rw [PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 2) ≠ 0)]
    exact Submodule.zero_mem _

end
end ElmanSilvesterWathen.Chapter03
