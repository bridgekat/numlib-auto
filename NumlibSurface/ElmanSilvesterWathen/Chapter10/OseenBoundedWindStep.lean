/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PerturbationConvectionBound
import NumlibSurface.ElmanSilvesterWathen.Chapter10.FittedUnsteadyOseen

/-! # A quantitative time-step condition for bounded Oseen winds -/

namespace ElmanSilvesterWathen.Chapter10

open Chapter01 Chapter03 Chapter08 Matrix MeasureTheory Module Set TopologicalSpace
open scoped Matrix

noncomputable section

variable {d : ℕ} (Ω : Opens (FlowSpace d))

private theorem unsteadyVelocityMassForm_diag (u : StokesVelocity Ω) :
    unsteadyVelocityMassForm Ω u u = ‖velocityToL2 Ω u‖ ^ 2 := by
  rw [unsteadyVelocityMassForm_apply, PiLp.norm_sq_eq_of_L2]
  simp only [real_inner_self_eq_norm_sq]
  rfl

/-- **Equation (10.40)** of [elman2014finite]. For a wind with essential
speed at most $M$ and viscosity $\nu>0$, the time-step form is strictly
positive on each nonzero velocity when $k\ge 0$ and $kM^2<8\nu$. -/
theorem unsteadyOseenVelocityForm_pos_of_boundedWind (E : NavierStokesL4Embedding Ω)
    (w u : StokesVelocity Ω) (hu : u ≠ 0) {M ν k : ℝ} (hM : 0 ≤ M)
    (hw : ∀ᵐ x ∂volume.restrict (Ω : Set (FlowSpace d)),
      navierStokesVelocityMagnitude Ω w x ≤ M)
    (hν : 0 < ν) (hk : 0 ≤ k) (hsmall : k * M ^ 2 < 8 * ν) :
    0 < unsteadyOseenVelocityForm Ω E ν k w u u := by
  let m := ‖velocityToL2 Ω u‖
  let g := Real.sqrt (stokesVelocityForm Ω u u)
  let c := navierStokesConvection Ω E w u u
  have hm : 0 < m := norm_pos_iff.mpr fun hz =>
    hu (Chapter08.velocityToL2_injective Ω (hz.trans (map_zero _).symm))
  have hg : g ^ 2 = stokesVelocityForm Ω u u :=
    Real.sq_sqrt (stokesVelocityForm_self_nonneg Ω u)
  have hc : -(M * m * g) ≤ c :=
    (abs_le.mp (navierStokesConvection_self_le_of_ae_wind_bound Ω E w u hM hw)).1
  have hscaled : (8 * ν - k * M ^ 2) * m ^ 2 ≤
      (4 * ν) * unsteadyOseenVelocityForm Ω E ν k w u u := by
    have he : (4 * ν) * unsteadyOseenVelocityForm Ω E ν k w u u -
        (8 * ν - k * M ^ 2) * m ^ 2 =
          k * (2 * ν * g - M * m) ^ 2 + (4 * ν * k) * (c + M * m * g) := by
      simp only [unsteadyOseenVelocityForm, add_apply,
        smul_apply, smul_eq_mul, unsteadyVelocityMassForm_diag, ← hg]
      change (4 * ν) * (2 * m ^ 2 + ν * k * g ^ 2 + k * c) -
        (8 * ν - k * M ^ 2) * m ^ 2 = _
      ring
    apply sub_nonneg.mp
    rw [he]
    exact add_nonneg (mul_nonneg hk (sq_nonneg _))
      (mul_nonneg (by positivity) (by linarith only [hc]))
  exact (mul_pos_iff_of_pos_left (by positivity : 0 < 4 * ν)).mp
    ((mul_pos (sub_pos.mpr hsmall) (pow_pos hm 2)).trans_le hscaled)

set_option maxHeartbeats 1000000 in
-- The ambient, subspace and nodal representations use the same Gram matrix.
/-- **Equation (10.39)** of [elman2014finite]. The frozen-wind step is
invertible for $kM^2<8\nu$ whenever the chosen divergence has full row rank.
The sufficient time-step restriction involves only the speed bound and
viscosity. -/
theorem unsteadyOseen_isUnit_of_boundedWind (E : NavierStokesL4Embedding Ω)
    {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}
    {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Y) (w : StokesVelocity Ω) {M ν k : ℝ} (hM : 0 ≤ M)
    (hw : ∀ᵐ x ∂volume.restrict (Ω : Set (FlowSpace d)),
      navierStokesVelocityMagnitude Ω w x ≤ M)
    (hν : 0 < ν) (hk : 0 ≤ k) (hsmall : k * M ^ 2 < 8 * ν)
    (hB : Function.Injective (mixedStokesDivergence Ω φ ψ)ᵀ.mulVec) :
    IsUnit (unsteadyOseenMatrix (unsteadyVelocityMass Ω φ) (mixedStokesStiffness Ω φ)
      (vectorConvectionMatrix Ω E φ w) (mixedStokesDivergence Ω φ ψ) ν k) := by
  apply unsteady_oseen_nonsingular _ _ _ _ _ _ hB
  intro x _ hx
  let a := unsteadyOseenVelocityForm Ω E ν k w
  let u := (φ.equivFun.symm x : StokesVelocity Ω)
  have hu : u ≠ 0 := by
    intro hu
    apply hx
    apply φ.equivFun.symm.injective
    rw [map_zero]
    exact Subtype.ext hu
  change 0 < x ⬝ᵥ ((SesqForm.gramMatrix a (fun i => (φ i : StokesVelocity Ω))) *ᵥ x)
  rw [SesqForm.dotProduct_gramMatrix_mulVec_real]
  have he : ∑ i, x i • (φ i : StokesVelocity Ω) = u := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      (congrArg Subtype.val (φ.equivFun_symm_apply x)).symm
  rw [he]
  exact unsteadyOseenVelocityForm_pos_of_boundedWind Ω E w u hu hM hw hν hk hsmall

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype

set_option maxHeartbeats 1000000 in
-- The basis of the mixed outlet space retains the pressure nodes on its open edge.
open Classical in
/-- On the fitted square Poiseuille geometry the mixed velocity trace gives
full pressure divergence rank. The sufficient bounded-wind time-step
condition therefore holds uniformly over the fitted Q₂–Q₁ meshes. -/
theorem poiseuilleOutlet_unsteadyOseen_injective_of_boundedWind {ρ : ℝ} (hρ : 1 ≤ ρ)
    {I : Type*} [Fintype I] [Nontrivial I]
    (T : PoissonRectangleQ1Mesh squareStokesDomain I) (R : PoissonRectangleSideRefinement T)
    (ha : ∀ i, (T.cells i).aspect ≤ ρ) (E : NavierStokesL4Embedding squareStokesDomain)
    (w : StokesVelocity squareStokesDomain) {M ν k : ℝ} (hM : 0 ≤ M)
    (hw : ∀ᵐ x ∂volume.restrict (squareStokesDomain : Set (FlowSpace 2)),
      navierStokesVelocityMagnitude squareStokesDomain w x ≤ M)
    (hν : 0 < ν) (hk : 0 ≤ k) (hsmall : k * M ^ 2 < 8 * ν) :
    let φ := poiseuilleQ2VelocityBasis T
    let ψ := Chapter04.stokesFittedTaylorHoodFullPressureBasis T
    Function.Injective (unsteadyOseenMatrix (unsteadyVelocityMass squareStokesDomain φ)
      (mixedStokesStiffness squareStokesDomain φ)
      (vectorConvectionMatrix squareStokesDomain E φ w)
      (mixedStokesDivergence squareStokesDomain φ ψ) ν k).mulVec := by
  intro φ ψ
  obtain ⟨hB, _, _⟩ := poiseuilleOutlet_unsteadyOseen_geometry hρ T R ha φ ψ E w ν
  exact @Matrix.mulVec_injective_of_isUnit _ ℝ _ _ (fun a b => instDecidableEqSum a b) _
    (unsteadyOseen_isUnit_of_boundedWind squareStokesDomain E φ ψ w hM hw hν hk hsmall hB)

end
end ElmanSilvesterWathen.Chapter10
