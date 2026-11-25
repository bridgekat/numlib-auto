/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.GalerkinForms

/-! # Physical and viscosity-normalized Navier–Stokes Newton coordinates -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 MeasureTheory TopologicalSpace

noncomputable section

variable {n : ℕ} (Ω : Opens (FlowSpace n)) (E : NavierStokesL4Embedding Ω)
  {σ : Measure (FlowSpace n)} (tr : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σ)
  (Q : Submodule ℝ (StokesPressure Ω))

local notation "U" => StokesVelocity Ω
local notation "X" => homogeneousVelocitySpace Ω tr
local notation "W" => StokesDiscretePair Ω X Q
local notation "a" => stokesVelocityForm Ω
local notation "b" => stokesPressureForm Ω
local notation "c" => navierStokesConvection Ω E

set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxHeartbeats 250000 in
-- Unfold the mixed product norm and the two Sobolev coercions.
set_option maxHeartbeats 4300000 in
-- Evaluate the two formulations on the same physical velocity and pressure coordinates.
private theorem scaledNavierStokesMixedJacobian_eq_weak_rows
    {ν : ℝ} (hν : ν ≠ 0) (u : U) (z : W) (v : X) (q : Q) :
    let J := navierStokesWeakJacobian Ω E tr Q ν u
    scaledNavierStokesMixedJacobian Ω E X Q ν u z (WithLp.toLp 1 (v, q)) =
      ν⁻¹ * (J (z.fst, ν • z.snd)).1 v - (J (z.fst, ν • z.snd)).2 q := by
  change scaledNavierStokesMixedJacobian Ω E X Q ν u z (WithLp.toLp 1 (v, q)) = _
  rw [scaledNavierStokesMixedJacobian, add_apply,
    add_apply, stokesDiscreteMixedForm_apply, stokesMixedForms_apply]
  change a z.fst v - b q z.fst - b z.snd v +
    ν⁻¹ * (c u z.fst v + c z.fst u v) =
      ν⁻¹ * (ν * a z.fst v + c u z.fst v + c z.fst u v - b ((ν • z.snd : Q) : StokesPressure Ω) v)
        - b q z.fst
  simp only [Submodule.coe_smul, map_smul, smul_apply, smul_eq_mul]
  field_simp [hν]
  ring

set_option synthInstance.maxHeartbeats 250000 in
-- Infer the Sobolev dual instances in the mixed coordinates.
set_option maxHeartbeats 6300000 in
-- Transfer solvability between the mixed sum norm and the pair of row duals.
/-- An invertible physical Newton Jacobian yields the invertible mixed
Jacobian in the viscosity-normalized coordinates of the Galerkin theorem.
The test pressure row changes sign and the unknown pressure is divided
by viscosity. -/
theorem scaledNavierStokesMixedJacobian_isInvertible_of_weak
    [CompleteSpace X] [CompleteSpace Q] {ν : ℝ} (hν : ν ≠ 0)
    (u : U) (hJ : (navierStokesWeakJacobian Ω E tr Q ν u).IsInvertible) :
    (scaledNavierStokesMixedJacobian Ω E X Q ν u).IsInvertible := by
  let J := navierStokesWeakJacobian Ω E tr Q ν u
  let F := scaledNavierStokesMixedJacobian Ω E X Q ν u
  let e := (WithLp.prodContinuousLinearEquiv 1 ℝ X Q).symm
  let iV : X →L[ℝ] W := e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ X Q)
  let iQ : Q →L[ℝ] W := e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ X Q)
  have hrow (z : W) (v : X) (q : Q) :
      F z (WithLp.toLp 1 (v, q)) =
        ν⁻¹ * (J (z.fst, ν • z.snd)).1 v - (J (z.fst, ν • z.snd)).2 q :=
    scaledNavierStokesMixedJacobian_eq_weak_rows Ω E tr Q hν u z v q
  have hs : Function.Surjective F := by
    intro f
    let g : (X →L[ℝ] ℝ) × (Q →L[ℝ] ℝ) := (ν • f.comp iV, -(f.comp iQ))
    obtain ⟨x, hx⟩ := hJ.surjective g
    let z : W := WithLp.toLp 1 (x.1, ν⁻¹ • x.2)
    have hscale : (z.fst, ν • z.snd) = x := Prod.ext rfl (by
      change ν • (ν⁻¹ • x.2) = x.2
      rw [smul_smul, mul_inv_cancel₀ hν, one_smul])
    refine ⟨z, ?_⟩
    ext y
    have hy : iV y.fst + iQ y.snd = y := by
      change e (y.fst, 0) + e (0, y.snd) = y
      rw [← map_add]
      exact congrArg e (Prod.ext (add_zero _) (zero_add _))
    change F z (WithLp.toLp 1 (y.fst, y.snd)) = f y
    rw [hrow, hscale, hx]
    change ν⁻¹ * (ν * f (iV y.fst)) - -(f (iQ y.snd)) = f y
    rw [← mul_assoc, inv_mul_cancel₀ hν, one_mul, sub_neg_eq_add, ← map_add, hy]
  have hker (z : W) (hz : F z = 0) : z = 0 := by
    have hrows : J (z.fst, ν • z.snd) = 0 := by
      apply Prod.ext
      · ext v
        have hh := (hrow z v 0).symm
        rw [hz] at hh
        have hm : ν⁻¹ * (J (z.fst, ν • z.snd)).1 v = 0 := by
          simpa only [map_zero, sub_zero, zero_apply] using hh
        exact (mul_eq_zero.mp hm).resolve_left (inv_ne_zero hν)
      · ext q
        have hh := (hrow z 0 q).symm
        rw [hz] at hh
        simpa only [map_zero, mul_zero, zero_sub, zero_apply, neg_eq_zero, Prod.snd_zero]
          using hh
    have hx : (z.fst, ν • z.snd) = 0 := hJ.injective (hrows.trans (map_zero J).symm)
    have hv : z.fst = 0 := congrArg Prod.fst hx
    have hq : ν • z.snd = 0 := congrArg Prod.snd hx
    apply WithLp.ofLp_injective 1
    exact Prod.ext hv ((smul_eq_zero.mp hq).resolve_left hν)
  have hi : Function.Injective F := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, hxy, sub_self]
  let L := ContinuousLinearEquiv.ofBijective F (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  exact ⟨L, rfl⟩

end
end ElmanSilvesterWathen.Chapter08
