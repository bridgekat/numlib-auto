/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesZeroBoundaryVelocity
import Numlib.Analysis.Sobolev.Density.Mollification

/-!
# Elman, Silvester and Wathen, Chapter 8: Sobolev convection Green identity for homogeneous tests

This module accompanies Chapter 8 of [elman2014finite]. The divergence correction pairs the weak
divergence with the pointwise velocity dot product in (8.15).
-/

open ContinuousLinearMap EuclideanSpace MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter08

open Chapter03

noncomputable section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
    (show (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ by norm_num)
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using h⟩

variable {n : ℕ} {Ω : Opens (FlowSpace n)}

local notation "V" => FlowSpace n
local notation "U" => StokesVelocity Ω
local notation "H" => SobolevEuclidean n 1 2 Ω
local notation "P" => StokesPressure Ω
local notation "μ" => volume.restrict (Ω : Set V)

/-- The divergence correction pairs the weak divergence with the
pointwise velocity dot product in (8.15). -/
def navierStokesDivergencePairing (E : NavierStokesL4Embedding Ω) (z u v : U) : ℝ :=
  ∑ a : Fin n, ⟪(ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2
    (E.toL4 (u a)) (E.toL4 (v a)), stokesDivergence Ω z⟫_ℝ

private theorem continuous_navierStokesDivergencePairing_test
    (E : NavierStokesL4Embedding Ω) (z u : U) :
    Continuous (navierStokesDivergencePairing E z u) := by
  unfold navierStokesDivergencePairing
  refine continuous_finsetSum _ fun a _ => ?_
  let L := (ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2 (E.toL4 (u a))
  exact (L.continuous.comp (E.toL4.continuous.comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => H) a).continuous)).inner continuous_const

private theorem velocity_value_memLp_four (E : NavierStokesL4Embedding Ω) (s : H) :
    MemLp (fn s) 4 μ :=
  (Lp.memLp (E.toL4 s)).ae_eq (E.ae_eq s)

private theorem integrable_velocity_pair_mul (E : NavierStokesL4Embedding Ω)
    (u v : H) (w : P) : Integrable (fun x => fn u x * fn v x * w x) μ := by
  have h : MemLp (fun x => fn u x * fn v x) 2 μ :=
    (velocity_value_memLp_four E u).fun_mul (velocity_value_memLp_four E v)
  exact h.integrable_mul (Lp.memLp w)

/-- The correction is the integrated product of the velocity
dot product with the physical weak divergence. -/
theorem navierStokesDivergencePairing_apply (E : NavierStokesL4Embedding Ω) (z u v : U) :
    navierStokesDivergencePairing E z u v =
      ∑ a : Fin n, ∫ x in (Ω : Set V), fn (u a) x * fn (v a) x * stokesDivergence Ω z x := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [L2.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    (E.toL4 (u a)) (E.toL4 (v a)), E.ae_eq (u a), E.ae_eq (v a)] with x hp hu hv
  change (ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2 (E.toL4 (u a)) (E.toL4 (v a)) x =
    E.toL4 (u a) x * E.toL4 (v a) x at hp
  rw [hp, hu, hv]

set_option maxHeartbeats 6500000 in
-- The weak product rule is evaluated against a compact smooth component.
private theorem navierStokesConvection_green_compact_test
    (E : NavierStokesL4Embedding Ω) (z u v : U)
    (φ : Fin n → 𝓓(Ω, ℝ)) (hv : ∀ a, fn (v a) =ᵐ[μ] (φ a : V → ℝ)) :
    navierStokesConvection Ω E z u v + navierStokesConvection Ω E z v u =
      -navierStokesDivergencePairing E z u v := by
  have hpart (a j : Fin n) :
      (∫ x in (Ω : Set V), fn (z j) x * weakDeriv (u a) (MultiIndexLE.single j) x * fn (v a) x) +
      (∫ x in (Ω : Set V), fn (z j) x * weakDeriv (v a) (MultiIndexLE.single j) x * fn (u a) x) =
      -(∫ x in (Ω : Set V), fn (u a) x * fn (v a) x *
        weakDeriv (z j) (MultiIndexLE.single j) x) := by
    let dz := weakDeriv (z j) (MultiIndexLE.single j)
    let du := weakDeriv (u a) (MultiIndexLE.single j)
    let dv := weakDeriv (v a) (MultiIndexLE.single j)
    have hz₁ := SobolevEuclidean.hasWeakIteratedLineDerivOn_fn_single (z j) j
    have hu₁ := SobolevEuclidean.hasWeakIteratedLineDerivOn_fn_single (u a) j
    have hprod := hz₁.mul rfl hu₁ (p := 2) (q := 2) (by norm_num)
      ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top
      (Lp.memLp (weakDeriv (z j) 0)).locallyMemLpOn (Lp.memLp dz).locallyMemLpOn
      (Lp.memLp (weakDeriv (u a) 0)).locallyMemLpOn (Lp.memLp du).locallyMemLpOn
    have hf : ContDiff ℝ 1 (φ a : V → ℝ) := (φ a).contDiff.of_le (by simp)
    have hh :=
      hprod.integral_smul_eq_of_contDiff_one hf (φ a).hasCompactSupport (φ a).tsupport_subset
    have hdv := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn Ω hf.contDiffOn (hv a) j
    have hzU : Integrable (fun x => fn (u a) x * fn (v a) x * dz x) μ :=
      integrable_velocity_pair_mul E _ _ _
    have huZ : Integrable (fun x => fn (z j) x * fn (v a) x * du x) μ :=
      integrable_velocity_pair_mul E _ _ _
    have hl : (∫ x in (Ω : Set V), fderiv ℝ (φ a) x (EuclideanSpace.single j 1) •
        (fn (z j) x * fn (u a) x)) =
        ∫ x in (Ω : Set V), fn (z j) x * dv x * fn (u a) x := by
      apply integral_congr_ae
      filter_upwards [hdv] with x hx
      change dv x = _ at hx
      rw [← hx, smul_eq_mul]
      ring
    have hr : (∫ x in (Ω : Set V), φ a x • (dz x * fn (u a) x + fn (z j) x * du x)) =
        (∫ x in (Ω : Set V), fn (u a) x * fn (v a) x * dz x) +
        (∫ x in (Ω : Set V), fn (z j) x * du x * fn (v a) x) := by
      have hi : Integrable (fun x => fn (z j) x * du x * fn (v a) x) μ :=
        huZ.congr (.of_forall fun x => by ring)
      rw [← integral_add hzU hi]
      apply integral_congr_ae
      filter_upwards [hv a] with x hx
      rw [← hx, smul_eq_mul]
      ring
    change (∫ x in (Ω : Set V), fderiv ℝ (φ a) x (EuclideanSpace.single j 1) •
        (fn (z j) x * fn (u a) x)) =
      -(∫ x in (Ω : Set V), φ a x • (dz x * fn (u a) x + fn (z j) x * du x)) at hh
    rw [hl, hr] at hh
    linarith only [hh]
  have hdiv (a : Fin n) :
      (∫ x in (Ω : Set V), fn (u a) x * fn (v a) x * stokesDivergence Ω z x) =
        ∑ j : Fin n, ∫ x in (Ω : Set V), fn (u a) x * fn (v a) x *
          weakDeriv (z j) (MultiIndexLE.single j) x := by
    rw [← integral_finsetSum Finset.univ (fun j _ => integrable_velocity_pair_mul E (u a) (v a)
      (weakDeriv (z j) (MultiIndexLE.single j)))]
    rw [stokesDivergence_apply]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j : Fin n =>
      weakDeriv (z j) (MultiIndexLE.single j))] with x hx
    rw [hx, Finset.sum_apply, Finset.mul_sum]
  rw [navierStokesConvection_apply, navierStokesConvection_apply,
    navierStokesDivergencePairing_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hdiv a, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => hpart a j

set_option maxHeartbeats 2600000 in
-- A test-function density argument is applied in the homogeneous Sobolev subtype.
/-- The Sobolev Green identity with a homogeneous test velocity only
requires zero trace in that slot. The wind and advected velocity may
have nonzero trace. -/
theorem navierStokesConvection_green_of_zeroTraceTest
    (E : NavierStokesL4Embedding Ω) (z u : U) (v : stokesZeroBoundaryVelocity Ω) :
    navierStokesConvection Ω E z u v + navierStokesConvection Ω E z v u =
      -navierStokesDivergencePairing E z u v := by
  let X := stokesZeroBoundaryVelocity Ω
  let S := {w : X | navierStokesConvection Ω E z u w + navierStokesConvection Ω E z w u =
    -navierStokesDivergencePairing E z u w}
  have hs : IsClosed S := by
    apply isClosed_eq
    · exact ((navierStokesConvection Ω E z u).continuous.add
        (((navierStokesConvection Ω E z).flip u).continuous)).comp continuous_subtype_val
    · exact ((continuous_navierStokesDivergencePairing_test E z u).neg).comp continuous_subtype_val
  have he : (stokesSmoothZeroBoundaryVelocities Ω) ⊆ S := by
    rintro w ⟨φ, hw⟩
    exact navierStokesConvection_green_compact_test E z u w φ hw
  have hc := closure_minimal he hs
  rw [(dense_stokesSmoothZeroBoundaryVelocities Ω).closure_eq] at hc
  exact hc (Set.mem_univ v)

/-- A weakly solenoidal wind has skew convection whenever the test
velocity lies in the homogeneous Sobolev space. -/
theorem navierStokesConvection_skew_of_zeroTraceTest
    (E : NavierStokesL4Embedding Ω) (z u : U) (v : stokesZeroBoundaryVelocity Ω)
    (hz : stokesDivergence Ω z = 0) :
    navierStokesConvection Ω E z u v = -navierStokesConvection Ω E z v u := by
  have h := navierStokesConvection_green_of_zeroTraceTest E z u v
  simp only [navierStokesDivergencePairing, hz, inner_zero_right, Finset.sum_const_zero,
    neg_zero] at h
  linarith only [h]

/-- The skew correction for Sobolev velocities with a homogeneous test
is half the volume pairing with the weak divergence of the wind. -/
theorem navierStokesSkewConvection_corrected_sobolev_enclosed
    (E : NavierStokesL4Embedding Ω) (z u : U) (v : stokesZeroBoundaryVelocity Ω) :
    navierStokesSkewConvection Ω E z u v =
      navierStokesConvection Ω E z u v + (1 / 2) * navierStokesDivergencePairing E z u v := by
  rw [navierStokesSkewConvection_apply]
  linarith only [navierStokesConvection_green_of_zeroTraceTest E z u v]

/-- A solenoidal wind contributes no energy when the advected velocity
has homogeneous Dirichlet data. -/
theorem navierStokesConvection_self_eq_zero_of_zeroTrace
    (E : NavierStokesL4Embedding Ω) (z : U) (v : stokesZeroBoundaryVelocity Ω)
    (hz : stokesDivergence Ω z = 0) :
    navierStokesConvection Ω E z v v = 0 := by
  linarith only [navierStokesConvection_skew_of_zeroTraceTest E z v v hz]

end
end ElmanSilvesterWathen.Chapter08
