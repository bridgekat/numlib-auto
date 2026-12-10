/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section02
import Numlib.Analysis.Sobolev.Inequality.Poincare

/-!
# Elman, Silvester and Wathen, Chapter 3: The homogeneous Sobolev velocity space

This module accompanies Chapter 3 of [elman2014finite]. The enclosed velocity space has all
components in (H^1_0).
-/

open EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped Distributions ENNReal Topology

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

variable {n : ℕ} (Ω : Opens (FlowSpace n))

local notation "U" => StokesVelocity Ω
local notation "H" => SobolevEuclidean n 1 2 Ω

/-- The enclosed velocity space has all components in (H^1_0). -/
def stokesZeroBoundaryVelocity : Submodule ℝ U where
  carrier := {v | ∀ a, v a ∈ SobolevEuclideanZero n 1 2 Ω}
  zero_mem' _a := (SobolevEuclideanZero n 1 2 Ω).zero_mem
  add_mem' hu hv a := (SobolevEuclideanZero n 1 2 Ω).add_mem (hu a) (hv a)
  smul_mem' c _u hu a := (SobolevEuclideanZero n 1 2 Ω).smul_mem c (hu a)

/-- Smooth compactly supported representatives in the enclosed velocity space. -/
def stokesSmoothZeroBoundaryVelocities : Set (stokesZeroBoundaryVelocity Ω) :=
  {u | ∃ φ : Fin n → 𝓓(Ω, ℝ), ∀ a,
    fn ((u : U) a) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] φ a}

/-- The physical smooth compactly supported velocities are dense in the
enclosed (H^1_0) velocity subspace. -/
theorem dense_stokesSmoothZeroBoundaryVelocities :
    Dense (stokesSmoothZeroBoundaryVelocities Ω) := by
  intro u
  have hu (a : Fin n) : (u : U) a ∈ SobolevEuclideanZero n 1 2 Ω := u.property a
  choose w φ hφ hw using fun a => SobolevMultiIndexZero.exists_seq_testFunction_tendsto (hu a)
  let Zₙ (m : ℕ) : U := WithLp.toLp 2 fun a => w a m
  have hm (m : ℕ) : Zₙ m ∈ stokesZeroBoundaryVelocity Ω := by
    intro a
    have hmem : w a m ∈ SobolevMultiIndex.testFunctions ℝ
        (basisFun (Fin n) ℝ).toBasis 1 2 Ω volume := ⟨φ a m, hφ a m⟩
    change w a m ∈ (SobolevMultiIndex.testFunctions ℝ
      (basisFun (Fin n) ℝ).toBasis 1 2 Ω volume).topologicalClosure
    exact Submodule.le_topologicalClosure _ hmem
  let z (m : ℕ) : stokesZeroBoundaryVelocity Ω := ⟨Zₙ m, hm m⟩
  have hpi : Tendsto (fun m a => w a m) atTop (𝓝 fun a => (u : U) a) := tendsto_pi_nhds.mpr hw
  have hz₀ : Tendsto Zₙ atTop (𝓝 (u : U)) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => H)).symm.continuous.tendsto _).comp hpi
  have hz : Tendsto z atTop (𝓝 u) := tendsto_subtype_rng.2 hz₀
  exact mem_closure_of_tendsto hz (Eventually.of_forall fun m => ⟨fun a => φ a m,
    fun a => hφ a m⟩)

/-- A smooth compactly supported velocity vanishes on the entire
exterior frontier. -/
theorem stokesSmoothZeroBoundaryVelocities_hasRepresentative (u : stokesZeroBoundaryVelocity Ω)
    (hu : u ∈ stokesSmoothZeroBoundaryVelocities Ω) :
    ∃ f : Fin n → FlowSpace n → ℝ,
      (∀ a, ContDiff ℝ 1 (f a)) ∧
      (∀ a, fn ((u : U) a) =ᵐ[volume.restrict (Ω : Set (FlowSpace n))] f a) ∧
      ∀ a, EqOn (f a) 0 (frontier (Ω : Set (FlowSpace n))) := by
  obtain ⟨φ, hφ⟩ := hu
  refine ⟨fun a => φ a, fun a => (φ a).contDiff.of_le (by simp), hφ, fun a x hx => ?_⟩
  by_contra hn
  have ht : x ∈ tsupport (φ a : FlowSpace n → ℝ) :=
    subset_tsupport (φ a : FlowSpace n → ℝ) (Function.mem_support.2 hn)
  exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Ω.isOpen) hx
    ((φ a).tsupport_subset ht)

/-- A bounded enclosed velocity space has a uniform positive
coercivity constant in the full Sobolev norm. -/
theorem exists_stokesZeroBoundaryVelocity_coercivity {D : Opens (FlowSpace (n + 1))}
    {R : ℝ} (hR : 0 ≤ R) (hD : (D : Set (FlowSpace (n + 1))) ⊆ Metric.ball 0 R) :
    ∃ α > 0, ∀ v ∈ stokesZeroBoundaryVelocity D, α * ‖v‖ ^ 2 ≤ stokesVelocityForm D v v := by
  let C := 1 + (2 * R) ^ 2
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro v hv
  have h (a : Fin (n + 1)) : ‖v a‖ ^ 2 ≤ C * gradNorm (v a) ^ 2 := by
    let x : SobolevEuclideanZero (n + 1) 1 2 D := ⟨v a, hv a⟩
    have hx := SobolevEuclideanZero.norm_le_gradNorm (p := 2)
      (d := n) ENNReal.ofNat_ne_top hR hD x
    rw [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow] at hx
    have hs := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (gradNorm_nonneg _))).mpr hx
    rw [mul_pow, Real.sq_sqrt hC.le] at hs
    exact hs
  have hsum : ‖v‖ ^ 2 ≤ C * stokesVelocityForm D v v := by
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      stokesVelocityForm_apply]
    simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => h a
  rw [inv_mul_eq_div, div_le_iff₀ hC]
  simpa only [mul_comm] using hsum

end
end ElmanSilvesterWathen.Chapter03
