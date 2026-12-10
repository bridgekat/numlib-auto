/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Separation.Connected
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.ProjectionStokesStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularMixedTaylorHood

/-!
# Elman, Silvester and Wathen, Chapter 3: Pressure projection kernel on fitted rectangular meshes

The local averaging in (3.90)–(3.94) of [elman2014finite] leaves a conforming bilinear pressure
unchanged exactly when the pressure is constant on the connected enclosure. The volume-mean-zero
space therefore has strictly positive pressure projection energy away from zero.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I : Type*} [Fintype I]
variable [IsFiniteMeasure (volume.restrict (Ω : Set V))]
variable (M : PoissonRectangleQ1Mesh Ω I)

local notation "P" => StokesPressure Ω
local notation "μΩ" => volume.restrict (Ω : Set V)

/-- The physical fluctuation after cell averaging vanishes on the global volume constant. -/
theorem stokesRectanglePressureFluctuation_constant :
    stokesRectanglePressureFluctuation M (stokesConstantPressure Ω) = 0 := by
  let Q := (stokesRectanglePZeroExpansion M).range
  have hQ : stokesConstantPressure Ω ∈ Q := by
    refine ⟨fun _ => 1, Lp.ext ?_⟩
    have h : (stokesRectanglePZeroExpansion M (fun _ => 1) : V → ℝ) =ᵐ[
        volume.restrict (⋃ i, ((M.cells i).cell : Set V))] fun _ => 1 :=
      (ae_eq_restrict_iUnion_iff _ _ _).mpr fun i =>
        stokesRectanglePZeroExpansion_ae_cell (M := M) (fun _ => 1) i
    exact (h.filter_mono (ae_mono (Measure.restrict_congr_set M.ae_union).ge)).trans
      (Lp.coeFn_const 2 μΩ 1).symm
  change stokesConstantPressure Ω - Q.starProjection (stokesConstantPressure Ω) = 0
  rw [Q.starProjection_eq_self_iff.mpr hQ, sub_self]

private theorem q1_cellAverages_eq_constant (hΩ : IsConnected (Ω : Set V))
    {p : P} (hp : p ∈ stokesRectangleQ1PressureSpace M)
    (hproj : stokesRectanglePZeroProjection M p = p) :
    ∃ t : ℝ, p = t • stokesConstantPressure Ω := by
  obtain ⟨u, ⟨a, rfl⟩, rfl⟩ := hp
  let p : P := fnL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume (M.q1Interp a)
  let f := M.glued a
  let c (i : I) := stokesRectanglePressureMean M i p
  have hf : ContinuousOn f (closure (Ω : Set V)) := M.continuousOn_glued a
  have hrep : (p : V → ℝ) =ᵐ[μΩ] f := M.fn_q1Interp a
  have hcell (i : I) : EqOn f (fun _ => c i) (closure ((M.cells i).cell : Set V)) := by
    apply (hf.mono (closure_mono (M.cell_le i))).eqOn_closure_of_ae_eq (μ := volume)
      (M.cells i).cell.isOpen continuousOn_const
    have h := stokesRectanglePZeroProjection_ae_eq_cell M p i
    rw [show stokesRectanglePZeroProjection M p = p from hproj] at h
    have hloc : (p : V → ℝ) =ᵐ[volume.restrict ((M.cells i).cell : Set V)] f :=
      ae_restrict_of_ae_restrict_of_subset (M.cell_le i) hrep
    exact hloc.symm.trans h
  have hsub : f '' (Ω : Set V) ⊆ range c := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (M.triangulation.subset_iUnion_closedK hx)
    exact ⟨M.owner i, (hcell _ (M.triangle_in_cell i hi)).symm⟩
  have hconn := hΩ.isPreconnected.image f (hf.mono subset_closure)
  have hs : (f '' (Ω : Set V)).Subsingleton := by
    by_contra h
    exact (hconn.infinite_of_nontrivial (not_subsingleton_iff.mp h)) ((finite_range c).subset hsub)
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  refine ⟨f x₀, Lp.ext ?_⟩
  have h₁ : (stokesConstantPressure Ω : V → ℝ) =ᵐ[μΩ] fun _ => 1 := Lp.coeFn_const 2 μΩ 1
  filter_upwards [hrep, ae_restrict_mem Ω.isOpen.measurableSet, h₁,
    Lp.coeFn_smul (f x₀) (stokesConstantPressure Ω)] with x hx hxΩ hone hsmul
  change p x = (f x₀ • stokesConstantPressure Ω : P) x
  rw [hx, hsmul, Pi.smul_apply, smul_eq_mul, hone, mul_one]
  exact hs ⟨x, hxΩ, rfl⟩ ⟨x₀, hx₀, rfl⟩

/-- Equation (3.90) has zero energy exactly on physical constants in the full
continuous bilinear pressure space of a connected fitted enclosure. -/
theorem stokesRectangleQ1Projection_self_eq_zero_iff (hΩ : IsConnected (Ω : Set V))
    (p : stokesRectangleQ1PressureSpace M) :
    stokesRectanglePressureProjectionForm M p p = 0 ↔
      ∃ t : ℝ, (p : P) = t • stokesConstantPressure Ω := by
  constructor
  · intro h
    rw [stokesRectanglePressureProjectionForm_self, pow_eq_zero_iff (by decide : 2 ≠ 0),
      norm_eq_zero, sub_eq_zero] at h
    exact q1_cellAverages_eq_constant M hΩ p.property h.symm
  · rintro ⟨t, ht⟩
    rw [stokesRectanglePressureProjectionForm_apply, ht, map_smul,
      stokesRectanglePressureFluctuation_constant, smul_zero, inner_zero_left]

/-- The physical projection stabilization is strictly positive on nonzero
continuous bilinear pressures of zero volume mean in a connected enclosure. -/
theorem stokesRectangleQ1Projection_self_pos (hΩ : IsConnected (Ω : Set V))
    (p : stokesRectangleQ1MeanZero M) (hp : p ≠ 0) :
    0 < stokesRectanglePressureProjectionForm M p p := by
  have hnon : 0 ≤ stokesRectanglePressureProjectionForm M p p := by
    rw [stokesRectanglePressureProjectionForm_self]
    positivity
  refine lt_of_le_of_ne hnon (Ne.symm fun he => hp (Subtype.ext ?_))
  change (p : P) = 0
  obtain ⟨t, ht⟩ := (stokesRectangleQ1Projection_self_eq_zero_iff M hΩ
    ⟨p.val, p.property.1⟩).mp he
  have hg := (mem_stokesMeanZeroPressure_iff_inner Ω p.val).mp p.property.2
  rw [ht, real_inner_smul_right, real_inner_self_eq_norm_sq] at hg
  rcases mul_eq_zero.mp hg with h | h
  · simpa only [h, zero_smul] using ht
  · have hn := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h
    have hc : stokesConstantPressure Ω = 0 := norm_eq_zero.mp hn
    simpa only [hc, smul_zero] using ht

end
end ElmanSilvesterWathen.Chapter03
