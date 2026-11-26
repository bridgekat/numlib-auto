/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.QuadrilateralMacroelementNeighborhood
import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # A uniform physical test throughout a fitted vertex neighborhood -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 Filter MeasureTheory Set TopologicalSpace
open scoped Topology

noncomputable section

local notation "V" => FlowSpace 2
local notation "LP" => Fin 2 → Fin 2
local notation "LV" => Fin 2 → Fin 3

private theorem firstCountable_onePoint_nat : FirstCountableTopology (OnePoint ℕ) := by
  have hc : coclosedCompact ℕ = atTop := by
    rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
  constructor
  rw [OnePoint.forall]
  refine ⟨?_, fun n => ?_⟩
  · rw [OnePoint.nhds_infty_eq, hc]
    infer_instance
  · rw [OnePoint.nhds_coe_eq, nhds_discrete]
    infer_instance

private def hasTest {I ι κ : Type*} [Finite I]
    {π : I → LP → ι} {adjacent : I → κ → LV → Prop}
    (N : EnclosedQuadrilateralMacroelement π adjacent) (β : ℝ) : Prop :=
  let _ := N.finiteVolume
  ∀ p : ↥(N.basis.pressureSpace ⊓ stokesMeanZeroPressure N.domain),
    ∃ v : N.basis.velocitySpace,
      stokesVelocityGradientNorm (v : StokesVelocity N.domain) ≤ ‖p‖ ∧
        β * ‖p‖ ^ 2 ≤ stokesPressureForm N.domain (p : StokesPressure N.domain) v

private theorem hasTest_mono {I ι κ : Type*} [Finite I]
    {π : I → LP → ι} {adjacent : I → κ → LV → Prop}
    {N : EnclosedQuadrilateralMacroelement π adjacent} {a b : ℝ}
    (hab : a ≤ b) (hb : hasTest N b) : hasTest N a := by
  intro p
  obtain ⟨v, hv, hp⟩ := hb p
  exact ⟨v, hv, (mul_le_mul_of_nonneg_right hab (sq_nonneg _)).trans hp⟩

set_option maxHeartbeats 1600000 in
-- A bad sequence and its limit form a compact family with the same physical incidence.
/-- From one stable enclosed patch, one physical pressure test constant works
throughout a vertex ball, for all actual fitted enclosed patches with the same
nodal incidence. The patches need only stay in the ball. -/
theorem EnclosedQuadrilateralMacroelement.exists_vertexBall_uniform_localDivergenceTest
    {I ι κ : Type*} [Fintype I] [Finite ι] [Finite κ]
    {π : I → LP → ι} {adjacent : I → κ → LV → Prop}
    (C : EnclosedQuadrilateralMacroelement π adjacent)
    (hC : let _ := C.finiteVolume
      macroelementStability C.domain C.basis.velocitySpace C.basis.pressureSpace) :
    ∃ r > 0, ∃ β > 0, ∀ N : EnclosedQuadrilateralMacroelement π adjacent,
      dist N.mesh.vertex C.mesh.vertex < r →
        let _ := N.finiteVolume
        ∀ p : ↥(N.basis.pressureSpace ⊓ stokesMeanZeroPressure N.domain),
          ∃ v : N.basis.velocitySpace,
            stokesVelocityGradientNorm (v : StokesVelocity N.domain) ≤ ‖p‖ ∧
              β * ‖p‖ ^ 2 ≤ stokesPressureForm N.domain (p : StokesPressure N.domain) v := by
  let P := EnclosedQuadrilateralMacroelement π adjacent
  change ∃ r > 0, ∃ β > 0, ∀ N : P,
    dist N.mesh.vertex C.mesh.vertex < r → hasTest N β
  obtain ⟨r₀, hr₀, hstable⟩ := C.exists_vertexBall_stable hC
  by_contra h
  push Not at h
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hw (n : ℕ) : ∃ N : P, dist N.mesh.vertex C.mesh.vertex < min r₀ (δ n) ∧
      ¬ hasTest N (δ n) :=
    h (min r₀ (δ n)) (lt_min hr₀ (hpos n)) (δ n) (hpos n)
  choose N hn hbad using hw
  let A (x : OnePoint ℕ) : P := x.elim C N
  have hcoords : Continuous (fun x : OnePoint ℕ => (A x).mesh.vertex) := by
    apply (OnePoint.continuous_iff_from_discrete _).mpr
    change Tendsto (fun n : ℕ => (N n).mesh.vertex) cofinite (𝓝 C.mesh.vertex)
    rw [Nat.cofinite_eq_atTop]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact ((tendsto_order.1 hδ).2 ε hε).mono fun n hδn =>
      ((hn n).trans_le (min_le_right _ _)).trans hδn
  let : FirstCountableTopology (OnePoint ℕ) := firstCountable_onePoint_nat
  let : ∀ x : OnePoint ℕ, IsFiniteMeasure (volume.restrict ((A x).domain : Set V)) :=
    fun x => (A x).finiteVolume
  have hA (x : OnePoint ℕ) : macroelementStability (A x).domain
      (A x).basis.velocitySpace (A x).basis.pressureSpace := by
    refine OnePoint.rec hC (fun n => hstable (N n) ?_) x
    exact (hn n).trans_le (min_le_left _ _)
  obtain ⟨β, hβ, htest⟩ := stokesBilinearMacroelement_uniform_localDivergenceTest
    (fun x : OnePoint ℕ => (A x).mesh) (fun x => (A x).basis.pressureNode)
    (fun x => (A x).basis.velocityNode) π adjacent isCompact_univ
    (fun e => ((continuous_apply e).comp hcoords).continuousOn)
    (fun x => (A x).basis.pressureIncidence) (fun x => (A x).basis.velocityIncidence)
    (fun x => (A x).basis.velocitySpace) (fun x => (A x).basis.pressureSpace)
    (fun x => (A x).basis.velocityBasis) (fun x => (A x).basis.pressureBasis)
    (fun x => (A x).basis.pressureBasis_eq) (fun x => (A x).basis.velocityBasis_eq)
    (fun x _ => hA x)
  obtain ⟨n, hnβ⟩ := ((tendsto_order.1 hδ).2 β hβ).exists
  have htestN : hasTest (N n) β := htest (n : OnePoint ℕ) (mem_univ _)
  exact hbad n (hasTest_mono hnβ.le htestN)

/-- Every physical trapezoid pair has a single pressure-test constant over its
full fitted vertex neighborhood. Only one physical base shape is needed. -/
theorem trapezoidPair_exists_vertexBall_uniform_localDivergenceTest
    {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    ∃ r > 0, ∃ β > 0, ∀ N : EnclosedQuadrilateralMacroelement trapezoidPairPressureLabel
        trapezoidPairVelocityIncidence,
      dist N.mesh.vertex (trapezoidPairVertex t) < r →
        let _ := N.finiteVolume
        ∀ p : ↥(N.basis.pressureSpace ⊓ stokesMeanZeroPressure N.domain),
          ∃ v : N.basis.velocitySpace,
            stokesVelocityGradientNorm (v : StokesVelocity N.domain) ≤ ‖p‖ ∧
              β * ‖p‖ ^ 2 ≤ stokesPressureForm N.domain (p : StokesPressure N.domain) v := by
  let C := trapezoidPair_enclosedMacroelement ht
  let : IsFiniteMeasure (volume.restrict (trapezoidPairDomain t : Set V)) :=
    trapezoidPair_finiteMeasure ht
  exact C.exists_vertexBall_uniform_localDivergenceTest
    (trapezoidPair_macroelementStability (trapezoidPairBasis ht) ht rfl)


/-- One radius and one physical pressure-test constant work throughout the fitted
vertex neighborhood of the whole closed trapezoid slope class. The neighboring
meshes may vary in all their vertex coordinates subject to their common incidence. -/
theorem trapezoidPair_uniform_localDivergenceTest_near_class :
    ∃ r > 0, ∃ β > 0, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      ∀ N : EnclosedQuadrilateralMacroelement trapezoidPairPressureLabel
        trapezoidPairVelocityIncidence,
        dist N.mesh.vertex (trapezoidPairVertex t) < r →
          let _ := N.finiteVolume
          ∀ p : ↥(N.basis.pressureSpace ⊓ stokesMeanZeroPressure N.domain),
            ∃ v : N.basis.velocitySpace,
              stokesVelocityGradientNorm (v : StokesVelocity N.domain) ≤ ‖p‖ ∧
                β * ‖p‖ ^ 2 ≤ stokesPressureForm N.domain (p : StokesPressure N.domain) v := by
  let S := Icc (-(1 / 2) : ℝ) (1 / 2)
  let P := EnclosedQuadrilateralMacroelement trapezoidPairPressureLabel
    trapezoidPairVelocityIncidence
  change ∃ r > 0, ∃ β > 0, ∀ t ∈ S, ∀ N : P,
    dist N.mesh.vertex (trapezoidPairVertex t) < r → hasTest N β
  by_contra h
  push Not at h
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hfail (n : ℕ) : ∃ t ∈ S, ∃ N : P,
      dist N.mesh.vertex (trapezoidPairVertex t) < δ n ∧ ¬ hasTest N (δ n) :=
    h (δ n) (hpos n) (δ n) (hpos n)
  choose t ht N hN hbad using hfail
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, φ, hφ, hlim⟩ :=
    trapezoidPairVertex_isCompact.isSeqCompact
      (x := fun n => trapezoidPairVertex (t n)) (fun n => ⟨t n, ht n, rfl⟩)
  obtain ⟨r, hr, β, hβ, htest⟩ := trapezoidPair_exists_vertexBall_uniform_localDivergenceTest ht₀
  have hsmall := ((tendsto_order.1 (hδ.comp hφ.tendsto_atTop)).2 _
    (lt_min (half_pos hr) hβ))
  obtain ⟨n, hnear, hnδ⟩ :=
    ((Metric.tendsto_nhds.mp hlim (r / 2) (half_pos hr)).and hsmall).exists
  change δ (φ n) < min (r / 2) β at hnδ
  change dist (trapezoidPairVertex (t (φ n))) (trapezoidPairVertex t₀) < r / 2 at hnear
  have hd : dist (N (φ n)).mesh.vertex (trapezoidPairVertex t₀) < r := by
    refine (dist_triangle _ (trapezoidPairVertex (t (φ n))) _).trans_lt ?_
    linarith only [hN (φ n), hnear, hnδ.trans_le (min_le_left _ _)]
  exact hbad (φ n) (hasTest_mono (hnδ.trans_le (min_le_right _ _)).le (htest _ hd))

end
end ElmanSilvesterWathen.Chapter03
