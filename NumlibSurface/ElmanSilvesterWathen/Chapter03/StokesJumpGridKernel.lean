/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealStokesStability

/-! # Nullspace of the assembled jump-stabilized Stokes problem -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V} {I J : Type*} [Fintype I] [Fintype J]
  [IsFiniteMeasure (volume.restrict (D : Set V))]
  {M : PoissonRectangleQ1Mesh D I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)

local notation "P" => StokesPressure D
local notation "U" => StokesVelocity D
local notation "Q" => LinearMap.range (stokesRectanglePZeroExpansion M)
local notation "Q₀" => stokesRectanglePZeroMeanZero M
local notation "C" => stokesRectangleMacroelementPressureForm A (1 / 4)
local notation "F" => stabilizedStokesMixedForm D C

omit [IsFiniteMeasure (volume.restrict (D : Set V))] in
private theorem stabilized_pressure_nonneg (p : P) : 0 ≤ C p p := by
  rw [stokesRectangleMacroelementPressureForm_apply]
  exact stokesRectangleMacroelementJump_nonneg A (by norm_num) _

set_option maxHeartbeats 4600000 in
-- The assembled mixed form is tested on both pressure gauges.
/-- The kernel of the actual ideal-jump form consists of zero velocity and
constant pressure subject to the remaining normal-flux tests. The mean-zero
stability bound is needed only on the homogeneous test subspace. -/
theorem stokesJumpStabilizationGrid_kernel
    (X₀ X : Submodule ℝ U) (hX₀ : X₀ ≤ X)
    (hflux₀ : ∀ v : X₀, (∫ x in (D : Set V), stokesDivergence D v x) = 0)
    (ha : ∀ v : X, (v : U) ≠ 0 → 0 < stokesVelocityForm D v v)
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ z : StokesDiscretePair D X₀ Q₀, γ * ‖z‖ ≤
      ‖(stokesDiscreteMixedForm D X₀ Q₀ -
        Chapter08.scaledIdealNavierStokesPressurePenalty D X₀ Q₀ A) z‖)
    (u : X) (p : Q) :
    (∀ (v : X) (q : Q), F ((u : U), (p : P)) ((v : U), (q : P)) = 0) ↔
      (u : U) = 0 ∧ ∃ c : ℝ, (p : P) = c • stokesConstantPressure D ∧
        ∀ v : X, c * (∫ x in (D : Set V), stokesDivergence D v x) = 0 := by
  classical
  have hc : stokesConstantPressure D ∈ stokesRectangleMacroelementPressureSpace A :=
    stokesRectangleMacroelementPressureSpace_one A
  have hC₁ : C (stokesConstantPressure D) = 0 :=
    stokesRectangleMacroelementPressureForm_eq_zero_of_mem A _ hc
  have hqconst : stokesConstantPressure D ∈ Q := stokesRectangleMacroelementPressureSpace_le A hc
  have hrow (q : P) (v : U) :
      F ((u : U), (p : P)) (v, q) =
        stokesVelocityForm D u v - stokesPressureForm D p v - stokesPressureForm D q u -
          C p q :=
    NonlinearGalerkin.stabilizedMixedForm_apply (stokesVelocityForm D) (stokesPressureForm D)
      C ((u : U), (p : P)) (v, q)
  have hconst (v : U) :
      stokesPressureForm D (stokesConstantPressure D) v =
        ∫ x in (D : Set V), stokesDivergence D v x :=
    stokesConstantPressure_inner D (stokesDivergence D v)
  constructor
  · intro h
    have hen := h u (-p)
    rw [hrow] at hen
    simp only [Submodule.coe_neg, map_neg, neg_apply] at hen
    have hu : (u : U) = 0 := by
      by_contra hn
      have hv := ha u hn
      have hp := stabilized_pressure_nonneg A (p : P)
      linarith only [hen, hv, hp]
    have hpV (v : X) : stokesPressureForm D p v = 0 := by
      have hh := h v 0
      rw [hrow, hu] at hh
      simpa only [Submodule.coe_zero, map_zero, zero_apply, sub_zero, zero_sub, neg_eq_zero]
        using hh
    have hpQ (q : Q) : C p q = 0 := by
      have hh := h 0 q
      rw [hrow, hu] at hh
      simpa only [Submodule.coe_zero, map_zero, zero_apply, sub_zero, zero_sub, neg_eq_zero]
        using hh
    let p₀ := stokesPressureMeanZeroProjection D (p : P)
    let c : ℝ := (∫ x in (D : Set V), (p : P) x) / (volume (D : Set V)).toReal
    have hp₀ : p₀ = (p : P) - c • stokesConstantPressure D :=
      stokesPressureMeanZeroProjection_eq_sub_average D p
    have hp₀mem : p₀ ∈ Q₀ := by
      refine ⟨?_, stokesPressureMeanZeroProjection_mem D p⟩
      change p₀ ∈ Q
      rw [hp₀]
      exact Submodule.sub_mem _ p.property (Submodule.smul_mem _ c hqconst)
    let z : StokesDiscretePair D X₀ Q₀ := WithLp.toLp 1 (0, ⟨p₀, hp₀mem⟩)
    have hz : (stokesDiscreteMixedForm D X₀ Q₀ -
        Chapter08.scaledIdealNavierStokesPressurePenalty D X₀ Q₀ A) z = 0 := by
      ext w
      change stokesMixedForms D (0, p₀) ((w.fst : U), (w.snd : P)) - C p₀ w.snd = 0
      have hq : C p₀ w.snd = 0 := by
        rw [hp₀, map_sub, sub_apply, map_smul, hC₁]
        simp only [smul_zero, zero_apply, sub_zero]
        exact hpQ ⟨w.snd, w.snd.property.1⟩
      have hb : stokesPressureForm D p₀ w.fst = 0 := by
        change stokesPressureForm D (stokesPressureMeanZeroProjection D p) w.fst = 0
        rw [stokesPressureForm_meanZeroProjection_eq D (p : P) (hflux₀ w.fst)]
        exact hpV ⟨w.fst, hX₀ w.fst.property⟩
      rw [stokesMixedForms_apply, hq, hb]
      simp
    have hz₀ : z = 0 := by
      have hh := hB z
      rw [hz, norm_zero] at hh
      by_contra hn
      exact (not_lt_of_ge hh) (mul_pos hγ (norm_pos_iff.2 hn))
    have hproj : p₀ = 0 := by
      exact congrArg (fun z' : StokesDiscretePair D X₀ Q₀ => (z'.snd : P)) hz₀
    have hp' : (p : P) = c • stokesConstantPressure D := sub_eq_zero.mp (hp₀.symm.trans hproj)
    refine ⟨hu, c, hp', fun v => ?_⟩
    have hh := hpV v
    rw [hp', map_smul, smul_apply, smul_eq_mul, hconst] at hh
    exact hh
  · rintro ⟨hu, c, hp, hflux⟩ v q
    have hb : stokesPressureForm D p v = 0 := by
      rw [hp, map_smul, smul_apply, smul_eq_mul, hconst]
      exact hflux v
    have hpen : C p q = 0 := by
      rw [hp, map_smul, hC₁]
      simp
    rw [hrow, hu, hb, hpen]
    simp

/-- In an enclosed flow the full pressure space leaves precisely the
constant-pressure nullspace of Equation (3.85). -/
theorem stokesJumpStabilizationGrid_kernel_enclosed
    (X : Submodule ℝ U)
    {B : BoundaryData D} (T : B.TraceFamily)
    (htrace : ∀ v : X, stokesBoundaryTrace D T univ v = 0)
    (ha : ∀ v : X, (v : U) ≠ 0 → 0 < stokesVelocityForm D v v)
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ z : StokesDiscretePair D X Q₀, γ * ‖z‖ ≤
      ‖(stokesDiscreteMixedForm D X Q₀ -
        Chapter08.scaledIdealNavierStokesPressurePenalty D X Q₀ A) z‖)
    (u : X) (p : Q) :
    (∀ (v : X) (q : Q), F ((u : U), (p : P)) ((v : U), (q : P)) = 0) ↔
      (u : U) = 0 ∧ ∃ c : ℝ, (p : P) = c • stokesConstantPressure D := by
  have hf (v : X) := stokesDivergence_integral_eq_zero_of_fullTrace D T (htrace v)
  rw [stokesJumpStabilizationGrid_kernel A X X le_rfl hf ha hγ hB u p]
  simp only [hf, mul_zero, implies_true, and_true]

/-- A discrete test with nonzero net outlet flux removes the constant
pressure from the nullspace of the physical jump-stabilized system. -/
theorem stokesJumpStabilizationGrid_kernel_of_outlet
    (X₀ X : Submodule ℝ U) (hX₀ : X₀ ≤ X)
    (hflux₀ : ∀ v : X₀, (∫ x in (D : Set V), stokesDivergence D v x) = 0)
    (hflux : ∃ v : X, (∫ x in (D : Set V), stokesDivergence D v x) ≠ 0)
    (ha : ∀ v : X, (v : U) ≠ 0 → 0 < stokesVelocityForm D v v)
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ z : StokesDiscretePair D X₀ Q₀, γ * ‖z‖ ≤
      ‖(stokesDiscreteMixedForm D X₀ Q₀ -
        Chapter08.scaledIdealNavierStokesPressurePenalty D X₀ Q₀ A) z‖)
    (u : X) (p : Q) :
    (∀ (v : X) (q : Q), F ((u : U), (p : P)) ((v : U), (q : P)) = 0) ↔
      (u : U) = 0 ∧ (p : P) = 0 := by
  rw [stokesJumpStabilizationGrid_kernel A X₀ X hX₀ hflux₀ ha hγ hB u p]
  obtain ⟨v, hv⟩ := hflux
  constructor
  · rintro ⟨hu, c, hp, hc⟩
    have hc₀ : c = 0 := (mul_eq_zero.mp (hc v)).resolve_right hv
    exact ⟨hu, by simpa only [hc₀, zero_smul] using hp⟩
  · rintro ⟨hu, hp⟩
    exact ⟨hu, 0, by rw [hp, zero_smul], fun _ => zero_mul _⟩

set_option maxHeartbeats 3500000 in
-- The existing macroelement bound is applied to the fixed mesh as a constant family.
/-- The four-cell reference coercivity and the physical coarse-pressure
tests supply the gauged stability used by the full grid kernel theorem. -/
theorem stokesJumpStabilizationGrid_kernel_of_coarseTests
    (href : ∀ j, Nonempty (StokesRectangleMacroelementReference
      (id : Fin 4 → Fin 4) (fun a => a + 1) A j))
    (X₀ X : Submodule ℝ U) (hX₀ : X₀ ≤ X)
    (hflux₀ : ∀ v : X₀, (∫ x in (D : Set V), stokesDivergence D v x) = 0)
    {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L)
    (ha : ∀ v : X, α * ‖v‖ ^ 2 ≤ stokesVelocityForm D v v)
    (hcoarse : ∀ p : Q₀, ∃ v : X₀,
      let p₀ := stokesRectangleMacroelementGaugedProjection A p
      ‖v‖ ≤ L * ‖p₀‖ ∧ ‖p₀‖ ^ 2 ≤ stokesPressureForm D (p₀ : P) v)
    (u : X) (p : Q) :
    (∀ (v : X) (q : Q), F ((u : U), (p : P)) ((v : U), (q : P)) = 0) ↔
      (u : U) = 0 ∧ ∃ c : ℝ, (p : P) = c • stokesConstantPressure D ∧
        ∀ v : X, c * (∫ x in (D : Set V), stokesDivergence D v x) = 0 := by
  have hcoerce (v : X₀) : α * ‖v‖ ^ 2 ≤ stokesVelocityForm D v v :=
    ha ⟨v, hX₀ v.property⟩
  obtain ⟨γ, hγ, hstable⟩ := Chapter08.exists_stokesRectangleIdeal_bStable
    (fun _ : ℕ => M) (fun _ => R) (fun _ => A) (fun _ => href)
    (fun _ => X₀) hα hL (fun _ => hcoerce) (fun _ => hcoarse)
  have hpos (v : X) (hv : (v : U) ≠ 0) : 0 < stokesVelocityForm D v v := by
    have hne : v ≠ 0 := fun h => hv (congrArg Subtype.val h)
    exact (mul_pos hα (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hne))).trans_le (ha v)
  exact stokesJumpStabilizationGrid_kernel A X₀ X hX₀ hflux₀ hpos hγ (hstable 0) u p

end
end ElmanSilvesterWathen.Chapter03
