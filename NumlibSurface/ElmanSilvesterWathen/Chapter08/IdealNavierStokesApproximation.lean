/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StabilizedNavierStokesGalerkin
import NumlibSurface.ElmanSilvesterWathen.Chapter08.IdealLinearApproximation

/-! # Fixed-viscosity approximation with the ideal macroelement jump -/

open Filter MeasureTheory Module TopologicalSpace
open scoped ENNReal Topology
open ContinuousLinearMap

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03
open scoped Chapter08
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

noncomputable section

variable {Ω : Opens (FlowSpace 2)}
  [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace 2)))]

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Pair" => StokesDiscretePair Ω

set_option maxHeartbeats 15000000 in
set_option synthInstance.maxHeartbeats 180000 in
-- The normalized weak rows are transported between the continuous, fine, and coarse mixed spaces.
/-- For fixed positive viscosity, the ideally stabilized rectangular
Navier–Stokes approximation is locally quasi-optimal around a nonsingular
regular weak solution. The best pressure error uses macroelement constants. -/
theorem navierStokesIdealGalerkin_fixedReynolds
    (E : NavierStokesL4Embedding Ω) {X : Submodule ℝ U}
    [CompleteSpace X] [CompleteSpace Q]
    {σ : Measure (FlowSpace 2)} {trD : U →L[ℝ] StokesBoundaryValues σ}
    {g : StokesBoundaryValues σ} (hX : X ≤ homogeneousVelocitySpace Ω trD)
    (ℓ : U →L[ℝ] ℝ) {ν : ℝ} (hν : 0 < ν) (lift : U) (x : Pair X Q)
    (hexact : IsWeakNavierStokesForLoad Ω E trD g ν ℓ (lift + (x.fst : U)) (ν • (x.snd : P)))
    (hE : IsCompactOperator E.toL4)
    (hStokes : (stokesDiscreteMixedForm Ω X Q).IsInvertible)
    (hNewton : (scaledNavierStokesMixedJacobian Ω E X Q ν (lift + x.fst)).IsInvertible)
    {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n)) (R : ∀ n, PoissonRectangleSideRefinement (M n))
    (A : ∀ n, StokesRectangleMacroelementPartition (J := J n) (M n) (R n))
    (Xh : ℕ → Submodule ℝ U) [∀ n, FiniteDimensional ℝ (Xh n)]
    (hsub : ∀ n, Xh n ≤ X)
    (hU : ∀ v : X, Tendsto (fun n => Metric.infDist v
      (Set.range (Submodule.inclusion (hsub n)))) atTop (𝓝 0))
    (hP : ∀ p : Q, Tendsto (fun n => Metric.infDist p
      (Set.range (Submodule.inclusion (show stokesRectangleCoarseMeanZero (A n) ≤ Q from inf_le_right))))
      atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ n (z : Pair (Xh n) (stokesRectanglePZeroMeanZero (M n))),
      γ * ‖z‖ ≤ ‖(stokesDiscreteMixedForm Ω (Xh n) (stokesRectanglePZeroMeanZero (M n)) -
        scaledIdealNavierStokesPressurePenalty Ω (Xh n) (stokesRectanglePZeroMeanZero (M n)) (A n)) z‖) :
    ∃ K > 0, ∃ r > 0, ∀ᶠ n in atTop, ∃ y : Pair (Xh n) (stokesRectanglePZeroMeanZero (M n)),
      let Qh := stokesRectanglePZeroMeanZero (M n)
      let i := stokesConformingPair Ω (hsub n) (show Qh ≤ Q from inf_le_right)
      let row := fun (z : Pair (Xh n) Qh) => IsIdeallyStabilizedNavierStokes Ω E (Xh n) Qh (A n)
        ν lift ℓ z.fst (ν • z.snd)
      row y ∧
      ‖i y - x‖ ≤ K * (Metric.infDist x.fst (Set.range (Submodule.inclusion (hsub n))) +
        Metric.infDist x.snd (Set.range (Submodule.inclusion
          (show stokesRectangleCoarseMeanZero (A n) ≤ Q from inf_le_right)))) ∧
      ‖i y - x‖ ≤ r ∧ ∀ z : Pair (Xh n) Qh, ‖i z - x‖ ≤ r → row z → z = y := by
  let Qh (n : ℕ) := stokesRectanglePZeroMeanZero (M n)
  let Qc (n : ℕ) := stokesRectangleCoarseMeanZero (A n)
  let Y (n : ℕ) := Pair (Xh n) (Qh n)
  let i (n : ℕ) := stokesConformingPair Ω (hsub n) (show Qh n ≤ Q from inf_le_right)
  let ic (n : ℕ) := stokesConformingPair Ω (hsub n) (show Qc n ≤ Q from inf_le_right)
  let W (n : ℕ) := (ic n).toLinearMap.range
  let C (n : ℕ) := scaledIdealNavierStokesPressurePenalty Ω X Q (A n)
  let : ∀ n, FiniteDimensional ℝ (Qh n) := fun n => Submodule.finiteDimensional_of_le
    (show Qh n ≤ (stokesRectanglePZeroExpansion (M n)).range from inf_le_left)
  let : ∀ n, FiniteDimensional ℝ (Y n) := fun n =>
    (WithLp.linearEquiv 1 ℝ (Xh n × Qh n)).symm.finiteDimensional
  have hWV (n : ℕ) : W n ≤ (i n).toLinearMap.range := by
    have hq : Qc n ≤ Qh n := inf_le_inf (stokesRectangleMacroelementPressureSpace_le (A n)) le_rfl
    let j := stokesConformingPair Ω (show Xh n ≤ Xh n from le_rfl) hq
    rintro w ⟨z, rfl⟩
    exact ⟨j z, rfl⟩
  have hC (n : ℕ) (w : W n) : C n w = 0 := by
    obtain ⟨v, hv⟩ := w.property
    have hs : (((ic n) v).snd : P) = (w.val.snd : P) :=
      congrArg (fun u : Pair X Q => (u.snd : P)) hv
    have hp : (w.val.snd : P) ∈ stokesRectangleMacroelementPressureSpace (A n) :=
      hs ▸ (show (((ic n) v).snd : P) ∈ stokesRectangleMacroelementPressureSpace (A n) from v.snd.property.1)
    apply ContinuousLinearMap.ext
    intro z
    change stokesRectangleMacroelementPressureForm (A n) (1 / 4) (w.val.snd : P) (z.snd : P) = 0
    rw [stokesRectangleMacroelementPressureForm_eq_zero_of_mem (A n) _ hp, zero_apply]
  have hW (z : Pair X Q) : Tendsto (fun n => Metric.infDist z (W n : Set (Pair X Q))) atTop (𝓝 0) := by
    have hh := (hU z.fst).add (hP z.snd)
    rw [add_zero] at hh
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    exact (stokesConformingPair_infDist Ω (hsub n) (show Qc n ≤ Q from inf_le_right) z).symm
  let S := stokesDiscreteMixedForm Ω X Q
  have hRestrict (n : ℕ) : (S - C n).bilinearComp (i n).toContinuousLinearMap (i n).toContinuousLinearMap =
      stokesDiscreteMixedForm Ω (Xh n) (Qh n) -
        scaledIdealNavierStokesPressurePenalty Ω (Xh n) (Qh n) (A n) := by
    apply ContinuousLinearMap.ext
    intro y
    apply ContinuousLinearMap.ext
    intro z
    rfl
  have hb (n : ℕ) (y : Y n) :
      γ * ‖y‖ ≤ ‖((S - C n).bilinearComp (i n).toContinuousLinearMap (i n).toContinuousLinearMap) y‖ :=
    (congrArg (fun B : Y n →L[ℝ] Y n →L[ℝ] ℝ => γ * ‖y‖ ≤ ‖B y‖) (hRestrict n)).mpr (hB n y)
  obtain ⟨K, hK, r, hr, hfin⟩ := navierStokes_stabilizedGalerkin_abstract Ω E hX ℓ hν lift x
    hexact hE hStokes hNewton Y i W hWV hW C hC hγ hb
  refine ⟨K, hK, r, hr, ?_⟩
  filter_upwards [hfin] with n hn
  obtain ⟨y, hy, herr, hball, huniq⟩ := hn
  have hmap (z : Y n) : (∀ w : Y n,
      S (i n z) (i n w) - C n (i n z) (i n w) +
        (scaledMixedLiftForm Ω E X Q ν lift (i n z) (i n w) +
          scaledMixedConvection Ω E X Q ν (i n z) (i n z) (i n w)) =
        scaledMixedLoad Ω E X Q ν lift ℓ (i n w)) ↔
      IsIdeallyStabilizedNavierStokes Ω E (Xh n) (Qh n) (A n) ν lift ℓ z.fst (ν • z.snd) :=
    scaledIdeallyStabilizedNavierStokes_iff Ω E (Xh n) (Qh n) (A n) ν hν.ne' lift ℓ z
  have hd := stokesConformingPair_infDist Ω (hsub n) (show Qc n ≤ Q from inf_le_right) x
  refine ⟨y, (hmap y).mp hy, herr.trans_eq (congrArg (K * ·) hd), hball, ?_⟩
  intro z hzne hz
  exact huniq z hzne ((hmap z).mpr hz)

end
end ElmanSilvesterWathen.Chapter08
