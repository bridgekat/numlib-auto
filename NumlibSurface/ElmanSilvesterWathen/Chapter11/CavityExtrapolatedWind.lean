/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityDiscreteStability

/-! # Small-step invertibility with the extrapolated cavity wind -/

open ContinuousLinearMap Matrix MeasureTheory Set TopologicalSpace Module

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter04 Chapter08 Chapter10

noncomputable section

section Assembly

variable {Ω : Opens (FlowSpace 2)} (E : NavierStokesL4Embedding Ω)
variable {X : Submodule ℝ (StokesVelocity Ω)} {P : Submodule ℝ (StokesPressure Ω)}
variable {S : Submodule ℝ (BoussinesqTemperature Ω)}
variable {ι κ η : Type*}
variable (φ : Basis ι ℝ X) (ψ : Basis κ ℝ P) (χ : Basis η ℝ S)

private theorem boussinesqTemperatureConvection_eq_component (w : StokesVelocity Ω)
    (θ s : BoussinesqTemperature Ω) :
    boussinesqTemperatureConvection Ω E w θ s =
      navierStokesConvection Ω E w (PiLp.single 2 (1 : Fin 2) θ) (PiLp.single 2 (1 : Fin 2) s) := by
  simpa only [ite_true] using (boussinesqVelocityConvection_single E w 1 1 θ s).symm

private theorem continuous_cavity_velocity_convection (u v : StokesVelocity Ω) :
    Continuous fun w : StokesVelocity Ω => navierStokesConvection Ω E w u v :=
  ((navierStokesConvection Ω E).continuous.clm_apply continuous_const).clm_apply continuous_const

private theorem continuous_cavity_temperature_convection (f g : BoussinesqTemperature Ω) :
    Continuous fun w : StokesVelocity Ω => boussinesqTemperatureConvection Ω E w f g := by
  simp_rw [boussinesqTemperatureConvection_eq_component E]
  exact continuous_cavity_velocity_convection E _ _

set_option maxHeartbeats 2500000 in
-- The coordinate row types are different for velocity, pressure and temperature.
/-- The assembled matrix (11.27) varies continuously with the step and a
continuous frozen wind, including at the zero-step mass system. -/
theorem boussinesqBlockMatrix_continuous_step_wind (D : BoussinesqStepData Ω)
    (w : ℝ → StokesVelocity Ω) (hw : Continuous w) :
    Continuous fun k : ℝ =>
      boussinesqBlockMatrix E {D with step := k, wind := w k} X P S φ ψ χ := by
  apply continuous_matrix
  intro i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j
  all_goals simp only [boussinesqBlockMatrix, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply]
  · simp only [boussinesqVelocityMatrix, BoussinesqStepData.velocityOperator,
      add_apply, smul_apply, smul_eq_mul]
    have hc := (continuous_cavity_velocity_convection E (φ j : StokesVelocity Ω)
      (φ i : StokesVelocity Ω)).comp hw
    fun_prop
  · exact continuous_const
  · change Continuous fun k : ℝ => -(k / 2) * boussinesqBuoyancy Ω D.up (χ j) (φ i)
    fun_prop
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · simp only [boussinesqTemperatureMatrix, BoussinesqStepData.temperatureOperator,
      add_apply, smul_apply, smul_eq_mul]
    have hc := (continuous_cavity_temperature_convection E
      (χ j : BoussinesqTemperature Ω) (χ i : BoussinesqTemperature Ω)).comp hw
    fun_prop

variable [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq ι] [DecidableEq κ] [DecidableEq η]

set_option maxHeartbeats 2500000 in
-- Use the mass positivity of the actual weak forms and the signed divergence rank.
/-- A full pressure rank and the two physical mass matrices imply invertibility
near zero for any continuous prescribed extrapolated wind. -/
theorem boussinesqBlockMatrix_smallStep_isUnit (D : BoussinesqStepData Ω)
    (w : ℝ → StokesVelocity Ω) (hw : Continuous w)
    (hν : 0 ≤ D.viscosity) (hε : 0 ≤ D.diffusivity)
    (hB : Function.Injective (mixedStokesDivergence Ω φ ψ)ᵀ.mulVec) :
    ∃ δ > 0, ∀ k : ℝ, |k| < δ →
      IsUnit (boussinesqBlockMatrix E {D with step := k, wind := w k} X P S φ ψ χ) := by
  let A (k : ℝ) := boussinesqBlockMatrix E {D with step := k, wind := w k} X P S φ ψ χ
  let D₀ : BoussinesqStepData Ω := {D with step := 0, wind := 0}
  have hA₀ : A 0 = boussinesqBlockMatrix E D₀ X P S φ ψ χ := by
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp [A, D₀, boussinesqBlockMatrix, boussinesqVelocityMatrix, boussinesqTemperatureMatrix,
        BoussinesqStepData.velocityOperator, BoussinesqStepData.temperatureOperator]
  let F := boussinesqVelocityMatrix E D₀ X φ
  have hQ : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (F *ᵥ x) := by
    intro x hx
    exact boussinesqVelocityMatrix_quadratic_pos_of_convection_self_eq_zero φ E D₀
      le_rfl hν (fun u => by simp [D₀]) hx
  have hF : IsUnit F := by
    apply isUnit_of_posDef_hermitianPart
    apply (posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos _).mpr
    simpa only [star_trivial, RCLike.re_to_real] using hQ
  have hS := boussinesqSchur_isUnit hF hQ hB
  have hT := boussinesqTemperatureMatrix_isUnit S χ E D₀ hε le_rfl (fun x => by
    have hN : ((fun i j => boussinesqTemperatureConvection Ω E D₀.wind (χ j) (χ i)) :
        Matrix η η ℝ) = 0 := by
      ext i j
      change boussinesqTemperatureConvection Ω E 0 (χ j) (χ i) = 0
      rw [boussinesqTemperatureConvection_eq_component E, map_zero, zero_apply, zero_apply]
    rw [hN]
    change 0 ≤ x ⬝ᵥ ((0 : Matrix η η ℝ) *ᵥ x)
    simp)
  have h₀ : IsUnit (A 0) := by
    rw [hA₀, boussinesqBlockMatrix_eq_systemMatrix]
    exact boussinesqSystemMatrix_isUnit _ _ _ _ hF hS hT
  have hdet : Continuous fun k => (A k).det :=
    (boussinesqBlockMatrix_continuous_step_wind E φ ψ χ D w hw).matrix_det
  have hopen : IsOpen {k : ℝ | (A k).det ≠ 0} := isOpen_ne_fun hdet continuous_const
  have hmem : 0 ∈ {k : ℝ | (A k).det ≠ 0} :=
    isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp h₀)
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
  refine ⟨δ, hδ, fun k hk => (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hnear ?_))⟩
  simpa [Real.dist_eq] using hk

end Assembly


section Fitted

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)

local notation "G" => rectangularCavity L H

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local instance {I : Type} (M : PoissonRectangleQ1Mesh G I) : DecidableEq M.Vertex :=
  Classical.decEq _

set_option maxHeartbeats 3500000 in
-- The fitted velocity, pressure and thermal bases carry distinct coefficient spaces.
/-- On a fixed fitted rectangular $Q_2$–$Q_1$–$Q_2$ cavity mesh, the actual
extrapolation (11.15) yields a nonsingular gauged step for all sufficiently
small positive steps. The two previous velocities are fixed. -/
theorem cavityFittedBoussinesqExtrapolatedMatrix_smallStep_isUnit
    {I : Type} [Finite I] [Nontrivial I] (M : PoissonRectangleQ1Mesh G I)
    (R : PoissonRectangleSideRefinement M) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (ha : ∀ i, (M.cells i).aspect ≤ ρ) (heating : CavityHeating) (anchor : M.Vertex)
    (D : BoussinesqStepData G) (prev : StokesVelocity G) (kOld : ℝ)
    (hν : 0 ≤ D.viscosity) (hε : 0 ≤ D.diffusivity) :
    ∃ δ > 0, ∀ k : ℝ, 0 < k → k < δ →
      IsUnit (cavityFittedBoussinesqMatrix hL hH M heating anchor
        {D with step := k, wind := equation_11_15 kOld k prev D.velocity}) := by
  let : IsFiniteMeasure (volume.restrict (G : Set (FlowSpace 2))) :=
    isFiniteMeasure_restrict.mpr ((rectangularCavityBoundaryData hL hH).isBounded.measure_lt_top.ne)
  let w (k : ℝ) := equation_11_15 kOld k prev D.velocity
  have hw : Continuous w := by
    unfold w equation_11_15 equation_10_31
    fun_prop
  obtain ⟨δ, hδ, hmain⟩ := boussinesqBlockMatrix_smallStep_isUnit
    (cavityL4Embedding hL hH) (stokesFittedTaylorHoodVelocityBasis M)
    (stokesFittedTaylorHoodPressureBasis M anchor) (cavityFittedTemperatureBasis M hL hH heating)
    D w hw hν hε (cavityFittedTaylorHood_transpose_injective hL hH M R hρ ha anchor)
  exact ⟨δ, hδ, fun k hk hkδ => hmain k (by rwa [abs_of_pos hk])⟩

set_option maxHeartbeats 4500000 in
-- Reconstruct the physical endpoint from its three independently assembled coordinate spaces.
/-- At fixed mesh and old data, the small extrapolated-wind step has a unique
fitted weak endpoint with the physical ramped trace at the new time. -/
theorem cavityFittedBoussinesqExtrapolatedStep_existsUnique
    {I : Type} [Finite I] [Nontrivial I] (M : PoissonRectangleQ1Mesh G I)
    (R : PoissonRectangleSideRefinement M) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (ha : ∀ i, (M.cells i).aspect ≤ ρ) (heating : CavityHeating) (anchor : M.Vertex)
    (D : BoussinesqStepData G) (prev : StokesVelocity G) (kOld : ℝ)
    (hν : 0 ≤ D.viscosity) (hε : 0 ≤ D.diffusivity) :
    letI := (rectangularCavityBoundaryData hL hH).isFiniteMeasure_volume_restrict
    let X := stokesRectangleQ2VelocitySpace M
    let P := stokesRectangleQ1MeanZero M
    let S := cavityFittedTemperatureSpace M hL hH heating
    let φ := stokesFittedTaylorHoodVelocityBasis M
    let ψ := stokesFittedTaylorHoodPressureBasis M anchor
    let χ := cavityFittedTemperatureBasis M hL hH heating
    let E := cavityL4Embedding hL hH
    ∃ δ > 0, ∀ k : ℝ, 0 < k → k < δ → ∀ t₀ t₁ : ℝ,
      D.velocity ∈ X →
      D.temperature ∈ M.tensorSpace (PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)) →
      D.temperature ∈ cavityTemperatureTrial hL hH (cavityTemperatureDatum hL hH heating t₀) →
      let Dk : BoussinesqStepData G :=
        {D with step := k, wind := equation_11_15 kOld k prev D.velocity}
      let lt := (2 / k) •
        (cavityTemperatureLift hL hH heating t₁ - cavityTemperatureLift hL hH heating t₀)
      ∃! a : (Fin (finrank ℝ X) → ℝ) × ({v : M.Vertex // v ≠ anchor} → ℝ) ×
          (Fin (finrank ℝ S) → ℝ),
        let z := boussinesqIncrementCoordinates X P S φ ψ χ 0 lt a.1 a.2.1 a.2.2
        let u := D.velocity + k • z.1
        let θ := D.temperature + (k / 2) • z.2.2
        IsBoussinesqEndpoint E Dk X P S (cavityVelocityTests hL hH : Set (StokesVelocity G))
          (cavityTemperatureTrial hL hH (cavityTemperatureDatum hL hH heating t₁)) u z.2.1 θ ∧
          u ∈ X ∧
            θ ∈ M.tensorSpace (PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)) := by
  let := (rectangularCavityBoundaryData hL hH).isFiniteMeasure_volume_restrict
  intro X P S φ ψ χ E
  obtain ⟨δ, hδ, hs⟩ :=
    cavityFittedBoussinesqExtrapolatedMatrix_smallStep_isUnit hL hH M R hρ ha heating anchor
      D prev kOld hν hε
  refine ⟨δ, hδ, ?_⟩
  intro k hk hkδ t₀ t₁ hu ht ht₀ Dk lt
  exact cavityFittedBoussinesqStep_existsUnique_of_isUnit hL hH M heating anchor Dk hk
    (hs k hk hkδ) t₀ t₁ hu ht ht₀

end Fitted

end
end ElmanSilvesterWathen.Chapter11
