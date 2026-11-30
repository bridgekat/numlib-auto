/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.RegularOpen
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedStabilizedLiftRate
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1NaturalOutletRate
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedTaylorHoodTheorem

/-!
# Elman, Silvester and Wathen, Chapter 3: Physical first-order estimates for the stabilized rectangular Stokes pairs

This module accompanies Chapter 3 of [elman2014finite]. The fitted $Q_1$–$P_0$ test spaces use the
homogeneous essential velocity trace and the physical cell-constant pressure, with its mean-zero
gauge on an enclosure.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D

private theorem fittedStabilized_trace_of_nodalRepresentative
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily) (Γ : Set V)
    (u : Fin 2 → H[2,Ω]) (f : Fin 2 → V → ℝ)
    (hf : ∀ i, fn (u i) =ᵐ[μ[Ω]] f i)
    (hfc : ∀ i, ContinuousOn (f i) (closure (Ω : Set V)))
    (wD : StokesBoundaryValues (B.σ.restrict Γ))
    (hw : stokesBoundaryTrace Ω T Γ (stokesVelocityOfH2 Ω u) = wD) :
    ∀ i, (wD i : V → ℝ) =ᵐ[B.σ.restrict Γ] f i := by
  intro i
  let v := stokesVelocityOfH2 Ω u
  have hi : wD i = poissonBoundaryTrace T Γ (v i) := by
    rw [← hw, stokesBoundaryTrace_apply]
  rw [hi]
  exact (poissonBoundaryTrace_ae_eq T Γ (v i)).trans
    (ae_restrict_of_ae (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top (v i) (f i) (hf i) (hfc i)))

private theorem fittedStabilized_openNatural_of_not_enclosed
    {Ω : Opens V} {Γ : Set V} (hclosed : IsClosed (frontier (Ω : Set V) ∩ Γ))
    (he : ¬ frontier (Ω : Set V) ⊆ Γ) :
    ∃ O : Set V, IsOpen O ∧ (frontier (Ω : Set V) ∩ O ⊆ Γᶜ) ∧
      (O ∩ frontier (Ω : Set V)).Nonempty := by
  let O := (frontier (Ω : Set V) ∩ Γ)ᶜ
  obtain ⟨x, hx, hxΓ⟩ := Set.not_subset.mp he
  refine ⟨O, hclosed.isOpen_compl, ?_, ⟨x, (fun h => hxΓ h.2), hx⟩⟩
  intro y hy hyΓ
  exact hy.2 ⟨hy.1, hyΓ⟩

/-- The fitted $Q_1$–$P_0$ test spaces use the homogeneous essential velocity
trace and the physical cell-constant pressure, with its mean-zero gauge
on an enclosure. -/
def stokesRectangularJumpStokesSpaces
    {Ω : Opens V} [IsFiniteMeasure μ[Ω]] {B : BoundaryData Ω}
    {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
    (S : PoissonRectangleSideRefinement M)
    (hI : M.triangulation.InteriorEdgesSubset) (T : B.TraceFamily) (Γ : Set V) :
    Submodule ℝ (StokesVelocity Ω) × Submodule ℝ (StokesPressure Ω) :=
  open Classical in
  if frontier (Ω : Set V) ⊆ Γ then
    (stokesRectangleQ1VelocityTestSpace M S hI, stokesRectanglePZeroMeanZero M)
  else
    (stokesRectangleQ1MixedTestSpace M T Γ, LinearMap.range (stokesRectanglePZeroExpansion M))

set_option maxHeartbeats 10500000 in
-- Use the fitted finite-element spaces in the gauge selected by the boundary.
/-- **Theorem 3.11** of [elman2014finite] for physical fitted rectangles.
With the ideal four-cell jump coefficient $1/4$, the $Q_1$–$P_0$ Galerkin
solution with its nodal essential lift has first-order velocity and
pressure error on sufficiently fine aspect-bounded meshes. The pressure
gauge is determined by whether the essential frontier closes the domain. -/
theorem theorem_3_11
    {Ω : Opens V} [IsFiniteMeasure μ[Ω]]
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hconn : IsConnected (Ω : Set V))
    {Γ : Set V} (hΓ : MeasurableSet Γ) (hclosed : IsClosed (frontier (Ω : Set V) ∩ Γ))
    (hessential : (hLipschitz.boundaryData hb).σ Γ ≠ 0)
    {I J : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
    [∀ k, LinearOrder (J k)] [∀ k, Nonempty (I k)]
    (M : ∀ k, PoissonRectangleQ1Mesh Ω (I k))
    (S : ∀ k, PoissonRectangleSideRefinement (M k))
    (A : ∀ k, StokesRectangleMacroelementPartition (J := J k) (M k) (S k))
    (G : ∀ k, StokesRectangleMacroelementGeometry (A k))
    (hG : ∀ k, StokesRectangleMacroelementConnectivity (G k))
    (refs : ∀ k j, StokesRectangleMacroelementReference (id : Fin 4 → Fin 4)
      (fun i => i + 1) (A k) j)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ k i, ((M k).cells i).aspect ≤ ρ)
    (hm : ∀ k, (M k).meshSize ≤ 1) :
    ∃ ε > 0, ∃ C > 0, ∀ k,
      stokesRectangleEssentialBoundaryFitted (M k) Γ → (M k).meshSize ≤ ε →
      ∀ (u : Fin 2 → H[2,Ω]) (p : H[1,Ω])
        (wD : StokesBoundaryValues ((hLipschitz.boundaryData hb).σ.restrict Γ))
        (ℓ : StokesVelocity Ω →L[ℝ] ℝ),
      stokesBoundaryTrace Ω (hLipschitz.traceFamily hb) Γ (stokesVelocityOfH2 Ω u) = wD →
      weakDeriv p 0 ∈ (stokesTaylorHoodContinuousSpaces (hLipschitz.traceFamily hb) Γ).2 →
      (∀ (v : (stokesTaylorHoodContinuousSpaces (hLipschitz.traceFamily hb) Γ).1)
          (q : (stokesTaylorHoodContinuousSpaces (hLipschitz.traceFamily hb) Γ).2),
        stokesMixedForms Ω (stokesVelocityOfH2 Ω u, weakDeriv p 0) (v, q) = ℓ v) →
      ∃ f : Fin 2 → V → ℝ,
        (∀ i, fn (u i) =ᵐ[μ[Ω]] f i) ∧
        (∀ i, ContinuousOn (f i) (closure (Ω : Set V))) ∧
        (∀ i, (wD i : V → ℝ) =ᵐ[(hLipschitz.boundaryData hb).σ.restrict Γ] f i) ∧
        let hI := (M k).triangulation.interiorEdgesSubset_of_regularOpen
          hLipschitz.interior_closure_eq
        let Aₕ := stokesRectangularJumpStokesSpaces (M k) (S k) hI (hLipschitz.traceFamily hb) Γ
        let lift := stokesRectangleQ1VelocityInterpolant (M k) f
        let row := fun (y z : StokesDiscretePair Ω Aₕ.1 Aₕ.2) =>
          stokesMixedForms Ω (lift + y.fst, y.snd) (z.fst, z.snd) -
            stokesRectangleMacroelementPressureForm (A k) (1 / 4) y.snd z.snd = ℓ z.fst
        ∃ y : StokesDiscretePair Ω Aₕ.1 Aₕ.2, (∀ z, row y z) ∧
          ‖stokesVelocityOfH2 Ω u - (lift + y.fst.val)‖ +
            ‖weakDeriv p 0 - (y.snd : StokesPressure Ω)‖ ≤ C * (M k).meshSize *
              (Real.sqrt (∑ i : Fin 2, poissonHessianSq (u i)) + gradNorm p) ∧
          ∀ z : StokesDiscretePair Ω Aₕ.1 Aₕ.2, (∀ t, row z t) → z = y := by
  let tr := hLipschitz.traceFamily hb
  classical
  by_cases he : frontier (Ω : Set V) ⊆ Γ
  · obtain ⟨C, hC, hrate⟩ := theorem_3_11_enclosed_nonhomogeneous_lipschitz
      tr hLipschitz hconn M S A G hG refs hρ ha hm
    refine ⟨1, zero_lt_one, C, hC, ?_⟩
    intro k _ _ u p wD ℓ htrace hp hweak
    have hA : stokesTaylorHoodContinuousSpaces (hLipschitz.traceFamily hb) Γ =
        (stokesZeroBoundaryVelocity Ω, stokesMeanZeroPressure Ω) := ite_eq_left he
    rw [hA] at hp hweak
    let v := stokesVelocityOfH2 Ω u
    obtain ⟨f, hf, hfc, _, hsolve⟩ :=
      hrate k u p (stokesBoundaryTrace Ω tr univ v) ℓ rfl hp hweak
    refine ⟨f, hf, hfc,
      fittedStabilized_trace_of_nodalRepresentative tr Γ u f hf hfc wD htrace, ?_⟩
    have hI := (M k).triangulation.interiorEdgesSubset_of_regularOpen hLipschitz.interior_closure_eq
    have hAh : stokesRectangularJumpStokesSpaces (M k) (S k) hI
        (hLipschitz.traceFamily hb) Γ =
        (stokesRectangleQ1VelocityTestSpace (M k) (S k) hI, stokesRectanglePZeroMeanZero (M k)) :=
      ite_eq_left he
    dsimp only
    rw [hAh]
    exact hsolve
  · obtain ⟨O, hO, hnatural, hne⟩ := fittedStabilized_openNatural_of_not_enclosed hclosed he
    have hσ := hLipschitz.boundaryData_σ_pos_of_isOpen hb hO hne
    obtain ⟨ε, hε, _, C, hC, hrate⟩ :=
      theorem_3_11_rectangularMeshes_openNaturalOutletQ1PZero tr hLipschitz hconn
        hΓ hessential hO hnatural hσ.ne' hρ
    refine ⟨ε, hε, C, hC, ?_⟩
    intro k hfit hsmall u p wD ℓ htrace _ hweak
    have hA : stokesTaylorHoodContinuousSpaces (hLipschitz.traceFamily hb) Γ =
        ((stokesBoundaryTrace Ω tr Γ).ker, ⊤) := ite_eq_right he
    rw [hA] at hweak
    have hw (v : (stokesBoundaryTrace Ω tr Γ).ker) (q : StokesPressure Ω) :
        stokesMixedForms Ω (stokesVelocityOfH2 Ω u, weakDeriv p 0) (v, q) =
          (ℓ + stokesWeakLoad Ω (stokesBoundaryTrace Ω tr Γᶜ) 0) v := by
      simpa only [stokesWeakLoad_zero, add_zero] using hweak v ⟨q, Submodule.mem_top⟩
    obtain ⟨f, hf, hfc, hwf, y, hy, _, _, herr, huniq⟩ :=
      hrate (A k) (G k) (hG k) (refs k) (ha k) hfit hsmall u p wD 0 ℓ htrace hw
    refine ⟨f, hf, hfc, hwf, ?_⟩
    have hI := (M k).triangulation.interiorEdgesSubset_of_regularOpen hLipschitz.interior_closure_eq
    have hAh : stokesRectangularJumpStokesSpaces (M k) (S k) hI (hLipschitz.traceFamily hb) Γ =
        (stokesRectangleQ1MixedTestSpace (M k) tr Γ,
          LinearMap.range (stokesRectanglePZeroExpansion (M k))) :=
      ite_eq_right he
    dsimp only
    rw [hAh]
    refine ⟨y, ?_, herr, ?_⟩
    · simpa only [stokesWeakLoad_zero, add_zero] using hy
    · simpa only [stokesWeakLoad_zero, add_zero] using huniq

/-- The fitted $Q_1$–$Q_1$ test spaces use the homogeneous essential velocity
trace and the physical continuous bilinear pressure, with its mean-zero gauge
on an enclosure. -/
def stokesRectangularProjectionStokesSpaces
    {Ω : Opens V} [IsFiniteMeasure μ[Ω]] {B : BoundaryData Ω}
    {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
    (S : PoissonRectangleSideRefinement M)
    (hI : M.triangulation.InteriorEdgesSubset) (T : B.TraceFamily) (Γ : Set V) :
    Submodule ℝ (StokesVelocity Ω) × Submodule ℝ (StokesPressure Ω) :=
  open Classical in
  if frontier (Ω : Set V) ⊆ Γ then
    (stokesRectangleQ1VelocityTestSpace M S hI, stokesRectangleQ1MeanZero M)
  else
    (stokesRectangleQ1MixedTestSpace M T Γ, stokesRectangleQ1PressureSpace M)

set_option maxHeartbeats 10500000 in
-- Use the fitted finite-element spaces in the gauge selected by the boundary.
/-- **Theorem 3.14** of [elman2014finite] for physical fitted rectangles.
With the cell-average pressure projection, the $Q_1$–$Q_1$ Galerkin
solution with its nodal essential lift has first-order velocity and
pressure error on sufficiently fine aspect-bounded meshes. The pressure
gauge is determined by whether the essential frontier closes the domain. -/
theorem theorem_3_14
    {Ω : Opens V} [IsFiniteMeasure μ[Ω]]
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hconn : IsConnected (Ω : Set V))
    {Γ : Set V} (hΓ : MeasurableSet Γ) (hclosed : IsClosed (frontier (Ω : Set V) ∩ Γ))
    (hessential : (hLipschitz.boundaryData hb).σ Γ ≠ 0)
    {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, Nonempty (I k)]
    (M : ∀ k, PoissonRectangleQ1Mesh Ω (I k))
    (S : ∀ k, PoissonRectangleSideRefinement (M k))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ k i, ((M k).cells i).aspect ≤ ρ)
    (hm : ∀ k, (M k).meshSize ≤ 1) :
    ∃ ε > 0, ∃ C > 0, ∀ k,
      stokesRectangleEssentialBoundaryFitted (M k) Γ → (M k).meshSize ≤ ε →
      ∀ (u : Fin 2 → H[2,Ω]) (p : H[1,Ω])
        (wD : StokesBoundaryValues ((hLipschitz.boundaryData hb).σ.restrict Γ))
        (ℓ : StokesVelocity Ω →L[ℝ] ℝ),
      stokesBoundaryTrace Ω (hLipschitz.traceFamily hb) Γ (stokesVelocityOfH2 Ω u) = wD →
      weakDeriv p 0 ∈ (stokesTaylorHoodContinuousSpaces (hLipschitz.traceFamily hb) Γ).2 →
      (∀ (v : (stokesTaylorHoodContinuousSpaces (hLipschitz.traceFamily hb) Γ).1)
          (q : (stokesTaylorHoodContinuousSpaces (hLipschitz.traceFamily hb) Γ).2),
        stokesMixedForms Ω (stokesVelocityOfH2 Ω u, weakDeriv p 0) (v, q) = ℓ v) →
      ∃ f : Fin 2 → V → ℝ,
        (∀ i, fn (u i) =ᵐ[μ[Ω]] f i) ∧
        (∀ i, ContinuousOn (f i) (closure (Ω : Set V))) ∧
        (∀ i, (wD i : V → ℝ) =ᵐ[(hLipschitz.boundaryData hb).σ.restrict Γ] f i) ∧
        let hI := (M k).triangulation.interiorEdgesSubset_of_regularOpen
          hLipschitz.interior_closure_eq
        let Aₕ := stokesRectangularProjectionStokesSpaces (M k) (S k) hI
          (hLipschitz.traceFamily hb) Γ
        let lift := stokesRectangleQ1VelocityInterpolant (M k) f
        let row := fun (y z : StokesDiscretePair Ω Aₕ.1 Aₕ.2) =>
          stokesMixedForms Ω (lift + y.fst, y.snd) (z.fst, z.snd) -
            stokesRectanglePressureProjectionForm (M k) y.snd z.snd = ℓ z.fst
        ∃ y : StokesDiscretePair Ω Aₕ.1 Aₕ.2, (∀ z, row y z) ∧
          ‖stokesVelocityOfH2 Ω u - (lift + y.fst.val)‖ +
            ‖weakDeriv p 0 - (y.snd : StokesPressure Ω)‖ ≤ C * (M k).meshSize *
              (Real.sqrt (∑ i : Fin 2, poissonHessianSq (u i)) + gradNorm p) ∧
          ∀ z : StokesDiscretePair Ω Aₕ.1 Aₕ.2, (∀ t, row z t) → z = y := by
  let tr := hLipschitz.traceFamily hb
  classical
  by_cases he : frontier (Ω : Set V) ⊆ Γ
  · obtain ⟨C, hC, hrate⟩ := theorem_3_14_enclosed_nonhomogeneous_lipschitz
      tr hLipschitz hconn M S hρ ha hm
    refine ⟨1, zero_lt_one, C, hC, ?_⟩
    intro k _ _ u p wD ℓ htrace hp hweak
    have hA : stokesTaylorHoodContinuousSpaces (hLipschitz.traceFamily hb) Γ =
        (stokesZeroBoundaryVelocity Ω, stokesMeanZeroPressure Ω) := ite_eq_left he
    rw [hA] at hp hweak
    let v := stokesVelocityOfH2 Ω u
    obtain ⟨f, hf, hfc, _, hsolve⟩ :=
      hrate k u p (stokesBoundaryTrace Ω tr univ v) ℓ rfl hp hweak
    refine ⟨f, hf, hfc,
      fittedStabilized_trace_of_nodalRepresentative tr Γ u f hf hfc wD htrace, ?_⟩
    have hI := (M k).triangulation.interiorEdgesSubset_of_regularOpen hLipschitz.interior_closure_eq
    have hAh : stokesRectangularProjectionStokesSpaces (M k) (S k) hI
        (hLipschitz.traceFamily hb) Γ =
        (stokesRectangleQ1VelocityTestSpace (M k) (S k) hI, stokesRectangleQ1MeanZero (M k)) :=
      ite_eq_left he
    dsimp only
    rw [hAh]
    exact hsolve
  · obtain ⟨O, hO, hnatural, hne⟩ := fittedStabilized_openNatural_of_not_enclosed hclosed he
    have hσ := hLipschitz.boundaryData_σ_pos_of_isOpen hb hO hne
    obtain ⟨ε, hε, _, C, hC, hrate⟩ :=
      theorem_3_14_rectangularMeshes_openNaturalOutletQ1Q1 tr hLipschitz hconn
        hΓ hessential hO hnatural hσ.ne' hρ
    refine ⟨ε, hε, C, hC, ?_⟩
    intro k hfit hsmall u p wD ℓ htrace _ hweak
    have hA : stokesTaylorHoodContinuousSpaces (hLipschitz.traceFamily hb) Γ =
        ((stokesBoundaryTrace Ω tr Γ).ker, ⊤) := ite_eq_right he
    rw [hA] at hweak
    have hw (v : (stokesBoundaryTrace Ω tr Γ).ker) (q : StokesPressure Ω) :
        stokesMixedForms Ω (stokesVelocityOfH2 Ω u, weakDeriv p 0) (v, q) =
          (ℓ + stokesWeakLoad Ω (stokesBoundaryTrace Ω tr Γᶜ) 0) v := by
      simpa only [stokesWeakLoad_zero, add_zero] using hweak v ⟨q, Submodule.mem_top⟩
    obtain ⟨f, hf, hfc, hwf, y, hy, _, _, herr, huniq⟩ :=
      hrate (M k) (S k) (ha k) hfit hsmall u p wD 0 ℓ htrace hw
    refine ⟨f, hf, hfc, hwf, ?_⟩
    have hI := (M k).triangulation.interiorEdgesSubset_of_regularOpen hLipschitz.interior_closure_eq
    have hAh : stokesRectangularProjectionStokesSpaces (M k) (S k) hI
        (hLipschitz.traceFamily hb) Γ =
        (stokesRectangleQ1MixedTestSpace (M k) tr Γ, stokesRectangleQ1PressureSpace (M k)) :=
      ite_eq_right he
    dsimp only
    rw [hAh]
    refine ⟨y, ?_, herr, ?_⟩
    · simpa only [stokesWeakLoad_zero, add_zero] using hy
    · simpa only [stokesWeakLoad_zero, add_zero] using huniq

end

end ElmanSilvesterWathen.Chapter03
