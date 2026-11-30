/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1RectangularOutletRate
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1PZeroOutletRate
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1NaturalOutletStability
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularOutletTaylorHoodRate

/-!
# Elman, Silvester and Wathen, Chapter 3: First-order rates on fitted physical domains with exposed natural boundaries

This module accompanies Chapter 3 of [elman2014finite]. for the fitted physical Q₁–Q₁ pair with an
exposed open natural region on a bounded connected planar Lipschitz domain. The cell-average
pressure projection gives first-order velocity and full-pressure error. The discrete essential trace
is that of the nodal lift, and the load includes physical traction.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 ContinuousLinearMap EuclideanSpace MeasureTheory Module Set
  SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "Q[" M "]" => LinearMap.range (stokesRectanglePZeroExpansion M)

private theorem fittedRectangles_H2_nodalRepresentatives
    {Ω : Opens V} {B : BoundaryData Ω} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I) (S : PoissonRectangleSideRefinement M)
    (T : B.TraceFamily) {Γ : Set V}
    (hI : M.triangulation.InteriorEdgesSubset)
    (hno : PoissonRectangleNoPinchedVertices M)
    (u : Fin 2 → H[2,Ω]) (wD : StokesBoundaryValues (B.σ.restrict Γ))
    (hw : stokesBoundaryTrace Ω T Γ (stokesVelocityOfH2 Ω u) = wD) :
    ∃ f : Fin 2 → V → ℝ,
      (∀ i, fn (u i) =ᵐ[μ[Ω]] f i) ∧
      (∀ i, ContinuousOn (f i) (closure (Ω : Set V))) ∧
      (∀ i, (wD i : V → ℝ) =ᵐ[B.σ.restrict Γ] f i) := by
  let : Fintype I := Fintype.ofFinite I
  choose f hf hfc using fun i =>
    poissonRectangle_H2_exists_continuous_representative_of_noPinch M S hI hno (u i)
  refine ⟨f, hf, hfc, fun i => ?_⟩
  let v := stokesVelocityOfH2 Ω u
  have hi : wD i = poissonBoundaryTrace T Γ (v i) := by
    rw [← hw, stokesBoundaryTrace_apply]
  rw [hi]
  exact (poissonBoundaryTrace_ae_eq T Γ (v i)).trans
    (ae_restrict_of_ae (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top (v i) (f i) (hf i) (hfc i)))

set_option maxHeartbeats 8000000 in
-- The approximate pressure and the exact pressure enter the same volume projection.
/-- **Theorem 3.14** of [elman2014finite] for the fitted
physical Q₁–Q₁ pair with an exposed open natural region on a bounded
connected planar Lipschitz domain. The cell-average pressure projection
gives first-order velocity and full-pressure error. The discrete essential
trace is that of the nodal lift, and the load includes physical traction. -/
theorem theorem_3_14_rectangularMeshes_openNaturalOutletQ1Q1
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    {Γ O : Set V} (hΓ : MeasurableSet Γ) (hessential : B.σ Γ ≠ 0)
    (hO : IsOpen O) (hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hmeasure : B.σ O ≠ 0) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ C > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
        (M : PoissonRectangleQ1Mesh Ω I) (_S : PoissonRectangleSideRefinement M),
        (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
        M.meshSize ≤ ε →
      ∀ (u : Fin 2 → H[2,Ω]) (p : H[1,Ω])
        (wD : StokesBoundaryValues (B.σ.restrict Γ))
        (sN : StokesBoundaryValues (B.σ.restrict Γᶜ)) (body : StokesVelocity Ω →L[ℝ] ℝ),
      let U₀ := stokesVelocityOfH2 Ω u
      let p₀ := weakDeriv p 0
      let traceD := stokesBoundaryTrace Ω T Γ
      let ℓ := body + stokesWeakLoad Ω (stokesBoundaryTrace Ω T Γᶜ) sN
      traceD U₀ = wD →
      (∀ (v : traceD.ker) (q : StokesPressure Ω), stokesMixedForms Ω (U₀, p₀) (v, q) = ℓ v) →
      ∃ f : Fin 2 → V → ℝ, (∀ i, fn (u i) =ᵐ[μ[Ω]] f i) ∧
        (∀ i, ContinuousOn (f i) (closure (Ω : Set V))) ∧
        (∀ i, (wD i : V → ℝ) =ᵐ[B.σ.restrict Γ] f i) ∧
        let X := stokesRectangleQ1MixedTestSpace M T Γ
        let Q := stokesRectangleQ1PressureSpace M
        let lift := stokesRectangleQ1VelocityInterpolant M f
        let row := fun (y z : StokesDiscretePair Ω X Q) =>
          stokesMixedForms Ω (lift + y.fst, y.snd) (z.fst, z.snd) -
            stokesRectanglePressureProjectionForm M y.snd z.snd = ℓ z.fst
        ∃ y : StokesDiscretePair Ω X Q, (∀ z, row y z) ∧
          (∀ i, (lift + (y.fst : StokesVelocity Ω)) i ∈ M.q1Space) ∧
          traceD (lift + y.fst) = traceD lift ∧
          ‖U₀ - (lift + y.fst)‖ + ‖p₀ - (y.snd : StokesPressure Ω)‖ ≤ C * M.meshSize *
            (Real.sqrt (∑ i : Fin 2, poissonHessianSq (u i)) + gradNorm p) ∧
          ∀ w : StokesDiscretePair Ω X Q, (∀ z, row w z) → w = y := by
  obtain ⟨ε, hε, hε₁, γ, hγ, hstable⟩ :=
    stokesRectQ1Q1_uniform_bStable_of_openNaturalOutlet T hLipschitz hconn
      hΓ hessential hO hnatural hmeasure hρ
  obtain ⟨Cu, hCu, happu⟩ := exists_stokesRectangleQ1VelocityInterpolant_error_le
  obtain ⟨Cp, hCp, happp⟩ :=
    exists_stokesRectangleQ1Pressure_error_le_of_sideChains ρ (zero_le_one.trans hρ)
  obtain ⟨Cf, hCf, hfluc⟩ := piecewiseConstantPressureApproximation
  let A := stokesDiscreteMixedForm Ω ⊤ ⊤
  let K := 1 + (‖A‖ + 1) / γ
  have hK : 0 ≤ K := add_nonneg zero_le_one
    (div_nonneg (add_nonneg (norm_nonneg _) zero_le_one) hγ.le)
  let C := K * (Cu * ρ + Cp) + Cf / γ
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    (mul_nonneg hK (add_nonneg (mul_nonneg hCu.le hρ₀) hCp.le)) (div_pos hCf hγ)
  refine ⟨ε, hε, hε₁, C, hC, ?_⟩
  intro I _ _ N S hshape hfit hm u p wD sN body U₀ p₀ traceD ℓ hwD hweak
  have hreg := hLipschitz.interior_closure_eq
  have hno := poissonRectangle_noPinchedVertices_of_isLipschitzDomain N hLipschitz
  have hI := N.triangulation.interiorEdgesSubset_of_regularOpen hreg
  obtain ⟨f, hf, hfc, hwf⟩ := fittedRectangles_H2_nodalRepresentatives
    N S T hI hno u wD hwD
  refine ⟨f, hf, hfc, hwf, ?_⟩
  let X := stokesRectangleQ1MixedTestSpace N T Γ
  let Q := stokesRectangleQ1PressureSpace N
  let lift := stokesRectangleQ1VelocityInterpolant N f
  let : FiniteDimensional ℝ X := finiteDimensional_stokesRectangleQ1MixedTestSpace N T Γ
  let : Fintype N.Vertex := N.vertexFintype
  let : FiniteDimensional ℝ N.q1Space := N.q1NodalInterpolation.finiteDimensional
  let : FiniteDimensional ℝ Q := by
    change FiniteDimensional ℝ (stokesRectangleQ1PressureSpace N)
    unfold stokesRectangleQ1PressureSpace
    infer_instance
  have hweak' (z : StokesDiscretePair Ω X Q) :
      stokesMixedForms Ω (U₀, p₀) (z.fst, z.snd) = ℓ z.fst :=
    hweak ⟨z.fst, z.fst.property.2⟩ z.snd
  obtain ⟨y, hy, herr, hu⟩ := existsUnique_stokesRectangleProjection_lifted_error
    N hγ (hstable N S hshape hfit hm) U₀ lift p₀ ℓ hweak'
  have hchains := stokesRectanglePressureVertexConnectivity_of_noPinchedVertices N S hno
  obtain ⟨q, hq⟩ := happp N S hI hchains hshape p
  have hvel := happu N u f hf hfc ρ hρ (hm.trans hε₁) hshape
  let H := Real.sqrt (∑ a : Fin 2, poissonHessianSq (u a))
  let G := gradNorm p
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hG : 0 ≤ G := gradNorm_nonneg _
  have hh : 0 ≤ N.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((N.cells i).width_pos.le.trans (le_max_left _ _)).trans (N.size_le_meshSize i)
  refine ⟨y, hy, ?_, ?_, ?_, hu⟩
  · intro a
    change N.q1Interp (f a) + (y.fst : StokesVelocity Ω) a ∈ N.q1Space
    exact N.q1Space.add_mem (N.q1Interp_mem _) (y.fst.property.1 a)
  · rw [map_add, show traceD (y.fst : StokesVelocity Ω) = 0 from y.fst.property.2, add_zero]
  have hf' : ‖stokesRectanglePressureFluctuation N p₀‖ ≤ Cf * N.meshSize * G :=
    hfluc N S p
  calc
    _ ≤ K * (‖U₀ - lift‖ + ‖p₀ - (q : StokesPressure Ω)‖) +
        ‖stokesRectanglePressureFluctuation N p₀‖ / γ :=
      herr q
    _ ≤ K * (Cu * ρ * N.meshSize * H + Cp * N.meshSize * G) + (Cf * N.meshSize * G) / γ :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hvel hq) hK)
        (div_le_div_of_nonneg_right hf' hγ.le)
    _ = (K * (Cu * ρ)) * N.meshSize * H + (K * Cp + Cf / γ) * N.meshSize * G := by ring
    _ ≤ C * N.meshSize * (H + G) := by
      rw [mul_add]
      apply add_le_add
      · gcongr
        dsimp [C]
        nlinarith only [mul_nonneg hK hCp.le, div_nonneg hCf.le hγ.le]
      · gcongr
        dsimp [C]
        nlinarith only [mul_nonneg hK (mul_nonneg hCu.le hρ₀)]


set_option maxHeartbeats 9500000 in
-- The velocity comparison and the macroelement pressure average have different physical carriers.
/-- **Theorem 3.11** of [elman2014finite] for the fitted
physical Q₁–P₀ pair with an exposed open natural region on a bounded
connected planar Lipschitz domain. The four-cell macroelement pressure jump
gives first-order velocity and full-pressure error. The discrete essential
trace is that of the nodal lift, and the load includes physical traction. -/
theorem theorem_3_11_rectangularMeshes_openNaturalOutletQ1PZero
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    {Γ O : Set V} (hΓ : MeasurableSet Γ) (hessential : B.σ Γ ≠ 0)
    (hO : IsOpen O) (hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hmeasure : B.σ O ≠ 0) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ C > 0, ∀ {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J] [Nonempty I]
        {M : PoissonRectangleQ1Mesh Ω I} {S : PoissonRectangleSideRefinement M}
        (A : StokesRectangleMacroelementPartition (J := J) M S)
        (G : StokesRectangleMacroelementGeometry A), StokesRectangleMacroelementConnectivity G →
        (∀ j, StokesRectangleMacroelementReference (id : Fin 4 → Fin 4) (fun i => i + 1) A j) →
        (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
        M.meshSize ≤ ε →
      ∀ (u : Fin 2 → H[2,Ω]) (p : H[1,Ω])
        (wD : StokesBoundaryValues (B.σ.restrict Γ))
        (sN : StokesBoundaryValues (B.σ.restrict Γᶜ)) (body : StokesVelocity Ω →L[ℝ] ℝ),
      let U₀ := stokesVelocityOfH2 Ω u
      let p₀ := weakDeriv p 0
      let traceD := stokesBoundaryTrace Ω T Γ
      let ℓ := body + stokesWeakLoad Ω (stokesBoundaryTrace Ω T Γᶜ) sN
      traceD U₀ = wD →
      (∀ (v : traceD.ker) (q : StokesPressure Ω), stokesMixedForms Ω (U₀, p₀) (v, q) = ℓ v) →
      ∃ f : Fin 2 → V → ℝ, (∀ i, fn (u i) =ᵐ[μ[Ω]] f i) ∧
        (∀ i, ContinuousOn (f i) (closure (Ω : Set V))) ∧
        (∀ i, (wD i : V → ℝ) =ᵐ[B.σ.restrict Γ] f i) ∧
        let X := stokesRectangleQ1MixedTestSpace M T Γ
        let Q := Q[M]
        let lift := stokesRectangleQ1VelocityInterpolant M f
        let row := fun (y z : StokesDiscretePair Ω X Q) =>
          stokesMixedForms Ω (lift + y.fst, y.snd) (z.fst, z.snd) -
            stokesRectangleMacroelementPressureForm A (1 / 4) y.snd z.snd = ℓ z.fst
        ∃ y : StokesDiscretePair Ω X Q, (∀ z, row y z) ∧
          (∀ i, (lift + (y.fst : StokesVelocity Ω)) i ∈ M.q1Space) ∧
          traceD (lift + y.fst) = traceD lift ∧
          ‖U₀ - (lift + y.fst)‖ + ‖p₀ - (y.snd : StokesPressure Ω)‖ ≤ C * M.meshSize *
            (Real.sqrt (∑ i : Fin 2, poissonHessianSq (u i)) + gradNorm p) ∧
          ∀ w : StokesDiscretePair Ω X Q, (∀ z, row w z) → w = y := by
  obtain ⟨ε, hε, hε₁, γ, hγ, hstable⟩ :=
    stokesRectQ1PZero_uniform_bStable_of_openNaturalOutlet T hLipschitz hconn
      hΓ hessential hO hnatural hmeasure hρ
  obtain ⟨Cu, hCu, happu⟩ := exists_stokesRectangleQ1VelocityInterpolant_error_le
  obtain ⟨Cp, hCp, happp⟩ := exists_stokesRectangleMacroelementProjection_fine_error_le
  let Vform := stokesDiscreteMixedForm Ω ⊤ ⊤
  let K := 1 + ‖Vform‖ / γ
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (norm_nonneg _) hγ.le)
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  let C := K * (Cu * ρ + Cp)
  have hC : 0 < C := mul_pos hK (add_pos_of_nonneg_of_pos (mul_nonneg hCu.le hρ₀) hCp)
  refine ⟨ε, hε, hε₁, C, hC, ?_⟩
  intro I J _ _ _ _ M S A G hc refs hs hfit hm u p wD sN body U₀ p₀ traceD ℓ hwD hweak
  have hreg := hLipschitz.interior_closure_eq
  have hno := poissonRectangle_noPinchedVertices_of_isLipschitzDomain M hLipschitz
  have hI := M.triangulation.interiorEdgesSubset_of_regularOpen hreg
  obtain ⟨f, hf, hfc, hwf⟩ := fittedRectangles_H2_nodalRepresentatives
    M S T hI hno u wD hwD
  refine ⟨f, hf, hfc, hwf, ?_⟩
  let X := stokesRectangleQ1MixedTestSpace M T Γ
  let Q := Q[M]
  let lift := stokesRectangleQ1VelocityInterpolant M f
  let : FiniteDimensional ℝ X := finiteDimensional_stokesRectangleQ1MixedTestSpace M T Γ
  have hweak' (z : StokesDiscretePair Ω X Q) :
      stokesMixedForms Ω (U₀, p₀) (z.fst, z.snd) = ℓ z.fst :=
    hweak ⟨z.fst, z.fst.property.2⟩ z.snd
  obtain ⟨y, hy, herr, hu⟩ := existsUnique_stokesRectangleQ1PZero_lifted_error A hγ
    (hstable A G hc refs hs hfit hm) U₀ lift p₀ ℓ hweak'
  have hcard (j : J) : (stokesRectangleMacroelementCells A j).card ≤ 4 := by
    have h := Fintype.card_congr (refs j).cells
    simpa only [Fintype.card_fin, Fintype.card_coe] using h.ge
  have hvel := happu M u f hf hfc ρ hρ (hm.trans hε₁) hs
  have hpres := happp A G hcard p
  let H := Real.sqrt (∑ i : Fin 2, poissonHessianSq (u i))
  let D := gradNorm p
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hD : 0 ≤ D := gradNorm_nonneg _
  have hh : 0 ≤ M.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)
  refine ⟨y, hy, ?_, ?_, ?_, hu⟩
  · intro i
    change M.q1Interp (f i) + (y.fst : StokesVelocity Ω) i ∈ M.q1Space
    exact M.q1Space.add_mem (M.q1Interp_mem _) (y.fst.property.1 i)
  · rw [map_add, show traceD (y.fst : StokesVelocity Ω) = 0 from y.fst.property.2, add_zero]
  calc
    _ ≤ K * (‖U₀ - lift‖ + ‖p₀ - stokesRectangleMacroelementProjection A p₀‖) := herr
    _ ≤ K * (Cu * ρ * M.meshSize * H + Cp * M.meshSize * D) :=
      mul_le_mul_of_nonneg_left (add_le_add hvel hpres) hK.le
    _ ≤ K * ((Cu * ρ + Cp) * M.meshSize * (H + D)) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      nlinarith only [mul_nonneg hCp.le (mul_nonneg hh hH),
        mul_nonneg (mul_nonneg hCu.le hρ₀) (mul_nonneg hh hD)]
    _ = C * M.meshSize * (H + D) := by dsimp only [C]; ring


end
end ElmanSilvesterWathen.Chapter03
