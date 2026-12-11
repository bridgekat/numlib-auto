/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleMixedVertexPaths
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1OutletRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1RectangularOutletData
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1RectangularOutletFlux
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.LocallyWeightedProjectionRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.WeakFittedPressureApproximation

/-!
# Elman, Silvester and Wathen, Chapter 3: Pressure-projected Q₁–Q₁ rates on rectangular outlets

The fixed outlet selects the full pressure space. The weak load includes the physical traction, and
essential data are imposed through the nodal velocity lift. This material accompanies Chapter 3 of
[elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Module Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)
local notation "H[" k "," R "]" => SobolevEuclidean 2 k 2 (PoissonRectangle.cell R)

/-- The physical fitted bilinear test space with homogeneous essential trace is finite. -/
theorem finiteDimensional_stokesRectangleQ1MixedTestSpace {D : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh D I) {B : BoundaryData D} (T : B.TraceFamily) (Γ : Set V) :
    FiniteDimensional ℝ (stokesRectangleQ1MixedTestSpace M T Γ) := by
  let X := stokesRectangleQ1MixedTestSpace M T Γ
  let H := SobolevEuclidean 2 1 2 D
  let : Fintype M.Vertex := M.vertexFintype
  let : FiniteDimensional ℝ M.q1Space := M.q1NodalInterpolation.finiteDimensional
  let L : X →ₗ[ℝ] Fin 2 → M.q1Space := LinearMap.pi fun a =>
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => H) a).toLinearMap).comp X.subtype).codRestrict
      M.q1Space (fun v => v.property.1 a)
  apply FiniteDimensional.of_injective L
  intro v w he
  apply Subtype.ext
  apply PiLp.ext
  intro a
  exact congrArg (fun g : Fin 2 → M.q1Space => (g a : H)) he

set_option maxHeartbeats 8000000 in
-- The approximate pressure and the exact pressure enter the same volume projection.
/-- The fixed rectangular outlet case of **Theorem 3.14** of [elman2014finite].
For sufficiently fine fitted meshes, the physical Q₁–Q₁ solution uses
nodal essential data and the cell-average pressure penalty. It is unique
and has a uniform first-order bound in the full H¹ velocity and L² pressure
norms. The endpoints may span the entire side. -/
theorem theorem_3_14_rectangularOutletSubintervalQ1Q1
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    let U := StokesVelocity R.cell
    let P := StokesPressure R.cell
    ∃ ε > 0, ε ≤ 1 ∧ ∃ C > 0, ∀ (u : Fin 2 → H[2,R]) (p : H[1,R])
      (wD : StokesBoundaryValues ((B[R]).σ.restrict Γ))
      (sN : StokesBoundaryValues ((B[R]).σ.restrict Γᶜ)) (body : U →L[ℝ] ℝ),
      let U₀ := stokesVelocityOfH2 R.cell u
      let p₀ := weakDeriv p 0
      let traceD := stokesBoundaryTrace R.cell T[R] Γ
      let ℓ := body + stokesWeakLoad R.cell (stokesBoundaryTrace R.cell T[R] Γᶜ) sN
      traceD U₀ = wD →
      (∀ (v : traceD.ker) (q : P), stokesMixedForms R.cell (U₀, p₀) (v, q) = ℓ v) →
      ∃ f : Fin 2 → V → ℝ, (∀ i, fn (u i) =ᵐ[μ[R]] f i) ∧
        (∀ i, ContinuousOn (f i) (closure (R.cell : Set V))) ∧
        (∀ i, (wD i : V → ℝ) =ᵐ[(B[R]).σ.restrict Γ] f i) ∧
        ∀ {I : Type*} [Fintype I] [Nonempty I]
          (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M),
          (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
          M.meshSize ≤ ε →
          let X := stokesRectangleQ1MixedTestSpace M T[R] Γ
          let Q := stokesRectangleQ1PressureSpace M
          let lift := stokesRectangleQ1VelocityInterpolant M f
          let row := fun (y z : StokesDiscretePair R.cell X Q) =>
            stokesMixedForms R.cell (lift + y.fst, y.snd) (z.fst, z.snd) -
              stokesRectanglePressureProjectionForm M y.snd z.snd = ℓ z.fst
          ∃ y : StokesDiscretePair R.cell X Q, (∀ z, row y z) ∧
            (∀ i, (lift + (y.fst : U)) i ∈ M.q1Space) ∧
            traceD (lift + y.fst) = traceD lift ∧
            ‖U₀ - (lift + y.fst)‖ + ‖p₀ - (y.snd : P)‖ ≤ C * M.meshSize *
              (Real.sqrt (∑ i : Fin 2, poissonHessianSq (u i)) + gradNorm p) ∧
            ∀ w : StokesDiscretePair R.cell X Q, (∀ z, row w z) → w = y := by
  intro Γ U P
  obtain ⟨ε, hε, hε₁, γ, hγ, hstable⟩ :=
    stokesRectangleOutletSubintervalQ1Q1_uniform_bStable R k upper ha hab hb hρ
  obtain ⟨Cu, hCu, happu⟩ := exists_stokesRectangleQ1VelocityInterpolant_error_le
  obtain ⟨Cp, hCp, happp⟩ :=
    exists_stokesRectangleQ1Pressure_error_le_of_sideChains ρ (zero_le_one.trans hρ)
  obtain ⟨Cf, hCf, hfluc⟩ := piecewiseConstantPressureApproximation
  let A := stokesDiscreteMixedForm R.cell ⊤ ⊤
  let K := 1 + (‖A‖ + 1) / γ
  have hK : 0 ≤ K := add_nonneg zero_le_one
    (div_nonneg (add_nonneg (norm_nonneg _) zero_le_one) hγ.le)
  let C := K * (Cu * ρ + Cp) + Cf / γ
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    (mul_nonneg hK (add_nonneg (mul_nonneg hCu.le hρ₀) hCp.le)) (div_pos hCf hγ)
  refine ⟨ε, hε, hε₁, C, hC, ?_⟩
  intro u p wD sN body U₀ p₀ traceD ℓ hwD hweak
  choose f hf hfc using fun a =>
    poissonRectangle_H2_exists_continuous_representative R (u a)
  refine ⟨f, hf, hfc, ?_, ?_⟩
  · intro a
    have hwa : wD a = poissonBoundaryTrace T[R] Γ (U₀ a) := by
      rw [← hwD]
      exact stokesBoundaryTrace_apply R.cell T[R] Γ U₀ a
    rw [hwa]
    exact (poissonBoundaryTrace_ae_eq T[R] Γ (U₀ a)).trans <| ae_restrict_of_ae
      ((T[R]).traceL_ae_eq 2 ENNReal.ofNat_ne_top (U₀ a) (f a) (hf a) (hfc a))
  intro I _ _ N S hshape hfit hm X Q lift row
  let hI := N.triangulation.interiorEdgesSubset_of_regularOpen R.regularOpen_cell
  let : FiniteDimensional ℝ X := finiteDimensional_stokesRectangleQ1MixedTestSpace N T[R] Γ
  let : Fintype N.Vertex := N.vertexFintype
  let : FiniteDimensional ℝ N.q1Space := N.q1NodalInterpolation.finiteDimensional
  let : FiniteDimensional ℝ Q := by
    change FiniteDimensional ℝ (stokesRectangleQ1PressureSpace N)
    unfold stokesRectangleQ1PressureSpace
    infer_instance
  have hweak' (z : StokesDiscretePair R.cell X Q) :
      stokesMixedForms R.cell (U₀, p₀) (z.fst, z.snd) = ℓ z.fst :=
    hweak ⟨z.fst, z.fst.property.2⟩ z.snd
  obtain ⟨y, hy, herr, hu⟩ := existsUnique_stokesRectangleProjection_lifted_error
    N hγ (hstable N S hshape hfit hm) U₀ lift p₀ ℓ hweak'
  have hchains := stokesRectanglePressureVertexConnectivity_of_noPinchedVertices N S
    (poissonRectangle_noPinchedVertices_of_convex N R.convex_cell)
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
    change N.q1Interp (f a) + (y.fst : U) a ∈ N.q1Space
    exact N.q1Space.add_mem (N.q1Interp_mem _) (y.fst.property.1 a)
  · rw [map_add, show traceD (y.fst : U) = 0 from y.fst.property.2, add_zero]
  have hf' : ‖stokesRectanglePressureFluctuation N p₀‖ ≤ Cf * N.meshSize * G :=
    hfluc N S p
  calc
    _ ≤ K * (‖U₀ - lift‖ + ‖p₀ - (q : P)‖) + ‖stokesRectanglePressureFluctuation N p₀‖ / γ :=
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

end
end ElmanSilvesterWathen.Chapter03
