/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleMixedVertexPaths
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1OutletLift
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1OutletRate
import NumlibSurface.ElmanSilvesterWathen.Chapter03.LocallyWeightedProjectionRate
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1OutletTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter03.WeakFittedPressureApproximation

/-!
# First-order physical Stokes convergence on the graded square outlet

The essential trace is prescribed in the continuous problem. In the
conforming discrete problem it is interpolated at the essential vertices.
The natural traction enters through the physical outlet trace pairing.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Module Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "S" => squareStokesDomain
local notation "B" => squareStokesBoundaryData
local notation "T" => squareStokesTraceFamily
local notation "Γ" => poiseuilleOutletᶜ
local notation "μS" => volume.restrict (S : Set V)
local notation "U" => StokesVelocity S
local notation "P" => StokesPressure S
local notation "H[" k "]" => SobolevEuclidean 2 k 2 S

/-- The projected weak row has residual minus the cell fluctuation form.
The weak H¹ pressure bounds this residual in the full discrete L² dual norm. -/
theorem stokesRectangleProjection_weakResidual :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (_R : PoissonRectangleSideRefinement M)
      (u v : StokesVelocity Ω) (p : SobolevEuclidean 2 1 2 Ω) (q : StokesPressure Ω)
      (ℓ : ℝ), stokesMixedForms Ω (u, weakDeriv p 0) (v, q) = ℓ →
      let r := stokesMixedForms Ω (u, weakDeriv p 0) (v, q) -
        stokesRectanglePressureProjectionForm M (weakDeriv p 0) q - ℓ
      r = -stokesRectanglePressureProjectionForm M (weakDeriv p 0) q ∧
        |r| ≤ C * M.meshSize * gradNorm p * ‖q‖ := by
  obtain ⟨C, hC, happ⟩ := piecewiseConstantPressureApproximation
  refine ⟨C, hC, ?_⟩
  intro Ω I _ _ M R u v p q ℓ hw r
  have hr : r = -stokesRectanglePressureProjectionForm M (weakDeriv p 0) q := by
    dsimp only [r]
    rw [hw]
    ring
  refine ⟨hr, ?_⟩
  rw [hr, abs_neg]
  exact (stokesRectanglePressureProjectionForm_abs_le M (weakDeriv p 0) q).trans
    (mul_le_mul_of_nonneg_right (happ M R p) (norm_nonneg _))

private theorem squareOutlet_convex : Convex ℝ (S : Set V) :=
  ((convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
    ((convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj 1).toLinearMap)

private theorem squareOutlet_regularOpen : interior (closure (S : Set V)) = (S : Set V) := by
  rw [squareOutlet_convex.interior_closure_eq_interior_of_nonempty_interior,
    squareStokesDomain.isOpen.interior_eq]
  rw [squareStokesDomain.isOpen.interior_eq]
  refine ⟨0, ?_⟩
  change ((0 : V) 0 ∈ Ioo (-1 : ℝ) 1) ∧ ((0 : V) 1 ∈ Ioo (-1 : ℝ) 1)
  simp

/-- The all-free pressure vertex chains follow from convexity of the
physical square and whole-side matching. -/
theorem squareQ1Outlet_pressureVertexConnectivity
    {I : Type*} (M : PoissonRectangleQ1Mesh S I) (R : PoissonRectangleSideRefinement M) :
    PoissonRectangleAveragingVertexConnectivity M R :=
  stokesRectanglePressureVertexConnectivity_of_noPinchedVertices M R
    (poissonRectangle_noPinchedVertices_of_convex M squareOutlet_convex)

private theorem squareOutlet_meshSize_le {I : Type*} [Fintype I] [Nonempty I]
    (M : PoissonRectangleQ1Mesh S I) : M.meshSize ≤ 2 := by
  unfold PoissonRectangleQ1Mesh.meshSize
  apply Finset.sup'_le
  intro i _
  let C := M.cells i
  obtain ⟨hl₀, hr₀⟩ := squareOutlet_cellBounds M i 0
  obtain ⟨hl₁, hr₁⟩ := squareOutlet_cellBounds M i 1
  change -1 ≤ C.center 0 - C.width / 2 at hl₀
  change C.center 0 + C.width / 2 ≤ 1 at hr₀
  change -1 ≤ C.center 1 - C.height / 2 at hl₁
  change C.center 1 + C.height / 2 ≤ 1 at hr₁
  exact max_le (by linarith only [hl₀, hr₀]) (by linarith only [hl₁, hr₁])

private theorem squareOutlet_q1Velocity_finite {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh S I) :
    FiniteDimensional ℝ (stokesRectangleQ1MixedTestSpace M T Γ) := by
  let X := stokesRectangleQ1MixedTestSpace M T Γ
  let : Fintype M.Vertex := M.vertexFintype
  let : FiniteDimensional ℝ M.q1Space := M.q1NodalInterpolation.finiteDimensional
  let L : X →ₗ[ℝ] Fin 2 → M.q1Space := LinearMap.pi fun a =>
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => H[1]) a).toLinearMap).comp X.subtype).codRestrict
      M.q1Space (fun v => v.property.1 a)
  apply FiniteDimensional.of_injective L
  intro v w he
  apply Subtype.ext
  apply PiLp.ext
  intro a
  exact congrArg (fun g : Fin 2 → M.q1Space => (g a : H[1])) he

set_option maxHeartbeats 8000000 in
-- The approximate pressure and the exact pressure enter the same volume projection.
/-- The graded square outlet case of **Theorem 3.14** of [elman2014finite].
The conforming Q₁–Q₁ solution uses the nodal essential data and the
physical cell-average penalty. The full H¹ velocity and ungauged L²
pressure converge at first order for a weak H² velocity and H¹ pressure. -/
theorem theorem_3_14_squareQ1Outlet
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)]
    (M : ∀ k, PoissonRectangleQ1Mesh S (ι k)) (R : ∀ k, PoissonRectangleSideRefinement (M k))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ k i, ((M k).cells i).aspect ≤ ρ)
    (hs : ∀ k i, ((M k).cells i).coordUpper 1 ≤ 0 ∨ 0 ≤ ((M k).cells i).coordLower 1) :
    ∃ C > 0, ∀ (u : Fin 2 → H[2]) (p : H[1])
      (wD : StokesBoundaryValues ((B).σ.restrict Γ))
      (sN : StokesBoundaryValues ((B).σ.restrict Γᶜ)) (body : U →L[ℝ] ℝ),
      let U₀ := stokesVelocityOfH2 S u
      let p₀ := weakDeriv p 0
      let traceD := stokesBoundaryTrace S T Γ
      let ℓ := body + stokesWeakLoad S (stokesBoundaryTrace S T Γᶜ) sN
      traceD U₀ = wD →
      (∀ (v : traceD.ker) (q : P), stokesMixedForms S (U₀, p₀) (v, q) = ℓ v) →
      ∃ f : Fin 2 → V → ℝ, (∀ a, fn (u a) =ᵐ[μS] f a) ∧
        (∀ a, ContinuousOn (f a) (closure (S : Set V))) ∧
        (∀ a, (wD a : V → ℝ) =ᵐ[(B).σ.restrict Γ] f a) ∧
        ∀ k,
          let X := stokesRectangleQ1MixedTestSpace (M k) T Γ
          let Q := stokesRectangleQ1PressureSpace (M k)
          let lift := stokesRectangleQ1VelocityInterpolant (M k) f
          let row := fun (y z : StokesDiscretePair S X Q) =>
            stokesMixedForms S (lift + y.fst, y.snd) (z.fst, z.snd) -
              stokesRectanglePressureProjectionForm (M k) y.snd z.snd = ℓ z.fst
          ∃ y : StokesDiscretePair S X Q, (∀ z, row y z) ∧
            (∀ a, (lift + (y.fst : U)) a ∈ (M k).q1Space) ∧
            traceD (lift + y.fst) = traceD lift ∧
            ‖U₀ - (lift + y.fst)‖ + ‖p₀ - (y.snd : P)‖ ≤ C * (M k).meshSize *
              (Real.sqrt (∑ a : Fin 2, poissonHessianSq (u a)) + gradNorm p) ∧
            ∀ w : StokesDiscretePair S X Q, (∀ z, row w z) → w = y := by
  obtain ⟨γ, hγ, hstable⟩ := squareQ1Outlet_projection_bStable M R hρ ha hs
  obtain ⟨Cu, hCu, happu⟩ :=
    exists_stokesRectangleQ1VelocityInterpolant_error_le_of_meshSize_le (L := 2) (by norm_num)
  obtain ⟨Cp, hCp, happp⟩ :=
    exists_stokesRectangleQ1Pressure_error_le_of_sideChains ρ (zero_le_one.trans hρ)
  obtain ⟨Cf, hCf, hfluc⟩ := piecewiseConstantPressureApproximation
  let A := stokesDiscreteMixedForm S ⊤ ⊤
  let K := 1 + (‖A‖ + 1) / γ
  have hK : 0 ≤ K := add_nonneg zero_le_one
    (div_nonneg (add_nonneg (norm_nonneg _) zero_le_one) hγ.le)
  let C := K * (Cu * ρ + Cp) + Cf / γ
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    (mul_nonneg hK (add_nonneg (mul_nonneg hCu.le hρ₀) hCp.le)) (div_pos hCf hγ)
  refine ⟨C, hC, ?_⟩
  intro u p wD sN body U₀ p₀ traceD ℓ hwD hweak
  choose f hf hfc using fun a =>
    exists_poissonH2_continuous_representative squareStokes_isSobolevExtensionDomainAll
      (B).isBounded (u a)
  refine ⟨f, hf, hfc, ?_, ?_⟩
  · intro a
    have hwa : wD a = poissonBoundaryTrace T Γ (U₀ a) := by
      rw [← hwD]
      exact stokesBoundaryTrace_apply S T Γ U₀ a
    rw [hwa]
    exact (poissonBoundaryTrace_ae_eq T Γ (U₀ a)).trans <| ae_restrict_of_ae
      ((T).traceL_ae_eq 2 ENNReal.ofNat_ne_top (U₀ a) (f a) (hf a) (hfc a))
  intro k X Q lift row
  let N := M k
  let hI := N.triangulation.interiorEdgesSubset_of_regularOpen squareOutlet_regularOpen
  let : FiniteDimensional ℝ X := squareOutlet_q1Velocity_finite N
  let : Fintype N.Vertex := N.vertexFintype
  let : FiniteDimensional ℝ N.q1Space := N.q1NodalInterpolation.finiteDimensional
  let : FiniteDimensional ℝ Q := by
    change FiniteDimensional ℝ (stokesRectangleQ1PressureSpace N)
    unfold stokesRectangleQ1PressureSpace
    infer_instance
  have hweak' (z : StokesDiscretePair S X Q) :
      stokesMixedForms S (U₀, p₀) (z.fst, z.snd) = ℓ z.fst :=
    hweak ⟨z.fst, z.fst.property.2⟩ z.snd
  obtain ⟨y, hy, herr, hu⟩ := existsUnique_stokesRectangleProjection_lifted_error
    N hγ (hstable k) U₀ lift p₀ ℓ hweak'
  obtain ⟨q, hq⟩ := happp N (R k) hI (squareQ1Outlet_pressureVertexConnectivity N (R k)) (ha k) p
  have hvel := happu N u f hf hfc ρ hρ (squareOutlet_meshSize_le N) (ha k)
  let H := Real.sqrt (∑ a : Fin 2, poissonHessianSq (u a))
  let G := gradNorm p
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hG : 0 ≤ G := gradNorm_nonneg _
  have hh : 0 ≤ N.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty (ι k))
    exact ((N.cells i).width_pos.le.trans (le_max_left _ _)).trans (N.size_le_meshSize i)
  refine ⟨y, hy, ?_, ?_, ?_, hu⟩
  · intro a
    change N.q1Interp (f a) + (y.fst : U) a ∈ N.q1Space
    exact N.q1Space.add_mem (N.q1Interp_mem _) (y.fst.property.1 a)
  · rw [map_add, show traceD (y.fst : U) = 0 from y.fst.property.2, add_zero]
  have hf' : ‖stokesRectanglePressureFluctuation N p₀‖ ≤ Cf * N.meshSize * G :=
    hfluc N (R k) p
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
