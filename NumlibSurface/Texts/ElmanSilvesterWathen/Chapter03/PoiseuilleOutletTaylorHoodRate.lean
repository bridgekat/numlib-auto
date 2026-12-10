/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PoiseuilleOutletStability
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.EnclosedTaylorHoodRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MixedTaylorHoodLiftEstimate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.RectangularQ2Q1Approximation

/-!
# Elman, Silvester and Wathen, Chapter 3: Mixed Taylor–Hood approximation on rectangular meshes

Coercivity and the full-pressure inf–sup bound give the second-order gradient and pressure estimate
for the mixed problem. The square Poiseuille outlet supplies these stability bounds on its fitted
meshes. This material accompanies Chapter 3 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)
local notation "H3to1" => navierStokesVelocityToH1 _ (by decide : 1 ≤ 3)

private theorem mixedVelocity_finite {D : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh D I) {B : BoundaryData D} (T : B.TraceFamily) (Γ : Set V) :
    FiniteDimensional ℝ (stokesRectangleQ2MixedTestSpace M T Γ) := by
  let X := stokesRectangleQ2MixedTestSpace M T Γ
  let : Fintype (M.TensorNode G₂) := M.tensorNodeFintype G₂
  let : FiniteDimensional ℝ (M.tensorSpace G₂) := (M.tensorNodalInterpolation G₂).finiteDimensional
  let L : X →ₗ[ℝ] Fin 2 → M.tensorSpace G₂ := LinearMap.pi fun a =>
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => H[1,D]) a).toLinearMap).comp X.subtype).codRestrict
      (M.tensorSpace G₂) (fun v => v.property.1 a)
  apply FiniteDimensional.of_injective L
  intro v w he
  apply Subtype.ext
  apply PiLp.ext
  intro a
  exact congrArg (fun f : Fin 2 → M.tensorSpace G₂ => (f a : H[1,D])) he

private theorem fullPressure_finite {D : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh D I) :
    FiniteDimensional ℝ (stokesRectangleQ1PressureSpace M) := by
  let : Fintype M.Vertex := M.vertexFintype
  let : FiniteDimensional ℝ M.q1Space := M.q1NodalInterpolation.finiteDimensional
  unfold stokesRectangleQ1PressureSpace
  infer_instance

set_option maxHeartbeats 8000000 in
-- The approximant has the actual nodal lift and the ungauged pressure of the mixed pair.
/-- The mixed rectangular counterpart of **Theorem 3.6** of [elman2014finite].
Given uniform coercivity and full-pressure inf–sup, the physical Galerkin
solution with the tensor nodal lift has order-two velocity gradient and
full $L^2$ pressure error. The weak load may contain body forces and traction. -/
theorem theorem_3_6_rectangularMixed_of_uniformInfSup {D : Opens V}
    {B : BoundaryData D} (T : B.TraceFamily) (Γ : Set V) {ρ α β : ℝ}
    (hρ : 1 ≤ ρ) (hα : 0 < α) (hβ : 0 < β)
    (hc : ∀ v : (stokesBoundaryTrace D T Γ).ker,
      α * ‖v‖ ^ 2 ≤ stokesVelocityForm D v v) :
    ∃ C > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh D I) (_R : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) →
      (∀ p : stokesRectangleQ1PressureSpace M,
        β * ‖p‖ ≤ ‖(stokesPressureForm D (p : StokesPressure D)).comp
          (stokesRectangleQ2MixedTestSpace M T Γ).subtypeL‖) →
      ∀ (u : Fin 2 → H[3,D]) (p : H[2,D]) (f : Fin 2 → V → ℝ) (g : V → ℝ),
      (∀ a, fn (u a) =ᵐ[μ[D]] f a) → fn p =ᵐ[μ[D]] g →
      (∀ a, ContinuousOn (f a) (closure (D : Set V))) → ContinuousOn g (closure (D : Set V)) →
      ∀ ℓ : StokesVelocity D →L[ℝ] ℝ,
      (∀ (v : (stokesBoundaryTrace D T Γ).ker) (q : StokesPressure D),
        stokesMixedForms D (H3to1 (WithLp.toLp 2 u), weakDeriv p 0) (v, q) = ℓ v) →
      let lift := stokesRectangleQ2VelocityInterpolant M f
      ∃! y : StokesDiscretePair D (stokesRectangleQ2MixedTestSpace M T Γ)
          (stokesRectangleQ1PressureSpace M),
        mixedStokesGalerkin D ℓ lift y.fst y.snd ∧
        stokesVelocityGradientNorm (H3to1 (WithLp.toLp 2 u) - (lift + y.fst.val)) +
          ‖weakDeriv p 0 - (y.snd : StokesPressure D)‖ ≤ C * M.meshSize ^ 2 *
            (Real.sqrt (∑ a : Fin 2, poissonTopDerivativeSq (u a)) +
              Real.sqrt (poissonHessianSq p)) := by
  obtain ⟨Cv, hCv, huv⟩ := exists_stokesRectangleQ2VelocityInterpolation_gradNorm_le
  obtain ⟨Cp, hCp, hpv⟩ := poissonQ1Interpolation_L2_le
  let γ := stokesBStabilityConstant α β ‖stokesVelocityForm D‖
  have hγ : 0 < γ := stokesBStabilityConstant_pos hα hβ (norm_nonneg _)
  let K := max (Cv * ρ) Cp + 1
  have hK : 0 < K := by dsimp only [K]; linarith only [le_max_right (Cv * ρ) Cp, hCp]
  refine ⟨(1 + 2 / γ) * K, by positivity, ?_⟩
  intro I _ _ M _R ha hinf u p f g hf hg hfc hgc ℓ he
  let X := stokesRectangleQ2MixedTestSpace M T Γ
  let Q := stokesRectangleQ1PressureSpace M
  let U := H3to1 (WithLp.toLp 2 u)
  let P := weakDeriv p 0
  let lift := stokesRectangleQ2VelocityInterpolant M f
  let : FiniteDimensional ℝ X := mixedVelocity_finite M T Γ
  let : FiniteDimensional ℝ Q := fullPressure_finite M
  have hB : stokesBStability D X Q γ := lemma_3_2 D X Q hα hβ (norm_nonneg _)
    (fun a b => (stokesVelocityForm D).le_opNorm₂ a b)
    (fun v => hc ⟨v, v.property.2⟩) hinf
  obtain ⟨y, hy, hunique⟩ := mixedStokes_existsUnique_of_BStability D X Q ℓ lift hγ hB
  change ∃! y : StokesDiscretePair D X Q, mixedStokesGalerkin D ℓ lift y.fst y.snd ∧
    stokesVelocityGradientNorm (U - (lift + y.fst.val)) + ‖P - (y.snd : StokesPressure D)‖ ≤ _
  refine ⟨y, ⟨hy, ?_⟩, fun z hz => hunique z hz.1⟩
  let q : Q := ⟨fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 D volume (M.q1Interp g),
    ⟨M.q1Interp g, M.q1Interp_mem g, rfl⟩⟩
  have hq : ‖P - (q : StokesPressure D)‖ ≤ Cp * M.meshSize ^ 2 *
      Real.sqrt (poissonHessianSq p) := by
    have hp := hpv M.toPoissonRectanglePartition p g hg hgc (M.q1Interp g)
      (M.fn_q1Interp_on_cell g) M.meshSize M.size_le_meshSize
    change ‖fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 D volume
      (poissonH2ToH1 p - M.q1Interp g)‖ ≤ _ at hp
    rw [map_sub] at hp
    exact hp
  have hv := huv M u f hf hfc ρ (zero_le_one.trans hρ) ha
  have happrox : stokesVelocityGradientNorm (U - lift) + ‖P - (q : StokesPressure D)‖ ≤
      K * M.meshSize ^ 2 * (Real.sqrt (∑ a : Fin 2, poissonTopDerivativeSq (u a)) +
        Real.sqrt (poissonHessianSq p)) := by
    rw [mul_add]
    apply add_le_add
    · refine hv.trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
        (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _)
    · refine hq.trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
        (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _)
  have herror := stokesMixed_liftApproximation_gradNorm D hγ hB ℓ U lift P
    (fun v r => he ⟨v, v.property.2⟩ r) y hy q
  exact herror.trans ((mul_le_mul_of_nonneg_left happrox (by positivity)).trans_eq (by ring))

local notation "D" => squareStokesDomain
local notation "Γ" => poiseuilleOutletᶜ
local notation "T" => squareStokesTraceFamily

set_option maxHeartbeats 4000000 in
-- Specialize the mixed norm and both traces to the square.
/-- **Theorem 3.6** of [elman2014finite] on the square with the Poiseuille
essential and natural boundary portions. The physical fitted Taylor–Hood
solution with the nodal essential lift has second-order gradient and
full pressure error. -/
theorem theorem_3_6_poiseuilleOutlet {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ C > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh D I) (_R : PoissonRectangleSideRefinement M)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ)
      (u : Fin 2 → H[3,D]) (p : H[2,D]) (f : Fin 2 → V → ℝ) (g : V → ℝ),
      (∀ a, fn (u a) =ᵐ[μ[D]] f a) → fn p =ᵐ[μ[D]] g →
      (∀ a, ContinuousOn (f a) (closure (D : Set V))) → ContinuousOn g (closure (D : Set V)) →
      ∀ ℓ : StokesVelocity D →L[ℝ] ℝ,
      (∀ (v : (stokesBoundaryTrace D T Γ).ker) (q : StokesPressure D),
        stokesMixedForms D (H3to1 (WithLp.toLp 2 u), weakDeriv p 0) (v, q) = ℓ v) →
      let lift := stokesRectangleQ2VelocityInterpolant M f
      ∃! y : StokesDiscretePair D (stokesRectangleQ2MixedTestSpace M T Γ)
          (stokesRectangleQ1PressureSpace M),
        mixedStokesGalerkin D ℓ lift y.fst y.snd ∧
        stokesVelocityGradientNorm (H3to1 (WithLp.toLp 2 u) - (lift + y.fst.val)) +
          ‖weakDeriv p 0 - (y.snd : StokesPressure D)‖ ≤ C * M.meshSize ^ 2 *
            (Real.sqrt (∑ a : Fin 2, poissonTopDerivativeSq (u a)) +
              Real.sqrt (poissonHessianSq p)) := by
  obtain ⟨β, hβ, hinf⟩ := poiseuilleOutletQ2Q1_uniform_infSup hρ
  obtain ⟨α, hα, hc⟩ := poiseuilleOutlet_velocity_coercive
  obtain ⟨C, hC, hrate⟩ := theorem_3_6_rectangularMixed_of_uniformInfSup T Γ hρ hα hβ hc
  exact ⟨C, hC, fun M R ha => hrate M R ha (hinf M R ha)⟩

end
end ElmanSilvesterWathen.Chapter03
