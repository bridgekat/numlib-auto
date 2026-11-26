/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularMixedTaylorHood
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MixedTaylorHoodLiftEstimate

/-! # Taylor–Hood approximation on fitted triangular meshes with a natural outlet -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 Chapter08 EuclideanSpace MeasureTheory Set SobolevMultiIndex
  TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "H3to1" => navierStokesVelocityToH1 _ (by decide : 1 ≤ 3)

variable {Ω : Opens V} {B : BoundaryData Ω}

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω

private theorem triangleMixedVelocity_finite (M : Triangulation Ω)
    (T : B.TraceFamily) (Γ : Set V) :
    FiniteDimensional ℝ (stokesTriangleP2MixedVelocity M T Γ) := by
  let E := conformingTrianglePk M (by decide : 0 < (2 : ℕ))
  let S := M.polySpace 2 2
  let : Fintype (TriangleGlobalNode M E.node) := Fintype.ofFinite _
  let : FiniteDimensional ℝ S := (globalSimplicialNodalSpaces E).symm.finiteDimensional
  let X := stokesTriangleP2MixedVelocity M T Γ
  let L : X →ₗ[ℝ] Fin 2 → S := LinearMap.pi fun a =>
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => H[1,Ω]) a).toLinearMap).comp X.subtype).codRestrict
      S (fun v => Submodule.mem_pi.mp v.property.1 a (Set.mem_univ a))
  apply FiniteDimensional.of_injective L
  intro v w h
  apply Subtype.ext
  apply PiLp.ext
  intro a
  exact congrArg (fun f : Fin 2 → S => (f a : H[1,Ω])) h

set_option maxHeartbeats 12500000 in
-- The physical trace determines the nodal lift, and stability controls the full pressure.
/-- The triangular counterpart of **Theorem 3.6** of [elman2014finite] with
nonhomogeneous essential data and an exposed open natural outlet. On
sufficiently fine fitted angle-regular meshes the unique physical Galerkin
solution uses the quadratic nodal lift of the essential trace. The gradient
and full pressure errors are of order two in the longest edge length. -/
theorem theorem_3_6_triangularMeshes_openNaturalOutlet
    (T : B.TraceFamily) (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hconn : IsConnected (Ω : Set V))
    {Γ O : Set V} (hΓ : MeasurableSet Γ) (hessential : B.σ Γ ≠ 0)
    (hO : IsOpen O) (hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hmeasure : B.σ O ≠ 0) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ ε > 0, ∃ C > 0, ∀ (M : Triangulation Ω),
      3 ≤ Fintype.card M.elems →
      (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M i)) →
      (∃ edges : Finset (M.elems × Fin 3),
        (∀ e ∈ edges, M.IsBoundaryEdge e.1 e.2) ∧ triangleEssentialEdgeUnion M edges = Γ) →
      M.meshSize ≤ ε →
      ∀ (u : Fin 2 → H[3,Ω]) (p : H[2,Ω])
        (wD : StokesBoundaryValues (B.σ.restrict Γ))
        (sN : StokesBoundaryValues (B.σ.restrict Γᶜ))
        (body : U →L[ℝ] ℝ),
      stokesBoundaryTrace Ω T Γ (H3to1 (WithLp.toLp 2 u)) = wD →
      let ℓ := body + stokesWeakLoad Ω (stokesBoundaryTrace Ω T Γᶜ) sN
      (∀ (v : (stokesBoundaryTrace Ω T Γ).ker) (q : P),
        stokesMixedForms Ω (H3to1 (WithLp.toLp 2 u), weakDeriv p 0) (v, q) = ℓ v) →
      ∃ f : Fin 2 → V → ℝ,
        (∀ a, fn (u a) =ᵐ[μ[Ω]] f a) ∧
        (∀ a, ContinuousOn (f a) (closure (Ω : Set V))) ∧
        (∀ a, (wD a : V → ℝ) =ᵐ[B.σ.restrict Γ] f a) ∧
        let lift := stokesTriangleP2VelocityInterpolant M f
        ∃! y : StokesDiscretePair Ω (stokesTriangleP2MixedVelocity M T Γ)
            (stokesTriangleP1Pressure M),
          mixedStokesGalerkin Ω ℓ lift y.fst y.snd ∧
          stokesVelocityGradientNorm (H3to1 (WithLp.toLp 2 u) - (lift + y.fst.val)) +
            ‖weakDeriv p 0 - (y.snd : P)‖ ≤ C * M.meshSize ^ 2 *
              (Real.sqrt (∑ a : Fin 2, poissonTopDerivativeSq (u a)) +
                Real.sqrt (poissonHessianSq p)) := by
  obtain ⟨ε, hε, β, hβ, hstab⟩ :=
    stokesTriangleP2P1Mixed_uniformInfSup_of_openNaturalOutlet T hLipschitz hconn
      hΓ hessential hO hnatural hmeasure hθ hθ'
  obtain ⟨α, hα, hcoer⟩ :=
    stokesMixedVelocity_coercive T hLipschitz hconn.isPreconnected hessential
  obtain ⟨Cv, hCv, hvel⟩ := exists_stokesTriangleP2VelocityInterpolant_gradient_error_le
  obtain ⟨Cp, hCp, hpres⟩ := poissonP1Interpolation_L2_le
  let γ := stokesBStabilityConstant α β ‖stokesVelocityForm Ω‖
  have hγ : 0 < γ := stokesBStabilityConstant_pos hα hβ (norm_nonneg _)
  let K := max (Cv / Real.sin θ) Cp + 1
  have hK : 0 < K := by dsimp only [K]; linarith only [le_max_right (Cv / Real.sin θ) Cp, hCp]
  refine ⟨ε, hε, (1 + 2 / γ) * K, by positivity, ?_⟩
  intro M hcard ha hfit hm u p wD sN body hw ℓ hweak
  let u₂ (a : Fin 2) : H[2,Ω] :=
    toLowerOrder ℝ (basisFun (Fin 2) ℝ).toBasis 2 Ω volume (by decide : 2 ≤ 3) (u a)
  choose f hf hfc using fun a => poissonTriangle_H2_exists_continuous_representative M
    hLipschitz (u₂ a)
  obtain ⟨g, hg, hgc⟩ := poissonTriangle_H2_exists_continuous_representative M hLipschitz p
  let v := H3to1 (WithLp.toLp 2 u)
  have hwf (a : Fin 2) : (wD a : V → ℝ) =ᵐ[B.σ.restrict Γ] f a := by
    have hwa : wD a = poissonBoundaryTrace T Γ (v a) := by
      rw [← hw, stokesBoundaryTrace_apply]
    rw [hwa]
    exact (poissonBoundaryTrace_ae_eq T Γ (v a)).trans
      (ae_restrict_of_ae (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top (v a) (f a) (hf a) (hfc a)))
  refine ⟨f, hf, hfc, hwf, ?_⟩
  let X := stokesTriangleP2MixedVelocity M T Γ
  let Q := stokesTriangleP1Pressure M
  let lift := stokesTriangleP2VelocityInterpolant M f
  let : FiniteDimensional ℝ X := triangleMixedVelocity_finite M T Γ
  let : FiniteDimensional ℝ Q := finiteDimensional_stokesTriangleP1Pressure M
  have hB : stokesBStability Ω X Q γ := lemma_3_2 Ω X Q hα hβ (norm_nonneg _)
    (fun a b => (stokesVelocityForm Ω).le_opNorm₂ a b)
    (fun t => hcoer ⟨t, t.property.2⟩) (hstab M hcard ha hfit hm)
  obtain ⟨y, hy, hunique⟩ := mixedStokes_existsUnique_of_BStability Ω X Q ℓ lift hγ hB
  refine ⟨y, ⟨hy, ?_⟩, fun z hz => hunique z hz.1⟩
  let I := poissonP1Interpolant M g
  let q : Q := ⟨weakDeriv I.val 0, ⟨I.val, I.property, rfl⟩⟩
  have hq : ‖weakDeriv p 0 - (q : P)‖ ≤ Cp * M.meshSize ^ 2 *
      Real.sqrt (poissonHessianSq p) := by
    have hp := hpres M p g hg hgc
    rw [map_sub] at hp
    exact hp
  have hv := hvel M u f hf hfc θ hθ hθ' ha
  have happrox : stokesVelocityGradientNorm (v - lift) + ‖weakDeriv p 0 - (q : P)‖ ≤
      K * M.meshSize ^ 2 * (Real.sqrt (∑ a : Fin 2, poissonTopDerivativeSq (u a)) +
        Real.sqrt (poissonHessianSq p)) := by
    rw [mul_add]
    apply add_le_add
    · refine hv.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _))
        (Real.sqrt_nonneg _)
    · refine hq.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _))
        (Real.sqrt_nonneg _)
  have herror := stokesMixed_liftApproximation_gradNorm Ω hγ hB ℓ v lift (weakDeriv p 0)
    (fun t q => hweak ⟨t, t.property.2⟩ q) y hy q
  exact herror.trans ((mul_le_mul_of_nonneg_left happrox (by positivity)).trans_eq (by ring))

end
end ElmanSilvesterWathen.Chapter03
