/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.RegularOpen
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1PZeroOutletRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleMixedVertexPaths
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.FittedQ1OutletRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.LocallyWeightedProjectionRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.WeakFittedPressureApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularOutletTaylorHoodRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.EnclosedIdealStokesStability

/-!
# Elman, Silvester and Wathen, Chapter 3: Stabilized Stokes rates with prescribed velocity

This module accompanies Chapter 3 of [elman2014finite]. The enclosed case of **Theorem 3.11** of
[elman2014finite] with prescribed nonhomogeneous velocity. On aspect-bounded whole-side fitted
rectangular meshes with the stated four-cell macroelement condition, the physical affine Galerkin
velocity and gauged pressure have first-order error.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D

private theorem enclosedQ1_frontier_covered {Ω : Opens V} {I : Type*} [Fintype I]
    (M : PoissonRectangleQ1Mesh Ω I) (S : PoissonRectangleSideRefinement M)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) :
    frontier (Ω : Set V) ⊆ M.essentialSides (poissonRectangleDirichletSides M S) := by
  rw [poissonRectangleDirichletSides_essential_eq_triangular,
    M.triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
  rfl

private theorem enclosedQ1_nodalRepresentatives {Ω : Opens V} {B : BoundaryData Ω}
    {I : Type*} [Finite I] (M : PoissonRectangleQ1Mesh Ω I)
    (S : PoissonRectangleSideRefinement M) (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (u : Fin 2 → H[2,Ω]) (wD : StokesBoundaryValues (B.σ.restrict univ))
    (hw : stokesBoundaryTrace Ω T univ (stokesVelocityOfH2 Ω u) = wD) :
    ∃ f : Fin 2 → V → ℝ,
      (∀ i, fn (u i) =ᵐ[μ[Ω]] f i) ∧
      (∀ i, ContinuousOn (f i) (closure (Ω : Set V))) ∧
      (∀ i, (wD i : V → ℝ) =ᵐ[B.σ.restrict univ] f i) := by
  let : Fintype I := Fintype.ofFinite I
  have hI := M.triangulation.interiorEdgesSubset_of_regularOpen hLipschitz.interior_closure_eq
  have hno := poissonRectangle_noPinchedVertices_of_isLipschitzDomain M hLipschitz
  choose f hf hfc using fun i =>
    poissonRectangle_H2_exists_continuous_representative_of_noPinch M S hI hno (u i)
  refine ⟨f, hf, hfc, fun i => ?_⟩
  let v := stokesVelocityOfH2 Ω u
  have hi : wD i = poissonBoundaryTrace T univ (v i) := by
    rw [← hw, stokesBoundaryTrace_apply]
  rw [hi]
  exact (poissonBoundaryTrace_ae_eq T univ (v i)).trans
    (ae_restrict_of_ae (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top (v i) (f i) (hf i) (hfc i)))

private theorem enclosedQ1_meshSize_nonneg {Ω : Opens V} {I : Type*} [Fintype I] [Nonempty I]
    (M : PoissonRectangleQ1Mesh Ω I) : 0 ≤ M.meshSize := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)

set_option maxHeartbeats 10500000 in
-- The pressure projection stays in the gauged discrete pressure space.
/-- The enclosed case of **Theorem 3.11** of [elman2014finite] with prescribed
nonhomogeneous velocity. On aspect-bounded whole-side fitted rectangular
meshes with the stated four-cell macroelement condition, the physical
affine Galerkin velocity and gauged pressure have first-order error. -/
theorem theorem_3_11_enclosed_nonhomogeneous_lipschitz
    {Ω : Opens V} [IsFiniteMeasure μ[Ω]] {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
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
    ∃ C > 0, ∀ k (u : Fin 2 → H[2,Ω]) (p : H[1,Ω])
      (wD : StokesBoundaryValues (B.σ.restrict univ)) (ℓ : StokesVelocity Ω →L[ℝ] ℝ),
      stokesBoundaryTrace Ω T univ (stokesVelocityOfH2 Ω u) = wD →
      weakDeriv p 0 ∈ stokesMeanZeroPressure Ω →
      (∀ (v : stokesZeroBoundaryVelocity Ω) (q : stokesMeanZeroPressure Ω),
        stokesMixedForms Ω (stokesVelocityOfH2 Ω u, weakDeriv p 0) (v, q) = ℓ v) →
      ∃ f : Fin 2 → V → ℝ,
        (∀ i, fn (u i) =ᵐ[μ[Ω]] f i) ∧
        (∀ i, ContinuousOn (f i) (closure (Ω : Set V))) ∧
        (∀ i, (wD i : V → ℝ) =ᵐ[B.σ.restrict univ] f i) ∧
        let hI := (M k).triangulation.interiorEdgesSubset_of_regularOpen
          hLipschitz.interior_closure_eq
        let X := stokesRectangleQ1VelocityTestSpace (M k) (S k) hI
        let Q := stokesRectanglePZeroMeanZero (M k)
        let lift := stokesRectangleQ1VelocityInterpolant (M k) f
        let row := fun (y z : StokesDiscretePair Ω X Q) =>
          stokesMixedForms Ω (lift + y.fst, y.snd) (z.fst, z.snd) -
            stokesRectangleMacroelementPressureForm (A k) (1 / 4) y.snd z.snd = ℓ z.fst
        ∃ y : StokesDiscretePair Ω X Q, (∀ z, row y z) ∧
          ‖stokesVelocityOfH2 Ω u - (lift + y.fst.val)‖ +
            ‖weakDeriv p 0 - (y.snd : StokesPressure Ω)‖ ≤ C * (M k).meshSize *
              (Real.sqrt (∑ i : Fin 2, poissonHessianSq (u i)) + gradNorm p) ∧
          ∀ z : StokesDiscretePair Ω X Q, (∀ t, row z t) → z = y := by
  have hreg := hLipschitz.interior_closure_eq
  let hI (k : ℕ) := (M k).triangulation.interiorEdgesSubset_of_regularOpen hreg
  obtain ⟨γ, hγ, hstab⟩ := stokesRectangleQ1PZero_enclosed_uniform_bStable
    hLipschitz B.isBounded hconn hreg M S A
    (fun k => stokesRectangleMacroelementNodes_of_connectivity (G k) (hG k)) refs hρ ha hm
  obtain ⟨Cu, hCu, happu⟩ := exists_stokesRectangleQ1VelocityInterpolant_error_le
  obtain ⟨Cp, hCp, happp⟩ := exists_stokesRectangleMacroelementProjection_fine_error_le
  let Vform := stokesDiscreteMixedForm Ω ⊤ ⊤
  let K := 1 + ‖Vform‖ / γ
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (norm_nonneg _) hγ.le)
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  let C := K * (Cu * ρ + Cp)
  have hC : 0 < C := mul_pos hK (add_pos_of_nonneg_of_pos (mul_nonneg hCu.le hρ₀) hCp)
  refine ⟨C, hC, ?_⟩
  intro k u p wD ℓ hw hp hweak
  obtain ⟨f, hf, hfc, hwf⟩ := enclosedQ1_nodalRepresentatives (M k) (S k) T hLipschitz u wD hw
  refine ⟨f, hf, hfc, hwf, ?_⟩
  let X := stokesRectangleQ1VelocityTestSpace (M k) (S k) (hI k)
  let Q := stokesRectanglePZeroMeanZero (M k)
  let U₀ := stokesVelocityOfH2 Ω u
  let p₀ := weakDeriv p 0
  let lift := stokesRectangleQ1VelocityInterpolant (M k) f
  let : FiniteDimensional ℝ X := finiteDimensional_stokesRectangleQ1VelocityTestSpace
    (M k) (S k) (hI k)
  let : FiniteDimensional ℝ (LinearMap.range (stokesRectanglePZeroExpansion (M k))) :=
    inferInstance
  let : FiniteDimensional ℝ Q := Submodule.finiteDimensional_of_le
    (show Q ≤ LinearMap.range (stokesRectanglePZeroExpansion (M k)) from inf_le_left)
  have hX := stokesRectangleQ1VelocityTestSpace_le_zeroBoundary (M k) (S k) (hI k)
    (enclosedQ1_frontier_covered (M k) (S k) hreg)
  have hweak' (z : StokesDiscretePair Ω X Q) :
      stokesMixedForms Ω (U₀, p₀) (z.fst, z.snd) = ℓ z.fst :=
    hweak ⟨z.fst, hX z.fst.property⟩ ⟨z.snd, z.snd.property.2⟩
  have hq : stokesRectangleMacroelementProjection (A k) p₀ ∈ Q :=
    ⟨stokesRectangleMacroelementPressureSpace_le (A k)
      ((stokesRectangleMacroelementPressureSpace (A k)).starProjection_apply_mem p₀),
      stokesRectangleMacroelementProjection_mem_meanZero (A k) hp⟩
  obtain ⟨y, hy, herr, hu⟩ := existsUnique_stokesRectangleQ1PZero_lifted_error_of_projection_mem
    (A k) hγ (hstab k) U₀ lift p₀ ℓ hq hweak'
  have hcard (j : J k) : (stokesRectangleMacroelementCells (A k) j).card ≤ 4 := by
    have h := Fintype.card_congr (refs k j).cells
    simpa only [Fintype.card_fin, Fintype.card_coe] using h.ge
  have hvel := happu (M k) u f hf hfc ρ hρ (hm k) (ha k)
  have hpres := happp (A k) (G k) hcard p
  let H := Real.sqrt (∑ i : Fin 2, poissonHessianSq (u i))
  let D := gradNorm p
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hD : 0 ≤ D := gradNorm_nonneg _
  have hh := enclosedQ1_meshSize_nonneg (M k)
  refine ⟨y, hy, ?_, hu⟩
  calc
    _ ≤ K * (‖U₀ - lift‖ + ‖p₀ - stokesRectangleMacroelementProjection (A k) p₀‖) := herr
    _ ≤ K * (Cu * ρ * (M k).meshSize * H + Cp * (M k).meshSize * D) :=
      mul_le_mul_of_nonneg_left (add_le_add hvel hpres) hK.le
    _ ≤ K * ((Cu * ρ + Cp) * (M k).meshSize * (H + D)) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      nlinarith only [mul_nonneg hCp.le (mul_nonneg hh hH),
        mul_nonneg (mul_nonneg hCu.le hρ₀) (mul_nonneg hh hD)]
    _ = C * (M k).meshSize * (H + D) := by dsimp only [C]; ring

set_option maxHeartbeats 10500000 in
-- The projection approximation of the exact pressure uses its physical mean-zero gauge.
/-- The enclosed case of **Theorem 3.14** of [elman2014finite] with prescribed
nonhomogeneous velocity. The cell-average pressure stabilization gives
first-order error for the physical affine bilinear velocity and gauged
continuous bilinear pressure on graded aspect-bounded fitted meshes. -/
theorem theorem_3_14_enclosed_nonhomogeneous_lipschitz
    {Ω : Opens V} [IsFiniteMeasure μ[Ω]] {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, Nonempty (I k)]
    (M : ∀ k, PoissonRectangleQ1Mesh Ω (I k))
    (S : ∀ k, PoissonRectangleSideRefinement (M k))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ k i, ((M k).cells i).aspect ≤ ρ)
    (hm : ∀ k, (M k).meshSize ≤ 1) :
    ∃ C > 0, ∀ k (u : Fin 2 → H[2,Ω]) (p : H[1,Ω])
      (wD : StokesBoundaryValues (B.σ.restrict univ)) (ℓ : StokesVelocity Ω →L[ℝ] ℝ),
      stokesBoundaryTrace Ω T univ (stokesVelocityOfH2 Ω u) = wD →
      weakDeriv p 0 ∈ stokesMeanZeroPressure Ω →
      (∀ (v : stokesZeroBoundaryVelocity Ω) (q : stokesMeanZeroPressure Ω),
        stokesMixedForms Ω (stokesVelocityOfH2 Ω u, weakDeriv p 0) (v, q) = ℓ v) →
      ∃ f : Fin 2 → V → ℝ,
        (∀ i, fn (u i) =ᵐ[μ[Ω]] f i) ∧
        (∀ i, ContinuousOn (f i) (closure (Ω : Set V))) ∧
        (∀ i, (wD i : V → ℝ) =ᵐ[B.σ.restrict univ] f i) ∧
        let hI := (M k).triangulation.interiorEdgesSubset_of_regularOpen
          hLipschitz.interior_closure_eq
        let X := stokesRectangleQ1VelocityTestSpace (M k) (S k) hI
        let Q := stokesRectangleQ1MeanZero (M k)
        let lift := stokesRectangleQ1VelocityInterpolant (M k) f
        let row := fun (y z : StokesDiscretePair Ω X Q) =>
          stokesMixedForms Ω (lift + y.fst, y.snd) (z.fst, z.snd) -
            stokesRectanglePressureProjectionForm (M k) y.snd z.snd = ℓ z.fst
        ∃ y : StokesDiscretePair Ω X Q, (∀ z, row y z) ∧
          ‖stokesVelocityOfH2 Ω u - (lift + y.fst.val)‖ +
            ‖weakDeriv p 0 - (y.snd : StokesPressure Ω)‖ ≤ C * (M k).meshSize *
              (Real.sqrt (∑ i : Fin 2, poissonHessianSq (u i)) + gradNorm p) ∧
          ∀ z : StokesDiscretePair Ω X Q, (∀ t, row z t) → z = y := by
  have hreg := hLipschitz.interior_closure_eq
  let hI (k : ℕ) := (M k).triangulation.interiorEdgesSubset_of_regularOpen hreg
  obtain ⟨r, hr, hball⟩ := B.isBounded.subset_ball_lt 0 (0 : V)
  obtain ⟨L, hL, F, hFnorm, hF⟩ :=
    exists_stokesDivergenceRightInverse_lipschitzDomain hLipschitz B.isBounded hconn
  have hdiv (p : stokesMeanZeroPressure Ω) : ∃ v : stokesZeroBoundaryVelocity Ω,
      ‖v‖ ≤ L * ‖p‖ ∧ ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : StokesPressure Ω) v := by
    refine ⟨F p, (F.le_opNorm p).trans (mul_le_mul_of_nonneg_right hFnorm (norm_nonneg _)), ?_⟩
    change ‖p‖ ^ 2 ≤ ⟪(p : StokesPressure Ω), stokesDivergence Ω (F p)⟫_ℝ
    rw [show stokesDivergence Ω (F p) = (p : StokesPressure Ω) from congrArg Subtype.val (hF p)]
    exact (real_inner_self_eq_norm_sq (p : StokesPressure Ω)).ge
  obtain ⟨γ, hγ, hstab⟩ := exists_stokesRectangleQ1Projection_bStable_of_regularOpen
    M S hreg hρ ha hL.le hr.le hball hdiv
  obtain ⟨Cu, hCu, happu⟩ := exists_stokesRectangleQ1VelocityInterpolant_error_le
  obtain ⟨Cp, hCp, happp⟩ :=
    exists_stokesRectangleQ1MeanZero_error_le_of_sideChains ρ (zero_le_one.trans hρ)
  obtain ⟨Cf, hCf, hfluc⟩ := piecewiseConstantPressureApproximation
  let A := stokesDiscreteMixedForm Ω ⊤ ⊤
  let K := 1 + (‖A‖ + 1) / γ
  have hK : 0 ≤ K := add_nonneg zero_le_one
    (div_nonneg (add_nonneg (norm_nonneg _) zero_le_one) hγ.le)
  let C := K * (Cu * ρ + Cp) + Cf / γ
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    (mul_nonneg hK (add_nonneg (mul_nonneg hCu.le hρ₀) hCp.le)) (div_pos hCf hγ)
  refine ⟨C, hC, ?_⟩
  intro k u p wD ℓ hw hp hweak
  obtain ⟨f, hf, hfc, hwf⟩ := enclosedQ1_nodalRepresentatives (M k) (S k) T hLipschitz u wD hw
  refine ⟨f, hf, hfc, hwf, ?_⟩
  let X := stokesRectangleQ1VelocityTestSpace (M k) (S k) (hI k)
  let Q := stokesRectangleQ1MeanZero (M k)
  let U₀ := stokesVelocityOfH2 Ω u
  let p₀ := weakDeriv p 0
  let lift := stokesRectangleQ1VelocityInterpolant (M k) f
  let : FiniteDimensional ℝ X := finiteDimensional_stokesRectangleQ1VelocityTestSpace
    (M k) (S k) (hI k)
  let : FiniteDimensional ℝ Q := finiteDimensional_stokesRectangleQ1MeanZero (M k)
  have hX := stokesRectangleQ1VelocityTestSpace_le_zeroBoundary (M k) (S k) (hI k)
    (enclosedQ1_frontier_covered (M k) (S k) hreg)
  have hweak' (z : StokesDiscretePair Ω X Q) :
      stokesMixedForms Ω (U₀, p₀) (z.fst, z.snd) = ℓ z.fst :=
    hweak ⟨z.fst, hX z.fst.property⟩ ⟨z.snd, z.snd.property.2⟩
  obtain ⟨y, hy, herr, hu⟩ := existsUnique_stokesRectangleProjection_lifted_error
    (M k) hγ (hstab k) U₀ lift p₀ ℓ hweak'
  have hno := poissonRectangle_noPinchedVertices_of_isLipschitzDomain (M k) hLipschitz
  have hchains := stokesRectanglePressureVertexConnectivity_of_noPinchedVertices (M k) (S k) hno
  obtain ⟨q, hq⟩ := happp (M k) (S k) (hI k) hchains (ha k) p hp
  have hvel := happu (M k) u f hf hfc ρ hρ (hm k) (ha k)
  let H := Real.sqrt (∑ i : Fin 2, poissonHessianSq (u i))
  let D := gradNorm p
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hD : 0 ≤ D := gradNorm_nonneg _
  have hh := enclosedQ1_meshSize_nonneg (M k)
  have hF' : ‖stokesRectanglePressureFluctuation (M k) p₀‖ ≤ Cf * (M k).meshSize * D :=
    hfluc (M k) (S k) p
  refine ⟨y, hy, ?_, hu⟩
  calc
    _ ≤ K * (‖U₀ - lift‖ + ‖p₀ - (q : StokesPressure Ω)‖) +
        ‖stokesRectanglePressureFluctuation (M k) p₀‖ / γ := herr q
    _ ≤ K * (Cu * ρ * (M k).meshSize * H + Cp * (M k).meshSize * D) +
        (Cf * (M k).meshSize * D) / γ :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hvel hq) hK)
        (div_le_div_of_nonneg_right hF' hγ.le)
    _ = (K * (Cu * ρ)) * (M k).meshSize * H + (K * Cp + Cf / γ) * (M k).meshSize * D := by ring
    _ ≤ C * (M k).meshSize * (H + D) := by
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
