/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleH2Continuity
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PoiseuilleOutletTaylorHoodRate
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularOutletSubinterval

/-!
# Elman, Silvester and Wathen, Chapter 3: Taylor–Hood convergence on a rectangular outlet domain

For any whole outlet side of a fixed Cartesian rectangle, the geometry gives homogeneous velocity
coercivity and uniform full-pressure stability. The fitted mixed solution uses the essential trace's
nodal lift and admits a second-order estimate for the velocity gradient and the ungauged pressure.
The same estimate holds for a prescribed outlet subinterval once the essential sides are fitted and
the maximum cell size is sufficiently small. This material accompanies Chapter 3 of
[elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "H[" k "," R "]" => SobolevEuclidean 2 k 2 (PoissonRectangle.cell R)
local notation "H3to1" => navierStokesVelocityToH1 _ (by decide : 1 ≤ 3)

set_option maxHeartbeats 6600000 in
-- Both boundary restrictions and the interpolants are evaluated in physical Sobolev spaces.
/-- On Lipschitz domains the physical fitted rectangles furnish the continuous
nodal representatives needed for the uniform mixed Taylor–Hood rate. -/
theorem stokesFittedRectangles_secondOrder_of_uniformInfSup
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (Γ : Set V) {ρ α β : ℝ} (hρ : 1 ≤ ρ) (hα : 0 < α) (hβ : 0 < β)
    (hcoer : ∀ v : (stokesBoundaryTrace Ω T Γ).ker,
      α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v) :
    ∃ C > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) →
      (∀ p : stokesRectangleQ1PressureSpace M,
        β * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : StokesPressure Ω)).comp
          (stokesRectangleQ2MixedTestSpace M T Γ).subtypeL‖) →
      ∀ (u : Fin 2 → SobolevEuclidean 2 3 2 Ω) (p : SobolevEuclidean 2 2 2 Ω)
        (wD : StokesBoundaryValues (B.σ.restrict Γ))
        (sN : StokesBoundaryValues (B.σ.restrict Γᶜ))
        (body : StokesVelocity Ω →L[ℝ] ℝ),
      stokesBoundaryTrace Ω T Γ (H3to1 (WithLp.toLp 2 u)) = wD →
      let ℓ := body + stokesWeakLoad Ω (stokesBoundaryTrace Ω T Γᶜ) sN
      (∀ (v : (stokesBoundaryTrace Ω T Γ).ker) (q : StokesPressure Ω),
        stokesMixedForms Ω (H3to1 (WithLp.toLp 2 u), weakDeriv p 0) (v, q) = ℓ v) →
      ∃ f : Fin 2 → V → ℝ,
        (∀ a, fn (u a) =ᵐ[volume.restrict (Ω : Set V)] f a) ∧
        (∀ a, ContinuousOn (f a) (closure (Ω : Set V))) ∧
        (∀ a, (wD a : V → ℝ) =ᵐ[B.σ.restrict Γ] f a) ∧
        let lift := stokesRectangleQ2VelocityInterpolant M f
        ∃! y : StokesDiscretePair Ω (stokesRectangleQ2MixedTestSpace M T Γ)
            (stokesRectangleQ1PressureSpace M),
          mixedStokesGalerkin Ω ℓ lift y.fst y.snd ∧
          stokesVelocityGradientNorm (H3to1 (WithLp.toLp 2 u) - (lift + y.fst.val)) +
            ‖weakDeriv p 0 - (y.snd : StokesPressure Ω)‖ ≤ C * M.meshSize ^ 2 *
              (Real.sqrt (∑ a : Fin 2, poissonTopDerivativeSq (u a)) +
                Real.sqrt (poissonHessianSq p)) := by
  obtain ⟨C, hC, hrate⟩ := theorem_3_6_rectangularMixed_of_uniformInfSup T Γ hρ hα hβ hcoer
  refine ⟨C, hC, ?_⟩
  intro I _ _ M S ha hstab u p wD sN body hw ℓ hweak
  let u₂ (a : Fin 2) : SobolevEuclidean 2 2 2 Ω :=
    toLowerOrder ℝ (basisFun (Fin 2) ℝ).toBasis 2 Ω volume (by decide : 2 ≤ 3) (u a)
  have hI := M.triangulation.interiorEdgesSubset_of_regularOpen hreg
  have hno := poissonRectangle_noPinchedVertices_of_isLipschitzDomain M hLipschitz
  choose f hf hfc using fun a =>
    poissonRectangle_H2_exists_continuous_representative_of_noPinch M S hI hno (u₂ a)
  obtain ⟨g, hg, hgc⟩ :=
    poissonRectangle_H2_exists_continuous_representative_of_noPinch M S hI hno p
  refine ⟨f, hf, hfc, fun a => ?_, hrate M S ha hstab u p f g hf hg hfc hgc _ hweak⟩
  let U := H3to1 (WithLp.toLp 2 u)
  have hwa : wD a = poissonBoundaryTrace T Γ (U a) := by
    rw [← hw, stokesBoundaryTrace_apply]
  rw [hwa]
  exact (poissonBoundaryTrace_ae_eq T Γ (U a)).trans
    (ae_restrict_of_ae (T.traceL_ae_eq 2 ENNReal.ofNat_ne_top (U a) (f a) (hf a) (hfc a)))

set_option maxHeartbeats 6600000 in
-- The essential and natural trace spaces use different restricted surface measures.
/-- The rectangular outlet case of **Theorem 3.6** of [elman2014finite].
Prescribe the velocity trace on the complement of one open side and an
$L^2$ traction on that side. A regular weak solution with a continuous
linear body load has a continuous representative of its essential
trace. Its $Q_2$ nodal interpolant supplies the discrete lift.
The physical fitted solution is unique and has mesh-uniform order-two
error in the velocity gradient and the full $L^2$ pressure. -/
theorem theorem_3_6_rectangularOutlet (R : PoissonRectangle) (k : Fin 2) (upper : Bool)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    let Γ := (stokesRectangleOutlet R k upper)ᶜ
    ∃ C > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ (u : Fin 2 → H[3,R]) (p : H[2,R])
        (wD : StokesBoundaryValues ((B[R]).σ.restrict Γ))
        (sN : StokesBoundaryValues ((B[R]).σ.restrict Γᶜ))
        (body : StokesVelocity R.cell →L[ℝ] ℝ),
      stokesBoundaryTrace R.cell T[R] Γ (H3to1 (WithLp.toLp 2 u)) = wD →
      let ℓ := body + stokesWeakLoad R.cell (stokesBoundaryTrace R.cell T[R] Γᶜ) sN
      (∀ (v : (stokesBoundaryTrace R.cell T[R] Γ).ker) (q : StokesPressure R.cell),
        stokesMixedForms R.cell (H3to1 (WithLp.toLp 2 u), weakDeriv p 0) (v, q) = ℓ v) →
      ∃ f : Fin 2 → V → ℝ,
        (∀ a, fn (u a) =ᵐ[μ[R]] f a) ∧
        (∀ a, ContinuousOn (f a) (closure (R.cell : Set V))) ∧
        (∀ a, (wD a : V → ℝ) =ᵐ[(B[R]).σ.restrict Γ] f a) ∧
        let lift := stokesRectangleQ2VelocityInterpolant M f
        ∃! y : StokesDiscretePair R.cell (stokesRectangleQ2MixedTestSpace M T[R] Γ)
            (stokesRectangleQ1PressureSpace M),
          mixedStokesGalerkin R.cell ℓ lift y.fst y.snd ∧
          stokesVelocityGradientNorm (H3to1 (WithLp.toLp 2 u) - (lift + y.fst.val)) +
            ‖weakDeriv p 0 - (y.snd : StokesPressure R.cell)‖ ≤ C * M.meshSize ^ 2 *
              (Real.sqrt (∑ a : Fin 2, poissonTopDerivativeSq (u a)) +
                Real.sqrt (poissonHessianSq p)) := by
  let Γ := (stokesRectangleOutlet R k upper)ᶜ
  obtain ⟨β, hβ, hinf⟩ := stokesRectangleOutletQ2Q1_uniform_infSup R k upper hρ
  obtain ⟨α, hα, hcoer⟩ := stokesRectangleEnclosure_mixedVelocity_coercive R
    (stokesRectangleOutlet_compl_measure_pos R k upper).ne'
  obtain ⟨C, hC, hrate⟩ := stokesFittedRectangles_secondOrder_of_uniformInfSup T[R]
    R.isLipschitzDomain_cell R.regularOpen_cell Γ hρ hα hβ hcoer
  exact ⟨C, hC, fun M S ha => hrate M S ha (hinf M S ha)⟩

set_option maxHeartbeats 6600000 in
-- The outlet threshold fixes the stability constant before the mesh and load are chosen.
/-- The mixed rectangular second-order estimate for a prescribed open outlet
subinterval. The mesh fits the essential frontier with entire sides and
has sufficiently small maximum cell size. The velocity trace on the
complement and the square-integrable outlet traction enter the same
physical weak problem as for an entire outlet side. -/
theorem theorem_3_6_rectangularOutletSubinterval (R : PoissonRectangle)
    (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
    ∃ ε > 0, ∃ C > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) →
      stokesRectangleEssentialBoundaryFitted M Γ → M.meshSize ≤ ε →
      ∀ (u : Fin 2 → H[3,R]) (p : H[2,R])
        (wD : StokesBoundaryValues ((B[R]).σ.restrict Γ))
        (sN : StokesBoundaryValues ((B[R]).σ.restrict Γᶜ))
        (body : StokesVelocity R.cell →L[ℝ] ℝ),
      stokesBoundaryTrace R.cell T[R] Γ (H3to1 (WithLp.toLp 2 u)) = wD →
      let ℓ := body + stokesWeakLoad R.cell (stokesBoundaryTrace R.cell T[R] Γᶜ) sN
      (∀ (v : (stokesBoundaryTrace R.cell T[R] Γ).ker) (q : StokesPressure R.cell),
        stokesMixedForms R.cell (H3to1 (WithLp.toLp 2 u), weakDeriv p 0) (v, q) = ℓ v) →
      ∃ f : Fin 2 → V → ℝ,
        (∀ a, fn (u a) =ᵐ[μ[R]] f a) ∧
        (∀ a, ContinuousOn (f a) (closure (R.cell : Set V))) ∧
        (∀ a, (wD a : V → ℝ) =ᵐ[(B[R]).σ.restrict Γ] f a) ∧
        let lift := stokesRectangleQ2VelocityInterpolant M f
        ∃! y : StokesDiscretePair R.cell (stokesRectangleQ2MixedTestSpace M T[R] Γ)
            (stokesRectangleQ1PressureSpace M),
          mixedStokesGalerkin R.cell ℓ lift y.fst y.snd ∧
          stokesVelocityGradientNorm (H3to1 (WithLp.toLp 2 u) - (lift + y.fst.val)) +
            ‖weakDeriv p 0 - (y.snd : StokesPressure R.cell)‖ ≤ C * M.meshSize ^ 2 *
              (Real.sqrt (∑ a : Fin 2, poissonTopDerivativeSq (u a)) +
                Real.sqrt (poissonHessianSq p)) := by
  let Γ := (stokesRectangleOutletSubinterval R k upper a b)ᶜ
  obtain ⟨ε, hε, β, hβ, hinf⟩ :=
    stokesRectangleOutletSubintervalQ2Q1_uniform_infSup R k upper ha hab hb hρ
  have hΓ : 0 < (B[R]).σ Γ :=
    (stokesRectangleOutlet_compl_measure_pos R k upper).trans_le
      (measure_mono (compl_subset_compl.mpr inter_subset_left))
  obtain ⟨α, hα, hcoer⟩ := stokesRectangleEnclosure_mixedVelocity_coercive R hΓ.ne'
  obtain ⟨C, hC, hrate⟩ := stokesFittedRectangles_secondOrder_of_uniformInfSup T[R]
    R.isLipschitzDomain_cell R.regularOpen_cell Γ hρ hα hβ hcoer
  exact ⟨ε, hε, C, hC, fun M S hshape hfit hm => hrate M S hshape (hinf M S hshape hfit hm)⟩

end
end ElmanSilvesterWathen.Chapter03
