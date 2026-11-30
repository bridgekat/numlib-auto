/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.RegularOpen
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedTaylorHoodLiftRate
import NumlibSurface.ElmanSilvesterWathen.Chapter03.NaturalOutletTaylorHoodRate

/-!
# Elman, Silvester and Wathen, Chapter 3: The rectangular Taylor–Hood estimate in the physical pressure gauge

This module accompanies Chapter 3 of [elman2014finite]. The physical homogeneous test spaces for
Stokes flow with prescribed velocity on the essential frontier. The enclosed pressure has mean zero.
When there is a natural outlet, the pressure uses the full volume space.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

universe u

local notation "V" => FlowSpace 2
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "H3to1" => navierStokesVelocityToH1 _ (by decide : 1 ≤ 3)

section Spaces

variable {Ω : Opens V} {B : BoundaryData Ω}

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω

/-- The physical homogeneous test spaces for Stokes flow with prescribed
velocity on the essential frontier. The enclosed pressure has mean zero.
When there is a natural outlet, the pressure uses the full volume space. -/
def stokesTaylorHoodContinuousSpaces [IsFiniteMeasure μ[Ω]]
    (T : B.TraceFamily) (Γ : Set V) : Submodule ℝ U × Submodule ℝ P :=
  open Classical in
  if frontier (Ω : Set V) ⊆ Γ then
    (stokesZeroBoundaryVelocity Ω, stokesMeanZeroPressure Ω)
  else
    ((stokesBoundaryTrace Ω T Γ).ker, ⊤)

/-- The physical biquadratic velocity and bilinear pressure test spaces
with the matching boundary trace and pressure gauge. -/
def stokesTaylorHoodRectangularSpaces [IsFiniteMeasure μ[Ω]] {I : Type u}
    (M : PoissonRectangleQ1Mesh Ω I) (T : B.TraceFamily) (Γ : Set V) :
    Submodule ℝ U × Submodule ℝ P :=
  open Classical in
  if frontier (Ω : Set V) ⊆ Γ then
    (stokesRectangleQ2ZeroBoundarySpace M, stokesRectangleQ1MeanZero M)
  else
    (stokesRectangleQ2MixedTestSpace M T Γ, stokesRectangleQ1PressureSpace M)

end Spaces

set_option maxHeartbeats 7500000 in
-- The pressure gauge changes only when the essential portion covers the physical frontier.
/-- **Theorem 3.6** of [elman2014finite], equation (3.118). On fitted
aspect-bounded rectangular meshes of a bounded connected planar Lipschitz
domain with a closed essential frontier of positive surface measure, the
physical Taylor–Hood solution has second-order velocity gradient and
pressure error. The $H^3$ velocity and $H^2$ pressure use the physical weak
equations, and the load can include prescribed natural traction. The
mesh is sufficiently fine and has at least two cells. -/
theorem theorem_3_6 {Ω : Opens V} [IsFiniteMeasure μ[Ω]]
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hconn : IsConnected (Ω : Set V))
    {Γ : Set V} (hΓ : MeasurableSet Γ) (hclosed : IsClosed (frontier (Ω : Set V) ∩ Γ))
    (hessential : (hLipschitz.boundaryData hb).σ Γ ≠ 0)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ ε > 0, ∃ C > 0, ∀ {I : Type u} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) →
      stokesRectangleEssentialBoundaryFitted M Γ → M.meshSize ≤ ε →
      ∀ (u : Fin 2 → H[3,Ω]) (p : H[2,Ω])
        (wD : StokesBoundaryValues ((hLipschitz.boundaryData hb).σ.restrict Γ))
        (ℓ : StokesVelocity Ω →L[ℝ] ℝ),
      stokesBoundaryTrace Ω (hLipschitz.traceFamily hb) Γ
        (H3to1 (WithLp.toLp 2 u)) = wD →
      weakDeriv p 0 ∈ (stokesTaylorHoodContinuousSpaces (hLipschitz.traceFamily hb) Γ).2 →
      (∀ (v : (stokesTaylorHoodContinuousSpaces (hLipschitz.traceFamily hb) Γ).1)
          (q : (stokesTaylorHoodContinuousSpaces (hLipschitz.traceFamily hb) Γ).2),
        stokesMixedForms Ω (H3to1 (WithLp.toLp 2 u), weakDeriv p 0) (v, q) = ℓ v) →
      ∃ f : Fin 2 → V → ℝ,
        (∀ a, fn (u a) =ᵐ[μ[Ω]] f a) ∧
        (∀ a, ContinuousOn (f a) (closure (Ω : Set V))) ∧
        (∀ a, (wD a : V → ℝ) =ᵐ[(hLipschitz.boundaryData hb).σ.restrict Γ] f a) ∧
        let lift := stokesRectangleQ2VelocityInterpolant M f
        let Aₕ := stokesTaylorHoodRectangularSpaces M (hLipschitz.traceFamily hb) Γ
        ∃! y : StokesDiscretePair Ω Aₕ.1 Aₕ.2,
          mixedStokesGalerkin Ω ℓ lift y.fst y.snd ∧
          stokesVelocityGradientNorm (H3to1 (WithLp.toLp 2 u) - (lift + y.fst.val)) +
            ‖weakDeriv p 0 - (y.snd : StokesPressure Ω)‖ ≤ C * M.meshSize ^ 2 *
              (Real.sqrt (∑ a : Fin 2, poissonTopDerivativeSq (u a)) +
                Real.sqrt (poissonHessianSq p)) := by
  let tr := hLipschitz.traceFamily hb
  classical
  by_cases he : frontier (Ω : Set V) ⊆ Γ
  · obtain ⟨C, hC, hrate⟩ := theorem_3_6_enclosed_nonhomogeneous_lipschitz tr hLipschitz hconn hρ
    refine ⟨1, zero_lt_one, C, hC, ?_⟩
    intro I _ _ M S hshape _ _ u p wD ℓ htrace hp hweak
    have hA : stokesTaylorHoodContinuousSpaces (hLipschitz.traceFamily hb) Γ =
        (stokesZeroBoundaryVelocity Ω, stokesMeanZeroPressure Ω) := ite_eq_left he
    rw [hA] at hp hweak
    let w := H3to1 (WithLp.toLp 2 u)
    obtain ⟨f, hf, hfc, _, hsolve⟩ :=
      hrate M S hshape u p (stokesBoundaryTrace Ω tr univ w) ℓ rfl hp hweak
    refine ⟨f, hf, hfc, fun a => ?_, ?_⟩
    · have ha : wD a = poissonBoundaryTrace tr Γ (w a) := by
        rw [← htrace, stokesBoundaryTrace_apply]
      rw [ha]
      exact (poissonBoundaryTrace_ae_eq tr Γ (w a)).trans
        (ae_restrict_of_ae (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top (w a) (f a) (hf a) (hfc a)))
    · have hAh : stokesTaylorHoodRectangularSpaces M (hLipschitz.traceFamily hb) Γ =
          (stokesRectangleQ2ZeroBoundarySpace M, stokesRectangleQ1MeanZero M) := ite_eq_left he
      dsimp only
      rw [hAh]
      exact hsolve
  · let O := (frontier (Ω : Set V) ∩ Γ)ᶜ
    have hO : IsOpen O := hclosed.isOpen_compl
    have hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ := by
      intro x hx hxΓ
      exact hx.2 ⟨hx.1, hxΓ⟩
    obtain ⟨x, hx, hxΓ⟩ := Set.not_subset.mp he
    have hne : (O ∩ frontier (Ω : Set V)).Nonempty := ⟨x, (fun h => hxΓ h.2), hx⟩
    obtain ⟨ε, hε, C, hC, hrate⟩ := theorem_3_6_rectangularMeshes_openNaturalOutlet
      hLipschitz hb hconn hLipschitz.interior_closure_eq hΓ hessential hO hnatural hne hρ
    refine ⟨ε, hε, C, hC, ?_⟩
    intro I _ _ M S hshape hfit hm u p wD ℓ htrace _ hweak
    have hweak₀ (v : (stokesBoundaryTrace Ω tr Γ).ker) (q : StokesPressure Ω) :
        stokesMixedForms Ω (H3to1 (WithLp.toLp 2 u), weakDeriv p 0) (v, q) = ℓ v := by
      have hA : stokesTaylorHoodContinuousSpaces (hLipschitz.traceFamily hb) Γ =
          ((stokesBoundaryTrace Ω tr Γ).ker, ⊤) := ite_eq_right he
      rw [hA] at hweak
      exact hweak v ⟨q, Submodule.mem_top⟩
    have hw : ∀ (v : (stokesBoundaryTrace Ω tr Γ).ker) (q : StokesPressure Ω),
        stokesMixedForms Ω (H3to1 (WithLp.toLp 2 u), weakDeriv p 0) (v, q) =
          (ℓ + stokesWeakLoad Ω (stokesBoundaryTrace Ω tr Γᶜ) 0) v := by
      simpa only [stokesWeakLoad_zero, add_zero] using hweak₀
    obtain ⟨f, hf, hfc, hwf, hsolve⟩ := hrate M S hshape hfit hm u p wD 0 ℓ htrace hw
    refine ⟨f, hf, hfc, hwf, ?_⟩
    have hAh : stokesTaylorHoodRectangularSpaces M (hLipschitz.traceFamily hb) Γ =
        (stokesRectangleQ2MixedTestSpace M tr Γ, stokesRectangleQ1PressureSpace M) :=
      ite_eq_right he
    dsimp only
    rw [hAh]
    simpa only [stokesWeakLoad_zero, add_zero] using hsolve

end
end ElmanSilvesterWathen.Chapter03
