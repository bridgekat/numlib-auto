/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesResidualStability

/-!
# Linearized Navier–Stokes error equation

Equation (8.64) of [elman2014finite] matches the mixed Newton correction
with a localized residual load on an enclosed triangulation. The
continuity block is signed consistently with (8.63). Continuous
Jacobian invertibility supplies a unique correction for sufficiently
close velocity iterates.
-/

open Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal InnerProductSpace ElmanSilvesterWathen.Chapter08

namespace ElmanSilvesterWathen.Chapter08

open Chapter03

noncomputable section
set_option synthInstance.maxSize 512

section Residual

variable {D : Opens (FlowSpace 2)} (mesh : Triangulation D)
  (E : NavierStokesL4Embedding D) {σD : Measure (FlowSpace 2)}
  (traceD : StokesVelocity D →L[ℝ] StokesBoundaryValues σD)
  (Q : Submodule ℝ (StokesPressure D)) (ν : ℝ)

local notation "V₀" => homogeneousVelocitySpace D traceD
local notation "Y" => ((V₀ →L[ℝ] ℝ) × (Q →L[ℝ] ℝ))
local notation "J" => navierStokesWeakJacobian D E traceD Q ν
local notation "H₁[" K "]" => SobolevEuclidean 2 1 2 K
local notation "H₂[" K "]" => SobolevEuclidean 2 2 2 K

/-- The mixed residual for the linearized correction in (8.64), with
continuity tested on the pressure gauge. -/
def navierStokesLinearizedErrorLoad (f : Fin 2 → StokesPressure D)
    (uh : StokesVelocity D) (ph : StokesPressure D) : Y :=
  navierStokesGaugeResidual E traceD Q ν (navierStokesLoad D f) uh ph

/-- **Equation (8.64)** of [elman2014finite] on an enclosed physical
triangulation. The mixed correction uses both Newton convection terms
and tests against the localized momentum and divergence residuals. -/
def IsLinearizedNavierStokesError (f : Fin 2 → StokesPressure D) (uh : StokesVelocity D)
    (w : ∀ K : mesh.elems, Fin 2 → H₂[mesh.Kopens K])
    (p : ∀ K : mesh.elems, H₁[mesh.Kopens K]) (e : V₀) (ε : Q) : Prop :=
  ∀ (v : V₀) (q : Q),
    navierStokesStokesForm D ν e ε v q + navierStokesConvection D E e uh v +
      navierStokesConvection D E uh e v = navierStokesLocalizedResidual mesh ν f w p v q

set_option maxHeartbeats 1200000 in
-- Matching the cell residual with the two weak equations elaborates the Sobolev traces.
/-- The localized equation and the continuous mixed Newton correction
with the residual load are equivalent. -/
theorem isLinearizedNavierStokesError_iff (hI : mesh.InteriorEdgesSubset)
    (f : Fin 2 → StokesPressure D) (uh : StokesVelocity D) (ph : StokesPressure D)
    (w : ∀ K : mesh.elems, Fin 2 → H₂[mesh.Kopens K])
    (p : ∀ K : mesh.elems, H₁[mesh.Kopens K])
    (hw : ∀ K i, stokesVelocityOfH2 (mesh.Kopens K) (w K) i =
      navierStokesCellTest mesh K (uh i))
    (hp : ∀ K, SobolevMultiIndex.weakDeriv (p K) 0 = navierStokesCellL2 mesh K ph)
    (hv : ∀ (v : V₀) (i : Fin 2),
      mesh.traceL 2 (ENNReal.ofNat_ne_top (n := 2)) ((v : StokesVelocity D) i) = 0)
    (e : V₀) (ε : Q) :
    IsLinearizedNavierStokesError mesh E traceD Q ν f uh w p e ε ↔
      J uh (e, ε) = navierStokesLinearizedErrorLoad E traceD Q ν f uh ph := by
  let r := navierStokesLinearizedErrorLoad E traceD Q ν f uh ph
  have hres (v : V₀) (q : Q) : navierStokesLocalizedResidual mesh ν f w p v q = r.1 v - r.2 q := by
    rw [← navierStokesLocalizedResidual_eq mesh E hI ν f uh v ph q w p hw hp (hv v)]
    simp only [r, navierStokesLinearizedErrorLoad, navierStokesGaugeResidual,
      navierStokesWeakResidual_momentum, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      navierStokesWeakResidual_continuity]
    ring
  have hJ (v : V₀) (q : Q) : navierStokesStokesForm D ν e ε v q +
      navierStokesConvection D E e uh v + navierStokesConvection D E uh e v =
      (J uh (e, ε)).1 v - (J uh (e, ε)).2 q := by
    simp only [navierStokesStokesForm_apply, navierStokesWeakJacobian_momentum,
      navierStokesWeakJacobian_continuity]
    ring
  change (∀ (v : V₀) (q : Q), _ = navierStokesLocalizedResidual mesh ν f w p v q) ↔
    J uh (e, ε) = r
  simp_rw [hJ, hres]
  constructor
  · intro he
    apply Prod.ext
    · ext v
      simpa only [map_zero, sub_zero] using he v 0
    · ext q
      simpa only [map_zero, zero_sub, neg_inj] using he 0 q
  · intro he v q
    rw [he]

end Residual

section Perturbation

variable {D : Opens (FlowSpace 2)} (E : NavierStokesL4Embedding D)
  {σD : Measure (FlowSpace 2)} (traceD : StokesVelocity D →L[ℝ] StokesBoundaryValues σD)
  (Q : Submodule ℝ (StokesPressure D)) (ν : ℝ)

local notation "V₀" => homogeneousVelocitySpace D traceD
local notation "X" => (V₀ × Q)
local notation "Y" => ((V₀ →L[ℝ] ℝ) × (Q →L[ℝ] ℝ))
local notation "J" => navierStokesWeakJacobian D E traceD Q ν

set_option maxHeartbeats 1200000 in
-- The proof expands the Jacobian into continuous maps between Sobolev dual spaces.
set_option synthInstance.maxHeartbeats 100000 in
-- Those spaces have nested continuous linear map instances.
/-- The mixed Jacobian varies continuously with the reference velocity in
the Sobolev norm. -/
theorem navierStokesWeakJacobian_continuous : Continuous J := by
  let c := navierStokesConvection D E
  let injectVelocity : X →L[ℝ] StokesVelocity D :=
    (V₀).subtypeL.comp (ContinuousLinearMap.fst ℝ V₀ Q)
  let restrictTests := (ContinuousLinearMap.compL ℝ V₀ (StokesVelocity D) ℝ).flip (V₀).subtypeL
  let embedMomentum : (StokesVelocity D →L[ℝ] ℝ) →L[ℝ] Y :=
    (ContinuousLinearMap.inl ℝ (V₀ →L[ℝ] ℝ) (Q →L[ℝ] ℝ)).comp restrictTests
  let C (u : StokesVelocity D) : X →L[ℝ] Y :=
    embedMomentum.comp ((c u + c.flip u).comp injectVelocity)
  have hJ : J = fun u => J 0 + C u := by
    funext u
    apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext
    · ext v
      have hi : injectVelocity x = (x.1 : StokesVelocity D) := rfl
      simp only [C, embedMomentum, restrictTests, c, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.inl_apply, hi, Submodule.subtypeL_apply, Prod.fst_add,
        navierStokesWeakJacobian_momentum, map_zero, zero_apply, add_zero]
      ring
    · ext q
      simp [C, embedMomentum]
  rw [hJ]
  exact continuous_const.add (continuous_const.clm_comp
    ((c.continuous.add c.flip.continuous).clm_comp continuous_const))

set_option maxHeartbeats 1200000 in
-- Completeness and openness are instantiated on the mixed Sobolev space.
/-- Invertibility of the continuous Jacobian at the exact velocity persists
nearby. The linearized error equation then has a unique correction for
every mixed load, in particular the localized residual load. -/
theorem linearizedNavierStokesError_wellPosed (hQ : IsClosed (Q : Set (StokesPressure D)))
    {u : StokesVelocity D} (hu : (J u).IsInvertible) :
    ∃ δ > 0, ∀ (uh : StokesVelocity D), ‖uh - u‖ < δ →
      ∀ r : Y, ∃! x : X, J uh x = r := by
  let : CompleteSpace V₀ := traceD.isClosed_ker.completeSpace_coe
  let : CompleteSpace Q := hQ.completeSpace_coe
  have hc := (navierStokesWeakJacobian_continuous E traceD Q ν).continuousAt (x := u)
  have he := hc.eventually hu.eventually_nhds
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨δ, hδ, fun uh h r => ?_⟩
  have hs : (J uh).IsInvertible := hd (by simpa only [Metric.mem_ball, dist_eq_norm] using h)
  exact hs.bijective.existsUnique r

end Perturbation

end
end ElmanSilvesterWathen.Chapter08
