/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularBubbleEstimator
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section04

/-!
# Local Poisson corrections for Navier–Stokes residuals

Equations (8.65)–(8.66) of [elman2014finite] pair the full volume
residual and the outward stress residuals with the enriched tests.
The rectangular midpoint and center bubble space gives a unique
correction for each velocity component. The global estimator sums
their gradient energies and the actual divergence residual energies.
-/

open MeasureTheory TopologicalSpace SobolevMultiIndex
open scoped InnerProductSpace

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03

variable {T : Opens (FlowSpace 2)} {B : BoundaryData T} {E : Type*} [Fintype E]

local notation "H[" T "]" => SobolevEuclidean 2 1 2 T

/-- The load in (8.65) on one velocity component uses the full cell momentum
residual and subtracts the stress residual paired with the test on every side. -/
noncomputable def navierStokesLocalPoissonLoad (trace : B.TraceFamily)
    (side : E → Set (FlowSpace 2)) (r : Fin 2 → StokesPressure T)
    (jump : ∀ a, Fin 2 → Lp ℝ 2 (B.σ.restrict (side a))) (i : Fin 2) :
    H[T] →L[ℝ] ℝ :=
  Elliptic.load T (r i) -
    ∑ a : E, (innerSL ℝ (jump a i)).comp (poissonBoundaryTrace trace (side a))

/-- Evaluation of the load is the volume integral minus the side integrals. -/
theorem navierStokesLocalPoissonLoad_apply (trace : B.TraceFamily)
    (side : E → Set (FlowSpace 2)) (r : Fin 2 → StokesPressure T)
    (jump : ∀ a, Fin 2 → Lp ℝ 2 (B.σ.restrict (side a))) (i : Fin 2) (v : H[T]) :
    navierStokesLocalPoissonLoad trace side r jump i v =
      (∫ x in (T : Set (FlowSpace 2)), r i x * fn v x) -
        ∑ a : E, ∫ x, jump a i x * poissonBoundaryTrace trace (side a) v x
          ∂B.σ.restrict (side a) := by
  rw [navierStokesLocalPoissonLoad, sub_apply, Elliptic.load_apply, sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  exact L2.inner_eq_integral_mul _ _

/-- **Equation (8.65)** of [elman2014finite], expressed as the two uncoupled
Poisson corrections on the local enriched space. -/
def IsLocalNavierStokesPoissonCorrection (trace : B.TraceFamily)
    (side : E → Set (FlowSpace 2)) (r : Fin 2 → StokesPressure T)
    (jump : ∀ a, Fin 2 → Lp ℝ 2 (B.σ.restrict (side a))) (ν : ℝ)
    (Q : Submodule ℝ H[T]) (e : Fin 2 → Q) : Prop :=
  ∀ (i : Fin 2) (v : Q), ν * Elliptic.dirichletForm T (e i : H[T]) (v : H[T]) =
    navierStokesLocalPoissonLoad trace side r jump i v

set_option maxHeartbeats 800000 in
-- The scaled coercive form lives on a Sobolev bubble subtype.
/-- On the physical rectangular bubble space the two local corrections
exist uniquely for every positive viscosity and every square-integrable
cell and side residual. -/
theorem existsUnique_localNavierStokesPoissonCorrection (R : PoissonRectangle)
    (A : Finset (Fin 4)) {B : BoundaryData R.cell} (trace : B.TraceFamily)
    (side : E → Set (FlowSpace 2)) (r : Fin 2 → StokesPressure R.cell)
    (jump : ∀ a, Fin 2 → Lp ℝ 2 (B.σ.restrict (side a))) {ν : ℝ} (hν : 0 < ν) :
    ∃! e : Fin 2 → poissonRectangleBubbleSpace R A,
      IsLocalNavierStokesPoissonCorrection trace side r jump ν _ e := by
  let Q := poissonRectangleBubbleSpace R A
  let form := (Elliptic.dirichletForm R.cell).restrict Q
  let scaled : SesqForm ℝ Q := ν • form
  let load (i : Fin 2) : Q →L[ℝ] ℝ :=
    (navierStokesLocalPoissonLoad trace side r jump i).comp Q.subtypeL
  obtain ⟨c, hc, hC⟩ := poissonRectangleBubbleSpace_coercive R A
  have hc' : scaled.IsCoerciveWith (ν * c) := by
    apply (scaled.isCoerciveWith_real_iff _).2
    intro v
    have h := (form.isCoerciveWith_real_iff _).1 hC v
    change (ν * c) * ‖v‖ ^ 2 ≤ ν * form v v
    exact (mul_assoc ν c (‖v‖ ^ 2)).le.trans (mul_le_mul_of_nonneg_left h hν.le)
  have hsolve (i : Fin 2) : ∃! u : Q, ∀ v : Q, scaled u v = load i v :=
    scaled.laxMilgram (load i) (mul_pos hν hc) hc'
  choose e he hu using hsolve
  exact ⟨e, he, fun f hf => funext fun i => hu i (f i) (hf i)⟩

/-- Testing each local equation with its own correction gives the
viscosity-weighted component energy. -/
theorem IsLocalNavierStokesPoissonCorrection.energy (trace : B.TraceFamily)
    (side : E → Set (FlowSpace 2)) (r : Fin 2 → StokesPressure T)
    (jump : ∀ a, Fin 2 → Lp ℝ 2 (B.σ.restrict (side a))) {ν : ℝ}
    {Q : Submodule ℝ H[T]} {e : Fin 2 → Q}
    (h : IsLocalNavierStokesPoissonCorrection trace side r jump ν Q e) (i : Fin 2) :
    ν * gradNorm (e i : H[T]) ^ 2 = navierStokesLocalPoissonLoad trace side r jump i (e i) := by
  simpa only [Elliptic.dirichletForm_self_eq_gradNorm_sq] using h i (e i)

/-- The local indicator (8.66) combines the correction energy and the norm
of the actual cell divergence residual. -/
noncomputable def navierStokesPoissonIndicator (T : Opens (FlowSpace 2))
    (e : Fin 2 → H[T]) (divResidual : StokesPressure T) : ℝ :=
  Real.sqrt ((∑ i, gradNorm (e i) ^ 2) + ‖divResidual‖ ^ 2)

/-- The global estimator from §8.4.2 is the square-sum of its local indicators. -/
noncomputable def navierStokesPoissonEstimator {I : Type*} [Fintype I]
    (cells : I → Opens (FlowSpace 2)) (e : ∀ K, Fin 2 → H[cells K])
    (divResidual : ∀ K, StokesPressure (cells K)) : ℝ :=
  Real.sqrt (∑ K, navierStokesPoissonIndicator (cells K) (e K) (divResidual K) ^ 2)

/-- The square of the global estimator sums the correction energy and
divergence residual energy over all cells. -/
theorem navierStokesPoissonEstimator_sq {I : Type*} [Fintype I]
    (cells : I → Opens (FlowSpace 2)) (e : ∀ K, Fin 2 → H[cells K])
    (divResidual : ∀ K, StokesPressure (cells K)) :
    navierStokesPoissonEstimator cells e divResidual ^ 2 =
      ∑ K, ((∑ i, gradNorm (e K i) ^ 2) + ‖divResidual K‖ ^ 2) := by
  rw [navierStokesPoissonEstimator, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [navierStokesPoissonIndicator, Real.sq_sqrt (by positivity)]

end ElmanSilvesterWathen.Chapter08
