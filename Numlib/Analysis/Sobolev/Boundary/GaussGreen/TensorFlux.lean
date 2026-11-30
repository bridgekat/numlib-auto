/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Numlib.Analysis.Calculus.VectorField.EuclideanVectorField
import Numlib.Analysis.Sobolev.Boundary.Trace.Data

/-!
# Gauss–Green for tensor fields

Applying the vector Gauss–Green formula to each row expresses the volume
integral of the tensor divergence as its outward boundary traction.
-/

open EuclideanSpace
open scoped InnerProductSpace

namespace BoundaryData

private theorem continuousOn_contractDerivative {n m : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))}
    {D : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin m → Fin n → ℝ))}
    (hD : ContinuousOn D s) :
    ContinuousOn (fun x => WithLp.toLp 2
      (fun i => ∑ j : Fin n, D x (EuclideanSpace.single j 1) i j)) s := by
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  exact continuousOn_finsetSum _ (fun j _ =>
    (continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn
        (hD.clm_apply (continuousOn_const (c := EuclideanSpace.single j (1 : ℝ))))))

/-- The row divergence of a tensor with continuously differentiable coordinate fields
is continuous on its open domain. -/
theorem _root_.EuclideanSpace.continuousOn_tensorDivergence {n m : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s)
    {T : EuclideanSpace ℝ (Fin n) → Fin m → Fin n → ℝ} (hT : ContDiffOn ℝ 1 T s) :
    ContinuousOn (tensorDivergence T) s :=
  continuousOn_contractDerivative (hT.fderiv_of_isOpen hs (m := 0) (by decide)).continuousOn

open MeasureTheory TopologicalSpace in
open scoped Matrix in
private theorem integrable_tensorTraction {n m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (B : BoundaryData Ω) {T : EuclideanSpace ℝ (Fin n) → Fin m → Fin n → ℝ}
    (hT : ContinuousOn T (closure (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    Integrable (fun x => WithLp.toLp 2 (T x *ᵥ (fun i => B.ν x i))) B.σ := by
  have hσ : B.σ.restrict (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) = B.σ :=
    Measure.restrict_eq_self_of_ae_mem (B.ae_mem_frontier.mono fun _ h => frontier_subset_closure h)
  apply Integrable.of_eval_piLp
  intro i
  change Integrable (fun x => ∑ j : Fin n, T x i j * B.ν x j) B.σ
  refine integrable_finsetSum Finset.univ (fun j _ => ?_)
  have hc : ContinuousOn (fun x => T x i j) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hT)
  have hint : Integrable (fun x => T x i j) B.σ := by
    have H := hc.integrableOn_compact B.isBounded.isCompact_closure (μ := B.σ)
    rwa [IntegrableOn, hσ] at H
  exact hint.mul_bdd ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable
    B.aestronglyMeasurable_ν) (B.ae_norm_ν.mono fun x hx => (PiLp.norm_apply_le (B.ν x) j).trans hx.le)

open MeasureTheory TopologicalSpace in
open scoped Matrix in
/-- Gauss–Green applied to each row of an integrable tensor flux, with the
physical outward normal and continuous trace of the tensor on the boundary. -/
theorem integral_tensorDivergence_eq_boundary {n m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (B : BoundaryData Ω) {T : EuclideanSpace ℝ (Fin n) → Fin m → Fin n → ℝ}
    (hTc : ContinuousOn T (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hT : ContDiffOnClosure ℝ 1 T (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), tensorDivergence T x) =
      ∫ x, WithLp.toLp 2 (T x *ᵥ (fun i => B.ν x i)) ∂B.σ := by
  ext i
  let P : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj i
  let R : (Fin m → Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj i)
  let row := fun x => R (T x)
  obtain ⟨_, _, DT, hDT, hDTeq⟩ := contDiffOnClosure_one_iff.mp hT
  have hdiv : IntegrableOn (tensorDivergence T) (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    refine (B.integrableOn_of_continuousOn (continuousOn_contractDerivative hDT)).congr_fun
      (fun x hx => ?_) Ω.isOpen.measurableSet
    dsimp only
    rw [hDTeq hx]
    rfl
  have hleft := P.integral_comp_comm hdiv
  have hright := P.integral_comp_comm (integrable_tensorTraction B hTc)
  change P (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), tensorDivergence T x) =
    P (∫ x, WithLp.toLp 2 (T x *ᵥ (fun j => B.ν x j)) ∂B.σ)
  rw [← hleft, ← hright]
  have hRvol (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) :
      P (tensorDivergence T x) = EuclideanSpace.div row x := by
    have hd := (hT.1.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
    have he : fderiv ℝ row x = R.comp (fderiv ℝ T x) :=
      (R.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    change tensorDivergence T x i = EuclideanSpace.div row x
    calc
      _ = ∑ j : Fin n, fderiv ℝ T x (EuclideanSpace.single j 1) i j :=
        tensorDivergence_apply (T : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) x i
      _ = _ := by
        rw [EuclideanSpace.div, he]
        rfl
  have hRsurf (x : EuclideanSpace ℝ (Fin n)) :
      P (WithLp.toLp 2 (T x *ᵥ (fun j => B.ν x j))) = ⟪row x, B.ν x⟫_ℝ := by
    rw [real_inner_eq_sum]
    rfl
  rw [setIntegral_congr_fun Ω.isOpen.measurableSet hRvol, integral_congr_ae (.of_forall hRsurf)]
  exact B.integral_div_eq row (R.continuous.comp_continuousOn hTc)
    (hT.continuousLinearMap_comp Ω.isOpen R)


end BoundaryData
