/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesEstimatorResidualDual
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularSideMidpointLocalRows
import Numlib.Analysis.Sobolev.Compactness

/-! # Affine physical traction of rectangular Q₁–P₀ fields -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "H₂[" T "]" => SobolevEuclidean 2 2 2 T
local notation "μ[" T "]" => volume.restrict (T : Set V)

private def bilinearPartial (b c d : ℝ) (j : Fin 2) (x : V) : ℝ :=
  if j = 0 then b + d * x 1 else c + d * x 0

private theorem bilinearPartial_continuous (b c d : ℝ) (j : Fin 2) :
    Continuous (bilinearPartial b c d j) := by
  fin_cases j
  · change Continuous (fun x : V => b + d * x 1)
    fun_prop
  · change Continuous (fun x : V => c + d * x 0)
    fun_prop

private theorem bilinearPartial_trace {T : Opens V} {B : BoundaryData T} (tr : B.TraceFamily)
    (v : H₂[T]) (a b c d : ℝ) (hv : fn v =ᵐ[μ[T]] Chapter06.rectangularQ1 a b c d)
    (j : Fin 2) :
    tr.traceL 2 ENNReal.ofNat_ne_top
      (partialDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 2 T volume j v)
      =ᵐ[B.σ] bilinearPartial b c d j := by
  have hC : ContDiff ℝ 1 (Chapter06.rectangularQ1 a b c d) := by
    unfold Chapter06.rectangularQ1
    fun_prop
  let v₁ := stokesVelocityOfH2 T (fun _ : Fin 2 => v) 0
  have hv₁ : fn v₁ =ᵐ[μ[T]] Chapter06.rectangularQ1 a b c d := hv
  have hpart : fn (partialDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 2 T volume j v) =
      weakDeriv v (MultiIndexLE.singleLE j) := fn_partialDeriv j v
  have hD := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn T hC.contDiffOn hv₁ j
  have hrep : fn (partialDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 2 T volume j v) =ᵐ[μ[T]]
      bilinearPartial b c d j := by
    rw [hpart]
    change (weakDeriv v₁ (MultiIndexLE.single j) : V → ℝ) =ᵐ[μ[T]] bilinearPartial b c d j
    filter_upwards [hD] with x hx
    rw [hx, ← EuclideanSpace.gradient_apply, Chapter06.gradient_rectangularQ1]
    fin_cases j <;> rfl
  exact tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ hrep
    (bilinearPartial_continuous b c d j).continuousOn

private theorem bilinearPartial_normal (b c d : ℝ) (a : Fin 4) (x : V) :
    bilinearPartial b c d (stokesRectSideNormalCoord a) x =
      (if stokesRectSideNormalCoord a = 0 then b else c) +
        d * x (poissonRectangleSideTangent a) := by
  fin_cases a <;> rfl

private theorem tangent_lineMap (T : PoissonRectangle) (a : Fin 4) (t : ℝ) :
    let P := T.vertex (PoissonRectangle.edgeStart a)
    let Q := T.vertex (PoissonRectangle.edgeEnd a)
    let τ := poissonRectangleSideTangent a
    AffineMap.lineMap P Q t τ = P τ + t * poissonRectangleSideLength T a := by
  dsimp only
  rw [AffineMap.lineMap_apply_module', poissonRectangle_side_chord_eq_tangent]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_comm]

set_option maxHeartbeats 2500000 in
-- Actual Sobolev traces of the cell partials are restricted to physical arclength.
/-- The physical outward stress of a bilinear velocity and constant
pressure restricts to an affine function of the increasing whole-side
coordinate. Its odd coefficient is the signed mixed velocity coefficient
times half the side length. -/
theorem stokesRectangleQ1PZeroTraction_affine (T : PoissonRectangle)
    {B : BoundaryData T.cell} (tr : B.TraceFamily) (a : Fin 4)
    (w : Fin 2 → H₂[T.cell]) (p : H[T.cell]) (A b c d : Fin 2 → ℝ) (p₀ : ℝ)
    (hw : ∀ k, fn (w k) =ᵐ[μ[T.cell]] Chapter06.rectangularQ1 (A k) (b k) (c k) (d k))
    (hp : fn p =ᵐ[μ[T.cell]] fun _ => p₀)
    (hσ : B.σ.restrict (T.edge a) = edgeMeasure (T.vertex (PoissonRectangle.edgeStart a))
      (T.vertex (PoissonRectangle.edgeEnd a)))
    (hν : ∀ j : Fin 2, (fun x => B.ν x j) =ᵐ[edgeMeasure
      (T.vertex (PoissonRectangle.edgeStart a)) (T.vertex (PoissonRectangle.edgeEnd a))]
      fun _ => if j = stokesRectSideNormalCoord a then poissonRectangleSideNormalSign a else 0)
    (k : Fin 2) :
    let P := T.vertex (PoissonRectangle.edgeStart a)
    let Q := T.vertex (PoissonRectangle.edgeEnd a)
    let s := poissonRectangleSideNormalSign a * (poissonRectangleSideLength T a * d k / 2)
    ∃ F : V → ℝ, ∃ m : ℝ, Continuous F ∧
      (stokesOutwardTraction tr 1 w p k : V → ℝ) =ᵐ[edgeMeasure P Q] F ∧
      ∀ t : ℝ, F (AffineMap.lineMap P Q t) = m + s * (2 * t - 1) := by
  let P := T.vertex (PoissonRectangle.edgeStart a)
  let Q := T.vertex (PoissonRectangle.edgeEnd a)
  let ν := stokesRectSideNormalCoord a
  let τ := poissonRectangleSideTangent a
  let σ := poissonRectangleSideNormalSign a
  let ℓ := poissonRectangleSideLength T a
  let K := (if ν = 0 then b k else c k) - (if k = ν then p₀ else 0)
  let F (x : V) := σ * (K + d k * x τ)
  have hμ : edgeMeasure P Q ≤ B.σ := hσ ▸ Measure.restrict_le_self
  refine ⟨F, σ * (K + d k * (P τ + ℓ / 2)), ?_, ?_, ?_⟩
  · dsimp only [F]
    fun_prop
  · have hgrad (j : Fin 2) :
        tr.traceL 2 ENNReal.ofNat_ne_top
          (partialDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 2 T.cell volume j (w k))
          =ᵐ[edgeMeasure P Q] bilinearPartial (b k) (c k) (d k) j :=
      (bilinearPartial_trace tr (w k) (A k) (b k) (c k) (d k) (hw k) j).filter_mono (ae_mono hμ)
    have hP : tr.traceL 2 ENNReal.ofNat_ne_top p =ᵐ[edgeMeasure P Q] fun _ => p₀ :=
      (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top p _ hp continuousOn_const).filter_mono (ae_mono hμ)
    filter_upwards [(stokesOutwardTraction_ae_eq tr 1 w p k).filter_mono (ae_mono hμ),
      ae_all_iff.mpr hgrad, ae_all_iff.mpr hν, hP] with x hx hd hn hp'
    rw [hx, one_mul, hp', hn k]
    have hsum : tr.normalTrace (w k) x =
        σ * bilinearPartial (b k) (c k) (d k) ν x := by
      unfold BoundaryData.TraceFamily.normalTrace
      rw [Finset.sum_eq_single ν]
      · rw [hn ν, ite_eq_left rfl, hd]
      · intro j _ hj
        rw [hn j, ite_eq_right hj, zero_mul]
      · simp
    rw [hsum, bilinearPartial_normal]
    change σ * ((if ν = 0 then b k else c k) + d k * x τ) -
      p₀ * (if k = ν then σ else 0) = F x
    dsimp only [F, K]
    split_ifs <;> ring
  · intro t
    change F (AffineMap.lineMap P Q t) =
      σ * (K + d k * (P τ + ℓ / 2)) + σ * (ℓ * d k / 2) * (2 * t - 1)
    dsimp only [F]
    rw [tangent_lineMap]
    ring

end

end ElmanSilvesterWathen.Chapter03
