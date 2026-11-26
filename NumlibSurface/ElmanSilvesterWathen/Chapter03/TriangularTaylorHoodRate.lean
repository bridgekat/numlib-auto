/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Variational.StabilizedGalerkin
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangularH2Continuity
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodConnected
import NumlibSurface.ElmanSilvesterWathen.Chapter08.GalerkinForms

/-!
# Enclosed triangular Taylor–Hood convergence

The physical homogeneous $P_2$ velocity and mean-zero $P_1$ pressure have a
unique mixed Galerkin solution. On a bounded connected planar Lipschitz
domain, a common positive minimum angle gives a mesh-uniform
quasi-optimality constant. The triangular analogue of Theorem 3.6 of
[elman2014finite] bounds the full $H^1$ velocity error and $L^2$ pressure
error by the square of the longest mesh edge.

## Proof outline

The overlapping triples supply the discrete pressure inf–sup bound.
Combine it with velocity coercivity and mixed Galerkin quasi-optimality.
The Chapter 1 quadratic velocity and linear pressure interpolants give the
second-order bound. The Sobolev traces identify the nodal representatives
and their homogeneous velocity boundary values.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D
local notation "energyVelocity" => fun u => WithLp.toLp 2 (fun a => poissonHigherToH1 (u a))

variable {D : Opens V} [IsFiniteMeasure μ[D]]

local notation "X" => stokesZeroBoundaryVelocity D
local notation "Q" => stokesMeanZeroPressure D
local notation "U" => StokesVelocity D
local notation "P" => StokesPressure D
local notation "Pair" => StokesDiscretePair D

set_option maxHeartbeats 9500000 in
-- Transport the mixed form through the isometric embedding of the two physical subspaces.
set_option synthInstance.maxHeartbeats 260000 in
/-- The physical enclosed triangular Taylor–Hood solution exists uniquely
and is quasi-optimal in the full velocity $H^1$ and pressure $L^2$ sum norm.
The constant is uniform over all conforming meshes with at least three
cells and a common positive minimum angle. -/
theorem stokesTriangleP2P1_existsUnique_quasiOptimal
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ C > 0, ∀ (T : Triangulation D) (hfront : T.FrontierSubsetEdges),
      3 ≤ Fintype.card T.elems →
      (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) →
      ∀ (u : X) (p : Q) (ℓ : U →L[ℝ] ℝ),
      (∀ (v : X) (q : Q), stokesMixedForms D (u, p) (v, q) = ℓ v) →
      let Y := Pair (stokesTriangleP2Velocity T hfront) (stokesTriangleP1MeanZero T)
      ∃ y : Y,
        (∀ z : Y, stokesMixedForms D (y.fst, y.snd) (z.fst, z.snd) = ℓ z.fst) ∧
        (∀ w : Y, ‖(u : U) - y.fst.val‖ + ‖(p : P) - y.snd.val‖ ≤
          C * (‖(u : U) - w.fst.val‖ + ‖(p : P) - w.snd.val‖)) ∧
        ∀ w : Y, (∀ z : Y, stokesMixedForms D (w.fst, w.snd) (z.fst, z.snd) = ℓ z.fst) → w = y := by
  obtain ⟨β, hβ, hstable⟩ := stokesTriangleP2P1_uniformInfSup_overlappingTriples hD hb hc hθ hθ'
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr.le hball
  let A := stokesDiscreteMixedForm D X Q
  let γ := stokesBStabilityConstant α β ‖stokesVelocityForm D‖
  have hγ : 0 < γ := stokesBStabilityConstant_pos hα hβ (norm_nonneg _)
  let C := 1 + ‖A‖ / γ
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro T hfront hcard hangle u p ℓ hweak
  let Xh := stokesTriangleP2Velocity T hfront
  let Qh := stokesTriangleP1MeanZero T
  let Y := Pair Xh Qh
  let hX := stokesTriangleP2Velocity_le_zeroBoundary T hfront
  let hQ : Qh ≤ Q := inf_le_right
  let i := stokesConformingPair D hX hQ
  let x : Pair X Q := WithLp.toLp 1 (u, p)
  let : FiniteDimensional ℝ Xh := finiteDimensional_stokesTriangleP2Velocity T hfront
  let : FiniteDimensional ℝ Qh := finiteDimensional_stokesTriangleP1MeanZero T
  let : FiniteDimensional ℝ Y := (WithLp.linearEquiv 1 ℝ (Xh × Qh)).symm.finiteDimensional
  have hB : stokesBStability D Xh Qh γ :=
    lemma_3_2 D Xh Qh hα hβ (norm_nonneg _)
      (fun v w => (stokesVelocityForm D).le_opNorm₂ v w)
      (fun v => hcoer v (hX v.property)) (hstable T hfront hcard hangle)
  have hA : A.bilinearComp i.toContinuousLinearMap i.toContinuousLinearMap =
      stokesDiscreteMixedForm D Xh Qh := by
    ext v w
    rfl
  obtain ⟨y, hy, herr, hyunique⟩ :=
    NonlinearGalerkin.existsUnique_stabilized_linearGalerkin_isometric i A 0
      (LinearMap.range i.toLinearMap) le_rfl (fun _ => zero_apply _) hγ
      (fun z => by rw [sub_zero, hA]; exact hB z) x
  have hrow (z : Y) : A x (i z) = ℓ z.fst :=
    hweak (Submodule.inclusion hX z.fst) (Submodule.inclusion hQ z.snd)
  have hgalerkin (w : Y) (z : Y) :
      stokesMixedForms D (w.fst, w.snd) (z.fst, z.snd) = A (i w) (i z) := by
    rw [← stokesDiscreteMixedForm_apply D Xh Qh, ← hA]
    rfl
  have hdist (w : Y) : dist x (i w) = ‖(u : U) - w.fst.val‖ + ‖(p : P) - w.snd.val‖ := by
    rw [dist_eq_norm, WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd]
    rfl
  refine ⟨y, fun z => ?_, fun w => ?_, fun w hw => ?_⟩
  · rw [hgalerkin]
    simpa only [zero_apply, sub_zero, hrow] using hy z
  · have hmem : (i w) ∈ LinearMap.range i.toLinearMap := ⟨w, rfl⟩
    have hbest := Metric.infDist_le_dist_of_mem (x := x) hmem
    rw [← hdist y, ← hdist w, dist_eq_norm x (i y), norm_sub_rev x (i y)]
    exact herr.trans (mul_le_mul_of_nonneg_left hbest hC.le)
  · apply hyunique w
    intro z
    simpa only [zero_apply, sub_zero, hrow, ← hgalerkin] using hw z

set_option maxHeartbeats 7000000 in
-- The trace, pressure gauge and Galerkin estimate share the same Sobolev representatives.
/-- The triangular counterpart of **Theorem 3.6** of [elman2014finite],
equation (3.118). On a bounded connected planar Lipschitz enclosure, the
physical $P_2/P_1$ solution has second-order error in the full $H^1$
velocity and $L^2$ pressure norm under weak $H^3$ velocity and weak $H^2$
pressure regularity. The frontier is fitted by conformity and regular
openness. The printed theorem is for the rectangular $Q_2/Q_1$ pair and
uses the velocity gradient seminorm. -/
theorem theorem_3_6_enclosed_triangular_lipschitz
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ C > 0, ∀ (T : Triangulation D),
      3 ≤ Fintype.card T.elems →
      (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) →
      ∀ (u : Fin 2 → H[3,D]) (p : H[2,D]),
      energyVelocity u ∈ X → weakDeriv p 0 ∈ Q →
      ∀ ℓ : U →L[ℝ] ℝ,
      (∀ (v : X) (q : Q), stokesMixedForms D (energyVelocity u, weakDeriv p 0) (v, q) = ℓ v) →
      let hfront := T.frontierSubsetEdges_of_regularOpen hD.interior_closure_eq
      let Y := Pair (stokesTriangleP2Velocity T hfront) (stokesTriangleP1MeanZero T)
      ∃! y : Y,
        (∀ z : Y, stokesMixedForms D (y.fst, y.snd) (z.fst, z.snd) = ℓ z.fst) ∧
        ‖energyVelocity u - y.fst.val‖ + ‖weakDeriv p 0 - y.snd.val‖ ≤ C * T.meshSize ^ 2 *
          (Real.sqrt (∑ a, poissonTopDerivativeSq (u a)) + Real.sqrt (poissonHessianSq p)) := by
  obtain ⟨B, hB, hquasi⟩ := stokesTriangleP2P1_existsUnique_quasiOptimal hD hb hc hθ hθ'
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr.le hball
  obtain ⟨Cv, hCv, hv⟩ := exists_stokesTriangleP2Velocity_secondOrder_error_le
  obtain ⟨Cp, _, hp⟩ := exists_stokesTriangleP1MeanZero_secondOrder_error_le
  let Av := Cv / Real.sin θ / Real.sqrt α
  let S := max Av Cp + 1
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hS : 0 < S := by
    dsimp only [S, Av]
    have hnn : 0 ≤ Cv / Real.sin θ / Real.sqrt α := by positivity
    linarith only [hnn, le_max_left (Cv / Real.sin θ / Real.sqrt α) Cp]
  refine ⟨B * S, mul_pos hB hS, ?_⟩
  intro T hcard hangle u p hu₀ hp₀ ℓ hweak
  let hfront := T.frontierSubsetEdges_of_regularOpen hD.interior_closure_eq
  let U₀ : X := ⟨energyVelocity u, hu₀⟩
  let P₀ : Q := ⟨weakDeriv p 0, hp₀⟩
  obtain ⟨y, hy, he, hunique⟩ := hquasi T hfront hcard hangle U₀ P₀ ℓ hweak
  let u₂ (a : Fin 2) : H[2,D] :=
    toLowerOrder ℝ (basisFun (Fin 2) ℝ).toBasis 2 D volume (by decide : 2 ≤ 3) (u a)
  choose f hf hfc using fun a => poissonTriangle_H2_exists_continuous_representative T hD (u₂ a)
  obtain ⟨g, hg, hgc⟩ := poissonTriangle_H2_exists_continuous_representative T hD p
  have hf₀ (a : Fin 2) : EqOn (f a) 0 (frontier (D : Set V)) :=
    poissonTriangle_eqOn_frontier_of_mem_zero T hD.interior_closure_eq
      (energyVelocity u a) (hu₀ a) (hf a) (hfc a)
  obtain ⟨v, hvI⟩ := hv T hfront hα hcoer hθ hθ' hangle u f hu₀ hf hfc hf₀
  obtain ⟨q, hqI⟩ := hp T p g hp₀ hg hgc
  let w : Pair (stokesTriangleP2Velocity T hfront) (stokesTriangleP1MeanZero T) :=
    WithLp.toLp 1 (v, q)
  let H := Real.sqrt (∑ a, poissonTopDerivativeSq (u a))
  let J := Real.sqrt (poissonHessianSq p)
  have hw : ‖energyVelocity u - v.val‖ + ‖weakDeriv p 0 - q.val‖ ≤
      S * T.meshSize ^ 2 * (H + J) := by
    have hAv : Av ≤ S := (le_max_left Av Cp).trans (le_add_of_nonneg_right zero_le_one)
    have hCp : Cp ≤ S := (le_max_right Av Cp).trans (le_add_of_nonneg_right zero_le_one)
    refine (add_le_add hvI hqI).trans ?_
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAv (sq_nonneg _))
        (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCp (sq_nonneg _))
        (Real.sqrt_nonneg _))
  refine ⟨y, ⟨hy, ?_⟩, fun z hz => hunique z hz.1⟩
  exact (he w).trans ((mul_le_mul_of_nonneg_left hw hB.le).trans_eq (by ring))

end
end ElmanSilvesterWathen.Chapter03
