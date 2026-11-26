/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodThreeCell

/-!
# Cellwise pressure fluctuations from overlapping triangular triples

On a shape-regular triangulation, select a three-cell chain containing
each cell. With bounded assignment multiplicity, the two shared-edge
moments on each chain control the sum of the cell pressure fluctuations
about piecewise constants. Bounded support overlap allows one assembled
midpoint velocity to control the sum of the squared moments. This gives
a local-to-global fluctuation estimate for §§3.3.3 and 3.4.1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

variable {Ω : Opens V} {T : Triangulation Ω} {E : Type*}

/-- An indexed set of physical shared edges, with two edges chosen for
each cell so that their common left cell and their right cells cover it.
The two edges must be distinct sides in the common left cell. -/
structure StokesTriangleThreeCellCover (T : Triangulation Ω) (E : Type*) where
  side : E → StokesTriangleInteriorEdge T
  firstEdge : T.elems → E
  secondEdge : T.elems → E
  centers : ∀ i, (side (firstEdge i)).left = (side (secondEdge i)).left
  sides : ∀ i, let e := side (firstEdge i)
    let f := side (secondEdge i)
    ({e.leftStart, e.leftEnd} : Finset (Fin 3)) ≠ {f.leftStart, f.leftEnd}
  covers : ∀ i, i = (side (firstEdge i)).left ∨
    i = (side (firstEdge i)).right ∨ i = (side (secondEdge i)).right

/-- The local three-cell moment constant for the minimum angle bound. -/
def stokesTriangleOverlapChainConstant (θ : ℝ) : ℝ :=
  let κ := 4 / Real.sin θ ^ 2
  12 * κ * (1 + 2 * κ ^ 2) + 6 * κ * (κ + 1)

/-- The cellwise fluctuation constant from the lower angle bound $	heta$,
velocity coercivity $alpha$, edge support count $N$, and chain assignment count $K$. -/
def stokesTriangleOverlapFluctuationConstant (θ α : ℝ) (N K : ℕ) : ℝ :=
  Real.sqrt ((2 * stokesTriangleOverlapChainConstant θ ^ 2 * K) *
    ((2 * N) * (512 * (3 / Real.sin θ) ^ 2) / α))

private theorem projection_error_sq_le_scaledDerivatives (w : T.polySpace 2 1) :
    let p := weakDeriv (w : H[Ω]) 0
    let A := stokesTriangleMacroPressure T id
    ‖p - A.starProjection p‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : T.elems, stokesTriangleP1ScaledDerivativeNorm w i ^ 2 := by
  let p := weakDeriv (w : H[Ω]) 0
  let A := stokesTriangleMacroPressure T id
  let c (i : T.elems) := T.polySpaceRep 2 w (i.val 0)
  let g := stokesTriangleMacroExpansion T id c
  let r := p - g
  have hg : g ∈ A := ⟨c, rfl⟩
  have hp : ‖p - A.starProjection p‖ ≤ ‖r‖ := by
    rw [Submodule.starProjection_minimal]
    refine ciInf_le_of_le (c := (⟨g, hg⟩ : A)) ⟨0, ?_⟩ le_rfl
    rintro x ⟨y, hy⟩
    rw [← hy]
    exact norm_nonneg _
  have hcell (i : T.elems) : (∫ x in T.K i, r x * r x) ≤
      (1 / 2 : ℝ) * stokesTriangleP1ScaledDerivativeNorm w i ^ 2 := by
    let D := stokesTriangleP1CellDerivative T w i
    let h := poissonTriangleSize (poissonTriangleSimplex T i)
    have hh : 0 ≤ h := (poissonTriangleSimplex T i).diam_pos.le
    have hr : (r : V → ℝ) =ᵐ[volume.restrict (T.K i)]
        fun x => T.polySpaceRep 2 w x - c i := by
      refine ((Lp.coeFn_sub p g).filter_mono
        (ae_mono (Measure.restrict_mono (T.K_subset i) le_rfl))).trans ?_
      exact ((T.fn_ae_eq_polySpaceRep 2 w).filter_mono
        (ae_mono (Measure.restrict_mono (T.K_subset i) le_rfl))).sub
        (stokesTriangleMacroExpansion_ae T id c i)
    have hsq : ∀ᵐ x ∂volume.restrict (T.K i), r x * r x ≤ (h * ‖D‖) ^ 2 := by
      filter_upwards [hr, ae_restrict_mem (T.isOpen_K i).measurableSet] with x hx hxK
      have hx' := T.K_subset_closedK i hxK
      have he : r x = D (x - i.val 0) := by
        rw [hx, stokesTriangleP1Pressure_cell_affine T w i hx']
        change c i + _ - c i = _
        ring
      have hdist : ‖x - i.val 0‖ ≤ h := by
        rw [← dist_eq_norm]
        calc
          _ ≤ Metric.diam (T.closedK i) := Metric.dist_le_diam_of_mem
            (T.isCompact_closedK i).isBounded hx' (T.vertex_mem_closedK i 0)
          _ = h := by
            rw [← T.closure_K, Metric.diam_closure]
            exact (poissonTriangleSize_eq_diam_K T i).symm
      rw [he, ← pow_two, ← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hh (norm_nonneg D))).2
        ((D.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hdist (norm_nonneg _)).trans_eq
          (mul_comm _ _)))
    let : IsFiniteMeasure (volume.restrict (T.K i)) := by
      constructor
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (T.K_subset_closedK i)).trans_lt (T.isCompact_closedK i).measure_lt_top
    have hint : Integrable (fun x => r x * r x) (volume.restrict (T.K i)) :=
      ((Lp.memLp r).integrable_mul (Lp.memLp r)).mono_measure
        (Measure.restrict_mono (T.K_subset i) le_rfl)
    calc
      _ ≤ ∫ _ : V, (h * ‖D‖) ^ 2 ∂volume.restrict (T.K i) :=
        integral_mono_ae hint (integrable_const _) hsq
      _ = _ := by
        rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
          stokesTriangleP1ScaledDerivativeNorm]
        simp only [mul_pow]
        rw [Real.sq_sqrt (stokesTriangleTwiceArea_pos T i).le, stokesTriangleTwiceArea_eq_measure]
        change volume.real (T.K i) * (h ^ 2 * ‖D‖ ^ 2) =
          1 / 2 * (2 * volume.real (T.K i) * h ^ 2 * ‖D‖ ^ 2)
        ring
  change ‖p - A.starProjection p‖ ^ 2 ≤ _
  refine ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hp).trans ?_
  change ‖r‖ ^ 2 ≤ _
  rw [L2.norm_sq_eq_integral_sq]
  have he : (∫ x in (Ω : Set V), r x ^ 2) = ∑ i, ∫ x in T.K i, r x * r x := by
    rw [show (fun x : V => r x ^ 2) = fun x => r x * r x by funext x; rw [pow_two]]
    exact (StokesElementPartition.ofTriangulation T).integral_mul_eq_sum r r
  rw [he]
  exact (Finset.sum_le_sum fun i _ => hcell i).trans_eq (Finset.mul_sum _ _ _).symm

namespace StokesTriangleThreeCellCover

variable [Fintype E] (G : StokesTriangleThreeCellCover T E)

/-- The selected edge labels whose midpoint supports meet a given cell. -/
def incidentEdges (i : T.elems) : Finset E := by
  classical
  exact Finset.univ.filter fun e => i = (G.side e).left ∨ i = (G.side e).right

/-- A label meets the cell exactly when that cell is on either side of the edge. -/
theorem mem_incidentEdges (i : T.elems) (e : E) :
    e ∈ G.incidentEdges i ↔ i = (G.side e).left ∨ i = (G.side e).right := by
  classical
  simp [incidentEdges]

variable [DecidableEq E]

private theorem sum_assigned_le (row : T.elems → E) (K : ℕ)
    (hK : ∀ e, (Finset.univ.filter fun i => row i = e).card ≤ K)
    (F : E → ℝ) (hF : ∀ e, 0 ≤ F e) :
    ∑ i, F (row i) ≤ (K : ℝ) * ∑ e, F e := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ row (fun i => F (row i)), Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have he (i) (hi : i ∈ Finset.univ.filter fun i => row i = e) : row i = e :=
    (Finset.mem_filter.mp hi).2
  rw [Finset.sum_congr rfl (fun i hi => congrArg F (he i hi)), Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK e) (hF e)

private theorem sum_scaledDerivatives_le_moments (w : T.polySpace 2 1)
    {θ : ℝ} (hθ : 0 < θ) (hangle : ∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i))
    (K : ℕ)
    (hfirst : ∀ e, (Finset.univ.filter fun i => G.firstEdge i = e).card ≤ K)
    (hsecond : ∀ e, (Finset.univ.filter fun i => G.secondEdge i = e).card ≤ K) :
    ∑ i : T.elems, stokesTriangleP1ScaledDerivativeNorm w i ^ 2 ≤
      (4 * stokesTriangleOverlapChainConstant θ ^ 2 * K) *
        ∑ e, (‖(G.side e).tangent‖ * ‖(G.side e).midpointPressureMoment w‖) ^ 2 := by
  classical
  let F (e : E) := ‖(G.side e).tangent‖ * ‖(G.side e).midpointPressureMoment w‖
  let C := stokesTriangleOverlapChainConstant θ
  let S (i : T.elems) := stokesTriangleP1ScaledDerivativeNorm w i
  have hS (i : T.elems) : 0 ≤ S i := by
    unfold S stokesTriangleP1ScaledDerivativeNorm
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (poissonTriangleSimplex T i).diam_pos.le) (norm_nonneg _)
  have hcell (i : T.elems) :
      S i ^ 2 ≤ (2 * C ^ 2) * (F (G.firstEdge i) ^ 2 + F (G.secondEdge i) ^ 2) := by
    let e := G.side (G.firstEdge i)
    let f := G.side (G.secondEdge i)
    have hchain : S e.left + S e.right + S f.right ≤ C * (F (G.firstEdge i) + F (G.secondEdge i)) :=
      stokesTriangleP1ScaledDerivativeNorm_le_chain e f w (G.centers i) (G.sides i) hθ
        (hangle _) (hangle _) (hangle _)
    have hi : S i ≤ S e.left + S e.right + S f.right := by
      rcases G.covers i with h | h | h
      · change i = e.left at h
        rw [h]
        linarith only [hS e.right, hS f.right]
      · change i = e.right at h
        rw [h]
        linarith only [hS e.left, hS f.right]
      · change i = f.right at h
        rw [h]
        linarith only [hS e.left, hS e.right]
    calc
      _ ≤ (C * (F (G.firstEdge i) + F (G.secondEdge i))) ^ 2 :=
        pow_le_pow_left₀ (hS i) (hi.trans hchain) 2
      _ = C ^ 2 * (F (G.firstEdge i) + F (G.secondEdge i)) ^ 2 := by ring
      _ ≤ _ := by
        have he : (F (G.firstEdge i) + F (G.secondEdge i)) ^ 2 ≤
            2 * (F (G.firstEdge i) ^ 2 + F (G.secondEdge i) ^ 2) := by
          nlinarith only [sq_nonneg (F (G.firstEdge i) - F (G.secondEdge i))]
        exact (mul_le_mul_of_nonneg_left he (sq_nonneg C)).trans_eq (by ring)
  change (∑ i, S i ^ 2) ≤ (4 * C ^ 2 * K) * ∑ e, F e ^ 2
  calc
    _ ≤ ∑ i, (2 * C ^ 2) * (F (G.firstEdge i) ^ 2 + F (G.secondEdge i) ^ 2) :=
      Finset.sum_le_sum fun i _ => hcell i
    _ = (2 * C ^ 2) *
        ((∑ i, F (G.firstEdge i) ^ 2) + ∑ i, F (G.secondEdge i) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (2 * C ^ 2) * ((K : ℝ) * (∑ e, F e ^ 2) + K * ∑ e, F e ^ 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (sum_assigned_le G.firstEdge K hfirst _ fun e => sq_nonneg (F e))
          (sum_assigned_le G.secondEdge K hsecond _ fun e => sq_nonneg (F e))) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
-- The finite edge-direction index is used both for the support and the pressure pairing.
/-- The physical triangular Taylor–Hood divergence dual norm controls
the part of the pressure orthogonal to the cellwise constants. The
constant uses only the lower angle bound, velocity coercivity, the
number of edge supports meeting a cell, and the maximum assignment
multiplicity of either edge of the covering triples. -/
theorem fluctuation_le_dual (hfront : T.FrontierSubsetEdges)
    (w : T.polySpace 2 1) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (hangle : ∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i))
    (N K : ℕ) (hN : ∀ i, (G.incidentEdges i).card ≤ N)
    (hfirst : ∀ e, (Finset.univ.filter fun i => G.firstEdge i = e).card ≤ K)
    (hsecond : ∀ e, (Finset.univ.filter fun i => G.secondEdge i = e).card ≤ K)
    (hcoer : ∀ v : stokesTriangleP2Velocity T hfront,
      α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v.val v.val) :
    let p := weakDeriv (w : H[Ω]) 0
    let X := stokesTriangleP2Velocity T hfront
    let A := stokesTriangleMacroPressure T id
    ‖p - A.starProjection p‖ ≤ stokesTriangleOverlapFluctuationConstant θ α N K *
      ‖(stokesPressureForm Ω p).comp X.subtypeL‖ := by
  classical
  let p := weakDeriv (w : H[Ω]) 0
  let X := stokesTriangleP2Velocity T hfront
  let A := stokesTriangleMacroPressure T id
  let dir (e : E) (a : Fin 2) : V := ‖(G.side e).tangent‖ • EuclideanSpace.single a 1
  let u (ea : E × Fin 2) : X := (G.side ea.1).normalizedMidpointVelocity hfront (dir ea.1 ea.2)
  let supports (i : T.elems) := (G.incidentEdges i).product (Finset.univ : Finset (Fin 2))
  let B := 512 * (3 / Real.sin θ) ^ 2
  have hs (i : T.elems) : (supports i).card ≤ 2 * N := by
    calc
      _ = (G.incidentEdges i).card * (Finset.univ : Finset (Fin 2)).card :=
        Finset.card_product _ _
      _ ≤ _ := by
        rw [Finset.card_univ, Fintype.card_fin, mul_comm 2 N]
        exact Nat.mul_le_mul_right 2 (hN i)
  have hlocal (i : T.elems) (ea : E × Fin 2) (he : ea ∉ supports i) (a : Fin 2) :
      fn ((u ea).val a) =ᵐ[volume.restrict (T.K i)] 0 := by
    have hn : ¬ (i = (G.side ea.1).left ∨ i = (G.side ea.1).right) := by
      intro h
      exact he (Finset.mem_product.mpr ⟨(G.mem_incidentEdges i ea.1).mpr h, Finset.mem_univ _⟩)
    exact (G.side ea.1).normalizedMidpointVelocity_ae_zero hfront (dir ea.1 ea.2) i
      (fun h => hn (.inl h)) (fun h => hn (.inr h)) a
  have hB (ea : E × Fin 2) : stokesVelocityForm Ω (u ea).val (u ea).val ≤ B := by
    have hd : ‖dir ea.1 ea.2‖ ≤ ‖(G.side ea.1).tangent‖ := by
      simp [dir, norm_smul, EuclideanSpace.single, PiLp.norm_single]
    exact (G.side ea.1).normalizedMidpointVelocity_energy_le_of_minAngle hfront
      (dir ea.1 ea.2) hd hθ (hangle _) (hangle _)
  have hm := stokesRectangle_pressureMoments_sq_le X u hα (show 0 ≤ (2 * N : ℕ) * B by
    dsimp only [B]
    positivity) hcoer
      (stokesTriangle_patchEnergy_sum_le T supports (2 * N) hs (fun ea => (u ea).val)
        hlocal B hB) p
  have hsum : (∑ e, (‖(G.side e).tangent‖ * ‖(G.side e).midpointPressureMoment w‖) ^ 2) =
      ∑ ea : E × Fin 2, stokesPressureForm Ω p (u ea).val ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [(G.side e).midpointPressureMoment_length_mul_norm_sq w]
    exact Finset.sum_congr rfl fun a _ => by
      rw [show stokesPressureForm Ω p (u (e, a)).val =
        (G.side e).midpointPressureMoment w (dir e a) from
          (G.side e).normalizedMidpointVelocity_row hfront w (dir e a)]
  let C := stokesTriangleOverlapChainConstant θ
  have hfl : ‖p - A.starProjection p‖ ^ 2 ≤
      (2 * C ^ 2 * K) * ∑ ea : E × Fin 2, stokesPressureForm Ω p (u ea).val ^ 2 := by
    refine (projection_error_sq_le_scaledDerivatives w).trans ?_
    have h := G.sum_scaledDerivatives_le_moments w hθ hangle K hfirst hsecond
    rw [hsum] at h
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by
      dsimp only [C]
      ring)
  change ‖p - A.starProjection p‖ ≤ stokesTriangleOverlapFluctuationConstant θ α N K * _
  have hnon : 0 ≤ stokesTriangleOverlapFluctuationConstant θ α N K := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hnon (norm_nonneg _))).mp
  rw [mul_pow, stokesTriangleOverlapFluctuationConstant, Real.sq_sqrt (by positivity)]
  have he := hfl.trans (mul_le_mul_of_nonneg_left hm (show 0 ≤ (2 * C ^ 2 * K) by positivity))
  push_cast at he
  simpa only [C, B, mul_assoc] using he

end StokesTriangleThreeCellCover

end

end ElmanSilvesterWathen.Chapter03
