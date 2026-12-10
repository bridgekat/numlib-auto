/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularPatchError
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularBubbleEstimator

/-!
# Elman, Silvester and Wathen, Chapter 1: Reliability of the rectangular residual estimator

The cell indicator weights the volume residual by the squared maximum side length and the arclength
residuals by their side lengths. Galerkin orthogonality permits one conforming interpolant of the
error to be subtracted from the test. Its local volume and side bounds then give (1.108) of
[elman2014finite], using the bounded overlap of vertex patches.
-/

namespace ElmanSilvesterWathen.Chapter01

open scoped BigOperators

/-- Squaring the volume term and four side terms gives the local residual
indicator. Cauchy–Schwarz can be applied first within the cell and then
over the mesh. -/
private theorem rectangleResidual_sum_mul_patch_le {I : Type*} [Fintype I]
    (K v : I → ℝ) (e : I → Fin 4 → ℝ) (hK : ∀ i, 0 ≤ K i) :
    (∑ i, K i * (v i + ∑ a, e i a)) ≤
      Real.sqrt 5 * Real.sqrt (∑ i, K i ^ 2) *
        Real.sqrt (∑ i, (v i ^ 2 + ∑ a, e i a ^ 2)) := by
  let r (i : I) := v i ^ 2 + ∑ a, e i a ^ 2
  have hr (i : I) : 0 ≤ r i := add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hlocal (i : I) : v i + ∑ a, e i a ≤ Real.sqrt 5 * Real.sqrt (r i) := by
    let f : Option (Fin 4) → ℝ := fun a => a.elim (v i) (e i)
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Option (Fin 4) => (1 : ℝ)) f
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_option, Fintype.card_fin, Nat.cast_ofNat,
      (show (4 + 1 : ℕ) = 5 by rfl), Fintype.sum_option, f, Option.elim_none,
      Option.elim_some, r] using h
  calc
    _ ≤ ∑ i, K i * (Real.sqrt 5 * Real.sqrt (r i)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlocal i) (hK i)
    _ = Real.sqrt 5 * ∑ i, K i * Real.sqrt (r i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ Real.sqrt 5 * (Real.sqrt (∑ i, K i ^ 2) *
        Real.sqrt (∑ i, Real.sqrt (r i) ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Real.sqrt_nonneg _)
    _ = _ := by simp only [Real.sq_sqrt (hr _), ← mul_assoc, r]

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "L²[" Ω "]" => Lp ℝ 2 (volume.restrict (Ω : Set V))

variable {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))

local notation "ΓD" => M.essentialSides D
local notation "ΓN" => (frontier (Ω : Set V) \ ΓD)
local notation "σ[" e "]" => poissonRectangleSideMeasure M e

/-- The (L^2) representative of the physical side residual. -/
def poissonRectangleEdgeResidualLp
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) (uh : M.q1Space) (e : I × Fin 4) :
    Lp ℝ 2 σ[e] :=
  (poissonRectangleEdgeResidual_memLp M R D gN uh e).toLp
    (poissonRectangleEdgeResidual M R ΓD gN uh e)

/-- The square of the explicit residual indicator in (1.108). -/
def poissonRectangleExplicitEstimatorSq (f : L²[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (uh : M.q1Space) (i : I) : ℝ :=
  (M.cells i).size ^ 2 * ‖poissonRectangleCellResidual M f i‖ ^ 2 +
    ∑ a : Fin 4, poissonRectangleSideLength (M.cells i) a *
      ‖poissonRectangleEdgeResidualLp M R D gN uh (i, a)‖ ^ 2

/-- The explicit local estimator of Remark 1.28, formed from the volume
residual and the arclength residuals on the four sides. -/
def poissonRectangleExplicitEstimator (f : L²[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (uh : M.q1Space) (i : I) : ℝ :=
  Real.sqrt (poissonRectangleExplicitEstimatorSq M R D f gN uh i)

omit [Fintype I] in
/-- Squaring the explicit local estimator recovers the weighted residual sum. -/
theorem poissonRectangleExplicitEstimator_sq (f : L²[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (uh : M.q1Space) (i : I) :
    (poissonRectangleExplicitEstimator M R D f gN uh i) ^ 2 =
      poissonRectangleExplicitEstimatorSq M R D f gN uh i := by
  apply Real.sq_sqrt
  apply add_nonneg (by positivity)
  exact Finset.sum_nonneg fun a _ =>
    mul_nonneg (poissonRectangleSideLength_pos (M.cells i) a).le (sq_nonneg _)

/-- Patch-weighted pairing estimate for arbitrary square-integrable physical
rectangle volume and side residuals against a common Sobolev test. -/
theorem poissonRectangleVolumeSideAction_abs_le
    (r : ∀ i, L²[(M.cells i).cell]) (s : ∀ e : I × Fin 4, Lp ℝ 2 σ[e])
    (w : H[Ω]) (K : I → ℝ) (hK : ∀ i, 0 ≤ K i) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ i, ‖weakDeriv (poissonRectangleRestrictH1 M i w) 0‖ ≤
      C * (M.cells i).size * K i)
    (hE : ∀ i a, ‖poissonRectangleSideTraceL M R (i, a) w‖ ≤
      C * Real.sqrt (poissonRectangleSideLength (M.cells i) a) * K i) :
    |∑ i, (⟪r i, weakDeriv (poissonRectangleRestrictH1 M i w) 0⟫_ℝ -
        ∑ a, ⟪s (i, a), poissonRectangleSideTraceL M R (i, a) w⟫_ℝ)| ≤
      C * Real.sqrt 5 * Real.sqrt (∑ i, K i ^ 2) *
        Real.sqrt (∑ i, ((M.cells i).size ^ 2 * ‖r i‖ ^ 2 +
          ∑ a, poissonRectangleSideLength (M.cells i) a * ‖s (i, a)‖ ^ 2)) := by
  let V₀ (i : I) := (M.cells i).size * ‖r i‖
  let E₀ (i : I) (a : Fin 4) := Real.sqrt (poissonRectangleSideLength (M.cells i) a) * ‖s (i, a)‖
  have hEpair (i : I) (a : Fin 4) :
      |⟪s (i, a), poissonRectangleSideTraceL M R (i, a) w⟫_ℝ| ≤
        (C * K i) * E₀ i a := by
    calc
      _ ≤ ‖s (i, a)‖ * ‖poissonRectangleSideTraceL M R (i, a) w‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ ‖s (i, a)‖ * (C * Real.sqrt (poissonRectangleSideLength (M.cells i) a) * K i) :=
        mul_le_mul_of_nonneg_left (hE i a) (norm_nonneg _)
      _ = _ := by dsimp [E₀]; ring
  have hVpair (i : I) :
      |⟪r i, weakDeriv (poissonRectangleRestrictH1 M i w) 0⟫_ℝ| ≤
        (C * K i) * V₀ i := by
    calc
      _ ≤ ‖r i‖ * ‖weakDeriv (poissonRectangleRestrictH1 M i w) 0‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ ‖r i‖ * (C * (M.cells i).size * K i) :=
        mul_le_mul_of_nonneg_left (hV i) (norm_nonneg _)
      _ = _ := by dsimp [V₀]; ring
  have hweights (i : I) : V₀ i ^ 2 + ∑ a, E₀ i a ^ 2 =
      (M.cells i).size ^ 2 * ‖r i‖ ^ 2 +
        ∑ a, poissonRectangleSideLength (M.cells i) a * ‖s (i, a)‖ ^ 2 := by
    simp only [V₀, E₀, mul_pow, Real.sq_sqrt (poissonRectangleSideLength_pos _ _).le]
  let q (i : I) := ⟪r i, weakDeriv (poissonRectangleRestrictH1 M i w) 0⟫_ℝ
  let t (i : I) (a : Fin 4) := ⟪s (i, a), poissonRectangleSideTraceL M R (i, a) w⟫_ℝ
  change |∑ i, (q i - ∑ a, t i a)| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, C * (K i * (V₀ i + ∑ a, E₀ i a)) := by
      apply Finset.sum_le_sum
      intro i _
      refine (abs_sub _ _).trans ?_
      have ht : |q i| + |∑ a, t i a| ≤
          (C * K i) * V₀ i + ∑ a, (C * K i) * E₀ i a := by
        refine add_le_add (hVpair i) ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
        exact Finset.sum_le_sum fun a _ => hEpair i a
      refine ht.trans_eq ?_
      rw [← Finset.mul_sum, ← mul_add]
      ring
    _ = C * ∑ i, K i * (V₀ i + ∑ a, E₀ i a) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (Real.sqrt 5 * Real.sqrt (∑ i, K i ^ 2) *
        Real.sqrt (∑ i, (V₀ i ^ 2 + ∑ a, E₀ i a ^ 2))) :=
      mul_le_mul_of_nonneg_left (rectangleResidual_sum_mul_patch_le K V₀ E₀ hK) hC
    _ = _ := by simp_rw [hweights]; ring

/-- Patch-weighted pairing estimate for the physical volume residual and
half-jump side residuals of the fitted Q₁ discretization. -/
theorem poissonRectangleResidualAction_abs_le
    (f : L²[Ω]) (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (uh : M.q1Space) (w : H[Ω]) (K : I → ℝ)
    (hK : ∀ i, 0 ≤ K i) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ i, ‖weakDeriv (poissonRectangleRestrictH1 M i w) 0‖ ≤
      C * (M.cells i).size * K i)
    (hE : ∀ i a, ‖poissonRectangleSideTraceL M R (i, a) w‖ ≤
      C * Real.sqrt (poissonRectangleSideLength (M.cells i) a) * K i) :
    |poissonRectangleResidualAction M R ΓD f gN uh w| ≤
      C * Real.sqrt 5 * Real.sqrt (∑ i, K i ^ 2) *
        Real.sqrt (∑ i, poissonRectangleExplicitEstimatorSq M R D f gN uh i) := by
  let r (i : I) := poissonRectangleCellResidual M f i
  let s (e : I × Fin 4) := poissonRectangleEdgeResidualLp M R D gN uh e
  have he (i : I) (a : Fin 4) :
      (∫ x, poissonRectangleEdgeResidual M R ΓD gN uh (i, a) x *
          poissonRectangleSideTrace M R (i, a) w x ∂σ[(i, a)]) =
        ⟪s (i, a), poissonRectangleSideTraceL M R (i, a) w⟫_ℝ := by
    rw [L2.inner_eq_integral_mul]
    exact integral_congr_ae
      (((poissonRectangleEdgeResidual_memLp M R D gN uh (i, a)).coeFn_toLp).symm.mul
        (poissonRectangleSideTraceL_ae_eq M R (i, a) w).symm)
  unfold poissonRectangleResidualAction
  simp only [he]
  exact poissonRectangleVolumeSideAction_abs_le M R r s w K hK hC hV hE

/-- **Equation (1.108)** of [elman2014finite]. A conforming Galerkin error
satisfies the explicit residual estimate whenever one discrete test
function supplies the local volume and arclength error bounds. -/
theorem poissonRectangle_explicitResidual_reliable_of_interpolant
    (hI : M.triangulation.InteriorEdgesSubset)
    (f : L²[Ω]) (gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓD))
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    {u : H[Ω]} (uh : M.q1Space) (lift : H[Ω])
    (hLift : poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓD lift = gD)
    (hu : isWeakPoissonSolution Ω (poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓD)
      (poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓN) gD gN f u)
    (hh : isPoissonGalerkinSolution (M.q1TestSpace (M.triangulation.traceFamily hI) D)
      lift (poissonLoad (poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓN) f gN) uh)
    (w : H[Ω]) (hw : w ∈ M.q1TestSpace (M.triangulation.traceFamily hI) D)
    {C : ℝ} (hC : 0 ≤ C) :
    let e : H[Ω] := u - (uh : H[Ω])
    let K (i : I) := Real.sqrt (∑ j ∈ poissonRectangleVertexPatch M i,
      gradNorm (poissonRectangleRestrictH1 M j e) ^ 2)
    (∀ i, ‖weakDeriv (poissonRectangleRestrictH1 M i (e - w)) 0‖ ≤
      C * (M.cells i).size * K i) →
    (∀ i a, ‖poissonRectangleSideTraceL M R (i, a) (e - w)‖ ≤
      C * Real.sqrt (poissonRectangleSideLength (M.cells i) a) * K i) →
    gradNorm e ≤ 4 * C * Real.sqrt 5 *
      Real.sqrt (∑ i, poissonRectangleExplicitEstimatorSq M R D f gN uh i) := by
  intro e K hV hE
  let T := M.triangulation.traceFamily hI
  let traceD : H[Ω] →L[ℝ] Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓD) :=
    poissonBoundaryTrace T ΓD
  have hfree : M.q1TestSpace T D ≤ traceD.ker := inf_le_right
  have hLift' : traceD lift = gD := hLift
  have huD : traceD u = gD := hu.1
  have hD : traceD (uh : H[Ω]) = gD := by
    have h := hfree hh.1
    change traceD ((uh : H[Ω]) - lift) = 0 at h
    rw [map_sub, hLift'] at h
    exact sub_eq_zero.mp h
  have heD : e ∈ traceD.ker := by
    change traceD (u - (uh : H[Ω])) = 0
    rw [map_sub, huD, hD]
    exact sub_self gD
  let v : poissonHomogeneousTraceSpace Ω traceD := ⟨e - w, traceD.ker.sub_mem heD (hfree hw)⟩
  have horth : Elliptic.dirichletForm Ω e w = 0 := poissonGalerkinOrthogonality hfree hu hh w hw
  have heq : gradNorm e ^ 2 = poissonRectangleResidualAction M R ΓD f gN uh (e - w) := by
    have h := poissonRectangularResidualLocalization M R hI (M.measurableSet_essentialSides D)
      f gN hu uh v
    change Elliptic.dirichletForm Ω e (e - w) = _ at h
    rw [map_sub, horth, sub_zero, Elliptic.dirichletForm_self_eq_gradNorm_sq] at h
    exact h
  have hK : ∀ i, 0 ≤ K i := fun _ => Real.sqrt_nonneg _
  have hpatch : Real.sqrt (∑ i, K i ^ 2) ≤ 4 * gradNorm e := by
    apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero
      (mul_nonneg (by norm_num) (gradNorm_nonneg e))
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow]
    let G (i : I) := gradNorm (poissonRectangleRestrictH1 M i e) ^ 2
    have hpos (i : I) : 0 ≤ ∑ j ∈ poissonRectangleVertexPatch M i, G j :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum (i : I) : K i ^ 2 = ∑ j ∈ poissonRectangleVertexPatch M i, G j :=
      Real.sq_sqrt (hpos i)
    simp_rw [hsum]
    have h := poissonRectangle_vertexPatch_energy_sum_le M G (fun _ => sq_nonneg _)
    change (∑ i, ∑ j ∈ poissonRectangleVertexPatch M i, G j) ≤
      (4 : ℝ) ^ 2 * gradNorm e ^ 2
    refine h.trans_eq ?_
    have he : gradNorm e ^ 2 = ∑ j, G j :=
      (poissonRectanglePartition_gradNorm_sq_sum M.toPoissonRectanglePartition e).symm
    rw [he]
    norm_num
  have hres := poissonRectangleResidualAction_abs_le M R D f gN uh (e - w) K hK hC hV hE
  rcases eq_or_lt_of_le (gradNorm_nonneg e) with hz | hz
  · rw [← hz]
    positivity
  apply le_of_mul_le_mul_left (a := gradNorm e) _ hz
  calc
    _ = gradNorm e ^ 2 := (pow_two _).symm
    _ ≤ |poissonRectangleResidualAction M R ΓD f gN uh (e - w)| :=
      heq ▸ le_abs_self _
    _ ≤ C * Real.sqrt 5 * Real.sqrt (∑ i, K i ^ 2) *
        Real.sqrt (∑ i, poissonRectangleExplicitEstimatorSq M R D f gN uh i) := hres
    _ ≤ C * Real.sqrt 5 * (4 * gradNorm e) *
        Real.sqrt (∑ i, poissonRectangleExplicitEstimatorSq M R D f gN uh i) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpatch (by positivity))
        (Real.sqrt_nonneg _)
    _ = _ := by ring

end
end ElmanSilvesterWathen.Chapter01
