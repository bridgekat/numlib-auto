/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section05

/-!
# Elman, Silvester and Wathen, Chapter 1: Higher-order triangular Poisson approximation

The positive-degree principal lattice gives conforming triangular Lagrange interpolation. The
minimum angle supplies a ball of controlled size inside each triangle, allowing the reference
Bramble–Hilbert estimate to pass to the mesh. The boundary trace fixes the essential nodal values on
selected exterior edges, so Galerkin best approximation yields the gradient estimate of Theorem
1.21. This material accompanies Chapter 1 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation EuclideanSpace MeasureTheory Metric Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "Plane" => FlowSpace 2

variable {D : Opens Plane} {k : ℕ}

/-- The positive-degree principal lattice supplies conforming Pₖ shape data. -/
def conformingTrianglePk (M : Triangulation D) (hk : 0 < k) :
    ConformingTriangleElement M k (Fintype.card (LagrangeElement.LatticeNode k)) where
  node := LagrangeElement.node k
  shape := LagrangeElement.shape k
  node_mem := LagrangeElement.node_mem_closure hk
  nodal := LagrangeElement.isNodalBasis hk
  conforming := LagrangeElement.isConformingElement hk M
  polynomial := LagrangeElement.shape_eq_eval k
  reproduce := LagrangeElement.nodalInterp_eval hk

/-- The positive-degree triangular interpolant samples the distinct physical lattice nodes. -/
def poissonPkInterpolant (M : Triangulation D) (hk : 0 < k) (v : Plane → ℝ) :
    M.polySpace 2 k :=
  (globalSimplicialNodalSpaces (conformingTrianglePk M hk)).symm fun i => v i.val

/-- The assembled Pₖ interpolant takes the prescribed values at the physical lattice nodes. -/
theorem poissonPkInterpolant_apply_node (M : Triangulation D) (hk : 0 < k)
    (v : Plane → ℝ) (i : TriangleGlobalNode M (LagrangeElement.node k)) :
    M.polySpaceRep 2 (poissonPkInterpolant M hk v) i.val = v i.val :=
  congrFun ((globalSimplicialNodalSpaces (conformingTrianglePk M hk)).apply_symm_apply _) i

/-- The continuous representative restricts to the affine-mapped lattice interpolant on a cell. -/
theorem poissonPkInterpolant_eqOn_cell (M : Triangulation D) (hk : 0 < k)
    (v : Plane → ℝ) (T : M.elems) :
    EqOn (M.polySpaceRep 2 (poissonPkInterpolant M hk v))
      (M.localInterp (LagrangeElement.node k) (LagrangeElement.shape k) T v) (M.closedK T) := by
  intro x hx
  rw [poissonPkInterpolant, globalNodalInterp_on_cell (conformingTrianglePk M hk) _ T hx]
  rfl

/-- The weak Pₖ interpolant is in the affine trial space whenever its essential
nodal values agree with those of the imposed lift. -/
theorem poissonPkInterpolant_mem_trial (M : Triangulation D) (hk : 0 < k)
    (Γ : Set Plane) (v g : Plane → ℝ) (h : EqOn v g Γ) :
    let E := conformingTrianglePk M hk
    (poissonPkInterpolant M hk v).val ∈ poissonDiscreteSpaces
      ((triangleFreeNodalSpace E Γ).map (M.polySpace 2 k).subtype)
      (triangleEssentialNodalLift E Γ g).val := by
  let E := conformingTrianglePk M hk
  let lift := triangleEssentialNodalLift E Γ g
  let iv := poissonPkInterpolant M hk v
  change iv.val - lift.val ∈ (triangleFreeNodalSpace E Γ).map _
  refine ⟨iv - lift, ?_, rfl⟩
  apply (triangle_mem_essentialNodalSpace_iff E Γ g iv).2
  intro i hi
  exact (poissonPkInterpolant_apply_node M hk v i).trans (h hi)

/-- The minimum angle supplies a uniformly scaled ball in the interior of each mesh triangle. -/
theorem poissonTriangle_exists_closedBall (M : Triangulation D) (T : M.elems) {θ : ℝ}
    (hθ : 0 < θ) (hangle : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M T)) :
    ∃ c : Plane, closedBall c (diam (M.K T) * Real.sin θ / 32) ⊆ M.K T := by
  let S := poissonTriangleSimplex M T
  let h := poissonTriangleSize S
  let s := Real.sin θ
  let L := M.linearPart T
  have hsize : h = diam (M.K T) := poissonTriangleSize_eq_diam_K M T
  have hd : 0 < h := S.diam_pos
  have hmin : poissonTriangleMinAngle S ≤ Real.pi / 3 := poissonTriangleMinAngle_le_pi_div_three S
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith)
  have hsin : s ≤ Real.sin (poissonTriangleMinAngle S) :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ hangle
  have harea : h ^ 2 * s / 4 ≤ poissonTriangleArea S := by
    calc
      _ = h ^ 2 / 4 * s := by ring
      _ ≤ h ^ 2 / 4 * Real.sin (poissonTriangleMinAngle S) :=
        mul_le_mul_of_nonneg_left hsin (by positivity)
      _ ≤ _ := (proposition_1_14 S).1
  have hhs : 0 < h * s := mul_pos hd hs
  have hsmall : 0 < h ^ 2 * s / 2 := by positivity
  have hab : h ^ 2 * s / 2 ≤ 2 * poissonTriangleArea S := by linarith
  have hinvSq : ‖(L.symm : Plane →L[ℝ] Plane)‖ ^ 2 ≤ (3 / (h * s)) ^ 2 := by
    change ‖((poissonTriangleLinearPart S).symm : Plane →L[ℝ] Plane)‖ ^ 2 ≤ _
    refine (poissonTriangle_affine_norm_bounds S).2.trans ?_
    change 2 * h ^ 2 / (2 * poissonTriangleArea S) ^ 2 ≤ _
    calc
      _ ≤ 2 * h ^ 2 / (h ^ 2 * s / 2) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hsmall.le hab 2)
      _ = (8 : ℝ) / (h * s) ^ 2 := by
        field_simp
        norm_num
      _ ≤ (3 / (h * s)) ^ 2 := by
        rw [div_pow]
        gcongr
        norm_num
  have hinv := (sq_le_sq₀ (norm_nonneg _)
    (show 0 ≤ 3 / (h * s) by positivity)).mp hinvSq
  let ĉ : Plane := WithLp.toLp 2 ![(1 : ℝ) / 4, 1 / 4]
  let b := T.val 0
  refine ⟨L ĉ + b, ?_⟩
  intro x hx
  have hr : ‖x - (L ĉ + b)‖ ≤ h * s / 32 := by
    have hx' := Metric.mem_closedBall.mp hx
    rw [dist_eq_norm, ← hsize] at hx'
    exact hx'
  let y := L.symm (x - b)
  have hy : y ∈ closedBall ĉ (1 / 8) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : y - ĉ = L.symm (x - (L ĉ + b)) := by
      dsimp only [y]
      rw [show x - (L ĉ + b) = x - b - L ĉ by abel]
      simp only [map_sub, L.symm_apply_apply]
    rw [hsub]
    calc
      _ ≤ ‖(L.symm : Plane →L[ℝ] Plane)‖ * ‖x - (L ĉ + b)‖ :=
        (L.symm : Plane →L[ℝ] Plane).le_opNorm _
      _ ≤ (3 / (h * s)) * (h * s / 32) :=
        mul_le_mul hinv hr (norm_nonneg _) (by positivity)
      _ = 3 / 32 := by field_simp
      _ ≤ _ := by norm_num
  change x ∈ (M.Kopens T : Set Plane)
  rw [← M.image_referenceTriangle T]
  have hy' : y ∈ closedBall ĉ ((1 / 4 : ℝ) / 2) := by
    norm_num at hy ⊢
    exact hy
  exact ⟨y, closedBall_subset_referenceTriangle hy', by simp [y, b, L]⟩

private theorem localPkInterpolation_gradient_le_of_order {j : ℕ}
    (hk : 0 < k) (hj : 0 < j) (hjk : j ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} (M : Triangulation D)
      (T : M.elems) (v : Plane → ℝ), MemSobolev v (j + 1) 2 (M.Kopens T) volume →
      ContinuousOn v (closure (M.K T)) →
      ∀ θ : ℝ, 0 < θ → θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M T) →
      sobolevSeminorm (v - M.localInterp (LagrangeElement.node k) (LagrangeElement.shape k) T v)
          1 2 (M.Kopens T) volume ≤
        ENNReal.ofReal (C / Real.sin θ * diam (M.K T) ^ j) *
          sobolevSeminorm v (j + 1) 2 (M.Kopens T) volume := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  obtain ⟨C, hC, hloc⟩ := FiniteElement.sobolevSeminorm_sub_nodalInterp_comp_affine_le
    isSobolevExtensionDomainAll_referenceTriangle isBounded_referenceTriangle
    convex_referenceTriangle.isPreconnected (by norm_num : (0 : ℝ) < 1 / 4)
    closedBall_subset_referenceTriangle (k := j) (m := 1) (by omega) (by norm_num; linarith)
    (LagrangeElement.node k) (LagrangeElement.shape k) (LagrangeElement.node_mem_closure hk)
    (fun i => ((LagrangeElement.contDiff_shape k i).of_le (by simp)).memSobolev_of_isBounded
      isBounded_referenceTriangle 2)
    (fun q hq x _ => LagrangeElement.nodalInterp_eval hk q (hq.trans hjk) x)
  refine ⟨16 * C, by positivity, fun {D} M T v hv hc θ hθ ha => ?_⟩
  let h := diam (M.K T)
  have hh : 0 < h := by
    change 0 < diam (M.K T)
    rw [← poissonTriangleSize_eq_diam_K M T]
    exact (poissonTriangleSimplex M T).diam_pos
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ
    (ha.trans_lt ((poissonTriangleMinAngle_le_pi_div_three _).trans_lt (by linarith [Real.pi_pos])))
  obtain ⟨c, hcT⟩ := poissonTriangle_exists_closedBall M T hθ ha
  have hr : 0 < h * Real.sin θ / 16 := by positivity
  have hball : closedBall c ((h * Real.sin θ / 16) / 2) ⊆ (M.Kopens T : Set Plane) := by
    change closedBall c ((h * Real.sin θ / 16) / 2) ⊆ M.K T
    rw [show h * Real.sin θ / 16 / 2 = h * Real.sin θ / 32 by ring]
    exact hcT
  have hest := hloc (M.linearPart T) (T.val 0) (M.Kopens T)
    (M.image_referenceTriangle T) hr hball v hv hc
  have hscale : C * h ^ (j + 1) / (h * Real.sin θ / 16) ^ (1 : ℕ) =
      16 * C / Real.sin θ * h ^ j := by
    rw [pow_one, pow_succ]
    field_simp
  change _ ≤ ENNReal.ofReal (C * h ^ (j + 1) / (h * Real.sin θ / 16) ^ (1 : ℕ)) * _ at hest
  rw [hscale] at hest
  exact hest

/-- On a shape-regular triangular mesh, fixed degree-$k$ lattice interpolation
has order-$j$ weak gradient error for $H^{j+1}$ data and $1 \le j \le k$. -/
theorem poissonPkInterpolation_gradNorm_le_of_order {j : ℕ}
    (hk : 0 < k) (hj : 0 < j) (hjk : j ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} (M : Triangulation D)
      (u : SobolevEuclidean 2 (j + 1) 2 D) (v : Plane → ℝ),
      fn u =ᵐ[volume.restrict (D : Set Plane)] v → ContinuousOn v (closure (D : Set Plane)) →
      ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi / 3 →
      (∀ T, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M T)) →
      gradNorm (poissonHigherToH1 u - (poissonPkInterpolant M hk v).val) ≤
        C / Real.sin θ * M.meshSize ^ j * Real.sqrt (poissonTopDerivativeSq u) := by
  obtain ⟨A, hA, hloc⟩ := localPkInterpolation_gradient_le_of_order hk hj hjk
  obtain ⟨B, hB, htop⟩ := poissonTopDerivative_tensorSq_le (j + 1)
  refine ⟨A * Real.sqrt B, by positivity, fun {D} M u v hv hcv θ hθ hθ' ha => ?_⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  let iv := poissonPkInterpolant M hk v
  let err := poissonHigherToH1 u - iv.val
  let Q := A / Real.sin θ * M.meshSize ^ j
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity [M.meshSize_nonneg]
  have hu : MemSobolev v (j + 1) 2 D volume := (memSobolev_fn u).congr_ae hv
  have herr (T : M.elems) : fn err =ᵐ[volume.restrict (M.K T)]
      v - M.localInterp (LagrangeElement.node k) (LagrangeElement.shape k) T v := by
    have hrep : fn err =ᵐ[volume.restrict (D : Set Plane)] v - M.polySpaceRep 2 iv :=
      (SobolevMultiIndex.fn_sub _ _).trans (hv.sub (M.fn_ae_eq_polySpaceRep 2 iv))
    have hrestrict : fn err =ᵐ[volume.restrict (M.K T)] v - M.polySpaceRep 2 iv :=
      ae_restrict_of_ae_restrict_of_subset (M.K_subset T) hrep
    refine hrestrict.trans ?_
    filter_upwards [ae_restrict_mem (M.isOpen_K T).measurableSet] with x hx
    exact congrArg (v x - ·) (poissonPkInterpolant_eqOn_cell M hk v T (M.K_subset_closedK T hx))
  have hs : poissonTriangleDerivativeSq D 1 (fn err) ≤
      Q ^ 2 * poissonTriangleDerivativeSq D (j + 1) v := by
    rw [triangleDerivativeSq_eq_sum M (memSobolev_fn err), triangleDerivativeSq_eq_sum M hu,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ => ?_
    have hvT := hu.mono_set (M.Kopens_le T)
    have h := hloc M T v hvT (hcv.mono (closure_mono (M.K_subset T))) θ hθ (ha T)
    have hle : A / Real.sin θ * diam (M.K T) ^ j ≤ Q :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ diam_nonneg (M.diam_le_meshSize T) j)
        (by positivity)
    have he : _ ≤ ENNReal.ofReal Q * sobolevSeminorm v (j + 1) 2 (M.Kopens T) volume :=
      h.trans (by gcongr)
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvT.sobolevSeminorm_ne_top) he
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hQ] at hr
    rw [triangleDerivativeSq_ae_eq (D := M.Kopens T) (herr T), poissonTriangleDerivativeSq,
      poissonTriangleDerivativeSq, ← mul_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2
  rw [poissonTriangleDerivativeSq_one] at hs
  have htop' := htop u
  rw [triangleDerivativeSq_ae_eq hv] at htop'
  have hout := hs.trans (mul_le_mul_of_nonneg_left htop' (sq_nonneg Q))
  apply (sq_le_sq₀ (gradNorm_nonneg _) (by positivity [M.meshSize_nonneg])).mp
  rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hB,
    Real.sq_sqrt (poissonTopDerivativeSq_nonneg u)]
  convert hout using 1
  dsimp only [Q]
  ring

/-- The conforming triangular Pₖ interpolant has the order-$k$ weak gradient bound
under a common positive minimum angle. -/
theorem poissonPkInterpolation_gradNorm_le (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} (M : Triangulation D)
      (u : SobolevEuclidean 2 (k + 1) 2 D) (v : Plane → ℝ),
      fn u =ᵐ[volume.restrict (D : Set Plane)] v → ContinuousOn v (closure (D : Set Plane)) →
      ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi / 3 →
      (∀ T, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M T)) →
      gradNorm (poissonHigherToH1 u - (poissonPkInterpolant M hk v).val) ≤
        C / Real.sin θ * M.meshSize ^ k * Real.sqrt (poissonTopDerivativeSq u) :=
  poissonPkInterpolation_gradNorm_le_of_order hk hk le_rfl

/-- Every fixed positive-degree triangular lattice interpolant has first-order
gradient error for weak $H^2$ data with a continuous closure representative. -/
theorem poissonPkInterpolation_gradNorm_le_of_H2 (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} (M : Triangulation D)
      (u : SobolevEuclidean 2 2 2 D) (v : Plane → ℝ),
      fn u =ᵐ[volume.restrict (D : Set Plane)] v → ContinuousOn v (closure (D : Set Plane)) →
      ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi / 3 →
      (∀ T, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M T)) →
      gradNorm (poissonH2ToH1 u - (poissonPkInterpolant M hk v).val) ≤
        C / Real.sin θ * M.meshSize * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C, hC, hrate⟩ := poissonPkInterpolation_gradNorm_le_of_order hk (j := 1)
    (by decide) hk
  refine ⟨C, hC, fun M u v hu hc θ hθ hθ' ha => ?_⟩
  simpa only [pow_one, poissonH2ToH1, poissonHigherToH1, poissonHessianSq,
    poissonTopDerivativeSq] using hrate M u v hu hc θ hθ hθ' ha

/-- **Theorem 1.21** of [elman2014finite], equation (1.81) on triangular meshes.
For each fixed positive degree, conforming lattice interpolation gives the
order-$k$ Galerkin gradient error under the book's minimum-angle condition.
The Dirichlet part consists of selected full boundary edges with continuous
data, and the discrete lift imposes their physical nodal values.

The fitted rectangular branch is `poissonQmConformingAssembly`. -/
theorem theorem_1_21 (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens Plane} (M : Triangulation D)
      (hI : M.InteriorEdgesSubset) (edges : Finset (M.elems × Fin 3)),
      (∀ e ∈ edges, M.IsBoundaryEdge e.1 e.2) →
      IsSobolevExtensionDomainAll 2 D →
      ∀ (u : SobolevEuclidean 2 (k + 1) 2 D) (g : Plane → ℝ),
      ContinuousOn g (triangleEssentialEdgeUnion M edges) →
      ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi / 3 →
      (∀ T, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M T)) →
      ∀ {σN : Measure Plane} (traceN : SobolevEuclidean 2 1 2 D →L[ℝ] Lp ℝ 2 σN)
        {gD : Lp ℝ 2 (M.boundaryMeasure.restrict (triangleEssentialEdgeUnion M edges))}
        {gN : Lp ℝ 2 σN} {f : Lp ℝ 2 (volume.restrict (D : Set Plane))}
        {uh : SobolevEuclidean 2 1 2 D},
      let Γ := triangleEssentialEdgeUnion M edges
      let E := conformingTrianglePk M (hk)
      (gD : Plane → ℝ) =ᵐ[M.boundaryMeasure.restrict Γ] g →
      isWeakPoissonSolution D (poissonBoundaryTrace (M.traceFamily hI) Γ)
        traceN gD gN f (poissonHigherToH1 u) →
      isPoissonGalerkinSolution ((triangleFreeNodalSpace E Γ).map (M.polySpace 2 k).subtype)
        (triangleEssentialNodalLift E Γ g).val (poissonLoad traceN f gN) uh →
      gradNorm (poissonHigherToH1 u - uh) ≤
        C / Real.sin θ * M.meshSize ^ k * Real.sqrt (poissonTopDerivativeSq u) := by
  obtain ⟨C, hC, hrate⟩ := poissonPkInterpolation_gradNorm_le hk
  refine ⟨C, hC, fun {D} M hI edges hboundary hD u g hcg θ hθ hθ' hangle
    {σN} traceN {gD gN f uh} hdata hweak hdisc => ?_⟩
  let Γ := triangleEssentialEdgeUnion M edges
  let E := conformingTrianglePk M hk
  let tr := M.traceFamily hI
  obtain ⟨v, hv, hcv⟩ := exists_poissonHigher_continuous_representative hk hD M.isBounded u
  have htrace : poissonBoundaryTrace tr Γ (poissonHigherToH1 u) = gD :=
    (mem_poissonEssentialTraceSpaces D).mp hweak.1
  have hagree := triangleEssentialEdgeUnion_eqOn_of_trace M hI edges hboundary
    (poissonHigherToH1 u) hv hcv hcg (htrace.symm ▸ hdata)
  have hfree := triangleFreeNodalSpace_le_traceKer E tr
    (measurableSet_triangleEssentialEdgeUnion M edges)
    (triangleEssentialEdgeUnion_cover M edges) (LagrangeElement.isEdgeUnisolvent hk)
  have hiv := poissonPkInterpolant_mem_trial M hk Γ v g hagree
  exact ((theorem_1_3 hfree hweak hdisc).2 ⟨_, hiv, rfl⟩).trans
    (hrate M u v hv hcv θ hθ hθ' hangle)

end

end ElmanSilvesterWathen.Chapter01
