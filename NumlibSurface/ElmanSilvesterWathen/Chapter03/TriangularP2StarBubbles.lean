/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.SimplexVelocityBubbles
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousPressure

/-!
# Physical cubic velocity bubbles for the triangular $P_{2^*}$–$P_{-1}$ pair

The two interior velocity degrees of freedom of [elman2014finite], §3.3.3, Figure 3.18,
use the same centroid-normalized cubic shape, mapped to a physical triangle and
extended by zero. The weak divergence has zero integral on every triangle, while its
pairing with a cell-affine pressure measures the pressure's directional derivative.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation.SimplexLagrange Chapter01 EuclideanSpace MeasureTheory MvPolynomial Set
open SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal Matrix RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

/-- The reference cubic bubble in Figure 3.18. -/
def stokesTriangleReferenceBubble : V → ℝ :=
  fun x => eval (fun j => x j) (stokesSimplexFaceBubble (Finset.univ : Finset (Fin 3)))

/-- The normalized reference cubic is the product of the three barycentric coordinates
multiplied by 27. -/
theorem stokesTriangleReferenceBubble_apply (x : V) :
    stokesTriangleReferenceBubble x = 27 * ((1 - x 0 - x 1) * x 0 * x 1) := by
  have h₀ : eval (fun j : Fin 2 => x j) (bary (0 : Fin 3)) = 1 - x 0 - x 1 := by
    change eval (fun j : Fin 2 => x j) (1 - ∑ j : Fin 2, X j) = _
    simp [Fin.sum_univ_two]
    ring
  have h₁ : eval (fun j : Fin 2 => x j) (bary (1 : Fin 3)) = x 0 := eval_X _
  have h₂ : eval (fun j : Fin 2 => x j) (bary (2 : Fin 3)) = x 1 := eval_X _
  rw [stokesTriangleReferenceBubble, stokesSimplexFaceBubble, map_mul, eval_C, map_prod]
  rw [Fin.prod_univ_three, h₀, h₁, h₂]
  norm_num

private theorem referenceBubble_zero_on_frontier :
    EqOn stokesTriangleReferenceBubble 0 (frontier (referenceTriangle : Set V)) := by
  intro x hx
  rw [referenceTriangle.isOpen.frontier_eq, mem_sdiff] at hx
  obtain ⟨h₀, h₁, hsum⟩ := closure_referenceTriangle_subset hx.1
  rw [mem_referenceTriangle] at hx
  rw [stokesTriangleReferenceBubble_apply, Pi.zero_apply]
  by_cases h0 : x 0 = 0
  · simp [h0]
  by_cases h1 : x 1 = 0
  · simp [h1]
  have he : 1 - x 0 - x 1 = 0 := by
    have hn : ¬ x 0 + x 1 < 1 := fun h => hx.2
      ⟨lt_of_le_of_ne h₀ (Ne.symm h0), lt_of_le_of_ne h₁ (Ne.symm h1), h⟩
    linarith
  simp [he]

variable {Ω : Opens V} (T : Triangulation Ω)

/-- The pullback of the normalized reference bubble by the inverse cell map. -/
def stokesTriangleLocalBubble (i : T.elems) (x : V) : ℝ :=
  stokesTriangleReferenceBubble ((T.linearPart i).symm (x - i.val 0))

/-- The pullback is smooth on the whole physical plane. -/
theorem stokesTriangleLocalBubble_contDiff (i : T.elems) :
    ContDiff ℝ 1 (stokesTriangleLocalBubble T i) :=
  T.contDiff_eval_symm i _

/-- The physical cubic has value one at the mapped reference centroid. -/
theorem stokesTriangleLocalBubble_at_centroid (i : T.elems) :
    stokesTriangleLocalBubble T i (T.linearPart i (!₂[1 / 3, 1 / 3]) + i.val 0) = 1 := by
  rw [stokesTriangleLocalBubble, T.affine_symm, stokesTriangleReferenceBubble_apply]
  norm_num

/-- The mapped bubble is the cubic generator of the reference $P_{2^*}$ space. -/
theorem stokesTriangleLocalBubble_polynomial (i : T.elems) :
    ∃ p ∈ stokesTriangleP2Star, p.totalDegree = 3 ∧
      stokesTriangleLocalBubble T i = fun x =>
        eval (fun j => (T.linearPart i).symm (x - i.val 0) j) p := by
  let p := stokesSimplexFaceBubble (Finset.univ : Finset (Fin 3))
  refine ⟨p, (show ℝ ∙ p ≤ stokesTriangleP2Star from le_sup_right)
    (Submodule.mem_span_singleton_self p), ?_, rfl⟩
  exact (stokesSimplexFaceBubble_degree_eq (by decide) _ Finset.univ_nonempty).trans (by decide)

/-- The mapped cubic vanishes on the full frontier of its physical cell. -/
theorem stokesTriangleLocalBubble_zero_on_frontier (i : T.elems) :
    EqOn (stokesTriangleLocalBubble T i) 0 (frontier (T.K i)) := by
  intro x hx
  rw [(T.isOpen_K i).frontier_eq, mem_sdiff, T.closure_K, ← T.image_closedReferenceTriangle] at hx
  obtain ⟨⟨y, hy, rfl⟩, hn⟩ := hx
  rw [stokesTriangleLocalBubble, T.affine_symm]
  apply referenceBubble_zero_on_frontier
  rw [referenceTriangle.isOpen.frontier_eq]
  refine ⟨?_, fun h => hn ?_⟩
  · rw [closure_referenceTriangle]
    exact hy
  · change _ ∈ (T.Kopens i : Set V)
    rw [← T.image_referenceTriangle i]
    exact Set.mem_image_of_mem _ h

/-- The interior shape of a single triangle, extended by zero to the plane. -/
def stokesTriangleBubble (i : T.elems) : V → ℝ :=
  (T.K i).indicator (stokesTriangleLocalBubble T i)

/-- The zero extension agrees with the mapped cubic on the closed cell. -/
theorem stokesTriangleBubble_eqOn_closedK (i : T.elems) :
    EqOn (stokesTriangleBubble T i) (stokesTriangleLocalBubble T i) (closure (T.K i)) := by
  intro x hx
  by_cases hi : x ∈ T.K i
  · exact indicator_of_mem hi _
  · rw [stokesTriangleBubble, indicator_of_notMem hi]
    exact (stokesTriangleLocalBubble_zero_on_frontier T i
      (by rw [(T.isOpen_K i).frontier_eq]; exact ⟨hx, hi⟩)).symm

/-- The zero-extended shape has value one at its physical cell centroid. -/
theorem stokesTriangleBubble_at_centroid (i : T.elems) :
    stokesTriangleBubble T i (T.linearPart i (!₂[1 / 3, 1 / 3]) + i.val 0) = 1 := by
  have hc : T.linearPart i (!₂[1 / 3, 1 / 3]) + i.val 0 ∈ T.K i := by
    change _ ∈ (T.Kopens i : Set V)
    rw [← T.image_referenceTriangle i]
    refine ⟨!₂[1 / 3, 1 / 3], ?_, rfl⟩
    rw [mem_referenceTriangle]
    norm_num
  exact (stokesTriangleBubble_eqOn_closedK T i (subset_closure hc)).trans
    (stokesTriangleLocalBubble_at_centroid T i)

/-- The zero extension vanishes on every other closed cell, including shared edges. -/
theorem stokesTriangleBubble_eqOn_zero (i j : T.elems) (hij : i ≠ j) :
    EqOn (stokesTriangleBubble T i) 0 (closure (T.K j)) := by
  intro x hx
  apply indicator_of_notMem
  have hsub : T.K j ⊆ (T.K i)ᶜ := fun _ hj hi =>
    Set.disjoint_left.mp (T.pairwise_disjoint_K hij) hi hj
  exact closure_minimal hsub (T.isOpen_K i).isClosed_compl hx

/-- The zero extension vanishes on the entire domain frontier. -/
theorem stokesTriangleBubble_zero_on_frontier (i : T.elems) :
    EqOn (stokesTriangleBubble T i) 0 (frontier (Ω : Set V)) := by
  intro x hx
  apply indicator_of_notMem
  rw [Ω.isOpen.frontier_eq] at hx
  exact fun hi => hx.2 (T.K_subset i hi)

private def bubblePiece (i j : T.elems) : V → ℝ := by
  classical
  exact if j = i then stokesTriangleLocalBubble T i else 0

private theorem bubble_eqOn_piece (i j : T.elems) :
    EqOn (stokesTriangleBubble T i) (bubblePiece T i j) (closure (T.K j)) := by
  classical
  by_cases h : j = i
  · subst j
    simpa [bubblePiece] using stokesTriangleBubble_eqOn_closedK T i
  · simpa only [bubblePiece, ite_eq_right h] using stokesTriangleBubble_eqOn_zero T i j (Ne.symm h)

private theorem bubblePiece_compatible (i : T.elems) :
    (stokesTriangleAffinePartition T).Compatible (bubblePiece T i) := by
  intro j k x hx
  exact (bubble_eqOn_piece T i j hx.1).symm.trans (bubble_eqOn_piece T i k hx.2)

private theorem bubblePiece_contDiff (i j : T.elems) :
    ContDiff ℝ 1 (bubblePiece T i j) := by
  classical
  by_cases h : j = i
  · simpa only [bubblePiece, ite_eq_left h] using stokesTriangleLocalBubble_contDiff T i
  · rw [bubblePiece, ite_eq_right h]
    exact contDiff_const

private theorem bubble_eq_glue (i : T.elems) :
    stokesTriangleBubble T i = (stokesTriangleAffinePartition T).glue (bubblePiece T i) := by
  classical
  funext x
  unfold AffineCellPartition.glue
  split
  · rename_i hx
    exact bubble_eqOn_piece T i hx.choose hx.choose_spec
  · rename_i hx
    exact indicator_of_notMem (fun hi => hx ⟨i, subset_closure hi⟩) _

/-- The physical bubble is continuous through all triangle interfaces. -/
theorem stokesTriangleBubble_continuousOn (i : T.elems) :
    ContinuousOn (stokesTriangleBubble T i) (closure (Ω : Set V)) := by
  rw [bubble_eq_glue]
  exact (stokesTriangleAffinePartition T).continuousOn_glue (bubblePiece_compatible T i)
    (fun j => (bubblePiece_contDiff T i j).continuous.continuousOn)

private theorem exists_bubbleSobolev (i : T.elems) :
    ∃ v : SobolevEuclideanZero 2 1 2 Ω,
      fn v.val =ᵐ[volume.restrict (Ω : Set V)] stokesTriangleBubble T i := by
  have hm : MemSobolev (stokesTriangleBubble T i) 1 2 Ω volume := by
    rw [bubble_eq_glue]
    exact (stokesTriangleAffinePartition T).memSobolev_glue (by decide)
      (bubblePiece_compatible T i) (bubblePiece_contDiff T i) 2
  obtain ⟨v, hv⟩ := (hm.memSobolevMultiIndex
    (b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  exact ⟨⟨v, SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier
    ENNReal.ofNat_ne_top v hv (stokesTriangleBubble_continuousOn T i)
    (stokesTriangleBubble_zero_on_frontier T i)⟩, hv⟩

/-- The normalized physical scalar bubble in the homogeneous Sobolev space. -/
def stokesTriangleBubbleSobolev (i : T.elems) : SobolevEuclideanZero 2 1 2 Ω :=
  (exists_bubbleSobolev T i).choose

/-- The Sobolev bubble has the zero-extended physical shape as a representative. -/
theorem stokesTriangleBubbleSobolev_ae_eq (i : T.elems) :
    fn (stokesTriangleBubbleSobolev T i).val =ᵐ[volume.restrict (Ω : Set V)]
      stokesTriangleBubble T i :=
  (exists_bubbleSobolev T i).choose_spec

/-- The two interior velocity degrees of freedom are obtained by choosing the
two components of the amplitude of this homogeneous Sobolev velocity. -/
def stokesTriangleBubbleVelocity (i : T.elems) (a : V) : stokesZeroBoundaryVelocity Ω :=
  ⟨WithLp.toLp 2 (fun k => a k • (stokesTriangleBubbleSobolev T i).val),
    fun k => (SobolevEuclideanZero 2 1 2 Ω).smul_mem (a k)
      (stokesTriangleBubbleSobolev T i).property⟩

/-- Each component is the corresponding amplitude times the physical bubble. -/
theorem stokesTriangleBubbleVelocity_ae_eq (i : T.elems) (a : V) (k : Fin 2) :
    fn ((stokesTriangleBubbleVelocity T i a).val k) =ᵐ[volume.restrict (Ω : Set V)]
      fun x => a k * stokesTriangleBubble T i x :=
  (fn_smul _ _).trans ((stokesTriangleBubbleSobolev_ae_eq T i).const_smul (a k))


/-- The physical bubble velocity has homogeneous trace on the full domain boundary
for any trace family on the domain. -/
theorem stokesTriangleBubbleVelocity_fullTrace {B : BoundaryData Ω} (tr : B.TraceFamily)
    (i : T.elems) (a : V) :
    stokesBoundaryTrace Ω tr univ (stokesTriangleBubbleVelocity T i a).val = 0 :=
  (stokesFullTrace_eq_zero_iff Ω tr _).2 fun k =>
    tr.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top
      ((stokesTriangleBubbleVelocity T i a).property k)

/-- On each cell, each component of the conforming bubble is the pullback of
a polynomial in the reference $P_{2^*}$ space. -/
theorem stokesTriangleBubbleVelocity_cellPolynomial (i j : T.elems) (a : V) (k : Fin 2) :
    ∃ p ∈ stokesTriangleP2Star,
      fn ((stokesTriangleBubbleVelocity T i a).val k) =ᵐ[volume.restrict (T.K j)]
        fun x => eval (fun l => (T.linearPart j).symm (x - j.val 0) l) p := by
  have hle : volume.restrict (T.K j) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (T.K_subset j) le_rfl
  have h := ae_mono hle (stokesTriangleBubbleVelocity_ae_eq T i a k)
  have hmem := ae_restrict_mem (μ := volume) (T.isOpen_K j).measurableSet
  by_cases hij : i = j
  · subst j
    obtain ⟨p, hp, -, he⟩ := stokesTriangleLocalBubble_polynomial T i
    refine ⟨a k • p, stokesTriangleP2Star.smul_mem (a k) hp, ?_⟩
    filter_upwards [h, hmem] with x hx hi
    rw [hx, stokesTriangleBubble_eqOn_closedK T i (subset_closure hi),
      smul_eq_C_mul, map_mul, eval_C]
    exact congrArg (a k * ·) (congrFun he x)
  · refine ⟨0, stokesTriangleP2Star.zero_mem, ?_⟩
    filter_upwards [h, hmem] with x hx hj
    rw [hx, stokesTriangleBubble_eqOn_zero T i j hij (subset_closure hj),
      Pi.zero_apply, mul_zero, map_zero]

private theorem bubbleVelocity_weakDeriv (i j : T.elems) (a : V) (k l : Fin 2) :
    (weakDeriv ((stokesTriangleBubbleVelocity T i a).val k) (MultiIndexLE.single l) : V → ℝ)
      =ᵐ[volume.restrict (T.K j)] fun x => a k *
        fderiv ℝ (bubblePiece T i j) x (EuclideanSpace.single l 1) := by
  let u := (stokesTriangleBubbleVelocity T i a).val k
  let v := restrictL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 volume (T.Kopens_le j) u
  let f := fun x => a k * bubblePiece T i j x
  have hf : ContDiff ℝ 1 f := contDiff_const.mul (bubblePiece_contDiff T i j)
  have hle : volume.restrict (T.K j) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (T.K_subset j) le_rfl
  have hv : fn v =ᵐ[volume.restrict (T.K j)] f := by
    refine (fn_restrictL (T.Kopens_le j) u).trans ?_
    filter_upwards [ae_mono hle (stokesTriangleBubbleVelocity_ae_eq T i a k),
      ae_restrict_mem (T.isOpen_K j).measurableSet] with x hx hj
    exact hx.trans (congrArg (a k * ·) (bubble_eqOn_piece T i j (subset_closure hj)))
  refine (weakDeriv_restrictL (T.Kopens_le j) u (MultiIndexLE.single l)).symm.trans ?_
  refine (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn (T.Kopens j)
    hf.contDiffOn hv l).mono fun x hx => ?_
  rw [hx]
  exact congrArg (fun D : V →L[ℝ] ℝ => D (EuclideanSpace.single l 1))
    (((bubblePiece_contDiff T i j).differentiable one_ne_zero x).hasFDerivAt.const_mul (a k)).fderiv

/-- Each component's weak partial derivative on the supporting triangle is
the corresponding multiple of the mapped cubic's classical partial derivative.
On every other triangle it vanishes. -/
theorem stokesTriangleBubbleVelocity_weakDeriv_ae_eq (i j : T.elems) (a : V) (k l : Fin 2) :
    haveI := Classical.decEq T.elems
    (weakDeriv ((stokesTriangleBubbleVelocity T i a).val k) (MultiIndexLE.single l) : V → ℝ)
      =ᵐ[volume.restrict (T.K j)] fun x =>
        if j = i then a k * fderiv ℝ (stokesTriangleLocalBubble T i) x (EuclideanSpace.single l 1)
        else 0 := by
  classical
  by_cases h : j = i <;> simpa [bubblePiece, h] using bubbleVelocity_weakDeriv T i j a k l

private theorem div_smul_const_eq {f : V → ℝ} {x : V}
    (hf : DifferentiableAt ℝ f x) (a : V) :
    div (fun y => f y • a) x = fderiv ℝ f x a := by
  have ha : (∑ k : Fin 2, a k • EuclideanSpace.single k (1 : ℝ)) = a := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr a
  calc
    _ = ∑ k : Fin 2, a k * fderiv ℝ f x (EuclideanSpace.single k 1) := by
      simp only [div, fderiv_smul_const hf, ContinuousLinearMap.smulRight_apply, PiLp.smul_apply,
        smul_eq_mul, mul_comm]
    _ = _ := by simp only [← smul_eq_mul, ← map_smul, ← map_sum, ha]

/-- On every open cell the weak divergence is the directional derivative of
the scalar cell piece in the velocity's amplitude direction. -/
private theorem bubbleVelocity_divergence_on_piece (i j : T.elems) (a : V) :
    (stokesDivergence Ω (stokesTriangleBubbleVelocity T i a).val : V → ℝ)
      =ᵐ[volume.restrict (T.K j)] fun x => fderiv ℝ (bubblePiece T i j) x a := by
  rw [stokesDivergence_apply]
  let d (k : Fin 2) :=
    weakDeriv ((stokesTriangleBubbleVelocity T i a).val k) (MultiIndexLE.single k)
  have hle : volume.restrict (T.K j) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (T.K_subset j) le_rfl
  change (↑↑(∑ k, d k) : V → ℝ) =ᵐ[_] _
  filter_upwards [ae_mono hle (Lp.coeFn_fun_finsetSum Finset.univ d),
    ae_all_iff.2 (fun k => bubbleVelocity_weakDeriv T i j a k k)] with x hx hk
  rw [hx, ← div_smul_const_eq ((bubblePiece_contDiff T i j).differentiable one_ne_zero x)]
  simp only [div, fderiv_smul_const ((bubblePiece_contDiff T i j).differentiable one_ne_zero x),
    ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => (hk k).trans (mul_comm _ _)

/-- The weak divergence on the bubble's own open cell is the physical
directional derivative of the mapped cubic. -/
theorem stokesTriangleBubbleVelocity_divergence_ae_eq (i : T.elems) (a : V) :
    (stokesDivergence Ω (stokesTriangleBubbleVelocity T i a).val : V → ℝ)
      =ᵐ[volume.restrict (T.K i)] fun x => fderiv ℝ (stokesTriangleLocalBubble T i) x a := by
  classical
  simpa [bubblePiece] using bubbleVelocity_divergence_on_piece T i i a

/-- The weak divergence vanishes almost everywhere on every other cell. -/
theorem stokesTriangleBubbleVelocity_divergence_ae_zero (i j : T.elems) (hij : i ≠ j) (a : V) :
    (stokesDivergence Ω (stokesTriangleBubbleVelocity T i a).val : V → ℝ)
      =ᵐ[volume.restrict (T.K j)] 0 := by
  classical
  simpa [bubblePiece, Ne.symm hij, Pi.zero_def] using bubbleVelocity_divergence_on_piece T i j a

private theorem setIntegral_bubbleProduct_fderiv (i : T.elems) (a : V) {q : V → ℝ}
    (hq : ContDiff ℝ 1 q) :
    (∫ x in T.K i, fderiv ℝ (fun y => q y * stokesTriangleLocalBubble T i y) x a) = 0 := by
  let f := fun y => q y * stokesTriangleLocalBubble T i y
  let B := triangleBoundaryData (i.val 0) (i.val 1) (i.val 2) (T.li i)
  have hf : ContDiff ℝ 1 f := hq.mul (stokesTriangleLocalBubble_contDiff T i)
  have hF : ContDiff ℝ 1 (fun y => f y • a) := hf.smul contDiff_const
  have h := B.integral_div_eq (fun y => f y • a) hF.continuous.continuousOn
    (hF.contDiffOn.contDiffOnClosure (T.isOpen_K i))
  change (∫ x in T.K i, div (fun y => f y • a) x) = _ at h
  calc
    _ = ∫ x in T.K i, div (fun y => f y • a) x := by
      simp_rw [div_smul_const_eq (hf.differentiable one_ne_zero _)]
      rfl
    _ = _ := h
    _ = ∫ _ : V, (0 : ℝ) ∂B.σ := by
      apply integral_congr_ae
      have hfront : ∀ᵐ x ∂B.σ, x ∈ frontier (T.K i) := by
        rw [ae_iff]
        exact B.measure_compl_frontier
      filter_upwards [hfront] with x hx
      simp [f, stokesTriangleLocalBubble_zero_on_frontier T i hx]
    _ = 0 := integral_zero _ _

/-- The normalized interior bubble velocity has exactly zero integral of its
weak divergence on every physical triangle. -/
theorem stokesTriangleBubbleVelocity_integral_divergence (i j : T.elems) (a : V) :
    (∫ x in T.K j, stokesDivergence Ω (stokesTriangleBubbleVelocity T i a).val x) = 0 := by
  by_cases h : i = j
  · subst j
    rw [integral_congr_ae (stokesTriangleBubbleVelocity_divergence_ae_eq T i a)]
    simpa only [one_mul] using
      setIntegral_bubbleProduct_fderiv T i a (contDiff_const (c := (1 : ℝ)))
  · rw [integral_congr_ae (stokesTriangleBubbleVelocity_divergence_ae_zero T i j h a),
      Pi.zero_def, integral_zero]


/-- The centroid-normalized reference bubble integrates to $9/40$. -/
theorem stokesTriangleReferenceBubble_integral :
    (∫ x in (referenceTriangle : Set V), stokesTriangleReferenceBubble x) = 9 / 40 := by
  have hc : Continuous stokesTriangleReferenceBubble := by
    simp_rw [show stokesTriangleReferenceBubble =
      fun x => 27 * ((1 - x 0 - x 1) * x 0 * x 1) from
        funext stokesTriangleReferenceBubble_apply]
    fun_prop
  have hf : IntegrableOn stokesTriangleReferenceBubble (referenceTriangle : Set V) :=
    (hc.continuousOn.integrableOn_compact isBounded_referenceTriangle.isCompact_closure).mono_set
      subset_closure
  rw [integral_referenceTriangle_eq hf]
  have hs (x : ℝ) :
      (∫ y in (0 : ℝ)..(1 - x), stokesTriangleReferenceBubble !₂[x, y]) =
        27 * x * (1 - x) ^ 3 / 6 := by
    simp only [stokesTriangleReferenceBubble_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    let F := fun y : ℝ => 27 * x * ((1 - x) * (y ^ 2 / 2) - y ^ 3 / 3)
    have hF (y : ℝ) : HasDerivAt F (27 * ((1 - x - y) * x * y)) y := by
      have hy := hasDerivAt_id y
      convert ((((hy.pow 2).div_const 2).const_mul (1 - x)).sub
        ((hy.pow 3).div_const 3)).const_mul (27 * x) using 1
      · rfl
      · norm_num [id]
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y)
      (Continuous.intervalIntegrable (by fun_prop) 0 (1 - x))]
    dsimp [F]
    ring
  simp_rw [hs]
  let G := fun x : ℝ => (27 / 6) * (x ^ 2 / 2 - x ^ 3 + 3 * (x ^ 4 / 4) - x ^ 5 / 5)
  have hG (x : ℝ) : HasDerivAt G (27 * x * (1 - x) ^ 3 / 6) x := by
    have hx := hasDerivAt_id x
    convert (((((hx.pow 2).div_const 2).sub (hx.pow 3)).add
      (((hx.pow 4).div_const 4).const_mul 3)).sub ((hx.pow 5).div_const 5)).const_mul
        (27 / 6) using 1
    · rfl
    · norm_num [id]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hG x)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num [G]

/-- On the physical cell, the bubble integral is $9/20$ times the cell area. -/
theorem stokesTriangleLocalBubble_integral (i : T.elems) :
    (∫ x in T.K i, stokesTriangleLocalBubble T i x) = (9 / 20) * volume.real (T.K i) := by
  have hK : T.K i =
      triangleAffine (i.val 0) (i.val 1) (i.val 2) '' (referenceTriangle : Set V) := by
    rw [← T.affine_eq_triangleAffine]
    exact (T.image_referenceTriangle i).symm
  have hp (x : V) :
      stokesTriangleLocalBubble T i (triangleAffine (i.val 0) (i.val 1) (i.val 2) x) =
        stokesTriangleReferenceBubble x := by
    rw [← T.affine_eq_triangleAffine, stokesTriangleLocalBubble, T.affine_symm]
  let J := triangleJacobian (i.val 0) (i.val 1) (i.val 2)
  have hinj : Function.Injective (triangleAffine (i.val 0) (i.val 1) (i.val 2)) := by
    rw [← T.affine_eq_triangleAffine]
    exact fun _ _ h => (T.linearPart i).injective (add_right_cancel h)
  have hd (x : V) : HasFDerivWithinAt (triangleAffine (i.val 0) (i.val 1) (i.val 2))
      Jᵀ.toEuclideanLin.toContinuousLinearMap (referenceTriangle : Set V) x :=
    (triangleElementJacobian _ _ _ x).hasFDerivWithinAt
  have hdet : LinearMap.det Jᵀ.toEuclideanLin = J.det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_transpose]
  conv_lhs => rw [hK]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume referenceTriangle.isOpen.measurableSet
    (fun x _ => hd x) hinj.injOn, LinearMap.det_toContinuousLinearMap, hdet, integral_smul]
  simp_rw [hp]
  rw [stokesTriangleReferenceBubble_integral]
  change stokesTriangleTwiceArea T i * (9 / 40) = _
  rw [stokesTriangleTwiceArea_eq_measure]
  ring

private theorem affinePressure_contDiff (x₀ : V) (c : ℝ) (L : V →L[ℝ] ℝ) :
    ContDiff ℝ 1 (fun x => c + L (x - x₀)) :=
  contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))

private theorem affineCellPressure_memLp (i : T.elems) (c : ℝ) (L : V →L[ℝ] ℝ) :
    MemLp (fun x => c + L (x - i.val 0)) 2
      (volume.restrict ((StokesElementPartition.ofTriangulation T).cell i : Set V)) :=
  Continuous.memLp_restrict_of_isCompact_closure (T.isBounded_K i).isCompact_closure
    (affinePressure_contDiff (i.val 0) c L).continuous

/-- A physical affine pressure on one open triangle, represented in the ambient
$L^2$ pressure space by zero extension. The constant is its value at the
first cell vertex before extension and the linear part is in physical coordinates. -/
def stokesTriangleAffineCellPressure (i : T.elems) (c : ℝ) (L : V →L[ℝ] ℝ) :
    StokesPressure Ω :=
  stokesCellPressureExtension (StokesElementPartition.ofTriangulation T) i
    (fun x => c + L (x - i.val 0)) (affineCellPressure_memLp T i c L)

/-- The cell pressure is the physical affine function on its cell and zero off the cell,
up to Lebesgue null sets. -/
theorem stokesTriangleAffineCellPressure_ae_eq (i : T.elems) (c : ℝ) (L : V →L[ℝ] ℝ) :
    (stokesTriangleAffineCellPressure T i c L : V → ℝ) =ᵐ[volume.restrict (Ω : Set V)]
      (T.K i).indicator (fun x => c + L (x - i.val 0)) :=
  stokesCellPressureExtension_ae _ _ _ _

private theorem affinePressure_hasFDerivAt (x₀ : V) (c : ℝ) (L : V →L[ℝ] ℝ) (x : V) :
    HasFDerivAt (fun y => c + L (y - x₀)) L x := by
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
    (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)).const_add c

/-- The pressure pairing with the bubble on its own cell is minus the
directional derivative of the physical affine pressure times the bubble integral. -/
theorem stokesPressureForm_triangleAffinePressure_bubble (i : T.elems)
    (c : ℝ) (L : V →L[ℝ] ℝ) (a : V) :
    stokesPressureForm Ω (stokesTriangleAffineCellPressure T i c L)
      (stokesTriangleBubbleVelocity T i a).val = -((9 / 20) * volume.real (T.K i) * L a) := by
  let q := fun x : V => c + L (x - i.val 0)
  let b := stokesTriangleLocalBubble T i
  have hq : ContDiff ℝ 1 q := affinePressure_contDiff (i.val 0) c L
  have hb : ContDiff ℝ 1 b := stokesTriangleLocalBubble_contDiff T i
  have hparts (x : V) :
      fderiv ℝ (fun y => q y * b y) x a = q x * fderiv ℝ b x a + L a * b x := by
    have hL : fderiv ℝ q x = L := (affinePressure_hasFDerivAt (i.val 0) c L x).fderiv
    rw [fderiv_fun_mul (hq.differentiable one_ne_zero x) (hb.differentiable one_ne_zero x), hL]
    simp only [add_apply, smul_apply, smul_eq_mul,
      mul_comm (b x) (L a)]
  have hdb : Continuous (fun x => fderiv ℝ b x a) :=
    (hb.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₁ : IntegrableOn (fun x => q x * fderiv ℝ b x a) (T.K i) :=
    ((hq.continuous.mul hdb).continuousOn.integrableOn_compact
      (T.isBounded_K i).isCompact_closure).mono_set subset_closure
  have h₂ : IntegrableOn (fun x => L a * b x) (T.K i) :=
    ((continuous_const.mul hb.continuous).continuousOn.integrableOn_compact
      (T.isBounded_K i).isCompact_closure).mono_set subset_closure
  have h := setIntegral_bubbleProduct_fderiv T i a hq
  change (∫ x in T.K i, fderiv ℝ (fun y => q y * b y) x a) = 0 at h
  simp_rw [hparts] at h
  rw [integral_add h₁ h₂, integral_const_mul, stokesTriangleLocalBubble_integral] at h
  unfold stokesTriangleAffineCellPressure
  rw [stokesPressureForm_cellExtension (StokesElementPartition.ofTriangulation T) i]
  change (∫ x in T.K i, q x * stokesDivergence Ω (stokesTriangleBubbleVelocity T i a).val x) = _
  rw [integral_congr_ae ((stokesTriangleBubbleVelocity_divergence_ae_eq T i a).mono
    fun x hx => congrArg (q x * ·) hx)]
  linarith only [h, mul_comm (L a) (9 / 20 * volume.real (T.K i))]

/-- An affine pressure supported on a different triangle has zero pairing with the bubble. -/
theorem stokesPressureForm_triangleAffinePressure_bubble_of_ne (i j : T.elems) (hij : i ≠ j)
    (c : ℝ) (L : V →L[ℝ] ℝ) (a : V) :
    stokesPressureForm Ω (stokesTriangleAffineCellPressure T j c L)
      (stokesTriangleBubbleVelocity T i a).val = 0 := by
  unfold stokesTriangleAffineCellPressure
  rw [stokesPressureForm_cellExtension (StokesElementPartition.ofTriangulation T) j]
  change (∫ x in T.K j, (c + L (x - j.val 0)) *
    stokesDivergence Ω (stokesTriangleBubbleVelocity T i a).val x) = 0
  rw [integral_congr_ae ((stokesTriangleBubbleVelocity_divergence_ae_zero T i j hij a).mono
    fun x hx => congrArg ((c + L (x - j.val 0)) * ·) hx)]
  simp

/-- The two independent bubble amplitudes detect all nonconstant affine
pressure modes on the supporting triangle. -/
theorem stokesTriangleAffineCellPressure_bubble_kernel (i : T.elems) (c : ℝ) (L : V →L[ℝ] ℝ) :
    (∀ a : V, stokesPressureForm Ω (stokesTriangleAffineCellPressure T i c L)
      (stokesTriangleBubbleVelocity T i a).val = 0) ↔ L = 0 := by
  have harea : 0 < volume.real (T.K i) := by
    have ht := stokesTriangleTwiceArea_pos T i
    rw [stokesTriangleTwiceArea_eq_measure T i] at ht
    linarith
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro a
    have ha := h a
    rw [stokesPressureForm_triangleAffinePressure_bubble T i, neg_eq_zero] at ha
    exact (mul_eq_zero.mp ha).resolve_left (by positivity)
  · rintro rfl a
    simp [stokesPressureForm_triangleAffinePressure_bubble]

end

end ElmanSilvesterWathen.Chapter03
