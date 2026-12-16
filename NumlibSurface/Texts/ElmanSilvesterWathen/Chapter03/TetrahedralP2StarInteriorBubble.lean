/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Approximation.Quadrature.Tetrahedron
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.TetrahedralMeshGeometry
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousPressure
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.SimplexVelocityBubbles
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesZeroBoundaryVelocity

/-!
# Elman, Silvester and Wathen, §3.3.4: the tetrahedral interior velocity bubble

The quartic enrichment in [elman2014finite] is the product of the four barycentric
coordinates, normalized at the centroid. Its zero extension from an affine cell is a
homogeneous Sobolev velocity when multiplied by any constant amplitude vector. Its weak
velocity divergence has zero integral on every cell. The pressure coupling to an affine
pressure is determined by its directional derivative on the supporting cell.

## Main definitions

* §3.3.4, `ElmanSilvesterWathen.Chapter03.stokesTetrahedronInteriorBubble` gives the
  mapped quartic extended by zero.
* §3.3.4, `ElmanSilvesterWathen.Chapter03.stokesTetrahedronInteriorBubbleVelocity`
  places the three amplitude directions in the homogeneous velocity space.

## Main results

* §3.3.4, `ElmanSilvesterWathen.Chapter03.stokesTetrahedronInteriorBubble_at_vertexCentroid`
  gives the nodal normalization at the mean of the four physical vertices.
* (3.101),
  `ElmanSilvesterWathen.Chapter03.stokesPressureForm_tetrahedronInteriorBubble_of_ae_eq`
  gives the pressure action with the reference integral coefficient. The Stokes pressure
  form in Lean uses the positive pressure–divergence pairing, so (3.101) has the opposite sign.
* §3.3.4, `ElmanSilvesterWathen.Chapter03.stokesTetrahedronInteriorBubbleVelocity_energy_le`
  gives the energy bound in terms of the cell volume and the inverse affine chart norm.

## Not formalized

* §3.3.4. The global face-bubble trace matching and the uniform stability of the
  enriched tetrahedral pair require intercell face tests in addition to the interior tests.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation.SimplexLagrange Chapter01 EuclideanSpace Filter MeasureTheory MvPolynomial
  Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff Distributions ENNReal Matrix Topology

noncomputable section

local notation "V" => FlowSpace 3
local notation "Kref" => EuclideanSpace.referenceTetrahedron

/-- The normalized quartic reference shape for the interior velocity degrees of freedom. -/
def stokesTetrahedronReferenceInteriorBubble (x : V) : ℝ :=
  eval (fun j => x j) (stokesTetrahedronP2StarBubble none)

private theorem referenceBubble_apply (x : V) :
    stokesTetrahedronReferenceInteriorBubble x =
      256 * (x 0 * x 1 * x 2 * (1 - x 0 - x 1 - x 2)) := by
  have h₀ : eval (fun j : Fin 3 => x j) (bary (0 : Fin 4)) = 1 - x 0 - x 1 - x 2 := by
    change eval (fun j : Fin 3 => x j) (1 - ∑ j : Fin 3, X j) = _
    simp [Fin.sum_univ_three]
    ring
  have h₁ : eval (fun j : Fin 3 => x j) (bary (1 : Fin 4)) = x 0 := eval_X _
  have h₂ : eval (fun j : Fin 3 => x j) (bary (2 : Fin 4)) = x 1 := eval_X _
  have h₃ : eval (fun j : Fin 3 => x j) (bary (3 : Fin 4)) = x 2 := eval_X _
  rw [stokesTetrahedronReferenceInteriorBubble, stokesTetrahedronP2StarBubble,
    stokesSimplexFaceBubble, map_mul, eval_C, map_prod, Fin.prod_univ_four, h₀, h₁, h₂, h₃]
  norm_num
  ring

private theorem referenceBubble_contDiff :
    ContDiff ℝ 1 stokesTetrahedronReferenceInteriorBubble := by
  let L := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  exact ((MvPolynomial.contDiff_eval _).comp L.contDiff).of_le (by simp)

private theorem referenceBubble_zero_on_frontier :
    EqOn stokesTetrahedronReferenceInteriorBubble 0 (frontier (Kref : Set V)) := by
  intro x hx
  rw [referenceTetrahedron.isOpen.frontier_eq, Set.mem_sdiff] at hx
  obtain ⟨hcoord, hsum⟩ := mem_closure_referenceTetrahedron_iff.mp hx.1
  rw [referenceBubble_apply, Pi.zero_apply]
  by_cases hz : ∃ i : Fin 3, x i = 0
  · obtain ⟨i, hi⟩ := hz
    fin_cases i
    · change x 0 = 0 at hi
      simp [hi]
    · change x 1 = 0 at hi
      simp [hi]
    · change x 2 = 0 at hi
      simp [hi]
  · have hpos (i : Fin 3) : 0 < x i := lt_of_le_of_ne (hcoord i) (fun h => hz ⟨i, h.symm⟩)
    have he : 1 - x 0 - x 1 - x 2 = 0 := by
      have hn : ¬ x 0 + x 1 + x 2 < 1 := fun h => hx.2 (mem_referenceTetrahedron.2 ⟨hpos, h⟩)
      linarith
    rw [he, mul_zero, mul_zero]

variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)

local notation "K" i => (M.partition.cell i : Set V)

/-- The quartic pulled back by the inverse affine chart of the physical tetrahedron. -/
def stokesTetrahedronLocalInteriorBubble (i : I) (x : V) : ℝ :=
  stokesTetrahedronReferenceInteriorBubble ((M.linear i).symm (x - M.origin i))

private theorem localBubble_contDiff (i : I) :
    ContDiff ℝ 1 (stokesTetrahedronLocalInteriorBubble M i) :=
  referenceBubble_contDiff.comp ((M.linear i).symm.contDiff.comp (contDiff_id.sub contDiff_const))

private theorem localBubble_zero_on_frontier (i : I) :
    EqOn (stokesTetrahedronLocalInteriorBubble M i) 0 (frontier (K i)) := by
  intro x hx
  rw [(M.partition.cell i).isOpen.frontier_eq, Set.mem_sdiff] at hx
  apply referenceBubble_zero_on_frontier
  rw [referenceTetrahedron.isOpen.frontier_eq, Set.mem_sdiff]
  refine ⟨(mem_poissonAffineTetrahedron_closure (M.linear i) (M.origin i) x).mp hx.1, ?_⟩
  intro hy
  apply hx.2
  change (M.linear i).symm x + -(M.linear i).symm (M.origin i) ∈ Kref
  rwa [← sub_eq_add_neg, ← map_sub]

/-- The physical interior shape, extended by zero from the open tetrahedron. -/
def stokesTetrahedronInteriorBubble (i : I) : V → ℝ :=
  (K i).indicator (stokesTetrahedronLocalInteriorBubble M i)

/-- The zero extension agrees with the affine-mapped quartic on its closed tetrahedron. -/
theorem stokesTetrahedronInteriorBubble_eqOn_cell (i : I) :
    EqOn (stokesTetrahedronInteriorBubble M i) (stokesTetrahedronLocalInteriorBubble M i)
      (closure (K i)) := by
  intro x hx
  by_cases hi : x ∈ K i
  · exact indicator_of_mem hi _
  · rw [stokesTetrahedronInteriorBubble, indicator_of_notMem hi]
    exact (localBubble_zero_on_frontier M i
      (by rw [(M.partition.cell i).isOpen.frontier_eq]; exact ⟨hx, hi⟩)).symm

/-- The zero extension vanishes on each other closed tetrahedron. -/
theorem stokesTetrahedronInteriorBubble_eqOn_zero (i j : I) (hij : i ≠ j) :
    EqOn (stokesTetrahedronInteriorBubble M i) 0 (closure (K j)) := by
  intro x hx
  apply indicator_of_notMem
  have hj : (K j) ⊆ (K i)ᶜ := (M.partition.cell_disjoint (Ne.symm hij)).subset_compl_right
  exact closure_minimal hj (M.partition.cell i).isOpen.isClosed_compl hx

/-- The zero-extended quartic has value one at the affine image of the reference centroid. -/
theorem stokesTetrahedronInteriorBubble_at_centroid (i : I) :
    stokesTetrahedronInteriorBubble M i (M.linear i !₂[1 / 4, 1 / 4, 1 / 4] + M.origin i) = 1 := by
  let x : V := !₂[1 / 4, 1 / 4, 1 / 4]
  have hx : x ∈ Kref := by
    refine mem_referenceTetrahedron.2 ⟨fun k => ?_, ?_⟩
    · fin_cases k <;> norm_num [x]
    · norm_num [x]
  have hK : M.linear i x + M.origin i ∈ K i := by
    change _ ∈ (poissonAffineTetrahedron (M.linear i) (M.origin i) : Set V)
    rw [← poissonAffineTetrahedron_image]
    exact mem_image_of_mem _ hx
  rw [stokesTetrahedronInteriorBubble_eqOn_cell M i (subset_closure hK),
    stokesTetrahedronLocalInteriorBubble, add_sub_cancel_right,
    ContinuousLinearEquiv.symm_apply_apply, referenceBubble_apply]
  norm_num [x]

/-- The physical interior shape is one at the arithmetic mean of the four vertices. -/
theorem stokesTetrahedronInteriorBubble_at_vertexCentroid (i : I) :
    stokesTetrahedronInteriorBubble M i ((1 / 4 : ℝ) •
      ∑ j : Fin 4, poissonTetrahedronVertex (M.linear i) (M.origin i) j) = 1 := by
  let x : V := !₂[1 / 4, 1 / 4, 1 / 4]
  have hx : (∑ j : Fin 4, (1 / 4 : ℝ) • (WithLp.toLp 2 (p1Node j) : V)) = x := by
    ext k
    change (∑ j : Fin 4, (1 / 4 : ℝ) • (WithLp.toLp 2 (p1Node j) : V)) k = x k
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, p1Node, point,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    fin_cases k <;> rfl
  have horigin : (1 / 4 : ℝ) • ((4 : ℕ) • M.origin i) = M.origin i := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  have he : (1 / 4 : ℝ) • ∑ j : Fin 4, poissonTetrahedronVertex (M.linear i) (M.origin i) j =
      M.linear i x + M.origin i := by
    simp only [Finset.smul_sum, poissonTetrahedronVertex, smul_add, Finset.sum_add_distrib,
      ← map_smul, ← _root_.map_sum (M.linear i), hx, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, horigin]
  rw [he]
  exact stokesTetrahedronInteriorBubble_at_centroid M i

private def bubblePiece (i j : I) : V → ℝ := by
  classical
  exact if j = i then stokesTetrahedronLocalInteriorBubble M i else 0

private theorem bubble_eqOn_piece (i j : I) :
    EqOn (stokesTetrahedronInteriorBubble M i) (bubblePiece M i j) (closure (K j)) := by
  classical
  by_cases h : j = i
  · subst j
    simpa [bubblePiece] using stokesTetrahedronInteriorBubble_eqOn_cell M i
  · simpa [bubblePiece, h] using stokesTetrahedronInteriorBubble_eqOn_zero M i j (Ne.symm h)

private theorem bubblePiece_compatible (i : I) : M.partition.Compatible (bubblePiece M i) := by
  intro j k x hx
  exact (bubble_eqOn_piece M i j hx.1).symm.trans (bubble_eqOn_piece M i k hx.2)

private theorem bubblePiece_contDiff (i j : I) : ContDiff ℝ 1 (bubblePiece M i j) := by
  classical
  by_cases h : j = i
  · simpa [bubblePiece, h] using localBubble_contDiff M i
  · rw [bubblePiece, ite_eq_right h]
    exact contDiff_const

private theorem bubble_eq_glue (i : I) :
    stokesTetrahedronInteriorBubble M i = M.partition.glue (bubblePiece M i) := by
  classical
  funext x
  unfold AffineCellPartition.glue
  split
  · rename_i hx
    exact bubble_eqOn_piece M i hx.choose hx.choose_spec
  · rename_i hx
    exact indicator_of_notMem (fun hi => hx ⟨i, subset_closure hi⟩) _

private theorem referenceTetrahedron_ae_eq_closure :
    (Kref : Set V) =ᵐ[volume] closure (Kref : Set V) := by
  rw [ae_eq_set]
  refine ⟨by simp [Set.sdiff_eq_empty.mpr subset_closure], ?_⟩
  rw [← referenceTetrahedron.isOpen.frontier_eq]
  exact convex_referenceTetrahedron.addHaar_frontier volume

/-- The centroid-normalized quartic has integral $16/315$ on the reference tetrahedron. -/
theorem stokesTetrahedronReferenceInteriorBubble_integral :
    (∫ x in (Kref : Set V), stokesTetrahedronReferenceInteriorBubble x) = 16 / 315 := by
  simp_rw [referenceBubble_apply]
  rw [integral_const_mul, setIntegral_congr_set referenceTetrahedron_ae_eq_closure]
  have h := Quadrature.integral_closedReferenceTetrahedron_barycentric 1 1 1 1
  norm_num [Nat.factorial] at h ⊢
  rw [h]
  norm_num

private theorem referenceTetrahedron_volume_real : volume.real (Kref : Set V) = 1 / 6 := by
  calc
    _ = ∫ _ : V in (Kref : Set V), (1 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ _ : V in closure (Kref : Set V), (1 : ℝ) :=
      setIntegral_congr_set referenceTetrahedron_ae_eq_closure
    _ = _ := by
      simpa [Nat.factorial] using Quadrature.integral_closedReferenceTetrahedron_barycentric 0 0 0 0

private theorem integral_cell_pullback (i : I) (f : V → ℝ) :
    (∫ x in K i, f x) = |LinearMap.det (M.linear i : V →ₗ[ℝ] V)| *
      ∫ y in (Kref : Set V), f (M.linear i y + M.origin i) := by
  let A := M.linear i
  let c := M.origin i
  have hinj : Function.Injective (fun y : V => A y + c) :=
    fun _ _ h => A.injective (add_right_cancel h)
  have hderiv (y : V) : HasFDerivWithinAt (fun z : V => A z + c)
      A.toContinuousLinearMap (Kref : Set V) y :=
    (A.toContinuousLinearMap.hasFDerivAt.add_const c).hasFDerivWithinAt
  conv_lhs =>
    change ∫ x in (poissonAffineTetrahedron A c : Set V), f x
    rw [← poissonAffineTetrahedron_image A c]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume
    referenceTetrahedron.isOpen.measurableSet (fun y _ => hderiv y) hinj.injOn, integral_smul]
  rfl

private theorem cell_volume_real_eq (i : I) :
    volume.real (K i) = |LinearMap.det (M.linear i : V →ₗ[ℝ] V)| * (1 / 6) := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one, referenceTetrahedron_volume_real] using
    integral_cell_pullback M i (fun _ => 1)

/-- The physical quartic integrates to $32/105$ times the volume of its tetrahedron. -/
theorem stokesTetrahedronLocalInteriorBubble_integral (i : I) :
    (∫ x in K i, stokesTetrahedronLocalInteriorBubble M i x) =
      (32 / 105) * volume.real (K i) := by
  rw [integral_cell_pullback, cell_volume_real_eq]
  simp_rw [stokesTetrahedronLocalInteriorBubble, add_sub_cancel_right,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [stokesTetrahedronReferenceInteriorBubble_integral]
  ring

private theorem cell_bounded (i : I) : Bornology.IsBounded (K i) :=
  M.bounded.subset (M.cell_le i)

/-! ### Homogeneous Sobolev realization -/

variable [Finite I]

private theorem exists_bubbleSobolev (i : I) :
    ∃ u : SobolevEuclideanZero 3 1 2 Ω,
      fn u.val =ᵐ[volume.restrict (Ω : Set V)] stokesTetrahedronInteriorBubble M i := by
  let _ := Fintype.ofFinite I
  have hmem : MemSobolev (stokesTetrahedronInteriorBubble M i) 1 2 Ω volume := by
    rw [bubble_eq_glue]
    exact M.partition.memSobolev_glue (by decide) (bubblePiece_compatible M i)
      (bubblePiece_contDiff M i) 2
  obtain ⟨u, hu⟩ := (hmem.memSobolevMultiIndex
    (b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)).exists_sobolevMultiIndex
  refine ⟨⟨u, SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier
    ENNReal.ofNat_ne_top u hu ?_ ?_⟩, hu⟩
  · rw [bubble_eq_glue]
    exact M.partition.continuousOn_glue (bubblePiece_compatible M i)
      (fun j => (bubblePiece_contDiff M i j).continuous.continuousOn)
  · intro x hx
    rw [Ω.isOpen.frontier_eq] at hx
    exact indicator_of_notMem (fun hi => hx.2 (M.cell_le i hi)) _

/-- The scalar interior bubble as an element of $H^1_0(\Omega)$. -/
def stokesTetrahedronInteriorBubbleSobolev (i : I) : SobolevEuclideanZero 3 1 2 Ω :=
  (exists_bubbleSobolev M i).choose

/-- The scalar Sobolev bubble is represented by the zero-extended quartic. -/
theorem stokesTetrahedronInteriorBubbleSobolev_ae_eq (i : I) :
    fn (stokesTetrahedronInteriorBubbleSobolev M i).val =ᵐ[volume.restrict (Ω : Set V)]
      stokesTetrahedronInteriorBubble M i :=
  (exists_bubbleSobolev M i).choose_spec

/-- The three interior velocity degrees of freedom are the components of an amplitude
multiplying the homogeneous scalar quartic bubble. -/
def stokesTetrahedronInteriorBubbleVelocity (i : I) (a : V) : stokesZeroBoundaryVelocity Ω :=
  ⟨WithLp.toLp 2 (fun k => a k • (stokesTetrahedronInteriorBubbleSobolev M i).val),
    fun k => (SobolevEuclideanZero 3 1 2 Ω).smul_mem (a k)
      (stokesTetrahedronInteriorBubbleSobolev M i).property⟩

/-- Each homogeneous velocity component is represented by its amplitude times the quartic. -/
theorem stokesTetrahedronInteriorBubbleVelocity_ae_eq (i : I) (a : V) (k : Fin 3) :
    fn ((stokesTetrahedronInteriorBubbleVelocity M i a).val k) =ᵐ[volume.restrict (Ω : Set V)]
      fun x => a k * stokesTetrahedronInteriorBubble M i x :=
  (fn_smul _ _).trans ((stokesTetrahedronInteriorBubbleSobolev_ae_eq M i).const_smul (a k))

/-- The zero-boundary quartic velocity has zero full trace for any trace family. -/
theorem stokesTetrahedronInteriorBubbleVelocity_fullTrace {B : BoundaryData Ω}
    (tr : B.TraceFamily) (i : I) (a : V) :
    stokesBoundaryTrace Ω tr univ (stokesTetrahedronInteriorBubbleVelocity M i a).val = 0 :=
  (stokesFullTrace_eq_zero_iff Ω tr _).2 fun k =>
    tr.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top
      ((stokesTetrahedronInteriorBubbleVelocity M i a).property k)

/-- Each component restricts to the pullback of a polynomial in the enriched
reference velocity space on every cell. -/
theorem stokesTetrahedronInteriorBubbleVelocity_cellPolynomial (i j : I) (a : V) (k : Fin 3) :
    ∃ p ∈ stokesTetrahedronP2Star,
      fn ((stokesTetrahedronInteriorBubbleVelocity M i a).val k) =ᵐ[volume.restrict (K j)]
        fun x => eval (fun l => (M.linear j).symm (x - M.origin j) l) p := by
  have hle : volume.restrict (K j) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (M.cell_le j) le_rfl
  have h := ae_mono hle (stokesTetrahedronInteriorBubbleVelocity_ae_eq M i a k)
  have hm := ae_restrict_mem (μ := volume) (M.partition.cell j).isOpen.measurableSet
  by_cases hij : i = j
  · subst j
    let p := stokesTetrahedronP2StarBubble none
    have hp : p ∈ stokesTetrahedronP2Star :=
      (show Submodule.span ℝ (range stokesTetrahedronP2StarBubble) ≤
        stokesTetrahedronP2Star from le_sup_right) (Submodule.subset_span ⟨none, rfl⟩)
    refine ⟨a k • p, stokesTetrahedronP2Star.smul_mem (a k) hp, ?_⟩
    filter_upwards [h, hm] with x hx hi
    rw [hx, stokesTetrahedronInteriorBubble_eqOn_cell M i (subset_closure hi),
      smul_eq_C_mul, map_mul, eval_C]
    rfl
  · refine ⟨0, stokesTetrahedronP2Star.zero_mem, ?_⟩
    filter_upwards [h, hm] with x hx hj
    rw [hx, stokesTetrahedronInteriorBubble_eqOn_zero M i j hij (subset_closure hj),
      Pi.zero_apply, mul_zero, map_zero]

/-! ### Pressure–divergence action -/

private abbrev tetrahedronStokesPartition : StokesElementPartition Ω I where
  cell := M.partition.cell
  cell_le := M.cell_le
  cover := M.partition.iUnion_cell_ae_eq
  disjoint := fun _ _ hij => (M.partition.cell_disjoint hij).aedisjoint

private theorem bubbleVelocity_weakDeriv_on_piece (i j : I) (a : V) (k l : Fin 3) :
    (weakDeriv ((stokesTetrahedronInteriorBubbleVelocity M i a).val k)
      (MultiIndexLE.single l) : V → ℝ) =ᵐ[volume.restrict (K j)]
        fun x => a k * fderiv ℝ (bubblePiece M i j) x (EuclideanSpace.single l 1) := by
  let f := fun x => a k * bubblePiece M i j x
  have hf : ContDiff ℝ 1 f := contDiff_const.mul (bubblePiece_contDiff M i j)
  have hle : volume.restrict (K j) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (M.cell_le j) le_rfl
  have hrep : fn ((stokesTetrahedronInteriorBubbleVelocity M i a).val k)
      =ᵐ[volume.restrict (K j)] f := by
    filter_upwards [ae_mono hle (stokesTetrahedronInteriorBubbleVelocity_ae_eq M i a k),
      ae_restrict_mem (M.partition.cell j).isOpen.measurableSet] with x hx hj
    exact hx.trans (congrArg (a k * ·) (bubble_eqOn_piece M i j (subset_closure hj)))
  refine ((tetrahedronStokesPartition M).weakDeriv_eq_fderiv j _ hf.contDiffOn hrep l).mono
    fun x hx => ?_
  rw [hx]
  exact congrArg (fun D : V →L[ℝ] ℝ => D (EuclideanSpace.single l 1))
    (((bubblePiece_contDiff M i j).differentiable one_ne_zero x).hasFDerivAt.const_mul (a k)).fderiv

private theorem sum_direction (F : V →L[ℝ] ℝ) (a : V) :
    (∑ k : Fin 3, a k * F (EuclideanSpace.single k 1)) = F a := by
  have ha : (∑ k : Fin 3, a k • EuclideanSpace.single k (1 : ℝ)) = a := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr a
  simp only [← smul_eq_mul, ← map_smul, ← map_sum, ha]

private theorem bubbleVelocity_divergence_on_piece (i j : I) (a : V) :
    (stokesDivergence Ω (stokesTetrahedronInteriorBubbleVelocity M i a).val : V → ℝ)
      =ᵐ[volume.restrict (K j)] fun x => fderiv ℝ (bubblePiece M i j) x a := by
  rw [stokesDivergence_apply]
  let d (k : Fin 3) :=
    weakDeriv ((stokesTetrahedronInteriorBubbleVelocity M i a).val k) (MultiIndexLE.single k)
  have hle : volume.restrict (K j) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (M.cell_le j) le_rfl
  change (↑↑(∑ k, d k) : V → ℝ) =ᵐ[_] _
  filter_upwards [ae_mono hle (Lp.coeFn_fun_finsetSum Finset.univ d),
    ae_all_iff.2 (fun k => bubbleVelocity_weakDeriv_on_piece M i j a k k)] with x hx hk
  rw [hx, ← sum_direction]
  exact Finset.sum_congr rfl fun k _ => hk k

/-- On its supporting tetrahedron, the weak divergence is the directional derivative
of the mapped quartic in the physical amplitude direction. -/
theorem stokesTetrahedronInteriorBubbleVelocity_divergence_ae_eq (i : I) (a : V) :
    (stokesDivergence Ω (stokesTetrahedronInteriorBubbleVelocity M i a).val : V → ℝ)
      =ᵐ[volume.restrict (K i)] fun x =>
        fderiv ℝ (stokesTetrahedronLocalInteriorBubble M i) x a := by
  classical
  simpa [bubblePiece] using bubbleVelocity_divergence_on_piece M i i a

/-- The weak divergence vanishes almost everywhere on each other tetrahedron. -/
theorem stokesTetrahedronInteriorBubbleVelocity_divergence_ae_zero (i j : I) (hij : i ≠ j)
    (a : V) : (stokesDivergence Ω (stokesTetrahedronInteriorBubbleVelocity M i a).val : V → ℝ)
      =ᵐ[volume.restrict (K j)] 0 := by
  classical
  simpa [bubblePiece, Ne.symm hij, Pi.zero_def] using bubbleVelocity_divergence_on_piece M i j a

private theorem integral_single_fderiv_eq_zero {D : Opens V}
    (hb : Bornology.IsBounded (D : Set V)) {f : V → ℝ} (hf : ContDiff ℝ 1 f)
    (hzero : EqOn f 0 (frontier (D : Set V))) (k : Fin 3) :
    (∫ x in (D : Set V), fderiv ℝ f x (EuclideanSpace.single k 1)) = 0 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hm : MemSobolev f 1 2 D volume := hf.memSobolev_of_isBounded hb 2
  obtain ⟨u, hu⟩ := (hm.memSobolevMultiIndex (b := b)).exists_sobolevMultiIndex
  have hz := SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier
    ENNReal.ofNat_ne_top u hu hf.continuous.continuousOn hzero
  obtain ⟨θ, hθ, hθone, hθsupport, _⟩ :=
    hb.isCompact_closure.exists_contDiff_eqOn_one_hasCompactSupport isOpen_univ (subset_univ _)
  let φ : 𝓓((⊤ : Opens V), ℝ) := ⟨θ, hθ, hθsupport, subset_univ _⟩
  let du := weakDeriv u (MultiIndexLE.single k)
  have hweak := SobolevMultiIndexZero.hasWeakIteratedLineDerivOn_indicator hz k
  have hgreen :
      (∫ x : V, fderiv ℝ θ x (EuclideanSpace.single k 1) * (D : Set V).indicator (fn u) x) =
        -(∫ x : V, θ x * (D : Set V).indicator (⇑du) x) := by
    have hφ : (φ : V → ℝ) = θ := rfl
    have h := hweak.integral_smul_eq' φ
    rw [hφ] at h
    simpa only [b, EuclideanSpace.basisFun_toBasis_apply, iteratedFDeriv_one_apply,
      Matrix.cons_val_fin_one, pow_one, neg_smul, one_smul, smul_eq_mul, neg_one_mul, du] using h
  have hθderiv (x : V) (hx : x ∈ D) : fderiv ℝ θ x = 0 := by
    have he : θ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [D.isOpen.mem_nhds hx] with y hy
      exact hθone (subset_closure hy)
    exact ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq he).fderiv
  have hl (x : V) :
      fderiv ℝ θ x (EuclideanSpace.single k 1) * (D : Set V).indicator (fn u) x = 0 := by
    by_cases hx : x ∈ (D : Set V)
    · rw [hθderiv x hx, zero_apply, zero_mul]
    · rw [indicator_of_notMem hx, mul_zero]
  have hr (x : V) : θ x * (D : Set V).indicator (⇑du) x = (D : Set V).indicator (⇑du) x := by
    by_cases hx : x ∈ (D : Set V)
    · rw [show θ x = 1 from hθone (subset_closure hx), one_mul]
    · rw [indicator_of_notMem hx, mul_zero]
  simp_rw [hl, hr, integral_zero, integral_indicator D.isOpen.measurableSet] at hgreen
  rw [← integral_congr_ae
    (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn D hf.contDiffOn hu k)]
  exact neg_eq_zero.mp hgreen.symm

private theorem integral_fderiv_eq_zero {D : Opens V}
    (hb : Bornology.IsBounded (D : Set V)) {f : V → ℝ} (hf : ContDiff ℝ 1 f)
    (hzero : EqOn f 0 (frontier (D : Set V))) (a : V) :
    (∫ x in (D : Set V), fderiv ℝ f x a) = 0 := by
  simp_rw [← sum_direction (a := a)]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_single_fderiv_eq_zero hb hf hzero, mul_zero]
    simp
  · intro k _
    have hc : Continuous (fun x => fderiv ℝ f x (EuclideanSpace.single k 1)) :=
      (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact ((hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
      subset_closure).const_mul (a k)

/-- The supporting tetrahedron and every other tetrahedron have zero integral
of the weak divergence of the interior bubble. -/
theorem stokesTetrahedronInteriorBubbleVelocity_integral_divergence (i j : I) (a : V) :
    (∫ x in K j, stokesDivergence Ω (stokesTetrahedronInteriorBubbleVelocity M i a).val x) = 0 := by
  by_cases h : i = j
  · subst j
    rw [integral_congr_ae (stokesTetrahedronInteriorBubbleVelocity_divergence_ae_eq M i a)]
    exact integral_fderiv_eq_zero (cell_bounded M i) (localBubble_contDiff M i)
      (localBubble_zero_on_frontier M i) a
  · rw [integral_congr_ae (stokesTetrahedronInteriorBubbleVelocity_divergence_ae_zero M i j h a),
      Pi.zero_def, integral_zero]

private theorem affinePressure_hasFDerivAt (x₀ : V) (c : ℝ) (L : V →L[ℝ] ℝ) (x : V) :
    HasFDerivAt (fun y => c + L (y - x₀)) L x := by
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
    (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)).const_add c

private theorem affinePressure_contDiff (x₀ : V) (c : ℝ) (L : V →L[ℝ] ℝ) :
    ContDiff ℝ 1 (fun x => c + L (x - x₀)) :=
  contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))

omit [Finite I] in
private theorem affinePressure_memLp (i : I) (c : ℝ) (L : V →L[ℝ] ℝ) :
    MemLp (fun x => c + L (x - M.origin i)) 2 (volume.restrict (K i)) :=
  Continuous.memLp_restrict_of_isCompact_closure (cell_bounded M i).isCompact_closure
    (affinePressure_contDiff (M.origin i) c L).continuous

/-- A physical affine pressure on one tetrahedron, extended by zero in $L^2(\Omega)$. -/
def stokesTetrahedronAffineCellPressure (i : I) (c : ℝ) (L : V →L[ℝ] ℝ) : StokesPressure Ω :=
  stokesCellPressureExtension (tetrahedronStokesPartition M) i
    (fun x => c + L (x - M.origin i)) (affinePressure_memLp M i c L)

/-- The local affine pressure has its zero extension as a volume representative. -/
theorem stokesTetrahedronAffineCellPressure_ae_eq (i : I) (c : ℝ) (L : V →L[ℝ] ℝ) :
    (stokesTetrahedronAffineCellPressure M i c L : V → ℝ) =ᵐ[volume.restrict (Ω : Set V)]
      (K i).indicator (fun x => c + L (x - M.origin i)) :=
  stokesCellPressureExtension_ae _ _ _ _

omit [Finite I] in
private theorem integral_affine_mul_bubble_fderiv (i : I) (c : ℝ) (L : V →L[ℝ] ℝ) (a : V) :
    (∫ x in K i, (c + L (x - M.origin i)) *
      fderiv ℝ (stokesTetrahedronLocalInteriorBubble M i) x a) =
        -((32 / 105) * volume.real (K i) * L a) := by
  let q := fun x => c + L (x - M.origin i)
  let b := stokesTetrahedronLocalInteriorBubble M i
  have hq : ContDiff ℝ 1 q := affinePressure_contDiff _ _ _
  have hb : ContDiff ℝ 1 b := localBubble_contDiff M i
  have hzero : EqOn (fun x => q x * b x) 0 (frontier (K i)) := by
    intro x hx
    change q x * b x = 0
    rw [show b x = 0 from localBubble_zero_on_frontier M i hx, mul_zero]
  have hparts (x : V) :
      fderiv ℝ (fun y => q y * b y) x a = q x * fderiv ℝ b x a + L a * b x := by
    have hL : fderiv ℝ q x = L := (affinePressure_hasFDerivAt (M.origin i) c L x).fderiv
    rw [fderiv_fun_mul (hq.differentiable one_ne_zero x) (hb.differentiable one_ne_zero x), hL]
    simp only [add_apply, smul_apply, smul_eq_mul, mul_comm (b x) (L a)]
  have hdb : Continuous (fun x => fderiv ℝ b x a) :=
    (hb.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₁ : IntegrableOn (fun x => q x * fderiv ℝ b x a) (K i) :=
    ((hq.continuous.mul hdb).continuousOn.integrableOn_compact
      (cell_bounded M i).isCompact_closure).mono_set subset_closure
  have h₂ : IntegrableOn (fun x => L a * b x) (K i) :=
    ((continuous_const.mul hb.continuous).continuousOn.integrableOn_compact
      (cell_bounded M i).isCompact_closure).mono_set subset_closure
  have h := integral_fderiv_eq_zero (cell_bounded M i) (hq.mul hb) hzero a
  simp_rw [hparts] at h
  rw [integral_add h₁ h₂, integral_const_mul,
    show (∫ x in K i, b x) = (32 / 105) * volume.real (K i) from
      stokesTetrahedronLocalInteriorBubble_integral M i] at h
  linarith only [h, mul_comm (L a) (32 / 105 * volume.real (K i))]

/-- The pressure–divergence pairing is $-32/105$ times the cell volume and the
affine pressure derivative in the amplitude direction. The form $b$ in (3.101)
of [elman2014finite] uses the opposite sign. -/
theorem stokesPressureForm_tetrahedronAffinePressure_interiorBubble (i : I)
    (c : ℝ) (L : V →L[ℝ] ℝ) (a : V) :
    stokesPressureForm Ω (stokesTetrahedronAffineCellPressure M i c L)
      (stokesTetrahedronInteriorBubbleVelocity M i a).val =
        -((32 / 105) * volume.real (K i) * L a) := by
  rw [stokesTetrahedronAffineCellPressure, stokesPressureForm_cellExtension]
  have h := (stokesTetrahedronInteriorBubbleVelocity_divergence_ae_eq M i a).mono
    fun x hx => congrArg ((c + L (x - M.origin i)) * ·) hx
  exact (integral_congr_ae h).trans (integral_affine_mul_bubble_fderiv M i c L a)

/-- A cell-affine pressure pairs to zero with an interior bubble on a different cell. -/
theorem stokesPressureForm_tetrahedronAffinePressure_interiorBubble_of_ne (i j : I) (hij : i ≠ j)
    (c : ℝ) (L : V →L[ℝ] ℝ) (a : V) :
    stokesPressureForm Ω (stokesTetrahedronAffineCellPressure M j c L)
      (stokesTetrahedronInteriorBubbleVelocity M i a).val = 0 := by
  rw [stokesTetrahedronAffineCellPressure, stokesPressureForm_cellExtension]
  have h := (stokesTetrahedronInteriorBubbleVelocity_divergence_ae_zero M i j hij a).mono
    fun x hx => congrArg ((c + L (x - M.origin j)) * ·) hx
  rw [integral_congr_ae h]
  simp

/-- The bubble depends only on the affine restriction of the pressure to its own
tetrahedron, with no condition on the pressure in the other cells. -/
theorem stokesPressureForm_tetrahedronInteriorBubble_of_ae_eq (i : I) (p : StokesPressure Ω)
    (c : ℝ) (L : V →L[ℝ] ℝ) (a : V)
    (hp : (p : V → ℝ) =ᵐ[volume.restrict (K i)] fun x => c + L (x - M.origin i)) :
    stokesPressureForm Ω p (stokesTetrahedronInteriorBubbleVelocity M i a).val =
      -((32 / 105) * volume.real (K i) * L a) := by
  classical
  let _ := Fintype.ofFinite I
  let u := (stokesTetrahedronInteriorBubbleVelocity M i a).val
  change inner ℝ p (stokesDivergence Ω u) = _
  rw [L2.inner_eq_integral_mul, (tetrahedronStokesPartition M).integral_mul_eq_sum,
    Finset.sum_eq_single i]
  · have hd := stokesTetrahedronInteriorBubbleVelocity_divergence_ae_eq M i a
    exact (integral_congr_ae (hp.mul hd)).trans (integral_affine_mul_bubble_fderiv M i c L a)
  · intro j _ hji
    have hd := stokesTetrahedronInteriorBubbleVelocity_divergence_ae_zero M i j hji.symm a
    have h := integral_congr_ae (hd.mono fun x hx => congrArg (p x * ·) hx)
    simpa using h
  · simp

/-- Pairing against the three interior amplitudes detects the linear part of a
cell-affine pressure. Its kernel consists of the cell constants. -/
theorem stokesTetrahedronAffineCellPressure_interiorBubble_kernel (i : I)
    (c : ℝ) (L : V →L[ℝ] ℝ) :
    (∀ a : V, stokesPressureForm Ω (stokesTetrahedronAffineCellPressure M i c L)
      (stokesTetrahedronInteriorBubbleVelocity M i a).val = 0) ↔ L = 0 := by
  have hvol : 0 < volume.real (K i) := by
    rw [cell_volume_real_eq]
    exact mul_pos (abs_pos.mpr (LinearEquiv.isUnit_det' (M.linear i).toLinearEquiv).ne_zero)
      (by norm_num)
  constructor
  · intro h
    ext a
    have he := h a
    rw [stokesPressureForm_tetrahedronAffinePressure_interiorBubble, neg_eq_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_pos (by norm_num) hvol).ne'
  · intro h a
    rw [stokesPressureForm_tetrahedronAffinePressure_interiorBubble, h, zero_apply, mul_zero,
      neg_zero]

/-! ### Velocity energy -/

omit [Finite I] in
private theorem localBubble_fderiv_affine (i : I) (x v : V) :
    fderiv ℝ (stokesTetrahedronLocalInteriorBubble M i) (M.linear i x + M.origin i) v =
      fderiv ℝ stokesTetrahedronReferenceInteriorBubble x ((M.linear i).symm v) := by
  let A := M.linear i
  let c := M.origin i
  let y := A x + c
  let G := fun z => A.symm (z - c)
  have hG : HasFDerivAt G A.symm.toContinuousLinearMap y :=
    (HasFDerivAt.comp (g := A.symm.toContinuousLinearMap) (f := fun z => z - c) y
      (A.symm.toContinuousLinearMap.hasFDerivAt (x := y - c))
      ((hasFDerivAt_id y).sub_const c)).congr_fderiv (ContinuousLinearMap.comp_id _)
  have hGy : G y = x := by
    dsimp only [G, y]
    rw [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  have h := (referenceBubble_contDiff.differentiable one_ne_zero (G y)).hasFDerivAt.comp y hG
  change fderiv ℝ (stokesTetrahedronReferenceInteriorBubble ∘ G) y v = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply, hGy]
  rfl

private theorem bubbleVelocity_weakDeriv_square (i : I) (a : V) (k l : Fin 3) :
    (∫ x in (Ω : Set V), (weakDeriv ((stokesTetrahedronInteriorBubbleVelocity M i a).val k)
      (MultiIndexLE.single l) x) ^ 2) = (a k) ^ 2 * ∫ x in K i,
        (fderiv ℝ (stokesTetrahedronLocalInteriorBubble M i) x
          (EuclideanSpace.single l 1)) ^ 2 := by
  classical
  let _ := Fintype.ofFinite I
  let d := weakDeriv ((stokesTetrahedronInteriorBubbleVelocity M i a).val k)
    (MultiIndexLE.single l)
  have hd : Integrable (fun x => d x ^ 2) (volume.restrict (Ω : Set V)) := by
    exact ((Lp.memLp d).integrable_mul (Lp.memLp d)).congr
      (Eventually.of_forall fun x => (pow_two (d x)).symm)
  calc
    (∫ x in (Ω : Set V), d x ^ 2) = ∑ j, ∫ x in K j, d x ^ 2 := by
      exact (congrArg (fun μ : Measure V => ∫ x, d x ^ 2 ∂μ)
        M.partition.volume_restrict_eq_sum).trans (integral_finsetSum_measure fun j _ =>
          hd.mono_measure (Measure.restrict_mono (M.cell_le j) le_rfl))
    _ = _ := by
      rw [Finset.sum_eq_single i]
      · have h := (bubbleVelocity_weakDeriv_on_piece M i i a k l).mono fun x hx =>
          congrArg (fun t : ℝ => t ^ 2) hx
        simp only [bubblePiece, ite_true, mul_pow] at h
        rw [integral_congr_ae h, integral_const_mul]
      · intro j _ hji
        have h := (bubbleVelocity_weakDeriv_on_piece M i j a k l).mono fun x hx =>
          congrArg (fun t : ℝ => t ^ 2) hx
        simpa [bubblePiece, hji] using integral_congr_ae h
      · simp

/-- The physical bubble's Stokes energy is the squared amplitude times the
reference derivative energy in the three inverse affine coordinate directions,
scaled by the absolute Jacobian determinant. -/
theorem stokesTetrahedronInteriorBubbleVelocity_energy (i : I) (a : V) :
    let u := (stokesTetrahedronInteriorBubbleVelocity M i a).val
    stokesVelocityForm Ω u u = ‖a‖ ^ 2 * (|LinearMap.det (M.linear i : V →ₗ[ℝ] V)| *
      ∫ x in (Kref : Set V), ∑ l : Fin 3, (fderiv ℝ stokesTetrahedronReferenceInteriorBubble x
        ((M.linear i).symm (EuclideanSpace.single l 1))) ^ 2) := by
  intro u
  let d := fun x : V => ∑ l : Fin 3,
    (fderiv ℝ (stokesTetrahedronLocalInteriorBubble M i) x (EuclideanSpace.single l 1)) ^ 2
  have hsum : stokesVelocityForm Ω u u = ‖a‖ ^ 2 * ∫ x in K i, d x := by
    rw [stokesVelocityForm_apply]
    simp_rw [Elliptic.dirichletForm_apply_inner, L2.inner_eq_integral_mul, ← pow_two]
    change (∑ k : Fin 3, ∑ l : Fin 3, ∫ x in (Ω : Set V), (weakDeriv
      ((stokesTetrahedronInteriorBubbleVelocity M i a).val k) (MultiIndexLE.single l) x) ^ 2) = _
    simp_rw [bubbleVelocity_weakDeriv_square, ← Finset.mul_sum]
    rw [← Finset.sum_mul, PiLp.norm_sq_eq_of_L2]
    simp_rw [Real.norm_eq_abs, sq_abs]
    congr 1
    unfold d
    rw [integral_finsetSum]
    intro l _
    have hc : Continuous (fun x =>
        fderiv ℝ (stokesTetrahedronLocalInteriorBubble M i) x (EuclideanSpace.single l 1)) :=
      ((localBubble_contDiff M i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact ((hc.pow 2).continuousOn.integrableOn_compact (cell_bounded M i).isCompact_closure)
      |>.mono_set subset_closure
  rw [hsum, integral_cell_pullback]
  simp only [d, localBubble_fderiv_affine]

/-- The physical energy is bounded by a fixed positive reference constant times
cell volume, the squared inverse chart norm, and the squared velocity amplitude. -/
theorem stokesTetrahedronInteriorBubbleVelocity_energy_le (i : I) (a : V) :
    let u := (stokesTetrahedronInteriorBubbleVelocity M i a).val
    let C := 18 * (1 +
      ∫ x in (Kref : Set V), ‖fderiv ℝ stokesTetrahedronReferenceInteriorBubble x‖ ^ 2)
    stokesVelocityForm Ω u u ≤ C * volume.real (K i) *
      ‖(M.linear i).symm.toContinuousLinearMap‖ ^ 2 * ‖a‖ ^ 2 := by
  intro u C
  let A := (M.linear i).symm.toContinuousLinearMap
  let D := fderiv ℝ stokesTetrahedronReferenceInteriorBubble
  let g := fun x : V => ∑ l : Fin 3, (D x (A (EuclideanSpace.single l 1))) ^ 2
  let h := fun x : V => ‖D x‖ ^ 2
  have hD : Continuous D := referenceBubble_contDiff.continuous_fderiv one_ne_zero
  have hg : Continuous g := continuous_finsetSum _ fun l _ =>
    (hD.clm_apply continuous_const).pow 2
  have hh : Continuous h := hD.norm.pow 2
  have hbound (x : V) : g x ≤ 3 * ‖A‖ ^ 2 * h x := by
    calc
      g x ≤ ∑ _l : Fin 3, ‖A‖ ^ 2 * h x := by
        refine Finset.sum_le_sum fun l _ => ?_
        have hv : ‖EuclideanSpace.single l (1 : ℝ)‖ = 1 := by simp
        have hA := A.le_opNorm (EuclideanSpace.single l (1 : ℝ))
        rw [hv, mul_one] at hA
        have hnorm := ((D x).le_opNorm (A (EuclideanSpace.single l 1))).trans
          (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        simpa only [Real.norm_eq_abs, sq_abs, mul_pow, h, mul_comm] using hsq
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hmono : (∫ x in (Kref : Set V), g x) ≤
      3 * ‖A‖ ^ 2 * ∫ x in (Kref : Set V), h x := by
    rw [← integral_const_mul]
    exact integral_mono
      ((hg.continuousOn.integrableOn_compact isBounded_referenceTetrahedron.isCompact_closure)
        |>.mono_set subset_closure)
      (((hh.continuousOn.integrableOn_compact isBounded_referenceTetrahedron.isCompact_closure)
        |>.mono_set subset_closure).const_mul _) hbound
  have hpos : 0 ≤ ‖a‖ ^ 2 * |LinearMap.det (M.linear i : V →ₗ[ℝ] V)| := by positivity
  have hm := mul_le_mul_of_nonneg_left hmono hpos
  change ‖a‖ ^ 2 * |LinearMap.det (M.linear i : V →ₗ[ℝ] V)| * (∫ x in (Kref : Set V), g x) ≤
    _ at hm
  rw [stokesTetrahedronInteriorBubbleVelocity_energy, ← mul_assoc]
  refine hm.trans ?_
  rw [cell_volume_real_eq]
  dsimp only [C, h, A, D]
  have hn : 0 ≤
      (∫ x in (Kref : Set V), ‖fderiv ℝ stokesTetrahedronReferenceInteriorBubble x‖ ^ 2) :=
    integral_nonneg fun _ => sq_nonneg _
  have hd : 0 ≤ |LinearMap.det (M.linear i : V →ₗ[ℝ] V)| := abs_nonneg _
  nlinarith only [mul_nonneg (mul_nonneg hd (sq_nonneg ‖(M.linear i).symm.toContinuousLinearMap‖))
    (sq_nonneg ‖a‖), hn]

end
end ElmanSilvesterWathen.Chapter03
