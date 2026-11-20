/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section03
import Numlib.LinearAlgebra.Matrix.Assembly
import Numlib.Geometry.Triangulation
import Numlib.Approximation.TriangleQuadrature
import Numlib.Approximation.Quadrature
import Mathlib.MeasureTheory.Integral.Pi
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.HarmonicPolynomial

/-!
# Elman, Silvester and Wathen, Section 1.4: Implementation aspects

The element implementation of the Poisson Galerkin method splits the volume and
Neumann integrals over the mesh and assembles the resulting local blocks by
connectivity [elman2014finite]. Essential coefficients are eliminated after assembly.
For affine triangles the gradient transformation uses the inverse of a constant
Jacobian, and degree-exact quadrature evaluates the transformed stiffness entries.
For bilinear quadrilaterals the determinant is affine in the reference coordinates.
On parallelograms the Jacobian is constant and the tensor Gauss rule is exact for
polynomial shape stiffness. For a general bilinear map the inverse Jacobian can
produce a rational stiffness integrand.

## Deviations from the source

* **Equations (1.38)–(1.45) and (1.48)–(1.51)** (reading). The source Jacobian is the
  transpose of the derivative matrix. The gradient inverse uses the signed determinant and the
  integration formula uses its absolute value.

## Not formalized

* The bilinear map is injective when the Jacobian is nonsingular on the reference cell.
  Deriving nonsingularity from the cyclic strictly convex vertex hypothesis remains pending.
* Neumann edge quadrature and verification of the assembly support hypotheses
  for global nodal bases remain pending.
-/

namespace ElmanSilvesterWathen.Chapter01

open MeasureTheory Set TopologicalSpace Matrix
open scoped InnerProductSpace Matrix Function

section Assembly

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {σ : Measure (FlowSpace n)}
  {E I : Type*} [Fintype E]

local notation "H" => SobolevEuclidean n 1 2 Ω

/-- Open cells and their Neumann portions give almost-everywhere disjoint finite covers of the
domain and of the Neumann measure. The shape of the cells can vary. -/
structure PoissonElementPartition (Ω : Opens (FlowSpace n)) (σ : Measure (FlowSpace n))
    (E : Type*) where
  cell : E → Opens (FlowSpace n)
  cell_le : ∀ e, cell e ≤ Ω
  volume_cover : (⋃ e, (cell e : Set (FlowSpace n))) =ᵐ[volume] (Ω : Set (FlowSpace n))
  volume_disjoint : Pairwise (AEDisjoint volume on fun e => (cell e : Set (FlowSpace n)))
  neumann : E → Set (FlowSpace n)
  neumann_subset_frontier : ∀ e, neumann e ⊆ frontier (cell e : Set (FlowSpace n))
  neumann_measurable : ∀ e, MeasurableSet (neumann e)
  neumann_cover : (⋃ e, neumann e) =ᵐ[σ] univ
  neumann_disjoint : Pairwise (AEDisjoint σ on neumann)

private theorem integral_partition {μ : Measure (FlowSpace n)} {s : E → Set (FlowSpace n)}
    {t : Set (FlowSpace n)} (hm : ∀ e, MeasurableSet (s e))
    (hsub : ∀ e, μ.restrict (s e) ≤ μ.restrict t)
    (hd : Pairwise (AEDisjoint μ on s)) (hc : (⋃ e, s e) =ᵐ[μ] t)
    {g : FlowSpace n → ℝ} (hg : Integrable g (μ.restrict t)) :
    (∫ x in t, g x ∂μ) = ∑ e, ∫ x in s e, g x ∂μ := by
  have he := (Measure.restrict_congr_set hc).symm.trans
    (Measure.restrict_iUnion_ae hd fun e => (hm e).nullMeasurableSet)
  rw [he, Measure.sum_fintype]
  exact integral_finsetSum_measure fun e _ => hg.mono_measure (hsub e)

private noncomputable def cellStiffness (M : PoissonElementPartition Ω σ E)
    (φ : I → H) (e : E) : Matrix I I ℝ :=
  Matrix.of fun i j => ∫ x in (M.cell e : Set (FlowSpace n)),
    ∑ a : Fin n, SobolevMultiIndex.weakDeriv (φ j) (MultiIndexLE.single a) x *
      SobolevMultiIndex.weakDeriv (φ i) (MultiIndexLE.single a) x

private noncomputable def cellLoad (M : PoissonElementPartition Ω σ E)
    (φ : I → H) (T : H →L[ℝ] Lp ℝ 2 σ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))) (g : Lp ℝ 2 σ) (e : E) : I → ℝ :=
  fun i => (∫ x in (M.cell e : Set (FlowSpace n)), f x * SobolevMultiIndex.fn (φ i) x) +
    ∫ x in M.neumann e, g x * T (φ i) x ∂σ

/-- **Equations (1.32)–(1.33)** of [elman2014finite]. The local stiffness block and load
vector use the restrictions of the indicated global basis functions to the cell and its
Neumann boundary portion. The local index type may depend on the element. -/
noncomputable def poissonElementData {K : E → Type*}
    (M : PoissonElementPartition Ω σ E) (φ : I → H) (ι : ∀ e, K e → I)
    (T : H →L[ℝ] Lp ℝ 2 σ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))) (g : Lp ℝ 2 σ) (e : E) :
    Matrix (K e) (K e) ℝ × (K e → ℝ) :=
  ((cellStiffness M φ e).submatrix (ι e) (ι e), cellLoad M φ T f g e ∘ ι e)

private theorem integrable_lp_mul {μ : Measure (FlowSpace n)} (u v : Lp ℝ 2 μ) :
    Integrable (fun x => u x * v x) μ := by
  simpa [RCLike.inner_apply] using L2.integrable_inner (𝕜 := ℝ) v u

private theorem stiffness_decompose (M : PoissonElementPartition Ω σ E) (φ : I → H) :
    (Elliptic.dirichletForm Ω).gramMatrix φ = ∑ e, cellStiffness M φ e := by
  ext i j
  rw [SesqForm.gramMatrix_apply, Elliptic.dirichletForm_apply, Matrix.sum_apply]
  exact integral_partition (fun e => (M.cell e).isOpen.measurableSet)
    (fun e => Measure.restrict_mono (M.cell_le e) le_rfl) M.volume_disjoint M.volume_cover
    (integrable_finsetSum _ fun a _ => integrable_lp_mul
      (SobolevMultiIndex.weakDeriv (φ j) (MultiIndexLE.single a))
      (SobolevMultiIndex.weakDeriv (φ i) (MultiIndexLE.single a)))

private theorem load_decompose (M : PoissonElementPartition Ω σ E) (φ : I → H)
    (T : H →L[ℝ] Lp ℝ 2 σ) (f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))) (g : Lp ℝ 2 σ) :
    (fun i => poissonLoad T f g (φ i)) = ∑ e, cellLoad M φ T f g e := by
  funext i
  simp only [Finset.sum_apply, cellLoad, Finset.sum_add_distrib]
  change Elliptic.load Ω f (φ i) + ⟪g, T (φ i)⟫_ℝ = _
  rw [Elliptic.load_apply, L2.inner_eq_integral_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact integral_partition (fun e => (M.cell e).isOpen.measurableSet)
      (fun e => Measure.restrict_mono (M.cell_le e) le_rfl) M.volume_disjoint M.volume_cover
      (integrable_lp_mul f (SobolevMultiIndex.weakDeriv (φ i) 0))
  · simpa using integral_partition M.neumann_measurable
      (fun e => Measure.restrict_mono (subset_univ _) le_rfl) M.neumann_disjoint
      M.neumann_cover (by simpa using integrable_lp_mul g (T (φ i)))

omit [Fintype E] in
private theorem derivative_zero_on_cell (M : PoissonElementPartition Ω σ E) (e : E) (u : H)
    (hu : SobolevMultiIndex.fn u =ᵐ[volume.restrict (M.cell e : Set (FlowSpace n))] 0)
    (a : Fin n) :
    (SobolevMultiIndex.weakDeriv u (MultiIndexLE.single a) : FlowSpace n → ℝ) =ᵐ[
      volume.restrict (M.cell e : Set (FlowSpace n))] 0 := by
  let R := SobolevMultiIndex.restrictL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    1 2 volume (M.cell_le e)
  have hR : R u = 0 := SobolevMultiIndex.ext_of_fn_ae_eq
    (((SobolevMultiIndex.fn_restrictL (M.cell_le e) u).trans hu).trans
      SobolevMultiIndex.fn_zero.symm)
  have hd := SobolevMultiIndex.weakDeriv_restrictL (M.cell_le e) u (MultiIndexLE.single a)
  change (SobolevMultiIndex.weakDeriv (R u) (MultiIndexLE.single a) : FlowSpace n → ℝ) =ᵐ[_] _ at hd
  rw [hR] at hd
  change (↑((SobolevMultiIndex.weakDerivL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    1 2 (M.cell e) volume (MultiIndexLE.single a)) 0) : FlowSpace n → ℝ) =ᵐ[_] _ at hd
  rw [map_zero] at hd
  exact hd.symm.trans (Lp.coeFn_zero _ _ _)

omit [Fintype E] in
private theorem cellStiffness_eq_zero (M : PoissonElementPartition Ω σ E) (φ : I → H)
    (e : E) (i j : I) (h : ∃ k, (k = i ∨ k = j) ∧
      SobolevMultiIndex.fn (φ k) =ᵐ[volume.restrict (M.cell e : Set (FlowSpace n))] 0) :
    cellStiffness M φ e i j = 0 := by
  obtain ⟨k, hk, hz⟩ := h
  have ha := ae_all_iff.mpr (derivative_zero_on_cell M e (φ k) hz)
  change (∫ x in (M.cell e : Set (FlowSpace n)), _) = 0
  rw [← integral_zero (μ := volume.restrict (M.cell e : Set (FlowSpace n))) (G := ℝ)]
  refine integral_congr_ae ?_
  filter_upwards [ha] with x hx
  rcases hk with rfl | rfl
  · simp [hx]
  · simp [hx]

omit [Fintype E] in
private theorem cellLoad_eq_zero (M : PoissonElementPartition Ω σ E) (φ : I → H)
    (T : H →L[ℝ] Lp ℝ 2 σ) (f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))) (g : Lp ℝ 2 σ)
    (e : E) (i : I)
    (hφ : SobolevMultiIndex.fn (φ i) =ᵐ[volume.restrict (M.cell e : Set (FlowSpace n))] 0)
    (hT : (T (φ i) : FlowSpace n → ℝ) =ᵐ[σ.restrict (M.neumann e)] 0) :
    cellLoad M φ T f g e i = 0 := by
  have h₁ : (∫ x in (M.cell e : Set (FlowSpace n)), f x * SobolevMultiIndex.fn (φ i) x) = 0 := by
    rw [← integral_zero (μ := volume.restrict (M.cell e : Set (FlowSpace n))) (G := ℝ)]
    exact integral_congr_ae (hφ.mono fun x hx => by simp [hx])
  have h₂ : (∫ x in M.neumann e, g x * T (φ i) x ∂σ) = 0 := by
    rw [← integral_zero (μ := σ.restrict (M.neumann e)) (G := ℝ)]
    exact integral_congr_ae (hT.mono fun x hx => by simp [hx])
  simp [cellLoad, h₁, h₂]

private theorem scatter_restrict {K : Type*} [Fintype K] [DecidableEq I]
    (ι : K → I) (hι : Function.Injective ι) (b : I → ℝ) (hb : ∀ i ∉ Set.range ι, b i = 0) :
    (connectivity ι : Matrix I K ℝ) *ᵥ (b ∘ ι) = b := by
  classical
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨p, rfl⟩ := hi
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      simp [show ι p ≠ ι q from fun h => hq (hι h).symm]
    · simp
  · rw [hb i hi]
    exact Finset.sum_eq_zero fun p _ => by
      have hn : i ≠ ι p := fun h => hi ⟨p, h.symm⟩
      simp [connectivity, hn]

/-- **Section 1.4.3** of [elman2014finite]. The full stiffness matrix and source vector
are the sum of the scattered element blocks and local source vectors. Volume and trace
support of the basis are stated with respect to the corresponding local measures. -/
theorem assemblePoissonGalerkin {K : E → Type*} [∀ e, Fintype (K e)] [DecidableEq I]
    (M : PoissonElementPartition Ω σ E) (φ : I → H) (ι : ∀ e, K e → I)
    (hι : ∀ e, Function.Injective (ι e))
    (T : H →L[ℝ] Lp ℝ 2 σ) (f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))) (g : Lp ℝ 2 σ)
    (hφ : ∀ e i, i ∉ Set.range (ι e) →
      SobolevMultiIndex.fn (φ i) =ᵐ[volume.restrict (M.cell e : Set (FlowSpace n))] 0)
    (hT : ∀ e i, i ∉ Set.range (ι e) → (T (φ i) : FlowSpace n → ℝ) =ᵐ[σ.restrict (M.neumann e)] 0) :
    (Elliptic.dirichletForm Ω).gramMatrix φ =
      (∑ e, (connectivity (ι e) : Matrix I (K e) ℝ) * (poissonElementData M φ ι T f g e).1 *
        (connectivity (ι e) : Matrix I (K e) ℝ)ᵀ) ∧
    (fun i => poissonLoad T f g (φ i)) =
      ∑ e, (connectivity (ι e) : Matrix I (K e) ℝ) *ᵥ (poissonElementData M φ ι T f g e).2 := by
  constructor
  · rw [stiffness_decompose M φ]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact (connectivity_mul_submatrix_mul_transpose (hι e)
      (fun i j hij => cellStiffness_eq_zero M φ e i j (hij.elim
        (fun hi => ⟨i, Or.inl rfl, hφ e i hi⟩) (fun hj => ⟨j, Or.inr rfl, hφ e j hj⟩)))).symm
  · rw [load_decompose M φ T f g]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact (scatter_restrict (ι e) (hι e) (cellLoad M φ T f g e)
      (fun i hi => cellLoad_eq_zero M φ T f g e i (hφ e i hi) (hT e i hi))).symm

/-- A triangulation supplies the volume-cell part of an element partition. Its Neumann
pieces are a measurable, almost-everywhere disjoint cover for the prescribed Neumann measure. -/
def PoissonElementPartition.ofTriangulation {Ω : Opens (FlowSpace 2)} {σ : Measure (FlowSpace 2)}
    (𝒯 : Triangulation Ω) (s : 𝒯.elems → Set (FlowSpace 2))
    (hs : ∀ e, s e ⊆ frontier (𝒯.K e)) (hm : ∀ e, MeasurableSet (s e)) (hc : (⋃ e, s e) =ᵐ[σ] univ)
    (hd : Pairwise (AEDisjoint σ on s)) : PoissonElementPartition Ω σ 𝒯.elems where
  cell := 𝒯.Kopens
  cell_le := 𝒯.Kopens_le
  volume_cover := 𝒯.ae_eq_iUnion_K
  volume_disjoint := 𝒯.pairwise_disjoint_K.aedisjoint
  neumann := s
  neumann_subset_frontier := hs
  neumann_measurable := hm
  neumann_cover := hc
  neumann_disjoint := hd

/-- Restriction of a Sobolev function to an open element. -/
noncomputable def poissonCellRestriction (M : PoissonElementPartition Ω σ E) (e : E) :
    H →L[ℝ] SobolevEuclidean n 1 2 (M.cell e) :=
  SobolevMultiIndex.restrictL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 1 2 volume (M.cell_le e)

omit [Fintype E] in
/-- **Equations (1.30)–(1.31)** of [elman2014finite]. The expansion on an element is
the sum of the restricted basis functions with their gathered global coefficients. -/
theorem poissonElementExpansion [Fintype I] {K : Type*} [Fintype K]
    (M : PoissonElementPartition Ω σ E) (e : E) (φ : I → H) (ι : K → I)
    (hι : Function.Injective ι) (ξ : I → ℝ)
    (hφ : ∀ i ∉ Set.range ι,
      SobolevMultiIndex.fn (φ i) =ᵐ[volume.restrict (M.cell e : Set (FlowSpace n))] 0) :
    poissonCellRestriction M e (∑ i, ξ i • φ i) =
      ∑ p : K, ξ (ι p) • poissonCellRestriction M e (φ (ι p)) := by
  classical
  rw [map_sum]
  simp only [map_smul]
  have he : (∑ i ∈ (Finset.univ : Finset K).image ι,
      ξ i • poissonCellRestriction M e (φ i)) =
        ∑ p : K, ξ (ι p) • poissonCellRestriction M e (φ (ι p)) :=
    Finset.sum_image hι.injOn
  rw [← he]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  have hi' : i ∉ Set.range ι := by simpa using hi
  have hz : poissonCellRestriction M e (φ i) = 0 :=
    SobolevMultiIndex.ext_of_fn_ae_eq
      (((SobolevMultiIndex.fn_restrictL (M.cell_le e) (φ i)).trans (hφ i hi')).trans
        SobolevMultiIndex.fn_zero.symm)
  rw [hz, smul_zero]

omit [Fintype E] in
/-- A stiffness entry vanishes if its two indices share no element. -/
theorem poissonStiffnessEntry_eq_zero_of_no_common_cell [Finite E] {K : E → Type*}
    (M : PoissonElementPartition Ω σ E) (φ : I → H) (ι : ∀ e, K e → I)
    (hφ : ∀ e i, i ∉ Set.range (ι e) →
      SobolevMultiIndex.fn (φ i) =ᵐ[volume.restrict (M.cell e : Set (FlowSpace n))] 0)
    (i j : I) (h : ∀ e, i ∉ Set.range (ι e) ∨ j ∉ Set.range (ι e)) :
    (Elliptic.dirichletForm Ω).gramMatrix φ i j = 0 := by
  let _ := Fintype.ofFinite E
  rw [stiffness_decompose M φ, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun e _ =>
    cellStiffness_eq_zero M φ e i j ((h e).elim
      (fun hi => ⟨i, Or.inl rfl, hφ e i hi⟩) (fun hj => ⟨j, Or.inr rfl, hφ e j hj⟩))

end Assembly


/-- **Section 1.4.3** of [elman2014finite]. Prescribing the essential coefficients $d$
in the full system and keeping its free equations gives the free block with the correction
$-A_{FD}d$ on the right-hand side. -/
theorem poissonEssentialElimination {F D : Type*} [Fintype F] [Fintype D]
    (A : Matrix (F ⊕ D) (F ⊕ D) ℝ) (b : F ⊕ D → ℝ) (u : F → ℝ) (d : D → ℝ) :
    (∀ i : F, (A *ᵥ Sum.elim u d) (Sum.inl i) = b (Sum.inl i)) ↔
      A.submatrix Sum.inl Sum.inl *ᵥ u =
        (fun i => b (Sum.inl i)) - A.submatrix Sum.inl Sum.inr *ᵥ d := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.submatrix_apply, Pi.sub_apply]
  exact eq_sub_iff_add_eq.symm

/-! ### Affine triangles -/

section Triangle

open EuclideanSpace

local notation "V" => FlowSpace 2

/-- **Equation (1.38)** of [elman2014finite]. The source's Jacobian has one row for each
reference coordinate direction, so it is the transpose of the derivative matrix. -/
def triangleJacobian (A B C : V) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![B 0 - A 0, B 1 - A 1; C 0 - A 0, C 1 - A 1]

/-- **Equations (1.34)–(1.36)** of [elman2014finite]. The element map interpolates the
three vertices with the reference barycentric shape functions. -/
theorem triangleAffine_eq_barycentric (A B C x : V) :
    triangleAffine A B C x = ∑ i : Fin 3, baryCoord i x • (![A, B, C] i) := by
  rw [Fin.sum_univ_three]
  simp [triangleAffine, baryCoord]
  module

private theorem triangleJacobian_transpose_toLin (A B C : V) :
    (triangleJacobian A B C)ᵀ.toEuclideanLin = spanLinear (B - A) (C - A) := by
  ext x i
  fin_cases i <;>
    simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      spanLinear_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      triangleJacobian] <;> ring

/-- The affine element map has the constant derivative given by the transpose of the
source's Jacobian. -/
theorem triangleElementJacobian (A B C x : V) :
    HasFDerivAt (triangleAffine A B C)
      ((triangleJacobian A B C)ᵀ.toEuclideanLin.toContinuousLinearMap) x := by
  rw [triangleJacobian_transpose_toLin]
  have he : triangleAffine A B C = fun y => spanLinear (B - A) (C - A) y + A := by
    funext y
    rw [triangleAffine, spanLinear_apply]
    abel
  rw [he]
  exact ((spanLinear (B - A) (C - A)).toContinuousLinearMap.hasFDerivAt (x := x)).add_const A

/-- The signed Jacobian determinant is the oriented double area. -/
theorem triangleJacobian_det (A B C : V) :
    (triangleJacobian A B C).det =
      (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) := by
  simp [triangleJacobian, Matrix.det_fin_two]

/-- **Equation (1.41)** of [elman2014finite]. The inverse uses the signed determinant in
the denominator. Positive orientation gives the denominator printed in the source. -/
theorem triangleJacobian_inv (A B C : V) :
    (triangleJacobian A B C)⁻¹ =
      (triangleJacobian A B C).det⁻¹ •
        !![C 1 - A 1, A 1 - B 1; A 0 - C 0, B 0 - A 0] := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triangleJacobian, neg_sub]

/-- **Equation (1.37)** of [elman2014finite]. Multiplying the physical gradient by the
source Jacobian gives the gradient of its pullback. -/
theorem triangleElement_gradient (A B C x : V) {u : V → ℝ}
    (hu : DifferentiableAt ℝ u (triangleAffine A B C x)) :
    gradient (u ∘ triangleAffine A B C) x =
      (triangleJacobian A B C).toEuclideanLin (gradient u (triangleAffine A B C x)) := by
  have hd := (hu.hasFDerivAt.comp x (triangleElementJacobian A B C x)).fderiv
  refine ext_inner_right ℝ fun y => ?_
  rw [inner_gradient_left, ← Matrix.toEuclideanLin_transpose_inner_right,
    inner_gradient_left, hd, ContinuousLinearMap.comp_apply]
  rfl

/-- **Equations (1.40) and (1.44)** of [elman2014finite]. Multiplication by the inverse
source Jacobian recovers the physical gradient from the reference gradient. -/
theorem triangleElement_gradient_inverse (A B C x : V) {u : V → ℝ}
    (hJ : (triangleJacobian A B C).det ≠ 0)
    (hu : DifferentiableAt ℝ u (triangleAffine A B C x)) :
    gradient u (triangleAffine A B C x) =
      (triangleJacobian A B C)⁻¹.toEuclideanLin (gradient (u ∘ triangleAffine A B C) x) := by
  rw [triangleElement_gradient A B C x hu, ← Matrix.toEuclideanLin_mul_apply,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJ), Matrix.toEuclideanLin_one,
    LinearMap.id_apply]

private theorem triangleJacobian_transpose_det (A B C : V) :
    LinearMap.det (triangleJacobian A B C)ᵀ.toEuclideanLin = (triangleJacobian A B C).det := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_transpose]

private theorem triangleJacobian_det_ne_zero (A B C : V)
    (h : LinearIndependent ℝ ![B - A, C - A]) : (triangleJacobian A B C).det ≠ 0 := by
  rw [← triangleJacobian_transpose_det, triangleJacobian_transpose_toLin]
  intro hz
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz)
    (LinearMap.ker_eq_bot.mpr (spanLinear_injective h))

private theorem triangle_integral_image (A B C : V)
    (h : LinearIndependent ℝ ![B - A, C - A]) {s : Set V}
    (hs : MeasurableSet s) (g : V → ℝ) :
    (∫ x in triangleAffine A B C '' s, g x) =
      |(triangleJacobian A B C).det| * ∫ x in s, g (triangleAffine A B C x) := by
  have hinj : Function.Injective (triangleAffine A B C) := by
    rw [triangleAffine_eq A B C h]
    exact fun x y hxy => (triangleEquiv A B C h).injective (add_right_cancel hxy)
  have hd : ∀ x ∈ s, HasFDerivWithinAt (triangleAffine A B C)
      (triangleJacobian A B C)ᵀ.toEuclideanLin.toContinuousLinearMap s x :=
    fun x _ => (triangleElementJacobian A B C x).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hd hinj.injOn]
  simp only [LinearMap.det_toContinuousLinearMap, triangleJacobian_transpose_det, smul_eq_mul,
    integral_const_mul]

/-- **Equation (1.39)** of [elman2014finite]. The absolute Jacobian determinant is twice the
Lebesgue area of the physical triangle. -/
theorem triangleJacobian_area (A B C : V) (h : LinearIndependent ℝ ![B - A, C - A]) :
    |(triangleJacobian A B C).det| = 2 * volume.real (closedTriangle A B C) := by
  have href : volume closedReferenceTriangle = ENNReal.ofReal (1 / 2) := by
    rw [show closedReferenceTriangle = WithLp.ofLp ⁻¹' Quadrature.refTriangle from rfl,
      (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
        Quadrature.measurableSet_refTriangle.nullMeasurableSet,
      Quadrature.volume_refTriangle]
  have he := triangle_integral_image A B C h isCompact_closedReferenceTriangle.measurableSet
    (fun _ => (1 : ℝ))
  change (∫ x in closedTriangle A B C, (1 : ℝ)) = _ at he
  simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, href,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at he ⊢
  linarith

/-- **Equation (1.42)** of [elman2014finite]. The local volume stiffness pairing uses the
two transformed reference gradients and the absolute determinant as the area factor. -/
theorem triangleElement_stiffness (A B C : V) (h : LinearIndependent ℝ ![B - A, C - A])
    {u v : V → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    (∫ y in openTriangle A B C, ⟪gradient u y, gradient v y⟫_ℝ) =
      |(triangleJacobian A B C).det| * ∫ x in (referenceTriangle : Set V),
        ⟪(triangleJacobian A B C)⁻¹.toEuclideanLin (gradient (u ∘ triangleAffine A B C) x),
          (triangleJacobian A B C)⁻¹.toEuclideanLin (gradient (v ∘ triangleAffine A B C) x)⟫_ℝ := by
  rw [openTriangle_eq_image_triangleAffine,
    triangle_integral_image A B C h referenceTriangle.isOpen.measurableSet]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact congrArg₂ (inner ℝ)
    (triangleElement_gradient_inverse A B C x (triangleJacobian_det_ne_zero A B C h) (hu _))
    (triangleElement_gradient_inverse A B C x (triangleJacobian_det_ne_zero A B C h) (hv _))

end Triangle


/-! ### Polynomial quadrature on a triangle -/

section TriangleQuadrature

open MvPolynomial EuclideanSpace

local notation "P" => MvPolynomial (Fin 2) ℝ
local notation "V" => FlowSpace 2

/-- The polynomial giving component $i$ of a reference gradient transformed by the
constant matrix $M$. In a physical triangle, $M$ is the inverse of the source Jacobian. -/
noncomputable def triangleGradientPolynomial (M : Matrix (Fin 2) (Fin 2) ℝ)
    (p : P) (i : Fin 2) : P :=
  ∑ j, MvPolynomial.C (M i j) * pderiv j p

/-- Evaluating the gradient polynomial gives the corresponding transformed gradient component. -/
theorem eval_triangleGradientPolynomial (M : Matrix (Fin 2) (Fin 2) ℝ) (p : P)
    (x : V) (i : Fin 2) :
    eval (WithLp.ofLp x) (triangleGradientPolynomial M p i) =
      (M.toEuclideanLin (gradient (evalBasis (basisFun (Fin 2) ℝ).toBasis p) x)) i := by
  simp only [triangleGradientPolynomial, map_sum, map_mul, eval_C, Matrix.toEuclideanLin_apply,
    Matrix.mulVec, dotProduct, PiLp.toLp_apply, EuclideanSpace.gradient_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← basisFun_toBasis_apply, fderiv_evalBasis_apply_basis, evalBasis_basisFun]

/-- The reference stiffness polynomial is the dot product of the two transformed gradients. -/
noncomputable def triangleStiffnessPolynomial (M : Matrix (Fin 2) (Fin 2) ℝ)
    (p q : P) : P :=
  ∑ i, triangleGradientPolynomial M p i * triangleGradientPolynomial M q i

/-- The stiffness polynomial has degree at most $2(k-1)$ for two degree-$k$ shape
polynomials. This gives degree zero for linear shapes and degree two for quadratic shapes. -/
theorem totalDegree_triangleStiffnessPolynomial_le (M : Matrix (Fin 2) (Fin 2) ℝ)
    {p q : P} {k : ℕ} (hp : p.totalDegree ≤ k) (hq : q.totalDegree ≤ k) :
    (triangleStiffnessPolynomial M p q).totalDegree ≤ (k - 1) + (k - 1) := by
  have hgrad (r : P) (hr : r.totalDegree ≤ k) (i : Fin 2) :
      (triangleGradientPolynomial M r i).totalDegree ≤ k - 1 := by
    refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_pderiv_le j r).trans (Nat.sub_le_sub_right hr 1)
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  exact add_le_add (hgrad p hp i) (hgrad q hq i)

/-- **Section 1.4.1** of [elman2014finite]. A rule exact to degree $2(k-1)$ on the
reference triangle integrates the transformed stiffness pairing of degree-$k$ shapes
exactly. Multiplication by the absolute Jacobian determinant gives the cell scaling. -/
theorem triangleElementQuadrature {K : Type*} [Fintype K] {w : K → ℝ} {x : K → Fin 2 → ℝ}
    {k : ℕ} (h : Approximation.IsExactOn (volume.restrict Quadrature.refTriangle) w x
      ((k - 1) + (k - 1))) (M : Matrix (Fin 2) (Fin 2) ℝ)
    {p q : P} (hp : p.totalDegree ≤ k) (hq : q.totalDegree ≤ k) :
    (∫ y in Quadrature.refTriangle,
        ⟪M.toEuclideanLin (gradient (evalBasis (basisFun (Fin 2) ℝ).toBasis p) (WithLp.toLp 2 y)),
          M.toEuclideanLin
            (gradient (evalBasis (basisFun (Fin 2) ℝ).toBasis q) (WithLp.toLp 2 y))⟫_ℝ) =
      ∑ i, w i * eval (x i) (triangleStiffnessPolynomial M p q) := by
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
    (h _ (totalDegree_triangleStiffnessPolynomial_le M hp hq)).symm
  change inner ℝ _ _ = _
  rw [EuclideanSpace.real_inner_eq_sum, triangleStiffnessPolynomial, map_sum]
  simp only [map_mul, ← eval_triangleGradientPolynomial]

/-- A degree-$k$ reference shape times a degree-$r$ pulled-back source is integrated
exactly by a rule of degree at least $k+r$. -/
theorem triangleElementLoadQuadrature {K : Type*} [Fintype K] {w : K → ℝ}
    {x : K → Fin 2 → ℝ} {k r : ℕ}
    (h : Approximation.IsExactOn (volume.restrict Quadrature.refTriangle) w x (r + k))
    {p f : P} (hp : p.totalDegree ≤ k) (hf : f.totalDegree ≤ r) :
    (∫ y in Quadrature.refTriangle, eval y f * eval y p) =
      ∑ i, w i * (eval (x i) f * eval (x i) p) := by
  simpa only [map_mul] using (h (f * p) ((totalDegree_mul _ _).trans (add_le_add hf hp))).symm

private theorem referenceTriangle_ae_eq_closed :
    (referenceTriangle : Set V) =ᵐ[volume] closedReferenceTriangle := by
  have hmap : triangleAffine (0 : V) (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 1 1) = id := by
    funext x
    ext i
    fin_cases i <;> simp [triangleAffine, PiLp.add_apply, PiLp.smul_apply]
  have href : openTriangle (0 : V) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
      referenceTriangle := by
    rw [openTriangle_eq_image_triangleAffine, hmap, Set.image_id]
  rw [← closure_referenceTriangle_eq, MeasureTheory.ae_eq_set]
  refine ⟨by simp [Set.sdiff_eq_empty.mpr subset_closure], ?_⟩
  have hfront : frontier (referenceTriangle : Set V) =
      closure (referenceTriangle : Set V) \ (referenceTriangle : Set V) := by
    unfold frontier
    rw [referenceTriangle.isOpen.interior_eq]
  rw [← hfront, ← href]
  exact volume_frontier_openTriangle _ _ _

private theorem integral_referenceTriangle_coordinates (g : V → ℝ) :
    (∫ x in (referenceTriangle : Set V), g x) =
      ∫ y in Quadrature.refTriangle, g (WithLp.toLp 2 y) := by
  rw [Measure.restrict_congr_set referenceTriangle_ae_eq_closed]
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  exact (PiLp.volume_preserving_ofLp (Fin 2)).setIntegral_preimage_emb e.measurableEmbedding
    (fun y => g (WithLp.toLp 2 y)) Quadrature.refTriangle

/-- A physical shape on a nondegenerate affine triangle evaluates its reference polynomial
at the inverse element coordinates. -/
noncomputable def triangleMappedPolynomial (A B C : V)
    (h : LinearIndependent ℝ ![B - A, C - A]) (p : P) (y : V) : ℝ :=
  evalBasis (basisFun (Fin 2) ℝ).toBasis p ((triangleEquiv A B C h).symm (y - A))

private theorem triangleMappedPolynomial_differentiable (A B C : V)
    (h : LinearIndependent ℝ ![B - A, C - A]) (p : P) :
    Differentiable ℝ (triangleMappedPolynomial A B C h p) :=
  ((contDiff_evalBasis _ p).differentiable (by simp)).comp
    ((triangleEquiv A B C h).symm.differentiable.comp (differentiable_id.sub_const A))

private theorem triangleMappedPolynomial_pullback (A B C : V)
    (h : LinearIndependent ℝ ![B - A, C - A]) (p : P) :
    triangleMappedPolynomial A B C h p ∘ triangleAffine A B C =
      evalBasis (basisFun (Fin 2) ℝ).toBasis p := by
  funext x
  change evalBasis _ p ((triangleEquiv A B C h).symm (triangleAffine A B C x - A)) = _
  rw [triangleAffine_eq A B C h]
  change evalBasis _ p ((triangleEquiv A B C h).symm (triangleEquiv A B C h x + A - A)) = _
  rw [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]

/-- **Equations (1.42)–(1.45)** of [elman2014finite]. A degree-exact reference rule
gives the physical stiffness entry of the mapped shape polynomials after scaling by
the absolute Jacobian determinant. -/
theorem triangleElementStiffnessQuadrature {K : Type*} [Fintype K]
    {w : K → ℝ} {x : K → Fin 2 → ℝ} {k : ℕ}
    (hQ : Approximation.IsExactOn (volume.restrict Quadrature.refTriangle) w x
      ((k - 1) + (k - 1))) (A B C : V) (h : LinearIndependent ℝ ![B - A, C - A])
    {p q : P} (hp : p.totalDegree ≤ k) (hq : q.totalDegree ≤ k) :
    (∫ y in openTriangle A B C,
      ⟪gradient (triangleMappedPolynomial A B C h p) y,
        gradient (triangleMappedPolynomial A B C h q) y⟫_ℝ) =
      |(triangleJacobian A B C).det| *
        ∑ i, w i * eval (x i) (triangleStiffnessPolynomial (triangleJacobian A B C)⁻¹ p q) := by
  rw [triangleElement_stiffness A B C h (triangleMappedPolynomial_differentiable A B C h p)
    (triangleMappedPolynomial_differentiable A B C h q),
    triangleMappedPolynomial_pullback A B C h p, triangleMappedPolynomial_pullback A B C h q,
    integral_referenceTriangle_coordinates, triangleElementQuadrature hQ _ hp hq]

/-- The three edge midpoints with weight $1/6$ integrate the physical stiffness
entry of two quadratic nodal shapes after scaling by the absolute determinant. -/
theorem triangleP2Stiffness_midpoint (A B C : V) (h : LinearIndependent ℝ ![B - A, C - A])
    (i j : Approximation.SimplexLagrange.P2Index 2) :
    let p := Approximation.SimplexLagrange.p2Shape i
    let q := Approximation.SimplexLagrange.p2Shape j
    let x : Fin 3 → Fin 2 → ℝ := ![![1 / 2, 0], ![0, 1 / 2], ![1 / 2, 1 / 2]]
    (∫ y in openTriangle A B C,
      ⟪gradient (triangleMappedPolynomial A B C h p) y,
        gradient (triangleMappedPolynomial A B C h q) y⟫_ℝ) =
      |(triangleJacobian A B C).det| *
        ∑ a, (1 / 6 : ℝ) *
          eval (x a) (triangleStiffnessPolynomial (triangleJacobian A B C)⁻¹ p q) :=
  triangleElementStiffnessQuadrature (k := 2) Quadrature.isExactOn_edgeMidpoint A B C h
    (Approximation.SimplexLagrange.totalDegree_p2Shape i)
    (Approximation.SimplexLagrange.totalDegree_p2Shape j)

/-- A degree-exact reference rule integrates the physical volume load after
multiplication by the absolute Jacobian determinant. -/
theorem triangleVolumeLoadQuadrature {K : Type*} [Fintype K]
    {w : K → ℝ} {x : K → Fin 2 → ℝ} {k r : ℕ}
    (hQ : Approximation.IsExactOn (volume.restrict Quadrature.refTriangle) w x (r + k))
    (A B C : V) (h : LinearIndependent ℝ ![B - A, C - A])
    {p f : P} (hp : p.totalDegree ≤ k) (hf : f.totalDegree ≤ r) :
    (∫ y in openTriangle A B C,
      triangleMappedPolynomial A B C h f y * triangleMappedPolynomial A B C h p y) =
      |(triangleJacobian A B C).det| * ∑ i, w i * (eval (x i) f * eval (x i) p) := by
  rw [openTriangle_eq_image_triangleAffine,
    triangle_integral_image A B C h referenceTriangle.isOpen.measurableSet,
    integral_referenceTriangle_coordinates, ← triangleElementLoadQuadrature hQ hp hf]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change ((triangleMappedPolynomial A B C h f ∘ triangleAffine A B C) (WithLp.toLp 2 y)) *
    ((triangleMappedPolynomial A B C h p ∘ triangleAffine A B C) (WithLp.toLp 2 y)) = _
  simp only [triangleMappedPolynomial_pullback, evalBasis_basisFun]

end TriangleQuadrature

/-! ### Bilinear quadrilateral maps -/

section Quadrilateral

open EuclideanSpace

local notation "V" => FlowSpace 2

/-- **Equations (1.46)–(1.47)** of [elman2014finite]. The element map interpolates the four
vertices with the bilinear reference shapes of §1.3. -/
noncomputable def quadrilateralElementMap (v : Fin 4 → V) (x : V) : V :=
  quadrilateralMap v (WithLp.ofLp x)

private noncomputable def quadrilateralCenter (v : Fin 4 → V) : V :=
  (1 / 4 : ℝ) • (v 0 + v 1 + v 2 + v 3)

private noncomputable def quadrilateralXiCoefficient (v : Fin 4 → V) : V :=
  (1 / 4 : ℝ) • (-v 0 + v 1 + v 2 - v 3)

private noncomputable def quadrilateralEtaCoefficient (v : Fin 4 → V) : V :=
  (1 / 4 : ℝ) • (-v 0 - v 1 + v 2 + v 3)

private noncomputable def quadrilateralMixedCoefficient (v : Fin 4 → V) : V :=
  (1 / 4 : ℝ) • (v 0 - v 1 + v 2 - v 3)

private theorem quadrilateralShape_euclidean (k : Fin 4) (x : V) :
    quadrilateralShape k (WithLp.ofLp x) =
      ![(x 0 - 1) * (x 1 - 1) / 4, -(x 0 + 1) * (x 1 - 1) / 4,
        (x 0 + 1) * (x 1 + 1) / 4, -(x 0 - 1) * (x 1 + 1) / 4] k := by
  have hx : (WithLp.ofLp x : Fin 2 → ℝ) = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  exact (congrArg (quadrilateralShape k) hx).trans (equation_1_26 k (x 0) (x 1))

/-- **Equations (1.46)–(1.47)** of [elman2014finite]. In each physical coordinate, the
map is the sum of the constant, linear and mixed terms obtained from the four vertices. -/
private theorem quadrilateralElementMap_expand (v : Fin 4 → V) (x : V) :
    quadrilateralElementMap v x =
      quadrilateralCenter v + x 0 • quadrilateralXiCoefficient v +
      x 1 • quadrilateralEtaCoefficient v + (x 0 * x 1) • quadrilateralMixedCoefficient v := by
  ext j
  simp [quadrilateralElementMap, quadrilateralMap, Fin.sum_univ_four, quadrilateralShape_euclidean,
    quadrilateralCenter, quadrilateralXiCoefficient, quadrilateralEtaCoefficient,
    quadrilateralMixedCoefficient, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Equation (1.48)** of [elman2014finite]. The rows of the source Jacobian are the
two reference directional derivatives. Each row depends affinely on the other coordinate. -/
noncomputable def quadrilateralJacobian (v : Fin 4 → V) (x : V) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    if i = 0 then quadrilateralXiCoefficient v j + x 1 * quadrilateralMixedCoefficient v j
    else quadrilateralEtaCoefficient v j + x 0 * quadrilateralMixedCoefficient v j

/-- The derivative of the bilinear geometry map is the transpose of the source Jacobian. -/
theorem quadrilateralElementJacobian (v : Fin 4 → V) (x : V) :
    HasFDerivAt (quadrilateralElementMap v)
      (quadrilateralJacobian v x)ᵀ.toEuclideanLin.toContinuousLinearMap x := by
  have hx := (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hy := (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).hasFDerivAt (x := x)
  have ha := hx.smul (hasFDerivAt_const (quadrilateralXiCoefficient v) x)
  have hb := hy.smul (hasFDerivAt_const (quadrilateralEtaCoefficient v) x)
  have hc := (hx.mul hy).smul (hasFDerivAt_const (quadrilateralMixedCoefficient v) x)
  have h := (((hasFDerivAt_const (quadrilateralCenter v) x).add ha).add hb).add hc
  rw [show quadrilateralElementMap v = _ from funext (quadrilateralElementMap_expand v)]
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro y
  ext j
  simp [quadrilateralJacobian, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Each Jacobian entry is the sum of vertex coordinates weighted by the corresponding
partial derivative of the four bilinear reference shapes. -/
theorem quadrilateralJacobian_apply (v : Fin 4 → V) (x : V) (i j : Fin 2) :
    quadrilateralJacobian v x i j =
      ∑ k : Fin 4, v k j * fderiv ℝ
        (fun y : V => quadrilateralShape k (WithLp.ofLp y)) x (EuclideanSpace.single i 1) := by
  have hs (k : Fin 4) :
      DifferentiableAt ℝ (fun y : V => quadrilateralShape k (WithLp.ofLp y)) x := by
    simp_rw [quadrilateralShape_euclidean]
    fin_cases k <;> simp <;> fun_prop
  have hsum :
      fderiv ℝ (fun y : V => ∑ k : Fin 4, v k j * quadrilateralShape k (WithLp.ofLp y)) x =
        ∑ k : Fin 4, v k j • fderiv ℝ
          (fun y : V => quadrilateralShape k (WithLp.ofLp y)) x := by
    rw [fderiv_fun_sum]
    · exact Finset.sum_congr rfl fun k _ => fderiv_const_mul (hs k) _
    · exact fun k _ => (hs k).const_mul _
  have hproj := ((EuclideanSpace.proj j : V →L[ℝ] ℝ).hasFDerivAt.comp x
    (quadrilateralElementJacobian v x)).fderiv
  have he : (⇑(EuclideanSpace.proj j) ∘ quadrilateralElementMap v) =
      fun y => ∑ k : Fin 4, v k j * quadrilateralShape k (WithLp.ofLp y) := by
    funext y
    simp [Function.comp_apply, quadrilateralElementMap, quadrilateralMap, mul_comm]
  rw [he, hsum] at hproj
  have happ := congrArg (fun D : V →L[ℝ] ℝ => D (EuclideanSpace.single i 1)) hproj
  have hsingle : (quadrilateralJacobian v x)ᵀ.toEuclideanLin
      (EuclideanSpace.single i 1) j = quadrilateralJacobian v x i j := by
    change ((quadrilateralJacobian v x)ᵀ.toEuclideanLin
      (WithLp.toLp 2 (Pi.single i 1))) j = _
    rw [Matrix.toEuclideanLin_toLp, Matrix.mulVec_single_one]
    rfl
  simpa [hsingle] using happ.symm

/-- **Problem 1.11** of [elman2014finite]. The signed Jacobian determinant is affine
in the two reference coordinates. The mixed term cancels. -/
theorem quadrilateralJacobian_det (v : Fin 4 → V) (x : V) :
    (quadrilateralJacobian v x).det = (quadrilateralJacobian v 0).det +
      x 0 * ((quadrilateralJacobian v (EuclideanSpace.single 0 1)).det -
        (quadrilateralJacobian v 0).det) +
      x 1 * ((quadrilateralJacobian v (EuclideanSpace.single 1 1)).det -
        (quadrilateralJacobian v 0).det) := by
  simp [quadrilateralJacobian, Matrix.det_fin_two]
  ring

/-- **Equation (1.49)** of [elman2014finite]. Gradient conversion uses the signed determinant
in the inverse. The absolute determinant is used for the measure change. -/
theorem quadrilateralJacobian_inv (v : Fin 4 → V) (x : V) :
    let J := quadrilateralJacobian v x
    J⁻¹ = J.det⁻¹ • !![J 1 1, -J 0 1; -J 1 0, J 0 0] := by
  dsimp only
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']

/-- The gradient of a pullback is obtained by multiplying the physical gradient by the
source Jacobian. -/
theorem quadrilateralElement_gradient (v : Fin 4 → V) (x : V) {u : V → ℝ}
    (hu : DifferentiableAt ℝ u (quadrilateralElementMap v x)) :
    gradient (u ∘ quadrilateralElementMap v) x =
      (quadrilateralJacobian v x).toEuclideanLin (gradient u (quadrilateralElementMap v x)) := by
  have hd := (hu.hasFDerivAt.comp x (quadrilateralElementJacobian v x)).fderiv
  refine ext_inner_right ℝ fun y => ?_
  rw [inner_gradient_left, ← Matrix.toEuclideanLin_transpose_inner_right,
    inner_gradient_left, hd, ContinuousLinearMap.comp_apply]
  rfl

/-- At a nonsingular point, the inverse source Jacobian recovers the physical gradient. -/
theorem quadrilateralElement_gradient_inverse (v : Fin 4 → V) (x : V) {u : V → ℝ}
    (hJ : (quadrilateralJacobian v x).det ≠ 0)
    (hu : DifferentiableAt ℝ u (quadrilateralElementMap v x)) :
    gradient u (quadrilateralElementMap v x) =
      (quadrilateralJacobian v x)⁻¹.toEuclideanLin
        (gradient (u ∘ quadrilateralElementMap v) x) := by
  rw [quadrilateralElement_gradient v x hu, ← Matrix.toEuclideanLin_mul_apply,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJ), Matrix.toEuclideanLin_one,
    LinearMap.id_apply]

private theorem quadrilateralMixedCoefficient_eq_zero (v : Fin 4 → V) (hv : v 0 + v 2 = v 1 + v 3) :
    quadrilateralMixedCoefficient v = 0 := by
  have he : v 0 - v 1 + v 2 - v 3 = v 0 + v 2 - (v 1 + v 3) := by abel
  rw [quadrilateralMixedCoefficient, he, hv, sub_self, smul_zero]

/-- **Problem 1.12** of [elman2014finite]. The Jacobian of a parallelogram is constant. -/
theorem quadrilateralJacobian_of_parallelogram (v : Fin 4 → V)
    (hv : v 0 + v 2 = v 1 + v 3) (x : V) :
    quadrilateralJacobian v x = quadrilateralJacobian v 0 := by
  ext i j
  simp [quadrilateralJacobian, quadrilateralMixedCoefficient_eq_zero v hv]

/-- **Problem 1.13** of [elman2014finite]. The source Jacobian of an axis-aligned
rectangle has diagonal entries equal to the two half-side lengths. -/
theorem quadrilateralJacobian_rectangle (o : V) (hₓ hᵧ : ℝ) (x : V) :
    quadrilateralJacobian
      ![o, o + EuclideanSpace.single 0 hₓ, o + EuclideanSpace.single 0 hₓ +
        EuclideanSpace.single 1 hᵧ, o + EuclideanSpace.single 1 hᵧ] x =
      !![hₓ / 2, 0; 0, hᵧ / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadrilateralJacobian, quadrilateralXiCoefficient, quadrilateralEtaCoefficient,
      quadrilateralMixedCoefficient, PiLp.add_apply, PiLp.sub_apply,
      PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- The reference domain corresponding to the square of §1.3 in the Euclidean coordinates
used for derivatives and area integrals. -/
def quadrilateralReferenceCell : Set V := WithLp.ofLp ⁻¹' quadrilateralReferenceSquare

/-- The physical element is the image of the reference square under its bilinear map. -/
noncomputable def quadrilateralCell (v : Fin 4 → V) : Set V :=
  quadrilateralElementMap v '' quadrilateralReferenceCell

private theorem quadrilateralReferenceSquare_eq_pi :
    quadrilateralReferenceSquare = Set.univ.pi (fun _ : Fin 2 => Icc (-1 : ℝ) 1) := by
  ext x
  constructor
  · intro hx
    exact Set.mem_pi.mpr fun i _ => hx i
  · intro hx i
    exact Set.mem_pi.mp hx i (Set.mem_univ i)

private theorem measurableSet_quadrilateralReferenceCell :
    MeasurableSet quadrilateralReferenceCell := by
  rw [quadrilateralReferenceCell, quadrilateralReferenceSquare_eq_pi]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurable

/-- **Equation (1.51)** of [elman2014finite]. An injective element map pulls back any
cell integral with the absolute Jacobian determinant. -/
theorem quadrilateralElement_integral (v : Fin 4 → V)
    (hinj : InjOn (quadrilateralElementMap v) quadrilateralReferenceCell) (g : V → ℝ) :
    (∫ y in quadrilateralCell v, g y) =
      ∫ x in quadrilateralReferenceCell,
        |(quadrilateralJacobian v x).det| * g (quadrilateralElementMap v x) := by
  have hd (x : V) (_ : x ∈ quadrilateralReferenceCell) :
      HasFDerivWithinAt (quadrilateralElementMap v)
        (quadrilateralJacobian v x)ᵀ.toEuclideanLin.toContinuousLinearMap
        quadrilateralReferenceCell x :=
    (quadrilateralElementJacobian v x).hasFDerivWithinAt
  rw [quadrilateralCell,
    integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_quadrilateralReferenceCell
      hd hinj]
  simp only [LinearMap.det_toContinuousLinearMap, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.det_toLin, Matrix.det_transpose, smul_eq_mul]

/-- **Equation (1.50)** of [elman2014finite]. On an injectively mapped nonsingular cell
the stiffness pairing pulls back to the transformed reference gradients. -/
theorem quadrilateralElement_stiffness (v : Fin 4 → V)
    (hinj : InjOn (quadrilateralElementMap v) quadrilateralReferenceCell)
    (hJ : ∀ x ∈ quadrilateralReferenceCell, (quadrilateralJacobian v x).det ≠ 0)
    {u w : V → ℝ} (hu : Differentiable ℝ u) (hw : Differentiable ℝ w) :
    (∫ y in quadrilateralCell v, ⟪gradient u y, gradient w y⟫_ℝ) =
      ∫ x in quadrilateralReferenceCell, |(quadrilateralJacobian v x).det| *
        ⟪(quadrilateralJacobian v x)⁻¹.toEuclideanLin (gradient (u ∘ quadrilateralElementMap v) x),
          (quadrilateralJacobian v x)⁻¹.toEuclideanLin
            (gradient (w ∘ quadrilateralElementMap v) x)⟫_ℝ := by
  rw [quadrilateralElement_integral v hinj]
  apply setIntegral_congr_fun measurableSet_quadrilateralReferenceCell
  intro x hx
  dsimp only
  rw [quadrilateralElement_gradient_inverse v x (hJ x hx) (hu _),
    quadrilateralElement_gradient_inverse v x (hJ x hx) (hw _)]

end Quadrilateral

/-! ### Tensor Gauss quadrature on the square -/

section QuadrilateralQuadrature

open MvPolynomial EuclideanSpace

local notation "V" => FlowSpace 2
local notation "P" => MvPolynomial (Fin 2) ℝ
local notation "μ" => OrthogonalPolynomial.legendreMeasure

local instance : IsFiniteMeasure μ := by
  unfold OrthogonalPolynomial.legendreMeasure
  infer_instance

/-- The tensor product of a one-dimensional Gauss rule with itself. For a mapped
load or stiffness entry the supplied integrand includes the absolute determinant. -/
noncomputable def quadrilateralGaussRule {m : ℕ} (w z : Fin m → ℝ)
    (g : (Fin 2 → ℝ) → ℝ) : ℝ :=
  ∑ a : Fin m × Fin m, w a.1 * w a.2 * g ![z a.1, z a.2]

/-- The tensor rule sums the integrand at each ordered pair of axis nodes, with
the product of the corresponding axis weights. -/
theorem quadrilateralGaussRule_apply {m : ℕ} (w z : Fin m → ℝ) (g : (Fin 2 → ℝ) → ℝ) :
    quadrilateralGaussRule w z g = ∑ i, ∑ j, w i * w j * g ![z i, z j] := by
  rw [quadrilateralGaussRule, Fintype.sum_prod_type]

private theorem quadrilateralReferenceSquare_measure :
    volume.restrict quadrilateralReferenceSquare = Measure.pi (fun _ : Fin 2 => μ) := by
  rw [quadrilateralReferenceSquare_eq_pi]
  change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)).restrict
    (Set.univ.pi fun _ => Icc (-1 : ℝ) 1) = _
  rw [Measure.restrict_pi_pi]
  simp only [OrthogonalPolynomial.legendreMeasure, restrict_Ioo_eq_restrict_Icc]

private theorem quadrilateralMonomial_gauss {m d : ℕ} {w z : Fin m → ℝ}
    (h : Quadrature.IsExactOnMeasure μ w z d) (e : Fin 2 →₀ ℕ)
    (he : ∀ i, e i ≤ d) :
    quadrilateralGaussRule w z (fun y => ∏ i, y i ^ e i) =
      ∫ y in quadrilateralReferenceSquare, ∏ i, y i ^ e i := by
  have hpow (i : Fin 2) : (∑ a, w a * z a ^ e i) = ∫ t, t ^ e i ∂μ := by
    have hd : ((Polynomial.X : Polynomial ℝ) ^ e i).degree ≤ d := by
      rw [Polynomial.degree_X_pow]
      exact_mod_cast he i
    simpa using h _ hd
  rw [quadrilateralReferenceSquare_measure,
    integral_fintype_prod_eq_prod (fun i t => t ^ e i), Fin.prod_univ_two,
    ← hpow 0, ← hpow 1, quadrilateralGaussRule_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Section 1.4.2** of [elman2014finite]. Tensoring an axis rule exact to degree $d$
integrates every square polynomial with degree at most $d$ in each coordinate. -/
theorem quadrilateralGaussRule_exact {m d : ℕ} {w z : Fin m → ℝ}
    (h : Quadrature.IsExactOnMeasure μ w z d) (p : P)
    (hp : ∀ i, p.degreeOf i ≤ d) :
    quadrilateralGaussRule w z (fun y => eval y p) =
      ∫ y in quadrilateralReferenceSquare, eval y p := by
  have hint (e : Fin 2 →₀ ℕ) :
      Integrable (fun y : Fin 2 → ℝ => ∏ i, y i ^ e i)
        (volume.restrict quadrilateralReferenceSquare) := by
    rw [quadrilateralReferenceSquare_measure]
    apply Integrable.fintype_prod (f := fun i (t : ℝ) => t ^ e i)
    intro i
    simpa using OrthogonalPolynomial.isWeight_legendreMeasure.integrable_eval
      ((Polynomial.X : Polynomial ℝ) ^ e i)
  conv_lhs => rw [MvPolynomial.as_sum p]
  conv_rhs => rw [MvPolynomial.as_sum p]
  simp only [quadrilateralGaussRule, map_sum, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rw [integral_finsetSum _ fun e _ => (hint e).const_mul _]
  simp only [integral_const_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← quadrilateralMonomial_gauss h e
    (fun i => (monomial_le_degreeOf i he).trans (hp i)), quadrilateralGaussRule, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The axis rules used in the tensor product exist with positive weights and distinct
interior nodes. A rule with $m+1$ nodes integrates through degree $2m+1$. -/
theorem exists_quadrilateralGaussAxis (m : ℕ) :
    ∃ z w : Fin (m + 1) → ℝ, Function.Injective z ∧ (∀ i, z i ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ i, 0 < w i) ∧ Quadrature.IsExactOnMeasure μ w z (2 * m + 1) := by
  obtain ⟨z, w, hz, hw, he⟩ :=
    Quadrature.exists_gauss OrthogonalPolynomial.isWeight_legendreMeasure (m + 1)
  have h : Quadrature.IsExactOnMeasure μ w z (2 * m + 1) := by
    apply Quadrature.isExactOnMeasure_iff_forall_degree_lt.mpr
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    exact he
  have hn := ((Quadrature.isExactOnMeasure_two_mul_add_one_iff
    OrthogonalPolynomial.isWeight_legendreMeasure hz w).mp h).1
  refine ⟨z, w, hz, fun i => ?_, hw, h⟩
  apply OrthogonalPolynomial.root_family_mem_Ioo OrthogonalPolynomial.isWeight_legendreMeasure
    OrthogonalPolynomial.legendreMeasure_compl_Icc
  rw [← hn]
  exact Lagrange.eval_nodal_at_node (Finset.mem_univ i)

private theorem degreeOf_pderiv_le_degreeOf (p : P) (i j : Fin 2) :
    (pderiv j p).degreeOf i ≤ p.degreeOf i := by
  rw [degreeOf_le_iff]
  intro e he
  have hm := monomial_le_degreeOf i (add_single_mem_support_of_mem_support_pderiv he)
  rw [Finsupp.add_apply] at hm
  exact (Nat.le_add_right _ _).trans hm

private theorem degreeOf_transformedGradient_le (M : Matrix (Fin 2) (Fin 2) ℝ)
    (p : P) (i j : Fin 2) :
    (triangleGradientPolynomial M p j).degreeOf i ≤ p.degreeOf i := by
  unfold triangleGradientPolynomial
  exact (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun a _ =>
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_pderiv_le_degreeOf p i a))

/-- The transformed stiffness polynomial on an affine cell has degree at most $2k$ in
each coordinate for two $Q_k$ shapes. Constant gradient mixing allows parallelograms. -/
theorem degreeOf_quadrilateralStiffnessPolynomial_le
    (M : Matrix (Fin 2) (Fin 2) ℝ) {p q : P} {k : ℕ}
    (hp : ∀ i, p.degreeOf i ≤ k) (hq : ∀ i, q.degreeOf i ≤ k) (i : Fin 2) :
    (triangleStiffnessPolynomial M p q).degreeOf i ≤ 2 * k := by
  unfold triangleStiffnessPolynomial
  rw [two_mul]
  exact (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ =>
    (degreeOf_mul_le _ _ _).trans (add_le_add
      ((degreeOf_transformedGradient_le M p i j).trans (hp i))
      ((degreeOf_transformedGradient_le M q i j).trans (hq i))))

private noncomputable def quadrilateralAxisPolynomial (i : Fin 2) (p : Polynomial ℝ) : P :=
  ∑ a ∈ p.support, monomial (Finsupp.single i a) (p.coeff a)

private theorem eval_quadrilateralAxisPolynomial (i : Fin 2) (p : Polynomial ℝ) (x : Fin 2 → ℝ) :
    eval x (quadrilateralAxisPolynomial i p) = p.eval (x i) := by
  rw [Polynomial.eval_eq_sum]
  simp [quadrilateralAxisPolynomial, MvPolynomial.eval_monomial, Finsupp.prod_single_index,
    Polynomial.sum]

private theorem degreeOf_quadrilateralAxisPolynomial (i j : Fin 2) (p : Polynomial ℝ) :
    (quadrilateralAxisPolynomial i p).degreeOf j ≤ if j = i then p.natDegree else 0 := by
  unfold quadrilateralAxisPolynomial
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [degreeOf_monomial_eq _ _ (Polynomial.mem_support_iff.mp ha)]
  by_cases h : j = i
  · subst j
    simpa using Polynomial.le_natDegree_of_mem_supp a ha
  · simp [h]

/-- The polynomial representing a square tensor Lagrange shape in reference coordinates.
The standard $Q_1$ and $Q_2$ shapes use `q1Axis` and `q2Axis` respectively. -/
noncomputable def quadrilateralTensorPolynomial {k : ℕ} (axis : Fin (k + 1) → ℝ)
    (a : Fin 2 → Fin (k + 1)) : P :=
  ∏ i, quadrilateralAxisPolynomial i (Lagrange.basis Finset.univ axis (a i))

@[simp]
theorem eval_quadrilateralTensorPolynomial {k : ℕ} (axis : Fin (k + 1) → ℝ)
    (a : Fin 2 → Fin (k + 1)) (x : Fin 2 → ℝ) :
    eval x (quadrilateralTensorPolynomial axis a) =
      Approximation.TensorLagrange.shape axis a x := by
  simp [quadrilateralTensorPolynomial, Approximation.TensorLagrange.shape,
    eval_quadrilateralAxisPolynomial]

/-- Tensor Lagrange shapes on $k+1$ distinct axis nodes have degree at most $k$
in each coordinate and so satisfy the stiffness quadrature bound. -/
theorem degreeOf_quadrilateralTensorPolynomial_le {k : ℕ} {axis : Fin (k + 1) → ℝ}
    (haxis : Function.Injective axis) (a : Fin 2 → Fin (k + 1)) (j : Fin 2) :
    (quadrilateralTensorPolynomial axis a).degreeOf j ≤ k := by
  unfold quadrilateralTensorPolynomial
  refine (degreeOf_prod_le _ _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin 2, if j = i then k else 0 := by
      refine Finset.sum_le_sum fun i _ => (degreeOf_quadrilateralAxisPolynomial _ _ _).trans ?_
      simp [Lagrange.natDegree_basis haxis.injOn (Finset.mem_univ (a i))]
    _ = k := by simp

private theorem integral_quadrilateralReferenceCell_coordinates (g : V → ℝ) :
    (∫ x in quadrilateralReferenceCell, g x) =
      ∫ y in quadrilateralReferenceSquare, g (WithLp.toLp 2 y) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  exact (PiLp.volume_preserving_ofLp (Fin 2)).setIntegral_preimage_emb e.measurableEmbedding
    (fun y => g (WithLp.toLp 2 y)) quadrilateralReferenceSquare

/-- The reference stiffness pairing of two $Q_k$ shapes with a constant inverse
Jacobian is integrated exactly by the $(k+1)$-node rule in each axis. -/
theorem quadrilateralGaussRule_stiffness {k : ℕ} {w z : Fin (k + 1) → ℝ}
    (h : Quadrature.IsExactOnMeasure μ w z (2 * k + 1))
    (M : Matrix (Fin 2) (Fin 2) ℝ) {p q : P}
    (hp : ∀ i, p.degreeOf i ≤ k) (hq : ∀ i, q.degreeOf i ≤ k) :
    (∫ x in quadrilateralReferenceCell,
        ⟪M.toEuclideanLin (gradient (evalBasis (basisFun (Fin 2) ℝ).toBasis p) x),
          M.toEuclideanLin (gradient (evalBasis (basisFun (Fin 2) ℝ).toBasis q) x)⟫_ℝ) =
      quadrilateralGaussRule w z (fun y => eval y (triangleStiffnessPolynomial M p q)) := by
  rw [integral_quadrilateralReferenceCell_coordinates]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)).trans
    (quadrilateralGaussRule_exact h _ (fun i =>
      (degreeOf_quadrilateralStiffnessPolynomial_le M hp hq i).trans (Nat.le_succ _))).symm
  rw [EuclideanSpace.real_inner_eq_sum, triangleStiffnessPolynomial, map_sum]
  simp only [map_mul, ← eval_triangleGradientPolynomial]

end QuadrilateralQuadrature

/-! ### Stiffness and loads on affine quadrilateral cells -/

section AffineQuadrilateral

open MvPolynomial EuclideanSpace

local notation "V" => FlowSpace 2
local notation "P" => MvPolynomial (Fin 2) ℝ
local notation "μ" => OrthogonalPolynomial.legendreMeasure

/-- The map to a parallelogram is affine, with the transpose of the constant
source Jacobian as its linear part. -/
theorem quadrilateralElementMap_of_parallelogram (v : Fin 4 → V)
    (hv : v 0 + v 2 = v 1 + v 3) (x : V) :
    quadrilateralElementMap v x =
      (quadrilateralJacobian v 0)ᵀ.toEuclideanLin x + quadrilateralElementMap v 0 := by
  rw [quadrilateralElementMap_expand v x, quadrilateralElementMap_expand v 0]
  ext j
  simp [quadrilateralJacobian, quadrilateralMixedCoefficient_eq_zero v hv,
    Matrix.toEuclideanLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The inverse coordinates for a nonsingular affine quadrilateral are obtained by
subtracting the element center and applying the inverse derivative matrix. -/
noncomputable def quadrilateralAffineReferenceCoords (v : Fin 4 → V) (y : V) : V :=
  ((quadrilateralJacobian v 0)ᵀ)⁻¹.toEuclideanLin (y - quadrilateralElementMap v 0)

/-- The inverse coordinates invert the element map for a nondegenerate parallelogram. -/
theorem quadrilateralAffineReferenceCoords_leftInverse (v : Fin 4 → V)
    (hv : v 0 + v 2 = v 1 + v 3) (hJ : (quadrilateralJacobian v 0).det ≠ 0) :
    Function.LeftInverse (quadrilateralAffineReferenceCoords v) (quadrilateralElementMap v) := by
  intro x
  have hunit : IsUnit (quadrilateralJacobian v 0)ᵀ := by
    apply (Matrix.isUnit_iff_isUnit_det _).2
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hJ
  rw [quadrilateralAffineReferenceCoords, quadrilateralElementMap_of_parallelogram v hv,
    add_sub_cancel_right, Matrix.toEuclideanLin_nonsing_inv_mul_apply hunit]

/-- The physical polynomial shape on an affine cell evaluates the reference polynomial
in the inverse affine coordinates. -/
noncomputable def quadrilateralAffineMappedPolynomial (v : Fin 4 → V) (p : P) : V → ℝ :=
  evalBasis (basisFun (Fin 2) ℝ).toBasis p ∘ quadrilateralAffineReferenceCoords v

/-- The pullback of a physical affine shape is the reference polynomial. -/
theorem quadrilateralAffineMappedPolynomial_pullback (v : Fin 4 → V)
    (hv : v 0 + v 2 = v 1 + v 3) (hJ : (quadrilateralJacobian v 0).det ≠ 0) (p : P) :
    quadrilateralAffineMappedPolynomial v p ∘ quadrilateralElementMap v =
      evalBasis (basisFun (Fin 2) ℝ).toBasis p := by
  funext x
  simp only [quadrilateralAffineMappedPolynomial, Function.comp_apply,
    quadrilateralAffineReferenceCoords_leftInverse v hv hJ x]

private theorem quadrilateralAffineMappedPolynomial_differentiable
    (v : Fin 4 → V) (p : P) : Differentiable ℝ (quadrilateralAffineMappedPolynomial v p) := by
  apply ((contDiff_evalBasis _ p).differentiable (by simp)).comp
  exact (((quadrilateralJacobian v 0)ᵀ)⁻¹.toEuclideanLin.toContinuousLinearMap.differentiable).comp
    (differentiable_id.sub_const _)

/-- **Section 1.4.2, equation (1.50)** of [elman2014finite]. On a nondegenerate
parallelogram the $(k+1)\times(k+1)$ Gauss rule computes each $Q_k$ physical stiffness
entry exactly, with scaling by the absolute determinant of the constant Jacobian.
In particular $Q_1$ uses $2\times2$ and $Q_2$ uses $3\times3$. -/
theorem quadrilateralAffineStiffnessGauss (v : Fin 4 → V)
    (hv : v 0 + v 2 = v 1 + v 3) (hJ : (quadrilateralJacobian v 0).det ≠ 0)
    {k : ℕ} {w z : Fin (k + 1) → ℝ} (hQ : Quadrature.IsExactOnMeasure μ w z (2 * k + 1))
    {p q : P} (hp : ∀ i, p.degreeOf i ≤ k) (hq : ∀ i, q.degreeOf i ≤ k) :
    (∫ y in quadrilateralCell v,
      ⟪gradient (quadrilateralAffineMappedPolynomial v p) y,
        gradient (quadrilateralAffineMappedPolynomial v q) y⟫_ℝ) =
      |(quadrilateralJacobian v 0).det| * quadrilateralGaussRule w z
        (fun x => eval x (triangleStiffnessPolynomial (quadrilateralJacobian v 0)⁻¹ p q)) := by
  rw [quadrilateralElement_stiffness v
    (quadrilateralAffineReferenceCoords_leftInverse v hv hJ).injective.injOn
    (fun x _ => (quadrilateralJacobian_of_parallelogram v hv x).symm ▸ hJ)
    (quadrilateralAffineMappedPolynomial_differentiable v p)
    (quadrilateralAffineMappedPolynomial_differentiable v q)]
  simp only [quadrilateralJacobian_of_parallelogram v hv,
    quadrilateralAffineMappedPolynomial_pullback v hv hJ]
  rw [integral_const_mul, quadrilateralGaussRule_stiffness hQ _ hp hq]

/-- **Equations (1.51)–(1.52)** of [elman2014finite]. If the pulled-back source and
test shape are polynomial and their separate degrees sum to at most the axis rule's
degree of exactness, the tensor quadrature computes the affine cell load exactly. -/
theorem quadrilateralAffineLoadGauss (v : Fin 4 → V)
    (hv : v 0 + v 2 = v 1 + v 3) (hJ : (quadrilateralJacobian v 0).det ≠ 0)
    {m d r s : ℕ} {w z : Fin m → ℝ} (hQ : Quadrature.IsExactOnMeasure μ w z d)
    {p q : P} (hp : ∀ i, p.degreeOf i ≤ r) (hq : ∀ i, q.degreeOf i ≤ s) (hd : r + s ≤ d) :
    (∫ y in quadrilateralCell v,
      quadrilateralAffineMappedPolynomial v p y * quadrilateralAffineMappedPolynomial v q y) =
      |(quadrilateralJacobian v 0).det| * quadrilateralGaussRule w z
        (fun x => eval x p * eval x q) := by
  rw [quadrilateralElement_integral v
    (quadrilateralAffineReferenceCoords_leftInverse v hv hJ).injective.injOn]
  simp only [quadrilateralJacobian_of_parallelogram v hv]
  rw [integral_const_mul, integral_quadrilateralReferenceCell_coordinates]
  have hpull (p' : P) (x : Fin 2 → ℝ) :
      quadrilateralAffineMappedPolynomial v p' (quadrilateralElementMap v (WithLp.toLp 2 x)) =
        eval x p' := by
    simpa only [Function.comp_apply, evalBasis_basisFun, WithLp.ofLp_toLp] using
      congrFun (quadrilateralAffineMappedPolynomial_pullback v hv hJ p') (WithLp.toLp 2 x)
  simp only [hpull]
  congr 1
  simpa only [map_mul] using (quadrilateralGaussRule_exact hQ (p * q) (fun i =>
    (degreeOf_mul_le _ _ _).trans ((add_le_add (hp i) (hq i)).trans hd))).symm

end AffineQuadrilateral

section BilinearInjectivity

open EuclideanSpace

local notation "V" => FlowSpace 2

/-- The secant of a bilinear map equals the midpoint differential applied
to the displacement. -/
theorem quadrilateralElementMap_secant (v : Fin 4 → V) (x y : V) :
    quadrilateralElementMap v x - quadrilateralElementMap v y =
      (quadrilateralJacobian v ((1 / 2 : ℝ) • (x + y)))ᵀ.toEuclideanLin (x - y) := by
  rw [quadrilateralElementMap_expand v x, quadrilateralElementMap_expand v y]
  ext j
  simp [quadrilateralJacobian, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Nonsingularity of the Jacobian throughout the reference square gives
injectivity of the bilinear map on that square. -/
theorem quadrilateralElementMap_injOn_of_det_ne_zero (v : Fin 4 → V)
    (hJ : ∀ x ∈ quadrilateralReferenceCell, (quadrilateralJacobian v x).det ≠ 0) :
    InjOn (quadrilateralElementMap v) quadrilateralReferenceCell := by
  intro x hx y hy he
  let mid : V := (1 / 2 : ℝ) • (x + y)
  have hm : mid ∈ quadrilateralReferenceCell := by
    change ∀ i, (WithLp.ofLp mid : Fin 2 → ℝ) i ∈ Icc (-1 : ℝ) 1
    intro i
    have hx' : x i ∈ Icc (-1 : ℝ) 1 := hx i
    have hy' : y i ∈ Icc (-1 : ℝ) 1 := hy i
    change (1 / 2 : ℝ) * (x i + y i) ∈ Icc (-1 : ℝ) 1
    exact ⟨by linarith [hx'.1, hy'.1], by linarith [hx'.2, hy'.2]⟩
  have hu : IsUnit (quadrilateralJacobian v mid)ᵀ := by
    apply (Matrix.isUnit_iff_isUnit_det _).2
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (hJ mid hm)
  have hs := quadrilateralElementMap_secant v x y
  rw [he, sub_self] at hs
  change 0 = (quadrilateralJacobian v mid)ᵀ.toEuclideanLin (x - y) at hs
  have hh := congrArg ((quadrilateralJacobian v mid)ᵀ)⁻¹.toEuclideanLin hs
  rw [map_zero, Matrix.toEuclideanLin_nonsing_inv_mul_apply hu] at hh
  exact sub_eq_zero.mp hh.symm

end BilinearInjectivity

end ElmanSilvesterWathen.Chapter01
