/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section03
import Numlib.LinearAlgebra.Matrix.Assembly
import Numlib.Geometry.Triangulation
import Numlib.Approximation.TriangleQuadrature
import Numlib.Analysis.HarmonicPolynomial
import Numlib.Analysis.Sobolev.DenyLions

/-!
# Stokes mixed forms and element assembly

The component blocks in (3.41)–(3.42) and the pressure Gram matrix in (3.155) are
assembled from the integrals on each cell. Pressure shapes are in $L^2$ and may be
discontinuous across interfaces. Polynomial representatives give exact local quadrature rules
through an affine change of variables.

The mixed form in (3.106) is stated as a continuous bilinear map. The stability and
error estimates of §3.4.1–§3.4.2 are pending. In particular, the macroelement local-to-global
argument, stabilized consistency, and coupled residual bounds need further results.
-/

namespace ElmanSilvesterWathen.Chapter03

open Function Matrix MeasureTheory TopologicalSpace
open scoped InnerProductSpace

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
variable {Ω : Opens (EuclideanSpace ℝ (Fin n))} {E I J : Type*}

/-- Open cells of a finite element mesh. Interfaces can be omitted since the cells cover
the domain up to a Lebesgue null set. -/
structure StokesElementPartition (Ω : Opens (EuclideanSpace ℝ (Fin n))) (E : Type*) where
  cell : E → Opens V
  cell_le : ∀ e, cell e ≤ Ω
  cover : (⋃ e, (cell e : Set V)) =ᵐ[volume] (Ω : Set V)
  disjoint : Pairwise (AEDisjoint volume on fun e => (cell e : Set V))

namespace StokesElementPartition

/-- A triangulation supplies the open cells, covering the domain up to their interfaces. -/
def ofTriangulation {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (T : Triangulation Ω) :
    StokesElementPartition Ω T.elems where
  cell := T.Kopens
  cell_le := T.K_subset
  cover := T.ae_eq_iUnion_K
  disjoint := fun _ _ h => (T.pairwise_disjoint_K h).aedisjoint

local notation "μΩ" => volume.restrict (Ω : Set V)
local notation "H" => SobolevEuclidean n 1 2 Ω
local notation "D" => fun (u : H) (a : Fin n) =>
  SobolevMultiIndex.weakDeriv u (MultiIndexLE.single a)

/-- The integral of a product of two $L^2$ functions is the sum of the cell integrals. -/
theorem integral_mul_eq_sum [Fintype E] (M : StokesElementPartition Ω E)
    (p q : StokesPressure Ω) :
    (∫ x in (Ω : Set V), p x * q x) =
      ∑ e, ∫ x in (M.cell e : Set V), p x * q x := by
  have hg : Integrable (fun x => p x * q x) μΩ := by
    simpa [RCLike.inner_apply] using L2.integrable_inner (𝕜 := ℝ) q p
  have hμ := (Measure.restrict_congr_set M.cover).symm.trans
    (Measure.restrict_iUnion_ae M.disjoint fun e =>
      (M.cell e).isOpen.measurableSet.nullMeasurableSet)
  rw [Measure.sum_fintype] at hμ
  refine (congrArg (fun μ => ∫ x, p x * q x ∂μ) hμ).trans ?_
  exact integral_finsetSum_measure fun e _ =>
    hg.mono_measure (Measure.restrict_mono (M.cell_le e) le_rfl)

/-- A smooth representative on one cell computes the global weak derivative there. -/
theorem weakDeriv_eq_fderiv (M : StokesElementPartition Ω E) (e : E) (u : H)
    {g : V → ℝ} (hg : ContDiffOn ℝ 1 g (M.cell e))
    (hu : SobolevMultiIndex.fn u =ᵐ[volume.restrict (M.cell e : Set V)] g) (a : Fin n) :
    (D u a : V → ℝ) =ᵐ[volume.restrict (M.cell e : Set V)]
      fun x => fderiv ℝ g x (EuclideanSpace.single a 1) := by
  exact (SobolevMultiIndex.weakDeriv_restrictL (M.cell_le e) u (MultiIndexLE.single a)).symm.trans
    (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn (M.cell e) hg
      ((SobolevMultiIndex.fn_restrictL (M.cell_le e) u).trans hu) a)

/-- If a conforming Sobolev shape vanishes on a cell, its weak partial derivatives vanish
there as well. -/
theorem weakDeriv_eq_zero (M : StokesElementPartition Ω E) (e : E) (u : H)
    (hu : SobolevMultiIndex.fn u =ᵐ[volume.restrict (M.cell e : Set V)] 0) (a : Fin n) :
    (D u a : V → ℝ) =ᵐ[volume.restrict (M.cell e : Set V)] 0 := by
  change (D u a : V → ℝ) =ᵐ[volume.restrict (M.cell e : Set V)] (fun _ => 0)
  simpa using M.weakDeriv_eq_fderiv e u contDiffOn_const hu a

end StokesElementPartition

local notation "H" => SobolevEuclidean n 1 2 Ω
local notation "D" => fun (u : H) (a : Fin n) =>
  SobolevMultiIndex.weakDeriv u (MultiIndexLE.single a)

/-- **Equation (3.155)** of [elman2014finite]. The pressure mass matrix of the indexed pressure
shapes is their $L^2$ Gram matrix. -/
noncomputable def stokesPressureMass (ψ : I → StokesPressure Ω) : Matrix I I ℝ :=
  Matrix.of fun i j => ⟪ψ i, ψ j⟫_ℝ

/-- The global pressure mass entries are volume product integrals. -/
theorem stokesPressureMass_apply (ψ : I → StokesPressure Ω) (i j : I) :
    stokesPressureMass ψ i j = ∫ x in (Ω : Set V), ψ i x * ψ j x := by
  simp [stokesPressureMass, L2.inner_def, RCLike.inner_apply, mul_comm]

/-- **Equations (3.41)–(3.42)** of [elman2014finite]. The divergence block for velocity
component $a$, with pressure rows and scalar velocity columns. -/
noncomputable def stokesComponentDivergence (a : Fin n) (ψ : I → StokesPressure Ω)
    (φ : J → H) : Matrix I J ℝ :=
  Matrix.of fun i j => -stokesPressureForm Ω (ψ i) (PiLp.single 2 a (φ j))

/-- The component divergence entries are the negative pressure–partial derivative integrals. -/
theorem stokesComponentDivergence_apply (a : Fin n) (ψ : I → StokesPressure Ω)
    (φ : J → H) (i : I) (j : J) :
    stokesComponentDivergence a ψ φ i j = -(∫ x in (Ω : Set V), ψ i x * D (φ j) a x) := by
  change -⟪ψ i, stokesDivergence Ω (PiLp.single 2 a (φ j))⟫_ℝ = _
  rw [stokesDivergence_single]
  simp [L2.inner_def, RCLike.inner_apply, mul_comm]

/-- The component blocks give the actual Galerkin divergence when the velocity basis consists
of copies of a scalar family in each coordinate direction. -/
theorem mixedStokesDivergence_apply_of_component {ι κ : Type*}
    {X : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}
    (φV : Module.Basis (Fin n × ι) ℝ X) (ψ : Module.Basis κ ℝ Q) (φ : ι → H)
    (hφ : ∀ a j, (φV (a, j) : StokesVelocity Ω) = PiLp.single 2 a (φ j))
    (a : Fin n) (i : κ) (j : ι) :
    mixedStokesDivergence Ω φV ψ i (a, j) =
      stokesComponentDivergence a (fun k => (ψ k : StokesPressure Ω)) φ i j := by
  change -stokesPressureForm Ω (ψ i) (φV (a, j)) = _
  rw [hφ]
  rfl

section MixedForms

variable (Ω)
local notation "W" => StokesVelocity Ω × StokesPressure Ω

/-- **Equations (3.101) and (3.106)** of [elman2014finite]. The mixed form is the
viscous pairing and the two negative velocity–pressure divergence pairings. -/
noncomputable def stokesMixedForms : W →L[ℝ] W →L[ℝ] ℝ :=
  let v := ContinuousLinearMap.fst ℝ (StokesVelocity Ω) (StokesPressure Ω)
  let p := ContinuousLinearMap.snd ℝ (StokesVelocity Ω) (StokesPressure Ω)
  (stokesVelocityForm Ω).bilinearComp v v - (stokesPressureForm Ω).flip.bilinearComp v p -
    (stokesPressureForm Ω).bilinearComp p v

/-- Evaluating the mixed form gives the three signed terms in (3.106). -/
theorem stokesMixedForms_apply (w z : W) :
    stokesMixedForms Ω w z =
      stokesVelocityForm Ω w.1 z.1 - stokesPressureForm Ω z.2 w.1 -
        stokesPressureForm Ω w.2 z.1 := by
  simp [stokesMixedForms]

/-- **Equation (3.102)** of [elman2014finite], extended to mixed test pairs by
applying the velocity load to the first component. -/
noncomputable def stokesMixedLoad (ℓ : StokesVelocity Ω →L[ℝ] ℝ) : W →L[ℝ] ℝ :=
  ℓ.comp (ContinuousLinearMap.fst ℝ _ _)

@[simp]
theorem stokesMixedLoad_apply (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (z : W) :
    stokesMixedLoad Ω ℓ z = ℓ z.1 := rfl

private theorem stokesMixedEquations_iff
    (X : Submodule ℝ (StokesVelocity Ω)) (Q : Submodule ℝ (StokesPressure Ω))
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (u : StokesVelocity Ω) (p : Q) :
    (∀ (v : X) (q : Q), stokesMixedForms Ω (u, p) (v, q) = stokesMixedLoad Ω ℓ (v, q)) ↔
      (∀ v : X, stokesVelocityForm Ω u v - stokesPressureForm Ω p v = ℓ v) ∧
      ∀ q : Q, stokesPressureForm Ω q u = 0 := by
  simp only [stokesMixedForms_apply, stokesMixedLoad_apply]
  constructor
  · intro h
    refine ⟨fun v => ?_, fun q => ?_⟩
    · simpa using h v 0
    · simpa using h 0 q
  · rintro ⟨hu, hp⟩ v q
    rw [hp, sub_zero, hu]

/-- **Equation (3.107)** of [elman2014finite]. On the essential trace class, the mixed
equation is equivalent to the weak Stokes equations with the chosen pressure space. -/
theorem isWeakStokesSolution_iff_mixed {σD σN : Measure V}
    (traceD : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σD)
    (traceN : StokesVelocity Ω →L[ℝ] StokesBoundaryValues σN)
    (w : StokesBoundaryValues σD) (s : StokesBoundaryValues σN)
    (Q : Submodule ℝ (StokesPressure Ω)) (u : StokesVelocity Ω) (p : Q) :
    isWeakStokesSolution Ω traceD traceN w s Q u p ↔
      u ∈ (stokesWeakSpaces Ω traceD w).1 ∧
      ∀ (v : traceD.ker) (q : Q),
        stokesMixedForms Ω (u, p) (v, q) =
          stokesMixedLoad Ω (stokesWeakLoad Ω traceN s) (v, q) :=
  and_congr_right fun _ =>
    (stokesMixedEquations_iff Ω traceD.ker Q (stokesWeakLoad Ω traceN s) u p).symm

/-- **Equation (3.108)** of [elman2014finite]. With an essential lift included in the
physical velocity, the discrete mixed equation is equivalent to the Galerkin equations. -/
theorem mixedStokesGalerkin_iff_mixed
    {X : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (lift : StokesVelocity Ω) (u : X) (p : Q) :
    mixedStokesGalerkin Ω ℓ lift u p ↔
      ∀ (v : X) (q : Q),
        stokesMixedForms Ω (lift + u, p) (v, q) = stokesMixedLoad Ω ℓ (v, q) :=
  (stokesMixedEquations_iff Ω X Q ℓ (lift + u) p).symm

end MixedForms

section Assembly

variable (M : StokesElementPartition Ω E)
variable {Kp Kv : E → Type*}

/-- Local pressure mass block, using the global pressure shapes restricted to this cell. -/
noncomputable def stokesElementPressureMass (ψ : I → StokesPressure Ω)
    (ip : ∀ e, Kp e → I) (e : E) : Matrix (Kp e) (Kp e) ℝ :=
  Matrix.of fun i j => ∫ x in (M.cell e : Set V), ψ (ip e i) x * ψ (ip e j) x

/-- Local negative divergence block for component $a$, with separate pressure and velocity
connectivity. -/
noncomputable def stokesElementComponentDivergence (a : Fin n) (ψ : I → StokesPressure Ω)
    (φ : J → H) (ip : ∀ e, Kp e → I) (iv : ∀ e, Kv e → J) (e : E) :
    Matrix (Kp e) (Kv e) ℝ :=
  Matrix.of fun i j => -(∫ x in (M.cell e : Set V), ψ (ip e i) x * D (φ (iv e j)) a x)

private theorem cellIntegral_mul_zero_of_ae_zero {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {p q : A → ℝ}
    (h : p =ᵐ[μ] 0 ∨ q =ᵐ[μ] 0) : (∫ x, p x * q x ∂μ) = 0 := by
  rw [← integral_zero (μ := μ) (G := ℝ)]
  rcases h with h | h
  · exact integral_congr_ae (h.mono fun x hx => by
      change p x = 0 at hx
      simp [hx])
  · exact integral_congr_ae (h.mono fun x hx => by
      change q x = 0 at hx
      simp [hx])

variable [Fintype E]

/-- The pressure mass is the sum of element masses scattered by the pressure connectivity.
A pressure shape outside the connectivity of a cell must vanish almost everywhere there. -/
theorem assembleStokesPressureMass [∀ e, Fintype (Kp e)] [DecidableEq I]
    (ψ : I → StokesPressure Ω) (ip : ∀ e, Kp e → I)
    (hip : ∀ e, Function.Injective (ip e))
    (hp : ∀ e i, i ∉ Set.range (ip e) →
      (ψ i : V → ℝ) =ᵐ[volume.restrict (M.cell e : Set V)] 0) :
    stokesPressureMass ψ = ∑ e, connectivity (ip e) * stokesElementPressureMass M ψ ip e *
      (connectivity (ip e))ᵀ := by
  let A (e : E) : Matrix I I ℝ :=
    Matrix.of fun i j => ∫ x in (M.cell e : Set V), ψ i x * ψ j x
  have hA : stokesPressureMass ψ = ∑ e, A e := by
    ext i j
    rw [stokesPressureMass_apply, Matrix.sum_apply]
    exact M.integral_mul_eq_sum (ψ i) (ψ j)
  rw [hA]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact (connectivity_mul_submatrix_mul_transpose (hip e) (M := A e) fun i j h =>
    cellIntegral_mul_zero_of_ae_zero (h.imp (hp e i) (hp e j))).symm

/-- Each component divergence block is the sum of its rectangular element blocks.
For a velocity shape outside the cell connectivity, vanishing of the shape itself suffices
by locality of the weak derivative. -/
theorem assembleStokesComponentDivergence [∀ e, Fintype (Kp e)] [∀ e, Fintype (Kv e)]
    [DecidableEq I] [DecidableEq J] (a : Fin n) (ψ : I → StokesPressure Ω) (φ : J → H)
    (ip : ∀ e, Kp e → I) (iv : ∀ e, Kv e → J)
    (hip : ∀ e, Function.Injective (ip e)) (hiv : ∀ e, Function.Injective (iv e))
    (hp : ∀ e i, i ∉ Set.range (ip e) →
      (ψ i : V → ℝ) =ᵐ[volume.restrict (M.cell e : Set V)] 0)
    (hv : ∀ e j, j ∉ Set.range (iv e) →
      SobolevMultiIndex.fn (φ j) =ᵐ[volume.restrict (M.cell e : Set V)] 0) :
    stokesComponentDivergence a ψ φ =
      ∑ e, connectivity (ip e) * stokesElementComponentDivergence M a ψ φ ip iv e *
        (connectivity (iv e))ᵀ := by
  let B (e : E) : Matrix I J ℝ :=
    Matrix.of fun i j => -(∫ x in (M.cell e : Set V), ψ i x * D (φ j) a x)
  have hB : stokesComponentDivergence a ψ φ = ∑ e, B e := by
    ext i j
    rw [stokesComponentDivergence_apply, Matrix.sum_apply, M.integral_mul_eq_sum,
      ← Finset.sum_neg_distrib]
    rfl
  rw [hB]
  refine Finset.sum_congr rfl fun e _ => ?_
  refine (connectivity_mul_submatrix_mul_transpose_rect (hip e) (hiv e) (M := B e) ?_).symm
  intro i j h
  change -(∫ x in (M.cell e : Set V), ψ i x * D (φ j) a x) = 0
  rw [cellIntegral_mul_zero_of_ae_zero
    (h.imp (hp e i) (fun hj => M.weakDeriv_eq_zero e (φ j) (hv e j hj) a)), neg_zero]

end Assembly

section Quadrature

open MvPolynomial
local notation "P" => MvPolynomial (Fin n) ℝ
local notation "basis" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin n) ℝ)

variable {K : Type*} [Fintype K] {w : K → ℝ} {x : K → Fin n → ℝ}

private theorem polynomialProduct_eq_quadrature (S : Set V) {m : ℕ}
    (hQ : Approximation.IsExactOn (volume.restrict (WithLp.ofLp '' S)) w x m)
    (p q : P) (hpq : (p * q).totalDegree ≤ m) :
    (∫ y in S, evalBasis basis p y * evalBasis basis q y) =
      ∑ k, w k * (eval (x k) p * eval (x k) q) := by
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hpre : (WithLp.ofLp : V → Fin n → ℝ) ⁻¹' (WithLp.ofLp '' S) = S :=
    Set.preimage_image_eq _ e.injective
  have h := (PiLp.volume_preserving_ofLp (Fin n)).setIntegral_preimage_emb e.measurableEmbedding
    (fun y => eval y (p * q)) (WithLp.ofLp '' S)
  rw [hpre] at h
  simpa only [evalBasis_basisFun, map_mul] using h.trans (hQ _ hpq).symm

/-- The element pressure mass entry of degree-$r$ and degree-$s$ polynomial
representatives is integrated exactly by a rule of total degree $r+s$. -/
theorem stokesElementPressureMass_quadrature {Kp : E → Type*}
    (M : StokesElementPartition Ω E) (ψ : I → StokesPressure Ω) (ip : ∀ e, Kp e → I)
    (e : E) (i j : Kp e) {p q : P} {r s : ℕ}
    (hp : p.totalDegree ≤ r) (hq : q.totalDegree ≤ s)
    (hi : (ψ (ip e i) : V → ℝ) =ᵐ[volume.restrict (M.cell e : Set V)] evalBasis basis p)
    (hj : (ψ (ip e j) : V → ℝ) =ᵐ[volume.restrict (M.cell e : Set V)] evalBasis basis q)
    (hQ : Approximation.IsExactOn (volume.restrict (WithLp.ofLp '' (M.cell e : Set V))) w x
      (r + s)) :
    stokesElementPressureMass M ψ ip e i j = ∑ k, w k * (eval (x k) p * eval (x k) q) := by
  change (∫ y in (M.cell e : Set V), ψ (ip e i) y * ψ (ip e j) y) = _
  exact (integral_congr_ae (hi.mul hj)).trans
    (polynomialProduct_eq_quadrature (M.cell e) hQ p q
      ((totalDegree_mul p q).trans (add_le_add hp hq)))

/-- The negative component divergence entry of degree-$r$ pressure and degree-$s$
velocity shapes is integrated exactly by a rule of total degree $r+(s-1)$.
Classical derivatives of the polynomial representatives compute the cellwise weak derivatives. -/
theorem stokesElementComponentDivergence_quadrature {Kp Kv : E → Type*}
    (M : StokesElementPartition Ω E) (a : Fin n) (ψ : I → StokesPressure Ω)
    (φ : J → H) (ip : ∀ e, Kp e → I) (iv : ∀ e, Kv e → J)
    (e : E) (i : Kp e) (j : Kv e) {p q : P} {r s : ℕ}
    (hp : p.totalDegree ≤ r) (hq : q.totalDegree ≤ s)
    (hi : (ψ (ip e i) : V → ℝ) =ᵐ[volume.restrict (M.cell e : Set V)] evalBasis basis p)
    (hj : SobolevMultiIndex.fn (φ (iv e j)) =ᵐ[volume.restrict (M.cell e : Set V)]
      evalBasis basis q)
    (hQ : Approximation.IsExactOn (volume.restrict (WithLp.ofLp '' (M.cell e : Set V))) w x
      (r + (s - 1))) :
    stokesElementComponentDivergence M a ψ φ ip iv e i j =
      -(∑ k, w k * (eval (x k) p * eval (x k) (pderiv a q))) := by
  have hderiv : (D (φ (iv e j)) a : V → ℝ) =ᵐ[volume.restrict (M.cell e : Set V)]
      evalBasis basis (pderiv a q) := by
    have hc : ContDiffOn ℝ 1 (evalBasis basis q) (M.cell e) :=
      ((contDiff_evalBasis basis q).of_le (by simp)).contDiffOn
    refine (M.weakDeriv_eq_fderiv e (φ (iv e j)) hc hj a).trans
      (Filter.Eventually.of_forall fun y => ?_)
    simpa only [EuclideanSpace.basisFun_toBasis_apply] using
      fderiv_evalBasis_apply_basis basis q y a
  have hdegree : (p * pderiv a q).totalDegree ≤ r + (s - 1) :=
    (totalDegree_mul _ _).trans
      (add_le_add hp ((totalDegree_pderiv_le a q).trans (Nat.sub_le_sub_right hq 1)))
  change -(∫ y in (M.cell e : Set V), ψ (ip e i) y * D (φ (iv e j)) a y) = _
  congr 1
  exact (integral_congr_ae (hi.mul hderiv)).trans
    (polynomialProduct_eq_quadrature (M.cell e) hQ p (pderiv a q) hdegree)

/-- On an affine cell, a degree-exact reference rule supplies the physical rule for the
pressure mass and component divergence entries. The nodes are mapped forward and the
weights are multiplied by the absolute determinant. -/
theorem stokesElementQuadrature_affine {T : Set (Fin n → ℝ)} (hT : MeasurableSet T)
    (M : StokesElementPartition Ω E) (e : E)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (hA : Function.Injective A) (c : Fin n → ℝ)
    (hcell : WithLp.ofLp '' (M.cell e : Set V) =ᵐ[volume] (fun y => A y + c) '' T)
    {m : ℕ} (hQ : Approximation.IsExactOn (volume.restrict T) w x m) :
    Approximation.IsExactOn (volume.restrict (WithLp.ofLp '' (M.cell e : Set V)))
      (fun k => |LinearMap.det A| * w k) (fun k => A (x k) + c) m := by
  rw [Measure.restrict_congr_set hcell]
  exact Quadrature.isExactOn_affineImage hT A hA c hQ

end Quadrature

section TriangleQuadrature

local notation "V₂" => EuclideanSpace ℝ (Fin 2)
local notation "C₂" => Fin 2 → ℝ
local notation "coordinates" => WithLp.linearEquiv 2 ℝ C₂

/-- The linear part of the triangle map expressed in Euclidean coordinates. -/
noncomputable def stokesTriangleQuadratureMap {Ω : Opens V₂} (T : Triangulation Ω) (e : T.elems) :
    C₂ ≃ₗ[ℝ] C₂ :=
  let C := coordinates
  (C.symm.trans (T.linearPart e).toLinearEquiv).trans C

/-- A reference triangle rule of degree $m$ gives a rule of the same degree for an open
triangular element. The reference rule may use boundary nodes, since the boundary has
zero volume and the integrands are polynomials. -/
theorem stokesTriangleQuadrature {Ω : Opens V₂} (T : Triangulation Ω) (e : T.elems)
    {K : Type*} [Fintype K] {w : K → ℝ} {x : K → C₂} {m : ℕ}
    (hQ : Approximation.IsExactOn (volume.restrict Quadrature.refTriangle) w x m) :
    let A := stokesTriangleQuadratureMap T e
    let cell := (StokesElementPartition.ofTriangulation T).cell e
    Approximation.IsExactOn (volume.restrict (WithLp.ofLp '' (cell : Set V₂)))
      (fun k => |LinearMap.det A.toLinearMap| * w k)
      (fun k => A (x k) + WithLp.ofLp (e.1 0)) m := by
  dsimp only
  let A := stokesTriangleQuadratureMap T e
  let f := (MeasurableEquiv.toLp 2 C₂).symm
  have href : f '' EuclideanSpace.closedReferenceTriangle = Quadrature.refTriangle := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨f.symm y, hy, f.apply_symm_apply y⟩
  have hclosed : (fun y => A y + WithLp.ofLp (e.1 0)) '' Quadrature.refTriangle =
      f '' (T.closedK e) := by
    rw [← href, ← T.image_closedReferenceTriangle, ← Set.image_comp, ← Set.image_comp]
    rfl
  have hs : T.K e =ᵐ[(volume : Measure V₂)] T.closedK e := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨by simp [Set.sdiff_eq_empty.mpr (T.K_subset_closedK e)], ?_⟩
    rw [← T.closure_K e, ← (T.isOpen_K e).frontier_eq]
    exact EuclideanSpace.volume_frontier_openTriangle _ _ _
  have hcoords : f '' T.K e =ᵐ[(volume : Measure C₂)] f '' T.closedK e := by
    rw [← (PiLp.volume_preserving_ofLp (Fin 2)).map_eq]
    apply f.measurableEmbedding.ae_map_iff.mpr
    filter_upwards [hs] with y hy
    simpa only [← Set.mem_preimage, Set.preimage_image_eq _ f.injective] using hy
  refine stokesElementQuadrature_affine Quadrature.measurableSet_refTriangle
    (StokesElementPartition.ofTriangulation T) e A.toLinearMap A.injective _ ?_ hQ
  change f '' T.K e =ᵐ[volume] (fun y => A y + WithLp.ofLp (e.1 0)) '' Quadrature.refTriangle
  rw [hclosed]
  exact hcoords

end TriangleQuadrature

end ElmanSilvesterWathen.Chapter03
