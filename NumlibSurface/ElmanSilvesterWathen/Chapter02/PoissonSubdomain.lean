/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.PoissonTotalError
import Numlib.DomainDecomposition.Schwarz

/-!
# Poisson subdomain preconditioning

Approach (iii) of §2.2.1 of [elman2014finite] chooses subdomain
problems that can be solved independently. Here the interior blocks
use free finite element shapes supported by zero extension, and their
principal stiffness matrices are the corresponding local gradient
forms. The interface block uses the remaining degrees of freedom.
The correction is a sum of the extended local solutions.
-/

open Matrix MeasureTheory TopologicalSpace SobolevMultiIndex
open scoped Matrix

namespace ElmanSilvesterWathen.Chapter02

open Chapter01

variable {d n : ℕ} {Ω : Opens (FlowSpace d)} {ι : Type*}
local notation "H" => SobolevEuclidean d 1 2 Ω
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- The subdomain interiors are disjoint, lie in the global domain, and
cover the global domain up to their interfaces after taking closures. -/
structure PoissonSubdomainPartition (Ω : Opens (FlowSpace d)) (ι : Type*) where
  /-- The open interior of each subdomain. -/
  region : ι → Opens (FlowSpace d)
  /-- Each subdomain is part of the global domain. -/
  region_le : ∀ k, region k ≤ Ω
  /-- The interiors of different subdomains do not overlap. -/
  disjoint : Pairwise fun k l =>
    Disjoint (region k : Set (FlowSpace d)) (region l : Set (FlowSpace d))
  /-- The closed subdomains cover the global domain. -/
  cover : (Ω : Set (FlowSpace d)) ⊆ ⋃ k, closure (region k : Set (FlowSpace d))

open Classical in
/-- The free shapes supported by zero extension from a subdomain. The
condition is on the whole Sobolev jet, including the shape itself. As a result
an artificial boundary carries the homogeneous condition imposed by the
zero extension. The original free basis supplies the global essential data. -/
noncomputable def poissonSubdomainDofs {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) (P : PoissonSubdomainPartition Ω ι) (k : ι) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ α : MultiIndexLE (Fin d) 1,
    ∀ᵐ x ∂volume.restrict ((Ω : Set (FlowSpace d)) \ P.region k),
      weakDeriv (φ i : H) α x = 0

/-- Membership identifies the free shapes whose whole Sobolev jet vanishes
almost everywhere outside the subdomain. -/
theorem mem_poissonSubdomainDofs {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) (P : PoissonSubdomainPartition Ω ι) (k : ι) (i : Fin n) :
    i ∈ poissonSubdomainDofs φ P k ↔ ∀ α : MultiIndexLE (Fin d) 1,
      ∀ᵐ x ∂volume.restrict ((Ω : Set (FlowSpace d)) \ P.region k),
        weakDeriv (φ i : H) α x = 0 := by
  simp only [poissonSubdomainDofs, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A nonzero free basis function cannot be supported in two disjoint
subdomain interiors. -/
theorem poissonSubdomainDofs_disjoint {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) (P : PoissonSubdomainPartition Ω ι) :
    Pairwise fun k l => Disjoint (poissonSubdomainDofs φ P k) (poissonSubdomainDofs φ P l) := by
  intro k l hkl
  refine Finset.disjoint_left.mpr fun i hk hl => ?_
  have hu : ((Ω : Set (FlowSpace d)) \ P.region k) ∪
      ((Ω : Set (FlowSpace d)) \ P.region l) = Ω := by
    ext x
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hx
      by_cases hxk : x ∈ P.region k
      · exact Or.inr ⟨hx, fun hxl => Set.disjoint_left.mp (P.disjoint hkl) hxk hxl⟩
      · exact Or.inl ⟨hx, hxk⟩
  have hα (α : MultiIndexLE (Fin d) 1) :
      ∀ᵐ x ∂volume.restrict (Ω : Set (FlowSpace d)), weakDeriv (φ i : H) α x = 0 := by
    let p (x : FlowSpace d) := weakDeriv (φ i : H) α x = 0
    have hμ := congrArg ((volume : Measure (FlowSpace d)).restrict) hu
    have h : ∀ᵐ x ∂volume.restrict
        (((Ω : Set (FlowSpace d)) \ P.region k) ∪ ((Ω : Set (FlowSpace d)) \ P.region l)), p x :=
      (ae_restrict_union_iff _ _ p).mpr ⟨
        (mem_poissonSubdomainDofs φ P k i).mp hk α, (mem_poissonSubdomainDofs φ P l i).mp hl α⟩
    exact (congrArg (fun μ : Measure (FlowSpace d) => ∀ᵐ x ∂μ, p x) hμ).mp h
  have hzero : (φ i : H) = 0 := by
    apply Subtype.ext
    apply PiLp.ext
    intro α
    apply Lp.ext
    exact Filter.EventuallyEq.trans (hα α) (Lp.coeFn_zero _ _ _).symm
  exact φ.ne_zero i (Subtype.ext hzero)

/-- Coordinate restriction onto a set of free degrees of freedom. Its
transpose extends a subdomain vector by zero. -/
def poissonSubdomainRestriction (S : Finset (Fin n)) : Matrix S (Fin n) ℝ :=
  fun i j => if i.val = j then 1 else 0

/-- Restriction extracts exactly the selected coordinates. -/
theorem poissonSubdomainRestriction_mulVec (S : Finset (Fin n)) (r : Fin n → ℝ) :
    poissonSubdomainRestriction S *ᵥ r = fun i => r i.val := by
  funext i
  simp [poissonSubdomainRestriction, Matrix.mulVec, dotProduct, ite_mul, eq_comm]

/-- The prolongation inserts zeros on the other coordinates. -/
theorem poissonSubdomainRestriction_transpose_mulVec (S : Finset (Fin n)) (u : S → ℝ)
    (i : Fin n) :
    ((poissonSubdomainRestriction S)ᵀ *ᵥ u) i = if hi : i ∈ S then u ⟨i, hi⟩ else 0 := by
  by_cases hi : i ∈ S
  · rw [dite_eq_left hi, Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨i, hi⟩ : S)]
    · simp [poissonSubdomainRestriction]
    · intro j _ hj
      have hne : j.val ≠ i := fun he => hj (Subtype.ext he)
      simp [poissonSubdomainRestriction, hne]
    · simp
  · rw [dite_eq_right hi, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : j.val ≠ i := fun he => hi (he ▸ j.property)
    simp [poissonSubdomainRestriction, hne]

/-- The local stiffness is the principal matrix on the selected degrees of freedom. -/
def poissonSubdomainMatrix (A : Mat) (S : Finset (Fin n)) : Matrix S S ℝ :=
  A.submatrix Subtype.val Subtype.val

/-- The local matrix is obtained by zero extension, stiffness application
and restriction. -/
theorem poissonSubdomainMatrix_eq (A : Mat) (S : Finset (Fin n)) :
    poissonSubdomainMatrix A S =
      poissonSubdomainRestriction S * A * (poissonSubdomainRestriction S)ᵀ := by
  ext i j
  simp [poissonSubdomainMatrix, poissonSubdomainRestriction, Matrix.mul_apply,
    ite_mul, mul_ite, eq_comm]

set_option maxHeartbeats 800000 in
-- Coercions through the restricted Sobolev and L² spaces take extra elaboration.
/-- For supported shapes the local stiffness entries are the integrals over
the corresponding subdomain interior. -/
theorem poissonSubdomainMatrix_apply {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) (P : PoissonSubdomainPartition Ω ι) (k : ι)
    (i j : poissonSubdomainDofs φ P k) :
    poissonSubdomainMatrix (poissonStiffness φ) (poissonSubdomainDofs φ P k) i j =
      ∫ x in (P.region k : Set (FlowSpace d)), ∑ a : Fin d,
        weakDeriv (φ j.val : H) (MultiIndexLE.single a) x *
          weakDeriv (φ i.val : H) (MultiIndexLE.single a) x := by
  rw [poissonSubdomainMatrix, Matrix.submatrix_apply, poissonStiffness,
    SesqForm.gramMatrix_apply, Elliptic.dirichletForm_apply]
  let f (x : FlowSpace d) : ℝ := ∑ a : Fin d,
    weakDeriv (φ j.val : H) (MultiIndexLE.single a) x *
      weakDeriv (φ i.val : H) (MultiIndexLE.single a) x
  have hInt : IntegrableOn f (Ω : Set (FlowSpace d)) volume := by
    refine integrable_finsetSum _ fun a _ => ?_
    exact (L2.integrable_inner (𝕜 := ℝ) (weakDeriv (φ j.val : H) (MultiIndexLE.single a))
      (weakDeriv (φ i.val : H) (MultiIndexLE.single a))).congr
      (Filter.Eventually.of_forall fun x => Real.inner_apply _ _)
  have hsupport : ∀ α : MultiIndexLE (Fin d) 1,
      ∀ᵐ x ∂volume.restrict ((Ω : Set (FlowSpace d)) \ P.region k),
        weakDeriv (φ j.val : H) α x = 0 := by
    exact (mem_poissonSubdomainDofs φ P k j.val).mp j.property
  have hzero : ∫ x in ((Ω : Set (FlowSpace d)) \ P.region k), f x = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
    filter_upwards [ae_all_iff.2 fun a : Fin d => hsupport (MultiIndexLE.single a)] with x hx
    exact Finset.sum_eq_zero fun a _ => by rw [hx a, zero_mul]
  have hsplit := integral_inter_add_sdiff (P.region k).isOpen.measurableSet hInt
  rw [Set.inter_eq_right.mpr (P.region_le k), hzero, add_zero] at hsplit
  exact hsplit.symm

/-- A positive-definite discrete Poisson stiffness gives SPD local problems. -/
theorem poissonSubdomainMatrix_posDef {A : Mat} (hA : A.PosDef) (S : Finset (Fin n)) :
    (poissonSubdomainMatrix A S).PosDef :=
  hA.submatrix Subtype.val_injective

/-- Solve the homogeneous local correction equation with restricted residual. -/
noncomputable def poissonSubdomainSolve (A : Mat) (S : Finset (Fin n)) (r : Fin n → ℝ) : S → ℝ :=
  (poissonSubdomainMatrix A S)⁻¹ *ᵥ (poissonSubdomainRestriction S *ᵥ r)

/-- The local solve is the unique solution of the restricted residual equation. -/
theorem poissonSubdomainSolve_spec {A : Mat} (hA : A.PosDef) (S : Finset (Fin n))
    (r : Fin n → ℝ) (u : S → ℝ) :
    poissonSubdomainSolve A S r = u ↔
      poissonSubdomainMatrix A S *ᵥ u = poissonSubdomainRestriction S *ᵥ r := by
  have hu := (poissonSubdomainMatrix_posDef hA S).isUnit
  have h := Matrix.mulVec_injective_iff_isUnit.mpr hu
  have he : poissonSubdomainMatrix A S *ᵥ poissonSubdomainSolve A S r =
      poissonSubdomainRestriction S *ᵥ r := by
    rw [poissonSubdomainSolve, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]
  exact ⟨fun hEq => hEq ▸ he, fun hEq => h (he.trans hEq.symm)⟩

/-- The zero-extended local solve of the residual of a global error is its
energy projection onto the subdomain coordinates. -/
theorem poissonSubdomainSolve_eq_energyProjection {A : Mat} (hA : A.PosDef)
    (S : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    let R := poissonSubdomainRestriction S
    let E := toEuclideanLin Rᵀ
    Schwarz.energyProjection (toEuclideanLin A)
        ((Matrix.posDef_iff_isSymmetricCoercive A).mp hA) (LinearMap.range E) x =
      E (WithLp.toLp 2 (poissonSubdomainSolve A S (A *ᵥ WithLp.ofLp x))) := by
  intro R E
  have hG : toEuclideanLin (poissonSubdomainMatrix A S) =
      Multigrid.galerkinCoarse (toEuclideanLin A) E := by
    rw [poissonSubdomainMatrix_eq, Matrix.toEuclideanLin_mul, Matrix.toEuclideanLin_mul]
    unfold Multigrid.galerkinCoarse
    rw [← Matrix.toEuclideanLin_transpose_eq_adjoint, transpose_transpose]
    rfl
  apply Schwarz.energyProjection_eq_of_galerkinCoarse
  rw [← hG, ← Matrix.toEuclideanLin_transpose_eq_adjoint, transpose_transpose]
  exact congrArg (WithLp.toLp 2)
    ((poissonSubdomainSolve_spec hA S _ _).mp rfl)

open Classical in
/-- The interface block contains the free shapes that do not live entirely
inside any subdomain. -/
noncomputable def poissonSubdomainInterfaceDofs {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) (P : PoissonSubdomainPartition Ω ι) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ k, i ∉ poissonSubdomainDofs φ P k

/-- Index the interior blocks by `some k` and the interface block by `none`. -/
noncomputable def poissonSubdomainBlockDofs {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) (P : PoissonSubdomainPartition Ω ι) :
    Option ι → Finset (Fin n)
  | none => poissonSubdomainInterfaceDofs φ P
  | some k => poissonSubdomainDofs φ P k

private theorem poissonSubdomainBlockDofs_cover {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) (P : PoissonSubdomainPartition Ω ι) (i : Fin n) :
    ∃ k, i ∈ poissonSubdomainBlockDofs φ P k := by
  classical
  by_cases h : ∃ k, i ∈ poissonSubdomainDofs φ P k
  · obtain ⟨k, hk⟩ := h
    exact ⟨some k, hk⟩
  · exact ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun k hk => h ⟨k, hk⟩⟩⟩

/-- One additive choice for approach (iii) of §2.2.1 of [elman2014finite].
Each subdomain has an independent Dirichlet correction. The remaining
interface degrees of freedom receive one principal-block correction. -/
noncomputable def poissonSubdomainPreconditioning [Fintype ι] {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) (P : PoissonSubdomainPartition Ω ι) : Mat :=
  ∑ k : Option ι, let S := poissonSubdomainBlockDofs φ P k
    (poissonSubdomainRestriction S)ᵀ * (poissonSubdomainMatrix (poissonStiffness φ) S)⁻¹ *
      poissonSubdomainRestriction S

/-- The action decomposes into independent solves followed by a sum of
prolongated corrections. -/
theorem poissonSubdomainPreconditioning_mulVec [Fintype ι] {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) (P : PoissonSubdomainPartition Ω ι) (r : Fin n → ℝ) :
    poissonSubdomainPreconditioning φ P *ᵥ r = ∑ k : Option ι,
      let S := poissonSubdomainBlockDofs φ P k
      (poissonSubdomainRestriction S)ᵀ *ᵥ poissonSubdomainSolve (poissonStiffness φ) S r := by
  simp only [poissonSubdomainPreconditioning, Matrix.sum_mulVec, poissonSubdomainSolve,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Including the interface block gives an SPD approximate inverse whenever
the global free Poisson stiffness is positive definite. -/
theorem poissonSubdomainPreconditioning_posDef [Fintype ι] {free : Submodule ℝ H}
    (φ : Module.Basis (Fin n) ℝ free) (P : PoissonSubdomainPartition Ω ι)
    (hA : (poissonStiffness φ).PosDef) : (poissonSubdomainPreconditioning φ P).PosDef := by
  let S := poissonSubdomainBlockDofs φ P
  let R (k : Option ι) := poissonSubdomainRestriction (S k)
  let B (k : Option ι) := (poissonSubdomainMatrix (poissonStiffness φ) (S k))⁻¹
  have hB (k : Option ι) : (B k).PosDef := (poissonSubdomainMatrix_posDef hA (S k)).inv
  have hsemi (k : Option ι) : ((R k)ᵀ * B k * R k).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hB k).posSemidef.conjTranspose_mul_mul_same (R k)
  have hsum : (∑ k : Option ι, (R k)ᵀ * B k * R k).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun k _ => hsemi k
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsum.isHermitian fun x hx => ?_
  change 0 < star x ⬝ᵥ (∑ k : Option ι, (R k)ᵀ * B k * R k) *ᵥ x
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun k _ => (hsemi k).dotProduct_mulVec_nonneg x) ?_
  have hcoord : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hcoord
  obtain ⟨k, hk⟩ := poissonSubdomainBlockDofs_cover φ P i
  have hr : R k *ᵥ x ≠ 0 := by
    intro h
    apply hi
    have hc := congrFun h (⟨i, hk⟩ : S k)
    rwa [show R k *ᵥ x = fun j => x j.val from poissonSubdomainRestriction_mulVec _ _] at hc
  refine ⟨k, Finset.mem_univ k, ?_⟩
  have he : star x ⬝ᵥ ((R k)ᵀ * B k * R k) *ᵥ x =
      star (R k *ᵥ x) ⬝ᵥ (B k *ᵥ (R k *ᵥ x)) := by
    simp only [star_trivial]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [he]
  exact (hB k).dotProduct_mulVec_pos hr

end ElmanSilvesterWathen.Chapter02
