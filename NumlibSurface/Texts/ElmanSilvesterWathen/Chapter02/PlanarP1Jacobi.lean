/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Multigrid.SymmetricSmoothing
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.TriangleNodalEnergyLower
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.PlanarP1Multigrid

/-!
# Elman, Silvester and Wathen, Chapter 2: Point-Jacobi spectrum on red-refined planar P₁ meshes

The physical nodal diagonals have uniform positive lower and upper bounds. One damping factor for
their inverses places the real Jacobi eigenvalues in a common nonnegative interval, with a
level-dependent gap below one. This material accompanies Chapter 2 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 EuclideanSpace Matrix MeasureTheory Multigrid Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" U "]" => SobolevEuclidean 2 1 2 U
local notation "L" => Matrix.toEuclideanLin

private theorem diagPart_quadratic_bounds {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) {δ U : ℝ} (h : ∀ i, δ ≤ A i i ∧ A i i ≤ U) (x : I → ℝ) :
    δ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (diagPart A *ᵥ x) ∧ x ⬝ᵥ (diagPart A *ᵥ x) ≤ U * (x ⬝ᵥ x) := by
  have hform : x ⬝ᵥ (diagPart A *ᵥ x) = ∑ i, A i i * (x i * x i) := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diagPart, mulVec_diagonal]
    change x i * (A i i * x i) = _
    ring
  rw [hform, dotProduct, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).1 (mul_self_nonneg _),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).2 (mul_self_nonneg _)⟩

/-- Rayleigh bounds for a real stiffness matrix and uniform bounds on its
positive diagonal give a damped point-Jacobi spectral enclosure. -/
theorem poissonDampedJacobi_spectral_from_rayleigh {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) {a U δ : ℝ} (ha : 0 ≤ a) (hU : 0 < U) (hδ : 0 < δ)
    (hdiag : ∀ i, δ ≤ A i i ∧ A i i ≤ U)
    (h : ∀ x : I → ℝ, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) ∧
      x ⬝ᵥ (A *ᵥ x) ≤ U * (x ⬝ᵥ x)) {t : ℝ}
    (ht : Module.End.HasEigenvalue (L (1 - (δ / U) • ((diagPart A)⁻¹ * A))) t) :
    t ∈ Icc 0 (1 - (δ / U) * (a / U)) := by
  let D := diagPart A
  let ω := δ / U
  have hω : 0 < ω := div_pos hδ hU
  have hD : IsUnit D := (isUnit_diagPart_iff A).2 fun i => ((hdiag i).1.trans_lt' hδ).ne'
  obtain ⟨v, hv⟩ := ht.exists_hasEigenvector
  let x := v.ofLp
  let μ := ω⁻¹ * (1 - t)
  have he := Module.End.mem_eigenspace_iff.mp hv.1
  change L (1 - ω • (D⁻¹ * A)) v = t • v at he
  rw [map_sub, map_smul, Matrix.toEuclideanLin_one, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.smul_apply] at he
  have hAx : L (D⁻¹ * A) v = μ • v := calc
    _ = ω⁻¹ • (ω • L (D⁻¹ * A) v) := by
      rw [smul_smul, inv_mul_cancel₀ hω.ne', one_smul]
    _ = ω⁻¹ • (v - t • v) := by rw [← he, sub_sub_cancel]
    _ = _ := by dsimp only [μ]; rw [smul_sub, smul_smul, mul_sub, mul_one, sub_smul]
  have hAv : (D⁻¹ * A) *ᵥ x = μ • x := congrArg WithLp.ofLp hAx
  have hmul : A *ᵥ x = μ • (D *ᵥ x) := calc
    _ = D *ᵥ ((D⁻¹ * A) *ᵥ x) := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hD), one_mul]
    _ = D *ᵥ (μ • x) := congrArg (fun y => D *ᵥ y) hAv
    _ = _ := mulVec_smul _ _ _
  have hn : x ⬝ᵥ x = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hx : 0 < x ⬝ᵥ x := by
    rw [hn]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv.2)
  have hQ := diagPart_quadratic_bounds A hdiag x
  have hQpos : 0 < x ⬝ᵥ (D *ᵥ x) := (mul_pos hδ hx).trans_le hQ.1
  have hEq : x ⬝ᵥ (A *ᵥ x) = μ * (x ⬝ᵥ (D *ᵥ x)) := by
    rw [hmul, dotProduct_smul, smul_eq_mul]
  have hlo : a / U ≤ μ := by
    apply le_of_mul_le_mul_right _ hQpos
    calc
      _ ≤ (a / U) * (U * (x ⬝ᵥ x)) :=
        mul_le_mul_of_nonneg_left hQ.2 (div_nonneg ha hU.le)
      _ = a * (x ⬝ᵥ x) := by field_simp [hU.ne']
      _ ≤ _ := (h x).1.trans_eq hEq
  have hup : μ ≤ U / δ := by
    apply le_of_mul_le_mul_right _ hQpos
    calc
      _ = x ⬝ᵥ (A *ᵥ x) := hEq.symm
      _ ≤ U * (x ⬝ᵥ x) := (h x).2
      _ = (U / δ) * (δ * (x ⬝ᵥ x)) := by field_simp [hδ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ.1 (div_nonneg hU.le hδ.le)
  have ht' : t = 1 - ω * μ := by
    dsimp only [μ]
    rw [← mul_assoc, mul_inv_cancel₀ hω.ne', one_mul, sub_sub_cancel]
  have hωU : ω * (U / δ) = 1 := by dsimp [ω]; field_simp [hU.ne', hδ.ne']
  exact ⟨ht'.symm ▸ sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_left hup hω.le).trans_eq hωU),
    ht'.symm ▸ sub_le_sub_left (mul_le_mul_of_nonneg_left hlo hω.le) 1⟩

/-- The assembled diagonal, inverted and scaled by the damping weight. -/
def poissonPointJacobiResponse {I : Type*} [Fintype I] [DecidableEq I] (ω : ℝ)
    (A : Matrix I I ℝ) : Matrix I I ℝ :=
  ω • (diagPart A)⁻¹

private theorem inner_matrix_self {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (x : EuclideanSpace ℝ I) :
    ⟪L A x, x⟫_ℝ = x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toEuclideanLin, dotProduct_comm]

private theorem dot_self_eq_norm_sq {I : Type*} [Fintype I] (x : EuclideanSpace ℝ I) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- The upper stiffness bound and positive diagonal comparisons imply the
smoothing and energy-loss assumptions for the damped point-Jacobi response.
The same weight $\delta/U$ as in the spectral enclosure gives the uniform
residual comparison constant $U/(\delta/U)$. -/
theorem poissonPointJacobi_symmetricSmoother {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) {U δ : ℝ} (hU : 0 < U) (hδ : 0 < δ)
    (hdiag : ∀ i, δ ≤ A i i ∧ A i i ≤ U)
    (hupper : ∀ x : I → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ U * (x ⬝ᵥ x)) :
    SymmetricSmoother (L A) (L (poissonPointJacobiResponse (δ / U) A)) (U / (δ / U)) := by
  let ω := δ / U
  let D := diagPart A
  let M := ω⁻¹ • D
  let B := poissonPointJacobiResponse ω A
  have hω : 0 < ω := div_pos hδ hU
  have hD : IsUnit D := (isUnit_diagPart_iff A).2 fun i => ((hdiag i).1.trans_lt' hδ).ne'
  have hM : Mᵀ = M := by simp [M, D, diagPart, transpose_smul]
  have hMB : M * B = 1 := by
    change (ω⁻¹ • D) * (ω • D⁻¹) = 1
    rw [smul_mul_assoc, mul_smul_comm, Matrix.mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hD),
      smul_smul, inv_mul_cancel₀ hω.ne', one_smul]
  have hquad (x : EuclideanSpace ℝ I) : ⟪L M x, x⟫_ℝ = ω⁻¹ * (x.ofLp ⬝ᵥ (D *ᵥ x.ofLp)) := by
    rw [inner_matrix_self]
    change x.ofLp ⬝ᵥ ((ω⁻¹ • D) *ᵥ x.ofLp) = _
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hωδ : ω⁻¹ * δ = U := by
    dsimp only [ω]
    rw [inv_div]
    field_simp [hδ.ne']
  change SymmetricSmoother (L A) (L B) (U / ω)
  refine SymmetricSmoother.of_inverse (M := L M) hA.isSymmetricCoercive_toEuclideanLin ?_ ?_
    (div_pos hU hω) ?_ ?_
  · intro x y
    nth_rw 1 [← hM]
    exact toEuclideanLin_transpose_inner_left M y x
  · intro r
    rw [← toEuclideanLin_mul_apply, hMB, toEuclideanLin_one]
    rfl
  · intro x
    rw [inner_matrix_self, hquad]
    have hd := (diagPart_quadratic_bounds A hdiag x.ofLp).1
    refine (hupper x.ofLp).trans ?_
    calc
      _ = ω⁻¹ * (δ * (x.ofLp ⬝ᵥ x.ofLp)) := by rw [← mul_assoc, hωδ]
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hω.le)
  · intro x
    rw [hquad]
    have hd := (diagPart_quadratic_bounds A hdiag x.ofLp).2
    calc
      _ ≤ ω⁻¹ * (U * (x.ofLp ⬝ᵥ x.ofLp)) := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hω.le)
      _ = _ := by rw [dot_self_eq_norm_sq, ← mul_assoc, mul_comm ω⁻¹ U, ← div_eq_mul_inv]

variable {Ω : Opens V}

set_option maxHeartbeats 3800000 in
-- Match the physical nodal basis, level indices and volume-space instances.
/-- Common level bounds for the free stiffness quadratic form and its
assembled diagonal. The lower Rayleigh bound scales with the mesh diameter. -/
theorem poissonP1RedFamily_stiffness_diagonal_comparison {σD σN : Measure V}
    {traceD : H[Ω] →L[ℝ] Lp ℝ 2 σD} {traceN : H[Ω] →L[ℝ] Lp ℝ 2 σN}
    (R : PoissonP1RedHierarchy Ω traceD.ker) (hreg : definition_1_9 traceD traceN) :
    ∃ a U δ : ℝ, 0 < a ∧ 0 < U ∧ 0 < δ ∧ ∀ n,
      (∀ x : (R.level n).FreeNode → ℝ,
        a * (R.level n).mesh.meshSize ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (R.stiffness n *ᵥ x) ∧
          x ⬝ᵥ (R.stiffness n *ᵥ x) ≤ U * (x ⬝ᵥ x)) ∧
      (∀ i : (R.level n).FreeNode, δ ≤ R.stiffness n i i ∧ R.stiffness n i i ≤ U) := by
  obtain ⟨a, U, ha, hU, hA⟩ :=
    @poissonP1FreeStiffness_rayleigh Ω σD σN traceD traceN ℕ R.level
      R.nonempty_cells R.shapeRegular R.quasiUniform R.trace_ker hreg
  obtain ⟨δ, hδ, hl⟩ := exists_poissonP1Stiffness_diagonal_lower
    (fun n => (R.level n).mesh) R.shapeRegular
  have hd (n : ℕ) (i : (R.level n).FreeNode) :
      δ ≤ R.stiffness n i i ∧ R.stiffness n i i ≤ U := by
    constructor
    · simpa only [PoissonP1MeshData.stiffness, poissonStiffness, SesqForm.gramMatrix_apply,
        PoissonP1MeshData.freeNodalBasis_val] using hl n i.val
    · have h := (hA n (Pi.single i (1 : ℝ))).2
      rwa [Matrix.mulVec_single_one, single_dotProduct, single_dotProduct, Pi.single_eq_same,
        one_mul, one_mul, mul_one] at h
  exact ⟨a, U, δ, ha, hU, hδ, fun n => ⟨hA n, hd n⟩⟩

set_option maxHeartbeats 3800000 in
-- Match the physical nodal basis, level indices and volume-space instances.
/-- One damping factor for the inverse of the actual assembled stiffness
diagonal works on every level. For mesh diameter $h$ the real eigenvalues
lie between zero and $1-\kappa h^2$. -/
theorem poissonP1RedFamily_dampedJacobi_spectral {σD σN : Measure V}
    {traceD : H[Ω] →L[ℝ] Lp ℝ 2 σD} {traceN : H[Ω] →L[ℝ] Lp ℝ 2 σN}
    (R : PoissonP1RedHierarchy Ω traceD.ker) (hreg : definition_1_9 traceD traceN) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ n (t : ℝ),
      Module.End.HasEigenvalue
        (L (1 - ω • ((diagPart (R.stiffness n))⁻¹ * R.stiffness n))) t →
      t ∈ Icc 0 (1 - κ * (R.level n).mesh.meshSize ^ 2) := by
  obtain ⟨a, U, δ, ha, hU, hδ, hb⟩ :=
    @poissonP1RedFamily_stiffness_diagonal_comparison Ω σD σN traceD traceN R hreg
  refine ⟨δ / U, by positivity, (δ / U) * (a / U), by positivity, fun n t ht => ?_⟩
  let d := (R.level n).mesh.meshSize
  have hbound := poissonDampedJacobi_spectral_from_rayleigh (R.stiffness n)
    (show 0 ≤ a * d ^ 2 from mul_nonneg ha.le (sq_nonneg _)) hU hδ (hb n).2 (hb n).1 ht
  exact ⟨hbound.1, hbound.2.trans_eq (show
    1 - δ / U * (a * d ^ 2 / U) = 1 - δ / U * (a / U) * d ^ 2 by ring)⟩

end
end ElmanSilvesterWathen.Chapter02
