/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Approximation.Quadrature.Tetrahedron
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.TetrahedralNodalSpaces
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.TensorPressureMass

/-!
# Elman, Silvester and Wathen, Chapter 4: Tetrahedral pressure mass and its diagonal

The affine barycentric basis gives the local Gram matrix $|K|(I+\mathbf{1}\mathbf{1}^T)/20$. The
physical pressure hats on the full vertex set yield the global matrix by scatter assembly. The
diagonal comparison gives the tetrahedral constants of Remark 4.4 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 PoissonTetrahedralMesh Approximation EuclideanSpace Matrix MeasureTheory
open MvPolynomial Nat Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Kref" => EuclideanSpace.referenceTetrahedron

private theorem referenceTetrahedron_ae_eq_closure :
    (Kref : Set V) =ᵐ[volume] closure (Kref : Set V) := by
  let R := ContinuousLinearEquiv.refl ℝ V
  have hK : poissonAffineTetrahedron R 0 = Kref := by
    apply SetLike.coe_injective
    simpa only [R, ContinuousLinearEquiv.refl_apply, add_zero, image_id'] using
      (poissonAffineTetrahedron_image R 0).symm
  have hNull : volume (frontier (Kref : Set V)) = 0 := by
    rw [← hK]
    exact measure_mono_null (poissonAffineTetrahedron_frontier_subset R 0)
      (measure_iUnion_null fun j => Measure.addHaar_affineSubspace volume _
        (poissonTetrahedronFacePlane_ne_top R 0 j))
  have hAvoid : ∀ᵐ x ∂(volume : Measure V), x ∉ frontier (Kref : Set V) := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hNull
  filter_upwards [hAvoid] with x hx
  exact propext ⟨fun h => subset_closure h, fun h => by
    by_contra hn
    exact hx ⟨h, fun hi => hn (interior_subset hi)⟩⟩

private theorem integral_referenceTetrahedron_barycentric (a b c d : ℕ) :
    ∫ x in (Kref : Set V), x 0 ^ a * x 1 ^ b * x 2 ^ c * (1 - x 0 - x 1 - x 2) ^ d =
      (a ! * b ! * c ! * d ! : ℝ) / (a + b + c + d + 3)! := by
  rw [Measure.restrict_congr_set referenceTetrahedron_ae_eq_closure]
  exact Quadrature.integral_closedReferenceTetrahedron_barycentric a b c d

private theorem referenceTetrahedron_volume_real : (volume (Kref : Set V)).toReal = 1 / 6 := by
  have h := integral_referenceTetrahedron_barycentric 0 0 0 0
  norm_num [setIntegral_const, Measure.real_def, Nat.factorial, smul_eq_mul] at h ⊢
  exact h

private theorem eval_referenceBary_zero (x : V) :
    eval (WithLp.ofLp x) (SimplexLagrange.bary (0 : Fin 4)) = 1 - x 0 - x 1 - x 2 := by
  simp [SimplexLagrange.bary, Fin.sum_univ_three]
  ring

private theorem eval_referenceBary_succ (x : V) (i : Fin 3) :
    eval (WithLp.ofLp x) (SimplexLagrange.bary i.succ) = x i := by
  simp [SimplexLagrange.bary]

private theorem eval_referenceBary (x : V) (i : Fin 4) :
    eval (WithLp.ofLp x) (SimplexLagrange.bary i) = ![1 - x 0 - x 1 - x 2, x 0, x 1, x 2] i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact eval_referenceBary_zero x
  · rw [eval_referenceBary_succ]
    fin_cases j <;> rfl

private theorem referenceTetrahedron_bary_mass (i j : Fin 4) :
    ∫ x in (Kref : Set V), eval (WithLp.ofLp x) (SimplexLagrange.bary i) *
        eval (WithLp.ofLp x) (SimplexLagrange.bary j) =
      if i = j then 1 / (60 : ℝ) else 1 / 120 := by
  let a (k : Fin 4) : ℕ := (if k = i then 1 else 0) + (if k = j then 1 else 0)
  have he : (fun x : V => eval (WithLp.ofLp x) (SimplexLagrange.bary i) *
      eval (WithLp.ofLp x) (SimplexLagrange.bary j)) =
        fun x => x 0 ^ a 1 * x 1 ^ a 2 * x 2 ^ a 3 * (1 - x 0 - x 1 - x 2) ^ a 0 := by
    funext x
    fin_cases i <;> fin_cases j <;>
      norm_num [a, eval_referenceBary] <;> ring
  rw [he, integral_referenceTetrahedron_barycentric]
  fin_cases i <;> fin_cases j <;> norm_num [a, Nat.factorial]

/-- Each physical pressure shape is the pulled-back barycentric coordinate. -/
def poissonTetrahedronP1PressureShape (T : V ≃L[ℝ] V) (c : V) (i : Fin 4) (x : V) : ℝ :=
  eval (WithLp.ofLp (T.symm (x - c))) (SimplexLagrange.bary i)

/-- The local physical pressure Gram matrix on an affine tetrahedron. -/
def poissonTetrahedronP1PressureMass (T : V ≃L[ℝ] V) (c : V) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ∫ x in (poissonAffineTetrahedron T c : Set V),
    poissonTetrahedronP1PressureShape T c i x * poissonTetrahedronP1PressureShape T c j x

/-- The affine tetrahedron has barycentric Gram matrix $|K|(I+\mathbf{1}\mathbf{1}^T)/20$. -/
theorem poissonTetrahedronP1PressureMass_eq (T : V ≃L[ℝ] V) (c : V) :
    poissonTetrahedronP1PressureMass T c =
      ((volume (poissonAffineTetrahedron T c : Set V)).toReal / 20) •
        ((1 : Matrix (Fin 4) (Fin 4) ℝ) + Matrix.of (fun _ _ => (1 : ℝ))) := by
  let K := poissonAffineTetrahedron T c
  let J := (ENNReal.ofReal |(LinearMap.det (T.symm : V →ₗ[ℝ] V))⁻¹|).toReal
  have heq : (fun x => T.symm x + -T.symm c) ⁻¹' (Kref : Set V) = (K : Set V) :=
    (affine_image_eq_affine_symm_preimage T c _).symm.trans (poissonAffineTetrahedron_image T c)
  have hIntegral (g : V → ℝ) :
      (∫ x in (K : Set V), g (T.symm (x - c))) = J * ∫ x in (Kref : Set V), g x := by
    have h := setIntegral_comp_affine (μ := volume) T.symm (-T.symm c) g (Kref : Set V)
    rw [heq] at h
    simpa only [J, sub_eq_add_neg, map_add, map_neg, smul_eq_mul] using h
  have hvol : (volume (K : Set V)).toReal = J * (1 / 6) := by
    have h := hIntegral (fun _ => (1 : ℝ))
    simpa only [setIntegral_const, Measure.real_def, smul_eq_mul, mul_one,
      referenceTetrahedron_volume_real] using h
  ext i j
  change (∫ x in (K : Set V), poissonTetrahedronP1PressureShape T c i x *
      poissonTetrahedronP1PressureShape T c j x) =
    ((volume (K : Set V)).toReal / 20) * ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j + 1)
  unfold poissonTetrahedronP1PressureShape
  rw [hIntegral (fun x => eval (WithLp.ofLp x) (SimplexLagrange.bary i) *
    eval (WithLp.ofLp x) (SimplexLagrange.bary j)), referenceTetrahedron_bary_mass, hvol,
    Matrix.one_apply]
  split_ifs <;> ring

private theorem tetraUnitMass_quadratic (a : Fin 4 → ℝ) :
    a ⬝ᵥ (((1 : Matrix (Fin 4) (Fin 4) ℝ) + Matrix.of (fun _ _ => (1 : ℝ))) *ᵥ a) =
      a ⬝ᵥ a + (∑ j, a j) ^ 2 := by
  have hones : (Matrix.of (fun _ _ => (1 : ℝ)) : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ a =
      fun _ => ∑ j, a j := by
    funext j
    simp [Matrix.mulVec, dotProduct]
  rw [add_mulVec, one_mulVec, hones, dotProduct_add]
  simp [dotProduct, pow_two, Finset.sum_mul]

/-- The local tetrahedral pressure mass is bounded by its own diagonal. -/
theorem poissonTetrahedronP1PressureMass_diagonalBounds (T : V ≃L[ℝ] V) (c : V) :
    MassDiagonalBounds (1 / 2) (5 / 2) (poissonTetrahedronP1PressureMass T c) := by
  let s := (volume (poissonAffineTetrahedron T c : Set V)).toReal / 20
  let B : Matrix (Fin 4) (Fin 4) ℝ := 1 + Matrix.of (fun _ _ => (1 : ℝ))
  have hs : 0 ≤ s := by positivity
  have hm : poissonTetrahedronP1PressureMass T c = s • B :=
    poissonTetrahedronP1PressureMass_eq T c
  have hd : diagonal (poissonTetrahedronP1PressureMass T c).diag =
      (2 * s) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [hm]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [B, Matrix.diag, mul_comm, two_mul]
    · simp [hij]
  intro a
  rw [hd, hm, smul_mulVec, one_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, tetraUnitMass_quadratic]
  have hCS : (∑ j, a j) ^ 2 ≤ 4 * (a ⬝ᵥ a) := by
    simpa [dotProduct, pow_two] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4)) (fun _ => (1 : ℝ)) a)
  constructor
  · calc
      _ = s * (a ⬝ᵥ a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hs
  · calc
      _ ≤ s * (a ⬝ᵥ a + 4 * (a ⬝ᵥ a)) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hCS) hs
      _ = _ := by ring

namespace TetrahedralPressure

variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)
local notation "N" => PoissonTetrahedralMesh.nodes M SimplexLagrange.p1Node

/-- The local pressure vertex identified with its physical mesh node. -/
def node (i : I) (j : Fin 4) : N :=
  ⟨poissonTetrahedronVertex (M.linear i) (M.origin i) j, ⟨(i, j), rfl⟩⟩

private theorem node_injective (i : I) : Function.Injective (node M i) := by
  intro j k h
  have he : SimplexLagrange.p1Node j = SimplexLagrange.p1Node k :=
    WithLp.toLp_injective _ ((M.linear i).injective (add_right_cancel (congrArg Subtype.val h)))
  by_contra hn
  have h₁ := (SimplexLagrange.p1_isNodal 3).eval_self j
  have h₀ := (SimplexLagrange.p1_isNodal 3).eval_of_ne j k hn
  rw [← he] at h₀
  exact one_ne_zero (h₁.symm.trans h₀)

/-- The full physical vertex hat used for the conforming pressure space. -/
def hat (a : N) : V → ℝ := by
  classical
  exact M.p1Interpolate (tetraNodalDataL N (Pi.single a 1))

private theorem hat_memLp [Finite I] (a : N) :
    MemLp (hat M a) 2 (volume.restrict (Ω : Set V)) := by
  classical
  exact (M.p1Interpolate_memSobolev (tetraNodalDataL N (Pi.single a 1)) 2).memLp

open Classical in
/-- The pressure hats have the physical Kronecker nodal values. -/
theorem hat_at_node (a b : N) : hat M a b = if b = a then 1 else 0 := by
  classical
  let w : N → ℝ := Pi.single a 1
  calc
    hat M a b = tetraNodalDataL N w b := M.p1Interpolate_node_value _ b.property
    _ = w b := tetraNodalDataL_at N w b
    _ = _ := by simp [w, Pi.single_apply]

private def localHat (i : I) (a : N) (x : V) : ℝ := by
  classical
  exact ∑ j : Fin 4, if node M i j = a then
    poissonTetrahedronP1PressureShape (M.linear i) (M.origin i) j x else 0

private theorem hat_on_cell (i : I) (a : N) {x : V} (hx : x ∈ M.partition.cell i) :
    hat M a x = localHat M i a x := by
  classical
  unfold hat
  rw [M.p1Interpolate_eqOn _ i (subset_closure hx)]
  simp only [poissonTetrahedronP1Interpolate, poissonTetrahedronNodalInterpolate,
    nodalInterp_apply, localHat]
  refine Finset.sum_congr rfl fun j _ => ?_
  change poissonTetrahedronP1PressureShape (M.linear i) (M.origin i) j x •
      tetraNodalDataL N (Pi.single a 1) (node M i j) = _
  rw [tetraNodalDataL_at N (Pi.single a 1) (node M i j)]
  by_cases hj : node M i j = a <;> simp [hj, smul_eq_mul]

private theorem localHat_at_vertex (i : I) (j : Fin 4) (x : V) :
    localHat M i (node M i j) x =
      poissonTetrahedronP1PressureShape (M.linear i) (M.origin i) j x := by
  classical
  simp [localHat, (node_injective M i).eq_iff]

private theorem localHat_off_cell (i : I) (a : N) (ha : a ∉ Set.range (node M i)) (x : V) :
    localHat M i a x = 0 := by
  classical
  have he (j : Fin 4) : node M i j ≠ a := fun h => ha ⟨j, h⟩
  simp [localHat, he]

/-- The global pressure mass matrix is the volume Gram matrix of the physical hats. -/
def mass : Matrix N N ℝ :=
  Matrix.of fun a b => ∫ x in (Ω : Set V), hat M a x * hat M b x

private def cellGram (i : I) : Matrix N N ℝ :=
  Matrix.of fun a b => ∫ x in (M.partition.cell i : Set V), hat M a x * hat M b x

private theorem mass_eq_sum_cellGram [Fintype I] : mass M = ∑ i, cellGram M i := by
  ext a b
  have hi : Integrable (fun x => hat M a x * hat M b x) (volume.restrict (Ω : Set V)) := by
    change Integrable (hat M a * hat M b) (volume.restrict (Ω : Set V))
    exact (hat_memLp M a).integrable_mul (hat_memLp M b)
  rw [Matrix.sum_apply]
  change (∫ x in (Ω : Set V), hat M a x * hat M b x) = _
  rw [M.partition.volume_restrict_eq_sum, ← Measure.sum_fintype] at hi ⊢
  rw [integral_sum_measure hi, tsum_fintype]
  rfl

private theorem cellGram_eq_scatter [DecidableEq N] (i : I) :
    cellGram M i =
      connectivity (node M i) * poissonTetrahedronP1PressureMass (M.linear i) (M.origin i) *
        (connectivity (node M i))ᵀ := by
  have hsub : (cellGram M i).submatrix (node M i) (node M i) =
      poissonTetrahedronP1PressureMass (M.linear i) (M.origin i) := by
    ext a b
    apply setIntegral_congr_fun (M.partition.cell i).isOpen.measurableSet
    intro x hx
    change hat M (node M i a) x * hat M (node M i b) x = _
    simp only [hat_on_cell M i _ hx, localHat_at_vertex]
  rw [← hsub]
  symm
  apply connectivity_mul_submatrix_mul_transpose (node_injective M i)
  intro a b hab
  change (∫ x in (M.partition.cell i : Set V), hat M a x * hat M b x) = 0
  trans ∫ _x in (M.partition.cell i : Set V), (0 : ℝ)
  swap
  · simp
  apply setIntegral_congr_fun (M.partition.cell i).isOpen.measurableSet
  rcases hab with h | h
  · intro x hx
    simp [hat_on_cell M i a hx, localHat_off_cell M i a h]
  · intro x hx
    simp [hat_on_cell M i b hx, localHat_off_cell M i b h]

/-- The physical pressure mass is the scatter sum of the tetrahedral Gram matrices. -/
theorem mass_assembly [Fintype I] [DecidableEq N] :
    mass M = ∑ i, connectivity (node M i) *
      poissonTetrahedronP1PressureMass (M.linear i) (M.origin i) * (connectivity (node M i))ᵀ := by
  rw [mass_eq_sum_cellGram M]
  exact Finset.sum_congr rfl fun i _ => cellGram_eq_scatter M i

/-- The local diagonal comparison is inherited by the full tetrahedral pressure mass. -/
theorem mass_diagonalBounds [Finite I] [Fintype N] [DecidableEq N] :
    MassDiagonalBounds (1 / 2) (5 / 2) (mass M) := by
  let _ := Fintype.ofFinite I
  rw [mass_assembly M]
  exact assembledMass_diagonalBounds (node M) (node_injective M)
    (fun i => poissonTetrahedronP1PressureMass (M.linear i) (M.origin i))
    (fun i => poissonTetrahedronP1PressureMass_diagonalBounds (M.linear i) (M.origin i))

/-- Each pressure hat has a positive squared volume norm. -/
theorem mass_diagonal_pos [Finite I] (a : N) : 0 < (mass M).diag a := by
  classical
  let μ := volume.restrict (Ω : Set V)
  let u := (hat_memLp M a).toLp (hat M a)
  have hn : u ≠ 0 := by
    intro h
    have hu : (u : V → ℝ) =ᵐ[μ] hat M a := (hat_memLp M a).coeFn_toLp
    rw [h] at hu
    have hzero : hat M a =ᵐ[μ] (0 : V → ℝ) := hu.symm.trans (Lp.coeFn_zero ℝ 2 μ)
    have hcont : ContinuousOn (hat M a) (closure (Ω : Set V)) := by
      unfold hat
      exact M.p1Interpolate_continuousOn _
    obtain ⟨⟨i, j⟩, hx⟩ := a.property
    have ha : (a : V) ∈ closure (Ω : Set V) := by
      apply closure_mono (SetLike.coe_subset_coe.2 (M.cell_le i))
      apply (mem_poissonAffineTetrahedron_closure (M.linear i) (M.origin i) _).2
      rw [← hx, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
      exact poissonTetrahedronReferencePoint_mem_closure (SimplexLagrange.p1Node_mem j)
    have he := hcont.eqOn_closure_of_ae_eq Ω.isOpen continuousOn_const hzero ha
    change hat M a a = (0 : ℝ) at he
    rw [hat_at_node, ite_eq_left rfl] at he
    exact one_ne_zero he
  have hq : ‖u‖ ^ 2 = (mass M).diag a := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [(hat_memLp M a).coeFn_toLp] with x hx
    rw [hx]
  rw [← hq]
  exact pow_pos (norm_pos_iff.mpr hn) 2

/-- The pressure mass diagonal is positive definite on the full nodal set. -/
theorem diagonal_posDef [Finite I] [DecidableEq N] :
    (diagonal (mass M).diag).PosDef :=
  Matrix.posDef_diagonal_iff.mpr (mass_diagonal_pos M)

/-- The Rayleigh quotient of the physical pressure mass and its diagonal. -/
def rayleigh [Fintype N] [DecidableEq N] (q : N → ℝ) : ℝ :=
  (q ⬝ᵥ (mass M *ᵥ q)) / (q ⬝ᵥ (diagonal (mass M).diag *ᵥ q))

/-- The tetrahedral pressure mass pencil has spectrum in $[1/2,5/2]$. -/
theorem mass_pencilSpectrum [Finite I] [Fintype N] [DecidableEq N] :
    pencilSpectrum (mass M) (diagonal (mass M).diag) ⊆ Icc (1 / 2 : ℝ) (5 / 2) := by
  intro μ hμ
  obtain ⟨q, hq, he⟩ := (mem_pencilSpectrum_iff_exists _ _ _).mp hμ
  have hT : 0 < q ⬝ᵥ (diagonal (mass M).diag *ᵥ q) := by
    simpa only [star_trivial] using (diagonal_posDef M).dotProduct_mulVec_pos hq
  obtain ⟨hl, hu⟩ := mass_diagonalBounds M q
  rw [he, dotProduct_smul, smul_eq_mul] at hl hu
  exact ⟨le_of_mul_le_mul_right hl hT, le_of_mul_le_mul_right hu hT⟩

end TetrahedralPressure

/-- **Remark 4.4** of [elman2014finite] for the conforming affine
tetrahedral $P_1$ pressure space. -/
theorem remark_4_4 {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonTetrahedralMesh Ω I)
    [Fintype (M.nodes SimplexLagrange.p1Node)] [DecidableEq (M.nodes SimplexLagrange.p1Node)]
    (q : M.nodes SimplexLagrange.p1Node → ℝ) (hq : q ≠ 0) :
    (1 / Real.sqrt 2) ^ 2 ≤ TetrahedralPressure.rayleigh M q ∧
      TetrahedralPressure.rayleigh M q ≤ (Real.sqrt (5 / 2)) ^ 2 := by
  have hT : 0 < q ⬝ᵥ (diagonal (TetrahedralPressure.mass M).diag *ᵥ q) := by
    simpa only [star_trivial] using (TetrahedralPressure.diagonal_posDef M).dotProduct_mulVec_pos hq
  obtain ⟨hl, hu⟩ := TetrahedralPressure.mass_diagonalBounds M q
  rw [div_pow, Real.sq_sqrt (by norm_num), one_pow, Real.sq_sqrt (by norm_num)]
  exact ⟨(le_div_iff₀ hT).2 hl, (div_le_iff₀ hT).2 hu⟩

end
end ElmanSilvesterWathen.Chapter04
