/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.SpatialStiffness

/-! # Energy of an incident affine tetrahedral hat -/

namespace ElmanSilvesterWathen.Chapter01.PoissonTetrahedralMesh

open Approximation EuclideanSpace Matrix MeasureTheory Metric MvPolynomial Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 3
local notation "H[" Ω "]" => SobolevEuclidean 3 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)

private def baryLinear (j : Fin 4) : V →L[ℝ] ℝ :=
  Fin.cases (-∑ k : Fin 3, EuclideanSpace.proj k) (fun k => EuclideanSpace.proj k) j

private theorem eval_bary_eq_linear_add (j : Fin 4) (x : V) :
    eval (fun k => x k) (SimplexLagrange.bary j) = baryLinear j x + (if j = 0 then 1 else 0) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [SimplexLagrange.bary, baryLinear, sub_eq_add_neg, add_comm]
  · simp [SimplexLagrange.bary, baryLinear]

private theorem point_mem_cellClosure {Ω : Opens V} {I : Type*}
    (M : PoissonTetrahedralMesh Ω I) (i : I) (j : Fin 4) :
    poissonTetrahedronVertex (M.linear i) (M.origin i) j ∈
      closure (M.partition.cell i : Set V) := by
  apply (mem_poissonAffineTetrahedron_closure (M.linear i) (M.origin i) _).2
  rw [poissonTetrahedronVertex, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  exact poissonTetrahedronReferencePoint_mem_closure (SimplexLagrange.p1Node_mem j)

set_option maxHeartbeats 2500000 in
-- The continuous hat and its weak Sobolev representative are identified cellwise.
/-- The volume of any incident cell times the reciprocal squared level
size bounds the energy of the physical unit nodal hat from below. -/
private theorem incident_cell_volume_le_energy {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonTetrahedralMesh Ω I) (a : M.freeNodes SimplexLagrange.p1Node)
    (i : I) (j : Fin 4) (ha : poissonTetrahedronVertex (M.linear i) (M.origin i) j = a.val)
    {h : ℝ} (hdiam : Metric.diam (M.partition.cell i : Set V) ≤ h) :
    (volume (M.partition.cell i : Set V)).toReal ≤ h ^ 2 * M.p1Stiffness a a := by
  classical
  let p := poissonTetrahedronVertex (M.linear i) (M.origin i)
  have hp : Function.Injective p := by
    intro l m he
    have hv := WithLp.toLp_injective 2 ((M.linear i).injective (add_right_cancel he))
    have hs := congrArg (fun x => eval x (SimplexLagrange.bary l)) hv
    by_contra hne
    simp [SimplexLagrange.eval_bary_p1Node, hne] at hs
  let aData := tetraNodalDataL (M.freeNodes SimplexLagrange.p1Node) (Pi.single a (1 : ℝ))
  have hdata (k : Fin 4) : aData (p k) = if k = j then 1 else 0 := by
    by_cases hkj : k = j
    · subst k
      rw [ite_eq_left rfl, show p j = a.val from ha]
      exact (tetraNodalDataL_at _ _ a).trans (Pi.single_eq_same _ _)
    · rw [ite_eq_right hkj]
      by_cases hk : p k ∈ M.freeNodes SimplexLagrange.p1Node
      · let b : M.freeNodes SimplexLagrange.p1Node := ⟨p k, hk⟩
        have hb : b ≠ a := fun e => hkj (hp ((congrArg Subtype.val e).trans ha.symm))
        exact (tetraNodalDataL_at _ _ b).trans (Pi.single_eq_of_ne hb _)
      · exact tetraNodalDataL_eqOn_zero disjoint_compl_right _ hk
  let K := (baryLinear j).comp ((M.linear i).symm : V →L[ℝ] V)
  let φ (x : V) := eval (fun k => (M.linear i).symm (x - M.origin i) k)
    (SimplexLagrange.bary j)
  let b := (if j = 0 then 1 else 0 : ℝ) - K (M.origin i)
  have hφ : φ = fun x => K x + b := by
    funext x
    dsimp only [φ]
    rw [eval_bary_eq_linear_add]
    change K (x - M.origin i) + _ = _
    rw [map_sub]
    dsimp only [b]
    ring
  have hc : ContDiff ℝ 1 φ := by rw [hφ]; exact K.contDiff.add contDiff_const
  have hder (x : V) : fderiv ℝ φ x = K := by
    rw [hφ]
    exact (K.hasFDerivAt.add_const b).fderiv
  have hloc : EqOn (M.p1NodalHat a) φ (closure (M.partition.cell i : Set V)) := by
    intro x hx
    change M.p1Interpolate aData x = φ x
    rw [M.p1Interpolate_eqOn _ i hx]
    simp only [poissonTetrahedronP1Interpolate, poissonTetrahedronNodalInterpolate,
      nodalInterp_apply]
    change (∑ k : Fin 4, eval (fun l => (M.linear i).symm (x - M.origin i) l)
      (SimplexLagrange.bary k) • aData (p k)) = φ x
    simp only [hdata, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [φ]
    · intro k _ hkj
      simp [hkj]
    · simp
  have hnode (k : Fin 4) : φ (p k) = if j = k then 1 else 0 := by
    change eval (fun l => (M.linear i).symm
      ((M.linear i) (WithLp.toLp 2 (SimplexLagrange.p1Node k)) + M.origin i - M.origin i) l)
        (SimplexLagrange.bary j) = _
    rw [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
    exact SimplexLagrange.eval_bary_p1Node j k
  let q := p j - p (j + 1)
  have hneq : j ≠ j + 1 := by fin_cases j <;> decide
  have hKq : K q = 1 := by
    have h₀ := hnode j
    have h₁ := hnode (j + 1)
    rw [hφ, ite_eq_left rfl] at h₀
    rw [hφ, ite_eq_right hneq] at h₁
    change K (p j - p (j + 1)) = _
    rw [map_sub]
    linarith
  have hBound : Bornology.IsBounded (M.partition.cell i : Set V) :=
    M.bounded.subset (SetLike.coe_subset_coe.2 (M.cell_le i))
  have hlen : ‖q‖ ≤ h := by
    change ‖p j - p (j + 1)‖ ≤ h
    rw [← dist_eq_norm]
    have hd := Metric.dist_le_diam_of_mem hBound.closure
      (point_mem_cellClosure M i j) (point_mem_cellClosure M i (j + 1))
    rw [Metric.diam_closure] at hd
    exact hd.trans hdiam
  let d (k : Fin 3) := K (EuclideanSpace.single k 1)
  let G := ∑ k : Fin 3, (d k) ^ 2
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdot : (∑ k : Fin 3, d k * q k) = K q := by
    let B := EuclideanSpace.basisFun (Fin 3) ℝ
    have hq := B.sum_repr q
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, B] at hq
    calc
      _ = ∑ k : Fin 3, K (q k • EuclideanSpace.single k (1 : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      _ = _ := (map_sum K _ _).symm.trans (congrArg (fun x : V => K x) hq)
  have hlow : 1 ≤ G * h ^ 2 := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d (fun k => q k)
    rw [hdot, hKq, one_pow] at hCS
    have hq := pow_le_pow_left₀ (norm_nonneg _) hlen 2
    rw [EuclideanSpace.norm_sq_eq] at hq
    simp only [Real.norm_eq_abs, sq_abs] at hq
    exact hCS.trans (mul_le_mul_of_nonneg_left hq hG)
  let v : H[Ω] := (M.p1NodalBasis a).val.val
  let cell := M.partition.cell i
  let vc : H[cell] := restrictL ℝ (basisFun (Fin 3) ℝ).toBasis 1 2 volume (M.cell_le i) v
  have hv : fn vc =ᵐ[μ[cell]] φ := by
    refine (fn_restrictL (M.cell_le i) v).trans ?_
    filter_upwards [ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl)
      (M.p1NodalBasis_ae_eq a), ae_restrict_mem cell.isOpen.measurableSet] with x hx hxc
    exact hx.trans (hloc (subset_closure hxc))
  have hgrad (k : Fin 3) :
      (weakDeriv v (MultiIndexLE.single k) : V → ℝ) =ᵐ[μ[cell]] fun _ => d k := by
    refine (weakDeriv_restrictL (M.cell_le i) v (MultiIndexLE.single k)).symm.trans ?_
    refine (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn
      cell hc.contDiffOn hv k).mono fun x hx => ?_
    change (weakDeriv vc (MultiIndexLE.single k) : V → ℝ) x = d k
    rw [hx]
    change (fderiv ℝ φ x) (EuclideanSpace.single k 1) = d k
    rw [hder]
  let density (x : V) := ∑ k : Fin 3, (weakDeriv v (MultiIndexLE.single k) x) ^ 2
  have hdensity : density =ᵐ[μ[cell]] fun _ => G := by
    filter_upwards [ae_all_iff.mpr hgrad] with x hx
    exact Finset.sum_congr rfl fun k _ => by rw [hx k]
  have hint : Integrable density μ[Ω] := by
    refine integrable_finsetSum _ fun k _ => ?_
    simp only [sq]
    let f : V → ℝ := weakDeriv v (MultiIndexLE.single k)
    change Integrable (f * f) μ[Ω]
    exact (Lp.memLp (weakDeriv v (MultiIndexLE.single k))).integrable_mul
      (Lp.memLp (weakDeriv v (MultiIndexLE.single k)))
  have heng : (volume (cell : Set V)).toReal * G ≤ M.p1Stiffness a a := by
    change _ ≤ Elliptic.dirichletForm Ω v v
    rw [Elliptic.dirichletForm_apply]
    have hm := integral_mono_measure (Measure.restrict_mono (M.cell_le i) le_rfl)
      (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun k _ => sq_nonneg _) hint
    change (∫ x, density x ∂μ[cell]) ≤ (∫ x, density x ∂μ[Ω]) at hm
    rw [integral_congr_ae hdensity, integral_const, measureReal_def, Measure.restrict_apply_univ,
      smul_eq_mul] at hm
    simpa only [sq, density] using hm
  calc
    _ ≤ (volume (cell : Set V)).toReal * (G * h ^ 2) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hlow ENNReal.toReal_nonneg
    _ = h ^ 2 * ((volume (cell : Set V)).toReal * G) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left heng (sq_nonneg _)

/-- The physical stiffness diagonal of each free tetrahedral vertex is at
least $(4pi/3)(	heta/2)^3 h$, for a level with the common inscribed diameter
fraction $	heta$ and diameter cap $h$. -/
theorem p1Stiffness_diagonal_lower {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonTetrahedralMesh Ω I) {θ h : ℝ} (hθ : 0 < θ)
    (hs : SpatialMeshScale M.partition θ h) (a : M.freeNodes SimplexLagrange.p1Node) :
    (4 * Real.pi / 3) * (θ / 2) ^ 3 * h ≤ M.p1Stiffness a a := by
  obtain ⟨⟨i, j⟩, hj⟩ := a.property.1
  have hpre := incident_cell_volume_le_energy M a i j hj (hs.diameter_le i)
  obtain ⟨z, hz⟩ := hs.inball i
  have hb := toReal_volume_ge_of_closedBall_subset
    (M.bounded.subset (SetLike.coe_subset_coe.2 (M.cell_le i)))
    (div_nonneg (mul_nonneg hθ.le hs.positive.le) (by norm_num)) hz
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs.positive)
  calc
    _ = (4 * Real.pi / 3) * (θ * h / 2) ^ 3 := by ring
    _ ≤ _ := hb.trans hpre

end
end ElmanSilvesterWathen.Chapter01.PoissonTetrahedralMesh
