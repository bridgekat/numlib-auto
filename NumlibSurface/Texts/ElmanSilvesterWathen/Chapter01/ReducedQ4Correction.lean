/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularBubbleEstimator

/-!
# Elman, Silvester and Wathen, Chapter 1: Reduced biquartic correction for Q2 Poisson approximation

The level-c node set follows Q. Liao, §2.3.3, Figure 2.8 and IFISS 3.6
`diffusion/diffpost_q2_with_q4.m`. Its physical polynomial traces define the cell and arclength
residual moments.

[Source for the node reduction](https://eprints.maths.manchester.ac.uk/1571/1/QifengLiaoThesis.pdf)
This material accompanies Chapter 1 of [elman2014finite].
-/

open Approximation EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)

/-- The Cartesian nodes retained in the level-c Q4 reduction. Both coordinates
avoid the midpoint, and at least one is an interior quarter point. -/
abbrev ReducedQ4Node :=
  {i : Fin 2 → Fin 5 // i 0 ≠ 2 ∧ i 1 ≠ 2 ∧ (i 0 = 1 ∨ i 0 = 3 ∨ i 1 = 1 ∨ i 1 = 3)}

/-- The complete level-c correction has twelve degrees of freedom. -/
theorem reducedQ4Node_card : Fintype.card ReducedQ4Node = 12 := by decide

private def q4Axis (i : Fin 5) : ℝ := (i.val : ℝ) / 2 - 1

private theorem q4Axis_injective : Function.Injective q4Axis := by
  intro i j h
  apply Fin.ext
  have he : (i.val : ℝ) = j.val := by unfold q4Axis at h; linarith
  exact_mod_cast he

private def q4Node (T : PoissonRectangle) (i : Fin 2 → Fin 5) : V :=
  T.linearPart (poissonReferenceTensorNode q4Axis i) + T.center

private def q4Shape (T : PoissonRectangle) (i : Fin 2 → Fin 5) (x : V) : ℝ :=
  TensorLagrange.shape q4Axis i (fun j => T.linearPart.symm (x - T.center) j)

private theorem q4Shape_on_node (T : PoissonRectangle) (i j : Fin 2 → Fin 5) :
    q4Shape T i (q4Node T j) = if i = j then (1 : ℝ) else 0 := by
  have h : IsNodalBasis (TensorLagrange.node (ι := Fin 2) q4Axis)
      (TensorLagrange.shape q4Axis) := TensorLagrange.isNodalBasis q4Axis_injective
  have he : q4Shape T i (q4Node T j) =
      TensorLagrange.shape q4Axis i (TensorLagrange.node q4Axis j) := by
    rw [q4Shape, q4Node, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [he]
  split_ifs with hij
  · subst j
    exact h.eval_self i
  · exact h.eval_of_ne i j hij

private theorem q4Node_mem_closure (T : PoissonRectangle) (i : Fin 2 → Fin 5) :
    q4Node T i ∈ closure (T.cell : Set V) := by
  let y := poissonReferenceTensorNode q4Axis i
  have hbox (j : Fin 2) : y j ∈ Icc (-1 : ℝ) 1 := by
    change q4Axis (i j) ∈ Icc (-1 : ℝ) 1
    generalize i j = k
    fin_cases k <;> norm_num [q4Axis, Set.mem_Icc]
  have href : y ∈ closure (poissonReferenceSquare : Set V) := by
    have ht : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo (by norm_num)]; simp
    have hsub : (fun t : ℝ => t • y) '' Ioo (0 : ℝ) 1 ⊆ (poissonReferenceSquare : Set V) := by
      rintro _ ⟨t, ht, rfl⟩
      have hx (j : Fin 2) : t * y j ∈ Ioo (-1 : ℝ) 1 := by
        have hl : -1 < t * (-1) := by
          rw [mul_neg, mul_one]
          exact neg_lt_neg ht.2
        have hu : t * y j ≤ t := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbox j).2 ht.1.le
        exact ⟨hl.trans_le (mul_le_mul_of_nonneg_left (hbox j).1 ht.1.le), hu.trans_lt ht.2⟩
      exact ⟨(hx 0).1, (hx 0).2, (hx 1).1, (hx 1).2⟩
    have hcont : Continuous (fun t : ℝ => t • y) := continuous_id.smul continuous_const
    simpa using (closure_mono hsub (image_closure_subset_closure_image hcont
      (mem_image_of_mem (fun t : ℝ => t • y) ht)))
  have hcont : Continuous (fun x : V => T.linearPart x + T.center) :=
    T.linearPart.continuous.add continuous_const
  have h := image_closure_subset_closure_image hcont (mem_image_of_mem _ href)
  rwa [T.image_ref] at h

private theorem q4Shape_contDiff (T : PoissonRectangle) (i : Fin 2 → Fin 5) :
    ContDiff ℝ 1 (q4Shape T i) :=
  (referenceTensorShape_contDiff q4Axis i 1).comp
    (T.linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))

private theorem q4Shape_sobolev_exists (T : PoissonRectangle) (i : ReducedQ4Node) :
    ∃ u : H[T.cell], fn u =ᵐ[μ[T.cell]] q4Shape T i := by
  have hb : Bornology.IsBounded (T.cell : Set V) :=
    Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)
  exact ((ContDiff.memSobolev_of_isBounded hb (q4Shape_contDiff T i) 2).memSobolevMultiIndex
    (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex

private def q4ShapeH1 (T : PoissonRectangle) (i : ReducedQ4Node) : H[T.cell] :=
  (q4Shape_sobolev_exists T i).choose

private theorem fn_q4ShapeH1 (T : PoissonRectangle) (i : ReducedQ4Node) :
    fn (q4ShapeH1 T i) =ᵐ[μ[T.cell]] q4Shape T i :=
  (q4Shape_sobolev_exists T i).choose_spec

private def q4Combination (T : PoissonRectangle) (c : ReducedQ4Node → ℝ) (x : V) : ℝ :=
  ∑ i, c i * q4Shape T i x

private theorem q4Combination_continuous (T : PoissonRectangle) (c : ReducedQ4Node → ℝ) :
    Continuous (q4Combination T c) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (q4Shape_contDiff T i).continuous

private theorem q4Combination_on_node (T : PoissonRectangle)
    (c : ReducedQ4Node → ℝ) (j : ReducedQ4Node) : q4Combination T c (q4Node T j) = c j := by
  classical
  simp only [q4Combination, q4Shape_on_node, Subtype.val_inj, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem q4Combination_on_removed_node (T : PoissonRectangle)
    (c : ReducedQ4Node → ℝ) (j : Fin 2 → Fin 5) (hj : ∀ i : ReducedQ4Node, i.val ≠ j) :
    q4Combination T c (q4Node T j) = 0 := by
  simp only [q4Combination, q4Shape_on_node, ite_eq_right (hj _), mul_zero, Finset.sum_const_zero]

private def q4Expansion (T : PoissonRectangle) : (ReducedQ4Node → ℝ) →ₗ[ℝ] H[T.cell] :=
  ∑ i, (LinearMap.proj i).smulRight (q4ShapeH1 T i)

private theorem fn_q4Expansion (T : PoissonRectangle) (c : ReducedQ4Node → ℝ) :
    fn (q4Expansion T c) =ᵐ[μ[T.cell]] q4Combination T c := by
  let L := fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 T.cell volume
  have he : q4Expansion T c = ∑ i, c i • q4ShapeH1 T i := by
    simp [q4Expansion, LinearMap.sum_apply]
  rw [← fnL_apply, he]
  change (L (∑ i, c i • q4ShapeH1 T i) : V → ℝ) =ᵐ[_] _
  rw [map_sum]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have h (i : ReducedQ4Node) :
      (L (c i • q4ShapeH1 T i) : V → ℝ) =ᵐ[μ[T.cell]] fun x => c i * q4Shape T i x := by
    rw [map_smul]
    refine (Lp.coeFn_smul _ _).trans ?_
    exact (fn_q4ShapeH1 T i).mono fun x hx => by
      change c i * fn (q4ShapeH1 T i) x = _
      rw [hx]
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

private theorem q4Expansion_injective (T : PoissonRectangle) :
    Function.Injective (q4Expansion T) := by
  intro c d h
  have he := (fn_q4Expansion T c).symm.trans (h ▸ fn_q4Expansion T d)
  have hc := (q4Combination_continuous T c).continuousOn.eqOn_closure_of_ae_eq
    T.cell.isOpen (q4Combination_continuous T d).continuousOn he
  funext i
  simpa only [q4Combination_on_node] using hc (q4Node_mem_closure T i)

/-- The physical level-c reduced Q4 correction space of Remark 1.23. -/
def reducedQ4CorrectionSpace (T : PoissonRectangle) : Submodule ℝ H[T.cell] :=
  (q4Expansion T).range

instance (T : PoissonRectangle) : FiniteDimensional ℝ (reducedQ4CorrectionSpace T) :=
  LinearMap.finiteDimensional_range (q4Expansion T)

/-- Retained nodal values give independent coordinates on the correction space. -/
def reducedQ4CorrectionCoordinates (T : PoissonRectangle) :
    (ReducedQ4Node → ℝ) ≃ₗ[ℝ] reducedQ4CorrectionSpace T :=
  LinearEquiv.ofInjective (q4Expansion T) (q4Expansion_injective T)

/-- The twelve retained basis functions give the dimension of the correction system. -/
theorem reducedQ4CorrectionSpace_finrank (T : PoissonRectangle) :
    Module.finrank ℝ (reducedQ4CorrectionSpace T) = 12 := by
  rw [← (reducedQ4CorrectionCoordinates T).finrank_eq, Module.finrank_fintype_fun_eq_card,
    reducedQ4Node_card]

/-- The polynomial used for the side traces of the reduced correction. -/
def reducedQ4CorrectionRep (T : PoissonRectangle) (u : reducedQ4CorrectionSpace T) : V → ℝ :=
  q4Combination T ((reducedQ4CorrectionCoordinates T).symm u)

/-- The polynomial representative agrees with the cell Sobolev function. -/
theorem fn_reducedQ4CorrectionRep (T : PoissonRectangle) (u : reducedQ4CorrectionSpace T) :
    fn (u : H[T.cell]) =ᵐ[μ[T.cell]] reducedQ4CorrectionRep T u := by
  have h := fn_q4Expansion T ((reducedQ4CorrectionCoordinates T).symm u)
  have he : q4Expansion T ((reducedQ4CorrectionCoordinates T).symm u) = (u : H[T.cell]) :=
    congrArg Subtype.val ((reducedQ4CorrectionCoordinates T).apply_symm_apply u)
  rwa [he] at h

/-- A vector in the reduced correction space that is constant almost
everywhere has zero value and zero nodal coefficients. -/
theorem reducedQ4Correction_no_constants (T : PoissonRectangle)
    (u : reducedQ4CorrectionSpace T) (k : ℝ)
    (hk : fn (u : H[T.cell]) =ᵐ[μ[T.cell]] fun _ => k) : k = 0 ∧ u = 0 := by
  let c := (reducedQ4CorrectionCoordinates T).symm u
  have h : EqOn (q4Combination T c) (fun _ => k) (closure (T.cell : Set V)) :=
    (q4Combination_continuous T c).continuousOn.eqOn_closure_of_ae_eq T.cell.isOpen
      continuousOn_const ((fn_reducedQ4CorrectionRep T u).symm.trans hk)
  let j : Fin 2 → Fin 5 := fun _ => 2
  have hj (i : ReducedQ4Node) : i.val ≠ j := fun hi =>
    i.property.1 (congrFun hi (0 : Fin 2))
  have hk0 : k = 0 := by
    have he := h (q4Node_mem_closure T j)
    exact he.symm.trans (q4Combination_on_removed_node T c j hj)
  have hc : c = 0 := by
    funext i
    have he := h (q4Node_mem_closure T i.val)
    change q4Combination T c (q4Node T i.val) = k at he
    simpa only [q4Combination_on_node, hk0, Pi.zero_apply] using he
  refine ⟨hk0, (reducedQ4CorrectionCoordinates T).symm.injective ?_⟩
  exact hc.trans (map_zero _).symm

private theorem q4Cell_preconnected (T : PoissonRectangle) : IsPreconnected (T.cell : Set V) := by
  have he : (T.cell : Set V) =
      ((EuclideanSpace.proj 0 : V →L[ℝ] ℝ) ⁻¹'
        Ioo (T.center 0 - T.width / 2) (T.center 0 + T.width / 2)) ∩
      ((EuclideanSpace.proj 1 : V →L[ℝ] ℝ) ⁻¹'
        Ioo (T.center 1 - T.height / 2) (T.center 1 + T.height / 2)) := by
    ext x
    simp only [PoissonRectangle.cell, EuclideanSpace.mem_rect, mem_inter_iff, mem_preimage, mem_Ioo]
    tauto
  rw [he]
  exact (((convex_Ioo _ _).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage (EuclideanSpace.proj 1).toLinearMap)).isPreconnected

private theorem q4Correction_energy_pos (T : PoissonRectangle) (u : reducedQ4CorrectionSpace T)
    (hu : u ≠ 0) : 0 < Elliptic.dirichletForm T.cell (u : H[T.cell]) u := by
  let z : H[T.cell] := u
  refine lt_of_le_of_ne (Elliptic.dirichletForm_self_nonneg T.cell z) ?_
  intro hz
  have he : ∑ j : Fin 2, ‖weakDeriv z (MultiIndexLE.single j)‖ ^ 2 = 0 :=
    (Elliptic.dirichletForm_self_eq T.cell z).symm.trans hz.symm
  have hderiv (j : Fin 2) : weakDeriv z (MultiIndexLE.singleLE j) = 0 := by
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp he j (Finset.mem_univ j)
    simpa [show (MultiIndexLE.single j : MultiIndexLE (Fin 2) 1) =
      MultiIndexLE.singleLE j from Subtype.ext rfl] using hj
  obtain ⟨k, hk⟩ := SobolevMultiIndex.exists_ae_eq_add_const_of_forall_fderiv_apply_ae_eq
    (q4Cell_preconnected T) z (g := fun _ => 0) contDiff_const (fun j => by
      rw [hderiv j]
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ[T.cell])] with x hx
      simpa using hx.symm)
  exact hu (reducedQ4Correction_no_constants T u k (by simpa using hk)).2

/-- The cell stiffness form is coercive on the twelve-mode correction space. -/
theorem reducedQ4CorrectionSpace_coercive (T : PoissonRectangle) :
    ((Elliptic.dirichletForm T.cell).restrict (reducedQ4CorrectionSpace T)).IsCoercive := by
  let Q := reducedQ4CorrectionSpace T
  let a : SesqForm ℝ Q := (Elliptic.dirichletForm T.cell).restrict Q
  let L : Q →ₗ[ℝ] Q := (SesqForm.toOperator a).toLinearMap
  have h := (@LinearMap.isCoercive_iff_forall_pos ℝ Q inferInstance inferInstance
    (Submodule.innerProductSpace Q) inferInstance L).mpr fun v hv => by
    change 0 < RCLike.re ⟪SesqForm.toOperator a v, v⟫_ℝ
    rw [SesqForm.inner_toOperator, RCLike.re_to_real]
    exact q4Correction_energy_pos T v hv
  obtain ⟨γ, hγ, hL⟩ := h
  exact ⟨γ, hγ, (a.isCoerciveWith_iff_toOperator γ).mpr hL⟩

/-- The physical basis of retained biquartic shapes. -/
def reducedQ4CorrectionBasis (T : PoissonRectangle) :
    Module.Basis ReducedQ4Node ℝ (reducedQ4CorrectionSpace T) :=
  Module.Basis.ofEquivFun (reducedQ4CorrectionCoordinates T).symm

/-- The twelve-by-twelve local stiffness matrix is positive definite. -/
theorem reducedQ4CorrectionStiffness_posDef (T : PoissonRectangle) :
    (poissonStiffness (reducedQ4CorrectionBasis T)).PosDef := by
  refine poissonStiffness_posDef _ fun v hv => ?_
  have h := q4Correction_energy_pos T v hv
  rw [Elliptic.dirichletForm_self_eq_gradNorm_sq] at h
  exact lt_of_le_of_ne (gradNorm_nonneg _) (fun hz => by simp [← hz] at h)

/-- **Remark 1.23** of [elman2014finite]. The level-c reduced Q4 space gives a
twelve-dimensional cell correction for a Q2 approximation. Every residual
load has a unique correction in the energy form of (1.94). -/
theorem remark_1_23 (T : PoissonRectangle) (ℓ : reducedQ4CorrectionSpace T →L[ℝ] ℝ) :
    Module.finrank ℝ (reducedQ4CorrectionSpace T) = 12 ∧
      ∃! u : reducedQ4CorrectionSpace T, ∀ v : reducedQ4CorrectionSpace T,
        Elliptic.dirichletForm T.cell (u : H[T.cell]) (v : H[T.cell]) = ℓ v := by
  refine ⟨reducedQ4CorrectionSpace_finrank T, ?_⟩
  obtain ⟨c, hc, h⟩ := reducedQ4CorrectionSpace_coercive T
  exact ((Elliptic.dirichletForm T.cell).restrict (reducedQ4CorrectionSpace T)).laxMilgram ℓ hc h

/-- The arclength measure on a physical rectangle side. -/
def reducedQ4EdgeMeasure (T : PoissonRectangle) (a : Fin 4) : Measure V :=
  edgeMeasure (T.vertex (PoissonRectangle.edgeStart a)) (T.vertex (PoissonRectangle.edgeEnd a))

private theorem q4Rep_add (T : PoissonRectangle) (v w : reducedQ4CorrectionSpace T) (x : V) :
    reducedQ4CorrectionRep T (v + w) x =
      reducedQ4CorrectionRep T v x + reducedQ4CorrectionRep T w x := by
  simp [reducedQ4CorrectionRep, q4Combination, add_mul, Finset.sum_add_distrib]

private theorem q4Rep_smul (T : PoissonRectangle) (c : ℝ) (v : reducedQ4CorrectionSpace T) (x : V) :
    reducedQ4CorrectionRep T (c • v) x = c * reducedQ4CorrectionRep T v x := by
  simp only [reducedQ4CorrectionRep, q4Combination, map_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

private def q4ResidualMoment (T : PoissonRectangle) (r : V → ℝ) (η : Measure V)
    (hr : ∀ v : reducedQ4CorrectionSpace T, Integrable
      (fun x => r x * reducedQ4CorrectionRep T v x) η) : reducedQ4CorrectionSpace T →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ∫ x, r x * reducedQ4CorrectionRep T v x ∂η
      map_add' := fun v w => by
        simp only [q4Rep_add, mul_add]
        exact integral_add (hr v) (hr w)
      map_smul' := fun c v => by
        simp only [q4Rep_smul, RingHom.id_apply, smul_eq_mul, mul_left_comm (r _) c,
          integral_const_mul] }

private theorem q4Rep_memLp_edge (T : PoissonRectangle) (v : reducedQ4CorrectionSpace T)
    (a : Fin 4) : MemLp (reducedQ4CorrectionRep T v) 2 (reducedQ4EdgeMeasure T a) := by
  let P := T.vertex (PoissonRectangle.edgeStart a)
  let Q := T.vertex (PoissonRectangle.edgeEnd a)
  change MemLp _ 2 (edgeMeasure P Q)
  have hv : Continuous (reducedQ4CorrectionRep T v) := q4Combination_continuous T _
  obtain ⟨B, hB⟩ := (isCompact_segment P Q).exists_bound_of_continuousOn hv.continuousOn
  exact MemLp.of_bound hv.aestronglyMeasurable B ((ae_mem_segment P Q).mono fun x hx => hB x hx)

/-- The physical residual moment of (1.94) for the reduced Q4 correction.
The signed side residuals are integrated against the polynomial traces. -/
def reducedQ4CorrectionLoad (T : PoissonRectangle) (f : Lp ℝ 2 μ[T.cell])
    (g : ∀ a : Fin 4, Lp ℝ 2 (reducedQ4EdgeMeasure T a)) :
    reducedQ4CorrectionSpace T →L[ℝ] ℝ :=
  q4ResidualMoment T f μ[T.cell] (fun v =>
    (Lp.memLp f).integrable_mul (((memSobolev_fn (v : H[T.cell])).memLp).ae_eq
      (fn_reducedQ4CorrectionRep T v))) -
    ∑ a : Fin 4, q4ResidualMoment T (g a) (reducedQ4EdgeMeasure T a) (fun v =>
      (Lp.memLp (g a)).integrable_mul (q4Rep_memLp_edge T v a))

/-- The load evaluates to a physical volume residual minus the side moments. -/
theorem reducedQ4CorrectionLoad_apply (T : PoissonRectangle) (f : Lp ℝ 2 μ[T.cell])
    (g : ∀ a : Fin 4, Lp ℝ 2 (reducedQ4EdgeMeasure T a)) (v : reducedQ4CorrectionSpace T) :
    reducedQ4CorrectionLoad T f g v =
      (∫ x, f x * reducedQ4CorrectionRep T v x ∂μ[T.cell]) -
        ∑ a : Fin 4, ∫ x, g a x * reducedQ4CorrectionRep T v x ∂reducedQ4EdgeMeasure T a := by
  simp only [reducedQ4CorrectionLoad, sub_apply, sum_apply]
  rfl

/-- The physical Q2 residual correction from Remark 1.23 is uniquely solvable
for every square-integrable cell and side residual datum. -/
theorem reducedQ4Correction_existsUnique (T : PoissonRectangle) (f : Lp ℝ 2 μ[T.cell])
    (g : ∀ a : Fin 4, Lp ℝ 2 (reducedQ4EdgeMeasure T a)) :
    ∃! u : reducedQ4CorrectionSpace T, ∀ v : reducedQ4CorrectionSpace T,
      Elliptic.dirichletForm T.cell (u : H[T.cell]) (v : H[T.cell]) =
        (∫ x, f x * reducedQ4CorrectionRep T v x ∂μ[T.cell]) -
          ∑ a : Fin 4, ∫ x, g a x * reducedQ4CorrectionRep T v x ∂reducedQ4EdgeMeasure T a := by
  simpa only [reducedQ4CorrectionLoad_apply] using (remark_1_23 T (reducedQ4CorrectionLoad T f g)).2


end
end ElmanSilvesterWathen.Chapter01
