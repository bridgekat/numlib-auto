/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section06

/-!
# Elman, Silvester and Wathen, Chapter 1: Triangular P1 nodal stiffness bounds

The variation of an affine hat across an incident triangle gives a uniform positive stiffness
diagonal under the minimum-angle condition. This material accompanies Chapter 1 of
[elman2014finite].
-/

open EuclideanSpace Matrix MeasureTheory Metric SobolevMultiIndex TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)

private def baryCoordLinear (j : Fin 3) : V →L[ℝ] ℝ :=
  ![-EuclideanSpace.proj (0 : Fin 2) - EuclideanSpace.proj 1,
    EuclideanSpace.proj 0, EuclideanSpace.proj 1] j

private theorem baryCoord_eq_linear_add (j : Fin 3) (x : V) :
    baryCoord j x = baryCoordLinear j x + (if j = 0 then 1 else 0) := by
  (fin_cases j <;> simp [baryCoord, baryCoordLinear, sub_apply, neg_apply]); ring

private theorem shapeEnergyControlsSize {Ω : Opens V} (M : Triangulation Ω)
    (e : M.elems) (j : Fin 3) :
    let E := conformingTriangleP1 M
    let v := (globalNodalBasis E (triangleGlobalNode M E.node e j) : H[Ω])
    let T := poissonTriangleSimplex M e
    poissonTriangleArea T ≤ poissonTriangleSize T ^ 2 * gradNorm v ^ 2 := by
  intro E v T
  let K := (baryCoordLinear j).comp ((M.linearPart e).symm : V →L[ℝ] V)
  let φ (x : V) := baryCoord j ((M.linearPart e).symm (x - e.val 0))
  let a := (if j = 0 then 1 else 0 : ℝ) - K (e.val 0)
  have hφ (x : V) : φ x = K x + a := by
    dsimp only [φ, a]
    rw [baryCoord_eq_linear_add j]
    change K (x - e.val 0) + _ = _
    rw [map_sub]
    ring
  have hc : ContDiff ℝ 1 φ := by
    rw [show φ = fun x => K x + a from funext hφ]
    exact K.contDiff.add contDiff_const
  have hder (x : V) : fderiv ℝ φ x = K := by
    rw [show φ = fun x => K x + a from funext hφ]
    exact (K.hasFDerivAt.add_const a).fderiv
  have hnode (k : Fin 3) : φ (e.val k) = if k = j then 1 else 0 := by
    rw [← M.affine_referenceTriangleVertex e k]
    dsimp only [φ]
    rw [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
    by_cases h : k = j
    · subst k
      rw [ite_eq_left rfl]
      exact isNodalBasis_baryCoord.eval_self j
    · rw [ite_eq_right h]
      exact isNodalBasis_baryCoord.eval_of_ne _ _ (Ne.symm h)
  let q := e.val j - e.val (j + 1)
  have hneq : j + 1 ≠ j := by fin_cases j <;> decide
  have hKv : K q = 1 := by
    have h₀ := (hφ (e.val j)).symm.trans (hnode j)
    have h₁ := (hφ (e.val (j + 1))).symm.trans (hnode (j + 1))
    rw [ite_eq_left rfl] at h₀
    rw [ite_eq_right hneq] at h₁
    dsimp only [q]
    rw [map_sub]
    linarith only [h₀, h₁]
  let d (i : Fin 2) := K (single i 1)
  let G := ∑ i : Fin 2, (d i) ^ 2
  have hq : (∑ i : Fin 2, q i • single i (1 : ℝ)) = q := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul]
  have hdot : (∑ i : Fin 2, d i * q i) = K q := by
    calc
      _ = ∑ i : Fin 2, K (q i • single i (1 : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      _ = K (∑ i : Fin 2, q i • single i (1 : ℝ)) := (map_sum K _ _).symm
      _ = K q := congrArg (fun x : V => K x) hq
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlen : ‖q‖ ≤ poissonTriangleSize T := by
    change ‖e.val j - e.val (j + 1)‖ ≤ _
    rw [← dist_eq_norm]
    exact T.dist_le_diam j (j + 1)
  have hlower : 1 ≤ G * poissonTriangleSize T ^ 2 := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d (fun i => q i)
    rw [hdot, hKv, one_pow] at hCS
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
      hCS.trans (mul_le_mul_of_nonneg_left (by
        simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg _) hlen 2) hG)
  let vₑ : H[M.Kopens e] := restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.Kopens_le e) v
  have hv : fn vₑ =ᵐ[μ[M.Kopens e]] φ := by
    refine (fn_restrictL (M.Kopens_le e) v).trans ?_
    filter_upwards [ae_mono (Measure.restrict_mono (M.Kopens_le e) le_rfl)
      (M.fn_ae_eq_polySpaceRep 2 (globalNodalBasis E (triangleGlobalNode M E.node e j))),
      ae_restrict_mem (M.Kopens e).isOpen.measurableSet] with x hx hxe
    exact hx.trans (globalNodalBasis_on_incident_cell E e j (M.K_subset_closedK e hxe))
  have hgrad (i : Fin 2) :
      (weakDeriv v (MultiIndexLE.single i) : V → ℝ) =ᵐ[μ[M.Kopens e]] fun _ => d i := by
    refine (weakDeriv_restrictL (M.Kopens_le e) v (MultiIndexLE.single i)).symm.trans ?_
    refine (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn
      (M.Kopens e) hc.contDiffOn hv i).mono fun x hx => ?_
    rw [hx]
    change (fderiv ℝ φ x) (single i 1) = d i
    rw [hder]
  let density (x : V) :=
    ∑ i : Fin 2, (weakDeriv v (MultiIndexLE.single i) x) ^ 2
  have h_density : density =ᵐ[μ[M.Kopens e]] fun _ => G := by
    filter_upwards [ae_all_iff.mpr hgrad] with x hx
    exact Finset.sum_congr rfl fun i _ => by rw [hx i]
  have hint : Integrable density μ[Ω] := by
    refine integrable_finsetSum _ fun i _ => ?_
    simp only [sq]
    let f : V → ℝ := weakDeriv v (MultiIndexLE.single i)
    change Integrable (f * f) μ[Ω]
    exact (Lp.memLp (weakDeriv v (MultiIndexLE.single i))).integrable_mul
      (Lp.memLp (weakDeriv v (MultiIndexLE.single i)))
  have harea : (μ[M.Kopens e]).real Set.univ = poissonTriangleArea T := by
    have h : volume.real (M.K e) = poissonTriangleArea T := by
      have hn : volume (frontier (M.K e)) = 0 := volume_frontier_openTriangle _ _ _
      rw [frontier, (M.isOpen_K e).interior_eq, M.closure_K] at hn
      change volume.real (M.K e) = volume.real (M.closedK e)
      exact measureReal_congr (ae_eq_set.2
        ⟨by simp [Set.sdiff_eq_empty.mpr (M.K_subset_closedK e)], hn⟩)
    rw [measureReal_def, Measure.restrict_apply_univ]
    change (volume (M.K e)).toReal = _
    exact h
  have heng : poissonTriangleArea T * G ≤ gradNorm v ^ 2 := by
    rw [← Elliptic.dirichletForm_self_eq_gradNorm_sq, Elliptic.dirichletForm_apply]
    have hm := integral_mono_measure (Measure.restrict_mono (M.Kopens_le e) le_rfl)
      (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _) hint
    rw [integral_congr_ae h_density, integral_const, harea, smul_eq_mul] at hm
    simpa only [sq, density] using hm
  calc
    _ ≤ poissonTriangleArea T * (G * poissonTriangleSize T ^ 2) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hlower (poissonTriangleArea_pos T).le
    _ = poissonTriangleSize T ^ 2 * (poissonTriangleArea T * G) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left heng (sq_nonneg _)

/-- A shape-regular planar triangular family has a uniform positive
lower bound on the stiffness diagonal of each physical nodal hat. -/
theorem exists_poissonP1Stiffness_diagonal_lower {D : Opens V} {G : Type*}
    (M : G → Triangulation D) (hs : definition_1_15 M) :
    ∃ c > 0, ∀ g (a : TriangleGlobalNode (M g) (conformingTriangleP1 (M g)).node),
      c ≤ poissonStiffness (globalNodalBasis (conformingTriangleP1 (M g))) a a := by
  obtain ⟨θ₀, hθ₀, hshape⟩ := hs
  let θ := min θ₀ (Real.pi / 3)
  have hθ : 0 < θ := lt_min hθ₀ (by positivity)
  have hθπ : θ < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  refine ⟨Real.sin θ / 4, by positivity, fun g a => ?_⟩
  obtain ⟨⟨e, j⟩, he⟩ := a.property
  have hnode : triangleGlobalNode (M g) (conformingTriangleP1 (M g)).node e j = a :=
    Subtype.ext he
  rw [← hnode]
  let T := poissonTriangleSimplex (M g) e
  have hdiam : 0 < poissonTriangleSize T :=
    (dist_pos.mpr (T.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1))).trans_le
      (T.dist_le_diam 0 1)
  have hsine : Real.sin θ ≤ Real.sin (poissonTriangleMinAngle T) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hθ, Real.pi_pos])
      ((poissonTriangleMinAngle_le_pi_div_three T).trans (by linarith [Real.pi_pos]))
      ((min_le_left _ _).trans (hshape g e))
  have hlower : (Real.sin θ / 4) * poissonTriangleSize T ^ 2 ≤ poissonTriangleArea T := by
    calc
      _ = poissonTriangleSize T ^ 2 / 4 * Real.sin θ := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsine (by positivity)).trans (proposition_1_14 T).1
  change Real.sin θ / 4 ≤ Elliptic.dirichletForm D
    (globalNodalBasis (conformingTriangleP1 (M g))
      (triangleGlobalNode (M g) (conformingTriangleP1 (M g)).node e j) : H[D]) _
  rw [Elliptic.dirichletForm_self_eq_gradNorm_sq]
  have hE := hlower.trans (shapeEnergyControlsSize (M g) e j)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hdiam)
  rwa [mul_comm (gradNorm _ ^ 2)]


end
end ElmanSilvesterWathen.Chapter01
