/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.ParametricSupport
import Numlib.Optimization.Constrained.DirectionalActiveEqualities
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.StrongCoherentOrientation

/-!
# Consistency in the reduced directional equality system

Source: [facchinei2003finite], Volume I, Equation (5.4.24).
-/

open Constrained ContinuousLinearMap Filter InnerProductSpace Matrix Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "M" => EuclideanSpace ℝ (Fin 2)

private noncomputable def e : E := EuclideanSpace.single 0 1

private def g (i : Fin 2) (q : E × E) : ℝ := q.1 0 - if i = 0 then 0 else q.2 0

private noncomputable def F (_ : E × E) : E := -e

private noncomputable def coord : E →L[ℝ] ℝ := EuclideanSpace.proj 0

private noncomputable def gMap (i : Fin 2) : (E × E) →L[ℝ] ℝ :=
  coord.comp (ContinuousLinearMap.fst ℝ E E) -
    if i = 0 then 0 else coord.comp (ContinuousLinearMap.snd ℝ E E)

private theorem g_eq_gMap (i : Fin 2) : g i = gMap i := by
  funext q
  by_cases hi : i = 0 <;> simp [g, gMap, coord, hi]

private theorem g_hasFDerivAt (i : Fin 2) (q : E × E) :
    HasFDerivAt (g i) (gMap i) q := by
  rw [g_eq_gMap]
  exact (gMap i).hasFDerivAt

private theorem g_smooth (i : Fin 2) : ContDiff ℝ 2 (g i) := by
  rw [g_eq_gMap]
  exact (gMap i).contDiff

private theorem g_convex (i : Fin 2) (p : E) : ConvexOn ℝ univ (fun y => g i (y, p)) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
  simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (if i = 0 then 0 else p 0) * hab

private theorem gradient_g (i : Fin 2) (q : E × E) : partialGradient (g i) q = e := by
  have h : HasFDerivAt (fun y : E => g i (y, q.2)) coord q.1 := by
    unfold g
    exact (coord.hasFDerivAt (x := q.1)).sub_const (if i = 0 then 0 else q.2 0)
  rw [partialGradient, gradient, h.fderiv]
  apply (toDual ℝ E).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext w
  simp [e, EuclideanSpace.inner_single_left, toDual_apply_apply]
  rfl

private theorem g_at_zero (i : Fin 2) : g i (0, 0) = 0 := by simp [g]

private theorem g_linearized_parameter (i : Fin 2) :
    fderiv ℝ (g i) (0, 0) (0, e) = if i = 0 then 0 else -1 := by
  rw [(g_hasFDerivAt i (0, 0)).fderiv]
  by_cases hi : i = 0 <;> simp [gMap, hi, coord, e]

private theorem g_joint_crcq : IsJointInequalityCRCQPoint g (0, 0) := by
  refine ⟨fun i => (g_at_zero i).le, Eventually.of_forall fun q J _ => ?_⟩
  have h : (fun j : J => partialGradient (g j) q) =
      (fun j : J => partialGradient (g j) (0, 0)) :=
    funext fun j => (gradient_g j q).trans (gradient_g j (0, 0)).symm
  rw [h]

private theorem g_mfcq :
    IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) (fun i y => g i (y, 0)) 0 := by
  refine isMFCQPoint_iff_direction.mpr
    ⟨⟨fun i => i.elim0, fun j => (g_at_zero j).le⟩,
      linearIndependent_empty_type, -e, fun i => i.elim0, fun j _ => ?_⟩
  rw [← inner_gradient_left]
  change ⟪partialGradient (g j) (0, 0), -e⟫ < (0 : ℝ)
  rw [gradient_g]
  simp [e]

private theorem g_base_vi :
    IsVariationalInequalitySolution (fun x => F (x, 0)) 0 0
      (parametricInequalityFeasible g 0) 0 := by
  refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨fun i => (g_at_zero i).le, ?_⟩
  intro x hx
  have h : x 0 ≤ 0 := by simpa [g] using hx 0
  simpa [F, e, EuclideanSpace.inner_single_left] using h

private theorem singleton_signed_det (J : Finset (Fin 2)) (j₀ : J) (h : ∀ j : J, j = j₀) :
    (signedKKTMatrix (J := J) (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => e)).det = 1 := by
  classical
  let equivJ : Fin 1 ≃ J := Equiv.ofBijective (fun _ => j₀)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun j => ⟨0, (h j).symm⟩⟩
  let r : Fin 2 ≃ Fin 1 ⊕ J := (finSumFinEquiv (m := 1) (n := 1)).symm.trans
    (Equiv.sumCongr (Equiv.refl _) equivJ)
  have h₀ : r 0 = Sum.inl 0 := by
    have hr : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 :=
      finSumFinEquiv_symm_apply_castAdd (0 : Fin 1)
    change (Equiv.sumCongr (Equiv.refl _) equivJ) ((finSumFinEquiv (m := 1) (n := 1)).symm 0) = _
    rw [hr]
    rfl
  have h₁ : r 1 = Sum.inr j₀ := by
    have hr : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 :=
      finSumFinEquiv_symm_apply_natAdd (0 : Fin 1)
    change (Equiv.sumCongr (Equiv.refl _) equivJ) ((finSumFinEquiv (m := 1) (n := 1)).symm 1) = _
    rw [hr]
    rfl
  rw [← det_submatrix_equiv_self r, det_fin_two]
  simp only [Matrix.submatrix_apply, h₀, h₁, signedKKTMatrix, Matrix.fromBlocks_apply₁₁,
    Matrix.zero_apply, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, zero_mul, zero_sub]
  have hone : (e 0 : ℝ) = 1 := by simp [e]
  change -((e 0) * -(e 0)) = 1
  norm_num [hone]

private theorem g_scoc : definition_5_4_11 g F (0 : E) (0 : E) := by
  classical
  unfold definition_5_4_11
  have hzero (ell : M) :
      fderiv ℝ (fun y : E => F (y, 0) + ∑ i, ell i • partialGradient (g i) (y, 0)) 0 = 0 := by
    simp [F, gradient_g]
  refine ⟨1, Or.inl rfl, fun J ell hJ => ?_⟩
  have hnon : J.Nonempty := by
    by_contra he
    have hf := hJ.2.2.1.2.2
    have hz (i : Fin 2) : ell i = 0 := hJ.2.2.2 i fun hi => he ⟨i, hi⟩
    simp only [hz, zero_smul, Finset.sum_const_zero, add_zero, F, neg_eq_zero] at hf
    have hh := congrArg (fun z : E => z 0) hf
    simp [e] at hh
  obtain ⟨j, hj⟩ := hnon
  let j₀ : J := ⟨j, hj⟩
  have hconst (i : J) : i = j₀ :=
    hJ.2.1.injective ((gradient_g i _).trans (gradient_g j₀ _).symm)
  have ha : (fun i => partialGradient (g i) (0, 0)) = fun _ => e :=
    funext fun i => gradient_g i _
  dsimp only
  have hl : ((0 : E →L[ℝ] E) : E →ₗ[ℝ] E) = 0 := rfl
  rw [hzero, hl, map_zero, ha, singleton_signed_det J j₀ hconst]
  norm_num

private theorem J_basis : IsActiveGradientBasis {i | g i (0, 0) = 0}
    (fun i => partialGradient (g i) (0, 0)) ({0} : Finset (Fin 2)) := by
  let J : Finset (Fin 2) := {0}
  refine ⟨fun i _ => g_at_zero i, ?_, ?_⟩
  · have hi : Subsingleton J := ⟨fun i j => Subtype.ext
      ((Finset.mem_singleton.mp i.2).trans (Finset.mem_singleton.mp j.2).symm)⟩
    let j₀ : J := ⟨0, Finset.mem_singleton_self 0⟩
    let _ : Unique J := ⟨⟨j₀⟩, fun j => hi.elim j j₀⟩
    have he : e ≠ 0 := by
      intro h
      have hh := congrArg (fun w : E => w 0) h
      simp [e] at hh
    have h : LinearIndependent ℝ (fun _ : J => e) := linearIndependent_unique_iff.mpr he
    simpa only [gradient_g] using h
  · rintro _ ⟨i, _, rfl⟩
    apply Submodule.subset_span
    exact ⟨0, Finset.mem_singleton_self 0, (gradient_g _ _).trans (gradient_g i _).symm⟩

/-- Even affine data satisfying the source conditions need not admit a
full solution of (5.4.24) when a reduced equality system is consistent. -/
theorem equation_5_4_24_counterexample_without_consistency :
    ∃ (G : Fin 2 → E × E → ℝ) (f : E × E → E) (dp : E) (J : Finset (Fin 2)),
      (∀ i, ContDiff ℝ 2 (G i)) ∧ (∀ i p, ConvexOn ℝ univ (fun y => G i (y, p))) ∧
      ContDiff ℝ 1 f ∧
      IsVariationalInequalitySolution (fun x => f (x, 0)) 0 0 (parametricInequalityFeasible G 0) 0 ∧
      IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) (fun i y => G i (y, 0)) 0 ∧
      IsJointInequalityCRCQPoint G (0, 0) ∧ definition_5_4_11 G f 0 0 ∧
      let I := {i | G i (0, 0) = 0}
      let a := fun i => partialGradient (G i) (0, 0)
      let b := fun i => fderiv ℝ (G i) (0, 0) (0, dp)
      IsActiveGradientBasis I a J ∧
        (∃ ell ∈ (inequalityMultiplierSet I a (f (0, 0))).extremePoints ℝ,
          multiplierSupport ell ⊆ J) ∧
        (directionalActiveEqualities I a b) = ∅ ∧
        ({z : E | ∀ i : J, ⟪z, a i⟫ + b i = 0} : Set E).Nonempty := by
  refine ⟨g, F, e, {0}, g_smooth, g_convex, contDiff_const, g_base_vi, g_mfcq, g_joint_crcq,
    g_scoc, J_basis, ?_, ?_, ?_⟩
  · let ell : M := EuclideanSpace.single 0 1
    have hs : multiplierSupport ell = {0} := by
      ext i
      fin_cases i <;> simp [ell]
    refine ⟨ell, (mem_extremePoints_inequalityMultiplierSet_iff _ _ _ ell).mpr
      ⟨⟨?_, fun i hi => (hi (g_at_zero i)).elim, ?_⟩, ?_⟩, hs.le⟩
    · intro i
      fin_cases i <;> norm_num [ell]
    · simp [F, ell, gradient_g]
    · rw [hs]
      exact J_basis.2.1
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have h0 := hz 0 (g_at_zero 0)
    have h1 := hz 1 (g_at_zero 1)
    dsimp only at h0 h1
    simp only [gradient_g, g_linearized_parameter] at h0 h1
    norm_num at h0 h1
    linarith only [h0, h1]
  · refine ⟨0, fun i => ?_⟩
    have hi : i.val = 0 := Finset.mem_singleton.mp i.2
    dsimp only
    rw [inner_zero_left, g_linearized_parameter, ite_eq_left hi, add_zero]

end FacchineiPang.Chapter05
