/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.KreinMilman
import NumlibSurface.Texts.Ye.Chapter05.Section02.Support

/-!
# Ye, Section 5.2.1: Coordinate maxima at basic optimal points

The maxima $\max_{x \in \Omega_p} x_j$ and $\max_{(y, s) \in \Omega_d} s_j$ in Equation (5.3) of
[ye1997interior] are attained at basic feasible points of the optimal faces. This is the step that
reduces the binary bounds of Exercise 5.4 to Cramer's rule.

## Main results

* `Ye.exists_basic_primalOptimalCoordinateMax`: a primal coordinate maximum is attained at a basic
  optimal point.
* `Ye.exists_basic_dualOptimalCoordinateMax`: a dual slack coordinate maximum is attained at a dual
  basic optimal point.
-/

open Matrix Set
open scoped BigOperators Matrix RealInnerProductSpace

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] {P : LinearProgram m n}

/-- A primal coordinate maximum on the optimal face is attained at a primal
basic feasible point. -/
theorem exists_basic_primalOptimalCoordinateMax
    (q : PrimalDualPotentialState P) (hA : LinearIndependent ℝ P.A) (j : n) :
    ∃ B x, P.IsBasicFeasible B x ∧ x ∈ P.primalOptimal ∧ x j = primalOptimalCoordinateMax P j := by
  have hinj : Function.Injective P.Aᵀ.mulVec := by
    change Function.Injective (fun v : m → ℝ ↦ P.Aᵀ *ᵥ v)
    simpa only [mulVec_transpose] using Matrix.vecMul_injective_of_linearIndependent hA
  obtain ⟨⟨x, hx, hval, hmax⟩, _⟩ := exists_lpOptimalCoordinateMax q hinj j
  let F := {z ∈ P.primalOptimal | z j = x j}
  have hc := (isCompact_lpOptimalFaces q hinj).1.inter_right
    (isClosed_eq (continuous_apply j) (continuous_const : Continuous (fun _ : n → ℝ ↦ x j)))
  have hcF : IsCompact F := hc
  have he : IsExposed ℝ P.primalFeasible P.primalOptimal := by
    intro _
    refine ⟨(-dotProductBilin ℝ ℝ P.c).toContinuousLinearMap, ?_⟩
    ext z
    simp only [LinearProgram.primalOptimal, isMinOn_iff, Set.mem_ofPred_eq,
      LinearMap.coe_toContinuousLinearMap', LinearMap.neg_apply, dotProductBilin_apply_apply,
      neg_le_neg_iff, LinearProgram.primalObjective]
  have heF : IsExposed ℝ P.primalOptimal F := by
    intro _
    refine ⟨(LinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).toContinuousLinearMap, ?_⟩
    ext z
    constructor
    · rintro ⟨hz, hzj⟩
      refine ⟨hz, fun y hy ↦ ?_⟩
      change y j ≤ z j
      rw [hzj]
      exact hmax y hy
    · rintro ⟨hz, hzj⟩
      exact ⟨hz, (hmax z hz).antisymm (hzj x hx)⟩
  obtain ⟨z, hz⟩ := hcF.extremePoints_nonempty ⟨x, hx, rfl⟩
  have hv := (he.isExtreme.trans heF.isExtreme).extremePoints_subset_extremePoints hz
  have hsurj : Function.Surjective P.A.mulVecLin := hA.mulVec_surjective
  obtain ⟨B, hB⟩ := (P.exists_basicFeasible_iff_mem_extremePoints hsurj).mpr hv
  exact ⟨B, z, hB, hz.1.1, hz.1.2.trans hval⟩

omit [Fintype n] in
/-- At a dual vertex the active columns of the constraint matrix contain a
column basis. -/
theorem exists_dualBasic_of_mem_extremePoints [Finite n] {ys : (m → ℝ) × (n → ℝ)}
    (h : ys ∈ P.dualFeasible.extremePoints ℝ) : ∃ B, P.IsDualBasicSolution B ys.1 := by
  classical
  let e := (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm
  let a (i : n) := e (P.Aᵀ i)
  let f (y : m → ℝ) := (y, P.c - P.Aᵀ *ᵥ y)
  have hf : f ys.1 = ys := by
    refine Prod.ext rfl ?_
    have hy := (P.mem_dualFeasible.mp h.1).1
    dsimp [f]
    rw [← hy, add_sub_cancel_left]
  have hc (w : EuclideanSpace ℝ m) (i : n) : ⟪w, a i⟫ = (P.Aᵀ *ᵥ e.symm w) i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [a, e, WithLp.linearEquiv_symm_apply, star_trivial]
    rfl
  let C : Set (EuclideanSpace ℝ m) := {w | ∀ i, ⟪w, a i⟫ ≤ P.c i}
  have hfeas (w : EuclideanSpace ℝ m) (hw : w ∈ C) : f (e.symm w) ∈ P.dualFeasible := by
    refine P.mem_dualFeasible.mpr ⟨add_sub_cancel _ _, fun i ↦ ?_⟩
    exact sub_nonneg.mpr (hc w i ▸ hw i)
  have hw : e ys.1 ∈ C := by
    intro i
    rw [hc, LinearEquiv.symm_apply_apply]
    have hy := congrFun (P.mem_dualFeasible.mp h.1).1 i
    have hn : 0 ≤ ys.2 i := (P.mem_dualFeasible.mp h.1).2 i
    simp only [Pi.add_apply] at hy
    linarith only [hy, hn]
  have hExtr : e ys.1 ∈ C.extremePoints ℝ := by
    refine ⟨hw, fun u hu v hv hseg ↦ ?_⟩
    obtain ⟨α, β, hα, hβ, hab, heq⟩ := hseg
    have h1 : α • e.symm u + β • e.symm v = ys.1 := by
      simpa only [map_add, map_smul, LinearEquiv.symm_apply_apply] using congrArg e.symm heq
    have h2 : α • f (e.symm u) + β • f (e.symm v) = ys := by
      rw [← hf]
      apply Prod.ext h1
      change α • (P.c - P.Aᵀ *ᵥ e.symm u) + β • (P.c - P.Aᵀ *ᵥ e.symm v) =
        P.c - P.Aᵀ *ᵥ ys.1
      rw [← h1, mulVec_add, mulVec_smul, mulVec_smul, smul_sub, smul_sub]
      have hc' : α • P.c + β • P.c = P.c := by rw [← add_smul, hab, one_smul]
      calc
        _ = (α • P.c + β • P.c) -
            (α • (P.Aᵀ *ᵥ e.symm u) + β • (P.Aᵀ *ᵥ e.symm v)) := by abel
        _ = _ := by rw [hc']
    have hf' := h.2 (hfeas u hu) (hfeas v hv) ⟨α, β, hα, hβ, hab, h2⟩
    exact e.symm.injective (congrArg Prod.fst hf')
  have hs := ConvexAnalysis.span_activeNormals_eq_top_of_mem_extremePoints hExtr
  let I : Set n := {i | (P.Aᵀ *ᵥ ys.1) i = P.c i}
  have hI : Submodule.span ℝ (P.Aᵀ '' I) = ⊤ := by
    have hh := congrArg (Submodule.map e.symm.toLinearMap) hs
    rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr e.symm.surjective] at hh
    simpa only [LinearEquiv.coe_toLinearMap, ← image_comp, a, Function.comp_def,
      LinearEquiv.symm_apply_apply, hc, I] using hh
  have hempty : LinearIndepOn ℝ P.Aᵀ (∅ : Set n) := linearIndepOn_empty _ _
  have hsI : (∅ : Set n) ⊆ I := empty_subset _
  refine ⟨hempty.extend hsI, ⟨hempty.linearIndepOn_extend hsI, ?_⟩, ?_⟩
  · exact (hempty.span_image_extend_eq_span_image hsI).trans hI
  · exact fun i hi ↦ hempty.extend_subset hsI hi

/-- A dual slack coordinate maximum on the optimal face is attained at a dual
basic feasible point. -/
theorem exists_basic_dualOptimalCoordinateMax
    (q : PrimalDualPotentialState P) (hA : LinearIndependent ℝ P.A) (j : n) :
    ∃ B ys, P.IsDualBasicSolution B ys.1 ∧ ys ∈ P.dualOptimal ∧
      ys.2 j = dualOptimalCoordinateMax P j := by
  have hinj : Function.Injective P.Aᵀ.mulVec := by
    change Function.Injective (fun v : m → ℝ ↦ P.Aᵀ *ᵥ v)
    simpa only [mulVec_transpose] using Matrix.vecMul_injective_of_linearIndependent hA
  obtain ⟨_, ⟨ys, hys, hval, hmax⟩⟩ := exists_lpOptimalCoordinateMax q hinj j
  let F := {zs ∈ P.dualOptimal | zs.2 j = ys.2 j}
  have hcF : IsCompact F := (isCompact_lpOptimalFaces q hinj).2.inter_right
    (isClosed_eq ((continuous_apply j).comp continuous_snd) continuous_const)
  have he : IsExposed ℝ P.dualFeasible P.dualOptimal := by
    intro _
    refine ⟨((dotProductBilin ℝ ℝ P.b).comp
      (LinearMap.fst ℝ (m → ℝ) (n → ℝ))).toContinuousLinearMap, ?_⟩
    ext zs
    simp only [LinearProgram.dualOptimal, isMaxOn_iff, Set.mem_ofPred_eq,
      LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.fst_apply,
      dotProductBilin_apply_apply, LinearProgram.dualObjective]
  have heF : IsExposed ℝ P.dualOptimal F := by
    intro _
    refine ⟨((LinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).comp
      (LinearMap.snd ℝ (m → ℝ) (n → ℝ))).toContinuousLinearMap, ?_⟩
    ext zs
    constructor
    · rintro ⟨hzs, hzs_j⟩
      refine ⟨hzs, fun ws hw ↦ ?_⟩
      change ws.2 j ≤ zs.2 j
      rw [hzs_j]
      exact hmax ws hw
    · rintro ⟨hzs, hzs_j⟩
      exact ⟨hzs, (hmax zs hzs).antisymm (hzs_j ys hys)⟩
  obtain ⟨zs, hzs⟩ := hcF.extremePoints_nonempty ⟨ys, hys, rfl⟩
  have hv := (he.isExtreme.trans heF.isExtreme).extremePoints_subset_extremePoints hzs
  obtain ⟨B, hB⟩ := exists_dualBasic_of_mem_extremePoints hv
  exact ⟨B, zs, hB, hzs.1.1, hzs.1.2.trans hval⟩

end Ye
