/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.MinJacobian

/-!
# Quasiregularity for the minimum KKT reformulation
-/

open Matrix Numlib.Optimization Set

namespace Complementarity.KKT

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

local notation "X" => EuclideanSpace ℝ (κ ⊕ ι)
local notation "U" => EuclideanSpace ℝ κ
local notation "V" => EuclideanSpace ℝ ι

omit [Fintype κ] [DecidableEq κ] in
/-- Indices at which the slack is strictly smaller than the multiplier. -/
noncomputable def minStrictSlack (H : X → V) (x : X) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ H x i < x (Sum.inr i)

omit [Fintype κ] [DecidableEq κ] in
/-- Indices at which the slack and multiplier agree. -/
noncomputable def minTied (H : X → V) (x : X) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ H x i = x (Sum.inr i)

/-- Every bordered matrix retaining the strict slack rows and any subset
of tied rows is nonsingular. -/
def IsMinQuasiRegular (G : X → U) (H : X → V) (x : X) : Prop :=
  ∀ J ⊆ minTied H x, selectedDet (mixedFieldJacobian G H x) (minStrictSlack H x ∪ J) ≠ 0

private theorem isUnit_weightedJacobian_min_iff {G : X → U} {H : X → V} {x : X}
    (S : Finset ι) :
    IsUnit (weightedJacobian G H x (fun i ↦ if i ∈ S then (0, 1) else (1, 0))) ↔
      selectedDet (mixedFieldJacobian G H x) S ≠ 0 := by
  let M := mixedFieldJacobian G H x
  let I := indexSet κ S
  let D := Matrix.of (I.piecewise M.row (1 : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ).row)
  let a : κ ⊕ ι → ℝ := Sum.elim (fun _ ↦ 0) (fun i ↦ if i ∈ S then 0 else 1)
  let b : κ ⊕ ι → ℝ := Sum.elim (fun _ ↦ 1) (fun i ↦ if i ∈ S then 1 else 0)
  have hd : D = diagonal a + diagonal b * M := by
    ext i j
    rw [Matrix.add_apply, diagonal_mul]
    cases i with
    | inl k => simp [D, I, a, b, indexSet, Finset.piecewise, diagonal_apply]
    | inr i =>
      by_cases hi : i ∈ S <;>
        simp [D, I, a, b, indexSet, hi, Finset.piecewise, diagonal_apply, Matrix.one_apply]
  let B := assembleResidualRows (Sum.elim (fun i ↦ (EuclideanSpace.proj i).comp (fderiv ℝ G x))
    (fun i ↦ (EuclideanSpace.proj i).comp (fderiv ℝ H x)))
  have he (v : X) : M *ᵥ WithLp.ofLp v = WithLp.ofLp (B v) :=
    congrArg WithLp.ofLp (LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply _) v)
  let A := weightedJacobian G H x (fun i ↦ if i ∈ S then (0, 1) else (1, 0))
  let e := Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (κ ⊕ ι) ℝ).toBasis
  have hA : A.toLinearMap = e.toRingEquiv D := by
    apply LinearMap.ext
    intro v
    ext j
    change A v j = (D *ᵥ WithLp.ofLp v) j
    rw [hd, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, he]
    simp only [Matrix.mulVec_diagonal, Pi.add_apply]
    cases j with
    | inl i => simp [A, a, b, B, weightedJacobian]
    | inr i =>
      by_cases hi : i ∈ S <;> simp [A, a, b, B, weightedJacobian, hi]
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, hA, isUnit_map_iff,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  change D.det ≠ 0 ↔ _
  rw [det_piecewise_one_eq_submatrix_det]
  rfl

/-- Quasiregularity means that every admissible row selection is nonsingular. -/
theorem isMinQuasiRegular_iff_models_isUnit {G : X → U} {H : X → V} {x : X} :
    IsMinQuasiRegular G H x ↔ ∀ A ∈ mixedMinJacobianModels G H x, IsUnit A := by
  classical
  constructor
  · intro hQ A
    rintro ⟨b, hb, rfl⟩
    let S : Finset ι := Finset.univ.filter fun i ↦ b i
    have hS (i : ι) : i ∈ S ↔ b i = true := by simp [S]
    have hα : minStrictSlack H x ⊆ S := by
      intro i hi
      have hlt : H x i < x (Sum.inr i) := (Finset.mem_filter.mp hi).2
      by_contra hn
      exact hlt.not_ge (by simpa only [ite_eq_right (fun h ↦ hn ((hS i).mpr h))] using hb i)
    have hJ : S \ minStrictSlack H x ⊆ minTied H x := by
      intro i hi
      obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hi
      have hle : H x i ≤ x (Sum.inr i) := by simpa only [ite_eq_left ((hS i).mp hs)] using hb i
      have hge : x (Sum.inr i) ≤ H x i := le_of_not_gt (fun hlt ↦
        hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hle hge⟩
    have hd := hQ (S \ minStrictSlack H x) hJ
    rw [Finset.union_sdiff_of_subset hα] at hd
    have he (i : ι) : (if b i then ((0, 1) : ℝ × ℝ) else (1, 0)) =
        if i ∈ S then (0, 1) else (1, 0) := by simp only [hS]
    simpa only [he] using (isUnit_weightedJacobian_min_iff S).mpr hd
  · intro hA J hJ
    let S := minStrictSlack H x ∪ J
    let b (i : ι) : Bool := decide (i ∈ S)
    have hb (i : ι) : if b i then H x i ≤ x (Sum.inr i) else x (Sum.inr i) ≤ H x i := by
      by_cases hi : i ∈ S
      · have hle : H x i ≤ x (Sum.inr i) := by
          rcases Finset.mem_union.mp hi with hα | hj
          · exact ((Finset.mem_filter.mp hα).2 : H x i < x (Sum.inr i)).le
          · exact ((Finset.mem_filter.mp (hJ hj)).2 : H x i = x (Sum.inr i)).le
        simpa [b, hi] using hle
      · have hle : x (Sum.inr i) ≤ H x i := le_of_not_gt fun hlt ↦
          hi (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
        simpa [b, hi] using hle
    apply (isUnit_weightedJacobian_min_iff S).mp
    apply hA
    exact ⟨b, hb, by simp [b]⟩

end Complementarity.KKT
