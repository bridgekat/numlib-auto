/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Bilinear
import Numlib.Analysis.Calculus.FiniteSelection
import Numlib.Analysis.Variational.Inequality.Complementarity.Function

/-!
# Finite selections for componentwise minimum equations

Each Boolean mask chooses a row from one of the two input vectors or
Jacobian maps. A mask is active when its selected values equal the
componentwise minimum.
-/

open Set Filter Topology
open scoped NNReal

namespace Complementarity

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

private def coordinateSelectionLinearMap (b : ι → Bool) : (V × V) →ₗ[ℝ] V where
  toFun v := WithLp.toLp 2 fun i ↦ if b i then v.1 i else v.2 i
  map_add' u v := by
    apply PiLp.ext
    intro i
    change (if b i then u.1 i + v.1 i else u.2 i + v.2 i) =
      (if b i then u.1 i else u.2 i) + (if b i then v.1 i else v.2 i)
    by_cases h : b i <;> simp [h]
  map_smul' t v := by
    apply PiLp.ext
    intro i
    change (if b i then t * v.1 i else t * v.2 i) =
      t * (if b i then v.1 i else v.2 i)
    by_cases h : b i <;> simp [h]

/-- A coordinate mask selects one input for each row. -/
noncomputable def coordinateSelection (b : ι → Bool) : (V × V) →L[ℝ] V :=
  (coordinateSelectionLinearMap b).toContinuousLinearMap

/-- A true mask entry selects the first vector's coordinate. -/
@[simp] theorem coordinateSelection_apply (b : ι → Bool) (u v : V) (i : ι) :
    coordinateSelection b (u, v) i = if b i then u i else v i := rfl

variable {E : Type*}

/-- The componentwise minimum residual for two vector fields. -/
noncomputable def minResidual (F G : E → V) (x : E) : V :=
  WithLp.toLp 2 (residual (fun p : ℝ × ℝ ↦ min p.1 p.2)
    (fun y i ↦ F y i) (fun y i ↦ G y i) x)

omit [Fintype ι] in
/-- Each coordinate of the residual is the minimum of the two field values there. -/
@[simp] theorem minResidual_apply (F G : E → V) (x : E) (i : ι) :
    minResidual F G x i = min (F x i) (G x i) := rfl

/-- The smooth piece corresponding to a coordinate mask. -/
noncomputable def minPiece (F G : E → V) (b : ι → Bool) (x : E) : V :=
  coordinateSelection b (F x, G x)

omit [Fintype ι] in
/-- The minimum residual is zero exactly at complementary pairs of field values. -/
theorem minResidual_eq_zero_iff {F G : E → V} {x : E} :
    minResidual F G x = 0 ↔ ∀ i, 0 ≤ F x i ∧ 0 ≤ G x i ∧ F x i * G x i = 0 := by
  constructor
  · intro h i
    exact (isComplementarityFunction_min (F x i) (G x i)).mp
      (congrArg (fun y : V ↦ y i) h)
  · intro h
    apply PiLp.ext
    intro i
    exact (isComplementarityFunction_min (F x i) (G x i)).mpr (h i)

/-- A mask is active exactly when each selected value is a coordinate minimum. -/
theorem activePieces_minResidual_iff {F G : E → V} {x : E} {b : ι → Bool} :
    b ∈ activePieces (minResidual F G) (minPiece F G) x ↔
      ∀ i, if b i then F x i ≤ G x i else G x i ≤ F x i := by
  change (minResidual F G x = minPiece F G b x) ↔ _
  rw [PiLp.ext_iff]
  simp only [minResidual_apply, minPiece, coordinateSelection_apply]
  constructor
  · intro h i
    by_cases hb : b i
    · simpa [hb, min_eq_left_iff] using h i
    · simpa [hb, min_eq_right_iff] using h i
  · intro h i
    by_cases hb : b i
    · simpa [hb, min_eq_left_iff] using h i
    · simpa [hb, min_eq_right_iff] using h i

/-- The componentwise minimum is the continuous selection of all coordinate masks. -/
theorem isFiniteSelectionOn_minResidual [TopologicalSpace E] {D : Set E} {F G : E → V}
    (hF : ContinuousOn F D) (hG : ContinuousOn G D) :
    IsFiniteSelectionOn (minResidual F G) (minPiece F G) D := by
  classical
  constructor
  · refine (PiLp.continuous_toLp 2 _).continuousOn.comp ?_ (mapsTo_univ _ _)
    rw [continuousOn_pi]
    intro i
    have hFi := (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).continuousOn.comp hF (mapsTo_univ _ _)
    have hGi := (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).continuousOn.comp hG (mapsTo_univ _ _)
    exact continuous_min.continuousOn.comp (hFi.prodMk hGi) (mapsTo_univ _ _)
  · intro x _
    let b (i : ι) := decide (F x i ≤ G x i)
    refine ⟨b, activePieces_minResidual_iff.mpr fun i ↦ ?_⟩
    by_cases hi : F x i ≤ G x i
    · simp [b, hi]
    · simpa [b, hi] using (le_of_not_ge hi)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The rows of the mixed Jacobian are chosen by the same mask as the smooth piece. -/
noncomputable def minJacobian (JF JG : E → E →L[ℝ] V) (b : ι → Bool) (x : E) : E →L[ℝ] V :=
  (coordinateSelection b).comp ((JF x).prod (JG x))

/-- Applying a masked Jacobian in a direction applies the corresponding row at each coordinate. -/
@[simp] theorem minJacobian_apply (JF JG : E → E →L[ℝ] V)
    (b : ι → Bool) (x d : E) (i : ι) :
    minJacobian JF JG b x d i = if b i then JF x d i else JG x d i := rfl

/-- A row representative for the minimum chooses a row from an input whose value is a
minimum at that coordinate. Ties allow either input. -/
def IsActiveMinRowRepresentative (F G : E → V) (JF JG : E → E →L[ℝ] V) (x : E)
    (M : E →L[ℝ] V) : Prop :=
  ∀ i, (F x i ≤ G x i ∧ ∀ d, M d i = JF x d i) ∨
    (G x i ≤ F x i ∧ ∀ d, M d i = JG x d i)

/-- The active mixed Jacobians are precisely the row representatives of the minimum. -/
theorem isActiveMinRowRepresentative_iff {F G : E → V} {JF JG : E → E →L[ℝ] V}
    {x : E} {M : E →L[ℝ] V} :
    IsActiveMinRowRepresentative F G JF JG x M ↔
      ∃ b ∈ activePieces (minResidual F G) (minPiece F G) x, M = minJacobian JF JG b x := by
  classical
  constructor
  · intro h
    let b (i : ι) := decide (F x i ≤ G x i ∧ ∀ d, M d i = JF x d i)
    refine ⟨b, activePieces_minResidual_iff.mpr ?_, ?_⟩
    · intro i
      by_cases hi : F x i ≤ G x i ∧ ∀ d, M d i = JF x d i
      · simp [b, hi]
      · simpa [b, hi] using ((h i).resolve_left hi).1
    · ext d i
      by_cases hi : F x i ≤ G x i ∧ ∀ d, M d i = JF x d i
      · simp [b, hi]
      · simpa [b, hi] using ((h i).resolve_left hi).2 d
  · rintro ⟨b, hb, rfl⟩ i
    have hh := activePieces_minResidual_iff.mp hb i
    by_cases hi : b i
    · exact Or.inl ⟨by simpa [hi] using hh, fun d ↦ by simp [hi]⟩
    · exact Or.inr ⟨by simpa [hi] using hh, fun d ↦ by simp [hi]⟩

/-- The derivative of a coordinate-selected piece is its mixed Jacobian. -/
theorem minPiece_hasFDerivAt {F G : E → V} {JF JG : E → E →L[ℝ] V} {x : E}
    (hF : HasFDerivAt F (JF x) x) (hG : HasFDerivAt G (JG x) x) (b : ι → Bool) :
    HasFDerivAt (minPiece F G b) (minJacobian JF JG b x) x :=
  (coordinateSelection b).hasFDerivAt.comp x (hF.prodMk hG)

private noncomputable def jacobianSelection (b : ι → Bool) :
    ((E →L[ℝ] V) × (E →L[ℝ] V)) →L[ℝ] E →L[ℝ] V :=
  let p : ((E →L[ℝ] V) × (E →L[ℝ] V)) ≃L[ℝ] (E →L[ℝ] V × V) := ContinuousLinearMap.prodL ℝ
  (ContinuousLinearMap.compL ℝ E (V × V) V (coordinateSelection b)).comp p.toContinuousLinearMap

/-- The mixed Jacobian is continuous wherever both input Jacobians are continuous. -/
theorem minJacobian_continuousOn {JF JG : E → E →L[ℝ] V} {D : Set E}
    (hF : ContinuousOn JF D) (hG : ContinuousOn JG D) (b : ι → Bool) :
    ContinuousOn (minJacobian JF JG b) D := by
  change ContinuousOn ((jacobianSelection b) ∘ fun x ↦ (JF x, JG x)) D
  exact (jacobianSelection b).continuous.continuousOn.comp (hF.prodMk hG) (mapsTo_univ _ _)

/-- Local Lipschitz bounds on both input Jacobians give a local Lipschitz bound on
every mixed Jacobian. -/
theorem minJacobian_eventually_lipschitzOnWith {JF JG : E → E →L[ℝ] V} {a : E}
    (hF : ∃ U ∈ 𝓝 a, ∃ K : ℝ≥0, LipschitzOnWith K JF U)
    (hG : ∃ U ∈ 𝓝 a, ∃ K : ℝ≥0, LipschitzOnWith K JG U) (b : ι → Bool) :
    ∃ U ∈ 𝓝 a, ∃ K : ℝ≥0, LipschitzOnWith K (minJacobian JF JG b) U := by
  obtain ⟨U, hU, K, hK⟩ := hF
  obtain ⟨W, hW, L, hL⟩ := hG
  have hP := (hK.mono (inter_subset_left : U ∩ W ⊆ U)).prodMk (hL.mono inter_subset_right)
  refine ⟨U ∩ W, inter_mem hU hW, ‖jacobianSelection (E := E) b‖₊ * max K L, ?_⟩
  change LipschitzOnWith _ ((jacobianSelection b) ∘ fun x ↦ (JF x, JG x)) (U ∩ W)
  exact (jacobianSelection b).lipschitzWith.comp_lipschitzOnWith hP

end Complementarity
