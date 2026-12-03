/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.MFCQMultipliers
import Numlib.Analysis.Variational.Inequality.CriticalCone
import Numlib.Optimization.Constrained.ParametricAVI

/-!
# The directional critical set with fixed constraints
-/

open ConvexAnalysis Set
open scoped RealInnerProductSpace

namespace Constrained

variable {ι κ : Type*} [Finite ι] [Fintype κ]
local notation "E" => EuclideanSpace ℝ κ

/-- For a fixed inequality system satisfying MFCQ, the optimal directions
for the linearized constraints form the VI's critical cone. -/
theorem directionalCriticalPrimalSet_zero_eq_criticalConeAt
    {g : ι → E → ℝ} {F : E → E} {x : E}
    (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) ↦ 0) g x)
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x) :
    directionalCriticalPrimalSet (activeSet g x) (fun i ↦ gradient (g i) x) (fun _ ↦ 0) (F x) =
      criticalConeAt (inequalityFeasible g) x (-F x) := by
  let K := inequalityFeasible g
  let T := posTangentConeAt K x
  have hT : directionalLinearizedFeasible (activeSet g x)
      (fun i ↦ gradient (g i) x) (fun _ ↦ 0) = T := by
    change _ = posTangentConeAt (inequalityFeasible g) x
    rw [posTangentConeAt_inequalityFeasible_eq_of_isMFCQPoint hg hM]
    ext w
    simp only [directionalLinearizedFeasible, mem_ofPred_eq, add_zero, inner_gradient_left]
  have h0 : (0 : E) ∈ T := by
    rw [← hT]
    intro i _
    simp
  have hh (w : E) (hw : w ∈ T) : 0 ≤ ⟪F x, w⟫ :=
    inner_nonneg_on_posTangentConeAt
      (isVariationalInequalitySolution_zero_zero_iff.mp hx).2 hw
  unfold directionalCriticalPrimalSet criticalConeAt
  rw [hT]
  ext w
  change (w ∈ T ∧ IsMinOn (fun v ↦ ⟪F x, v⟫) T w) ↔ w ∈ T ∧ ⟪w, -F x⟫ = 0
  rw [real_inner_comm, inner_neg_left, neg_eq_zero]
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, ?_⟩⟩
  · have hle := h.2 h0
    change ⟪F x, w⟫ ≤ ⟪F x, (0 : E)⟫ at hle
    exact le_antisymm (by simpa only [inner_zero_right] using hle) (hh w h.1)
  · intro y hy
    change ⟪F x, w⟫ ≤ ⟪F x, y⟫
    rw [h.2]
    exact hh y hy

/-- The critical cone of a convex set is a convex cone containing zero. -/
theorem exists_pointedCone_eq_criticalConeAt
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Set V} {x : V} (hK : Convex ℝ K) (hx : x ∈ K) (v : V) :
    ∃ C : PointedCone ℝ V, criticalConeAt K x v = (C : Set V) := by
  obtain ⟨T, _, hT⟩ := exists_isClosed_pointedCone_eq_posTangentConeAt hK hx
  let C : PointedCone ℝ V :=
    { carrier := (T : Set V) ∩ {w | ⟪w, v⟫ = 0}
      zero_mem' := ⟨T.zero_mem, inner_zero_left _⟩
      add_mem' := by
        rintro w z ⟨hw, hwv⟩ ⟨hz, hzv⟩
        exact ⟨T.add_mem hw hz, by
          change ⟪w + z, v⟫ = 0
          rw [inner_add_left, hwv, hzv, add_zero]⟩
      smul_mem' := by
        rintro r w ⟨hw, hwv⟩
        refine ⟨T.smul_mem r.2 hw, ?_⟩
        change ⟪(r : ℝ) • w, v⟫ = 0
        rw [real_inner_smul_left, hwv, mul_zero] }
  exact ⟨C, by rw [criticalConeAt, hT]; rfl⟩

end Constrained
