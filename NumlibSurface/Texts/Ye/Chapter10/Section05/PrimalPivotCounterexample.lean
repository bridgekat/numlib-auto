import NumlibSurface.Texts.Ye.Chapter10.Section05.PrimalPivots

/-!
# Ye, §10.5. A primal ratio step can leave the optimal face

When the initial basis has columns outside the positive primal support, the
nonnegativity ratio test can move into those columns. An optimal-face
invariant requires a support restriction on the directions or the basis.
-/

namespace Ye

open Matrix Set LinearProgram

/-- A two-column counterexample to preserving primal optimality by the
printed nonnegativity ratio test from an arbitrary initial basis. -/
theorem algorithm_10_2_arbitraryBasis_counterexample :
    ∃ (P : LinearProgram Unit (Fin 2)) (x x' : Fin 2 → ℝ)
      (ys : (Unit → ℝ) × (Fin 2 → ℝ)) (B : Set (Fin 2)),
      P.strictlyComplementary x ys ∧ IsSuperBasicPrimal P B x ∧
      algorithm_10_2 P (complementarityPartition x ys.2).1 B x B x' ∧
      P.primalObjective x < P.primalObjective x' := by
  let A : Matrix Unit (Fin 2) ℝ := fun _ _ ↦ 1
  let c : Fin 2 → ℝ := ![0, 1]
  let P : LinearProgram Unit (Fin 2) := ⟨A, fun _ ↦ 1, c⟩
  let x : Fin 2 → ℝ := ![1, 0]
  let x' : Fin 2 → ℝ := ![0, 1]
  let d : Fin 2 → ℝ := ![-1, 1]
  let ys : (Unit → ℝ) × (Fin 2 → ℝ) := (0, ![0, 1])
  let B : Set (Fin 2) := {1}
  have hB : P.IsColumnBasis B := by
    constructor
    · apply LinearIndepOn.singleton
      change (fun _ : Unit ↦ (1 : ℝ)) ≠ 0
      exact fun he ↦ one_ne_zero (congrFun he ())
    · apply top_unique
      intro u _
      have h := Submodule.subset_span (R := ℝ) (s := P.Aᵀ '' B) ⟨1, by simp [B], rfl⟩
      have he : u () • P.Aᵀ 1 = u := by
        funext i
        cases i
        simp [P, A, Matrix.transpose]
      exact he ▸ Submodule.smul_mem _ (u ()) h
  have hpr : x ∈ P.primalFeasible := by
    apply P.mem_primalFeasible.mpr
    constructor
    · funext i
      simp [P, A, x, mulVec, dotProduct, Fin.sum_univ_two]
    · intro i
      fin_cases i <;> norm_num [x]
  have hdu : ys ∈ P.dualFeasible := by
    apply P.mem_dualFeasible.mpr
    constructor
    · simp [P, A, c, ys]
    · intro i
      fin_cases i <;> norm_num [ys]
  have hsc : P.strictlyComplementary x ys := by
    refine ⟨hpr, hdu, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [x, ys]
    · intro i
      fin_cases i <;> norm_num [x, ys]
  have hd : primalBasisDirection P B 0 d := by
    refine ⟨?_, by simp [d], ?_⟩
    · funext i
      simp [P, A, d, mulVec, dotProduct, Fin.sum_univ_two]
    · intro i hi
      fin_cases i <;> simp [B] at hi
  have he : x' = x + (1 : ℝ) • d := by
    funext i
    fin_cases i <;> norm_num [x, x', d]
  have hmax : IsGreatest (primalBasisRatioDomain x d 0) 1 := by
    refine ⟨⟨⟨zero_le_one, by simp [x]⟩, ?_⟩, fun _ ht ↦ ?_⟩
    · intro i
      fin_cases i <;> norm_num [x, d]
    · simpa only [x, Matrix.cons_val_zero] using ht.1.2
  refine ⟨P, x, x', ys, B, hsc, ⟨hB, hpr⟩, ⟨hB, 0, ?_, by simp [x], d, hd, 1,
    hmax, he, Or.inl ⟨by simp [x], rfl⟩⟩, ?_⟩
  · norm_num [B, x, complementarityPartition]
  · norm_num [LinearProgram.primalObjective, P, c, x, x', dotProduct, Fin.sum_univ_two]

end Ye
