/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Direct.DensePositiveSolve
import Numlib.Analysis.Normed.Lp.PiLp

/-!
# Ye, Section 9.4.3: Counted recovery of the equality multiplier

The full-row-rank scaled constraints give a positive definite Gram
matrix. A dense solve recovers the multiplier of a stationarity
residual in the row space.
-/

open Matrix WithLp

namespace Ye

private theorem vecMul_injective_of_mulVec_surjective {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : Function.Surjective A.mulVec) :
    Function.Injective A.vecMul := by
  intro x y h
  change x ᵥ* A = y ᵥ* A at h
  funext i
  obtain ⟨v, hv⟩ := hA (Pi.single i 1)
  have hh : (x - y) ⬝ᵥ (A *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, sub_vecMul, h, sub_self, zero_dotProduct]
  rw [hv, dotProduct_single, mul_one, Pi.sub_apply] at hh
  exact sub_eq_zero.mp hh

/-- **§9.4.3** of [ye1997interior]. Solve the normal equations to
recover a multiplier for a shifted residual in the row space. -/
noncomputable def indefiniteQpDenseRecoverMultiplier {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ) : Option (Fin m → ℝ) × ℕ :=
  let G := B * Bᵀ
  let Bw := B *ᵥ w
  let rhs : Matrix (Fin m) (Fin 1) ℝ := fun i _ ↦ Bw i
  let out := densePositiveSolve 1 m G rhs
  (out.1.map (fun Y i ↦ Y i 0), out.2 + 2 * m ^ 2 * n + 2 * m * n)

/-- **§9.4.3** of [ye1997interior]. A row-space residual produces
the equality multiplier in the full-space shifted stationarity solve. -/
theorem indefiniteQpDenseRecoverMultiplier_spec {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ)
    (hB : Function.Surjective B.mulVec) (hrow : ∃ y, Bᵀ *ᵥ y = w) :
    ∃ y, (indefiniteQpDenseRecoverMultiplier B w).1 = some y ∧ Bᵀ *ᵥ y = w := by
  let G := B * Bᵀ
  let rhs : Matrix (Fin m) (Fin 1) ℝ := fun i _ ↦ (B *ᵥ w) i
  have hp : G.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) fun v hv ↦ ?_
    · simp [Matrix.IsSymm, G, transpose_mul]
    · have hne : Bᵀ *ᵥ v ≠ 0 := by
        intro he
        rw [mulVec_transpose] at he
        have hinj := vecMul_injective_of_mulVec_surjective B hB
        exact hv (hinj (he.trans (zero_vecMul B).symm))
      have hh : (toLp 2 (Bᵀ *ᵥ v) : EuclideanSpace ℝ (Fin n)) ≠ 0 := by simpa
      change 0 < star v ⬝ᵥ ((B * Bᵀ) *ᵥ v)
      rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        dotProduct_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hh)
  have hs := (densePositiveSolve_isSome_iff hp.1.isSymm rhs).mpr hp
  obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp hs
  let y : Fin m → ℝ := fun i ↦ Y i 0
  have hsolve : G *ᵥ y = B *ᵥ w := by
    funext i
    exact congrFun (congrFun (densePositiveSolve_correct hY) i) 0
  obtain ⟨y₀, hy₀⟩ := hrow
  have hyG : G *ᵥ y = G *ᵥ y₀ := by rw [hsolve, ← hy₀, mulVec_mulVec]
  have hyy : y = y₀ := by
    by_contra hne
    have hpos := hp.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [mulVec_sub, hyG, sub_self, dotProduct_zero] at hpos
    exact (lt_irrefl _ hpos)
  refine ⟨y, ?_, hyy ▸ hy₀⟩
  unfold indefiniteQpDenseRecoverMultiplier
  dsimp only
  rw [show (densePositiveSolve 1 m (B * Bᵀ) (fun i _ ↦ (B *ᵥ w) i)).1 = some Y from hY]
  rfl

/-- **§9.4.3** of [ye1997interior]. Forming the normal equations
and solving them costs at most eighteen ambient cubic units. -/
theorem indefiniteQpDenseRecoverMultiplier_operations_le {m n : ℕ} (hm : m ≤ n) (hn : 1 ≤ n)
    (B : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ) :
    (indefiniteQpDenseRecoverMultiplier B w).2 ≤ 18 * n ^ 3 := by
  have h := densePositiveSolve_operations_le_cubic hm (by omega : 1 ≤ n + 1) hn
    (B * Bᵀ) (fun i _ ↦ (B *ᵥ w) i)
  have h₂ : m ^ 2 * n ≤ n ^ 3 := by
    rw [show n ^ 3 = n ^ 2 * n by ring]
    gcongr
  have h₁ : m * n ≤ n ^ 2 := by
    rw [pow_two]
    gcongr
  have hn₃ : n ^ 2 ≤ n ^ 3 := calc
    _ = n ^ 2 * 1 := (mul_one _).symm
    _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
    _ = _ := by ring
  change (densePositiveSolve 1 m (B * Bᵀ) (fun i _ ↦ (B *ᵥ w) i)).2 + 2 * m ^ 2 * n +
    2 * m * n ≤ _
  linarith only [h, h₂, h₁, hn₃]

end Ye
