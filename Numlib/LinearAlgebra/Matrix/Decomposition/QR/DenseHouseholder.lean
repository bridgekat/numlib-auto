import Numlib.LinearAlgebra.Matrix.Decomposition.QR

/-!
# Counted dense real Householder QR

Applying a reflector to a dense matrix computes each column dot
product once and applies the rank-one update. The resulting arithmetic
count includes the two norms needed to form the next reflector.
-/

namespace Matrix

private noncomputable def denseReflectorApply {n m : ℕ} (w : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  let dots j := 2 * (w ⬝ᵥ (fun i ↦ X i j))
  fun i j ↦ X i j - dots j * w i

private theorem denseReflectorApply_eq {n m : ℕ} (w : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) : denseReflectorApply w X = householder w * X := by
  ext i j
  change X i j - (2 * (w ⬝ᵥ (fun i ↦ X i j))) * w i =
    (householder w *ᵥ (fun i ↦ X i j)) i
  rw [householder_mulVec, star_trivial]
  rfl

/-- Apply the stored rank-one reflector to both the accumulated
orthogonal factor and the working rectangular matrix. The returned
count includes the formation of the next Householder axis. -/
noncomputable def denseHouseholderTriangularize {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) :
    ℕ → (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) × ℕ
  | 0 => ((1, X), 0)
  | k + 1 =>
    let out := denseHouseholderTriangularize X k
    if hk : k < m then
      let w := householderTail (fun i ↦ out.1.2 i ⟨k, hk⟩) k
      ((denseReflectorApply w out.1.1, denseReflectorApply w out.1.2),
        out.2 + (n + m) * (4 * n + 1) + (6 * n + 10))
    else out

private theorem denseHouseholderTriangularize_invariant {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    let out := (denseHouseholderTriangularize X k).1
    out.1 ∈ Matrix.unitaryGroup (Fin n) ℝ ∧ out.2 = out.1 * X ∧
      ∀ (i : Fin n) (j : Fin m), (j : ℕ) < k → (j : ℕ) < (i : ℕ) → out.2 i j = 0 := by
  induction k with
  | zero =>
    exact ⟨one_mem _, (Matrix.one_mul X).symm, fun _ _ hj _ ↦ (Nat.not_lt_zero _ hj).elim⟩
  | succ k ih =>
    let P := (denseHouseholderTriangularize X k).1.1
    let R := (denseHouseholderTriangularize X k).1.2
    obtain ⟨hP, hR, hT⟩ := ih
    change P ∈ Matrix.unitaryGroup (Fin n) ℝ at hP
    change R = P * X at hR
    change ∀ (i : Fin n) (j : Fin m), (j : ℕ) < k → (j : ℕ) < (i : ℕ) → R i j = 0 at hT
    by_cases hk : k < m
    · let p : Fin m := ⟨k, hk⟩
      let w := householderTail (fun i ↦ R i p) k
      simp only [denseHouseholderTriangularize, dite_eq_left hk, denseReflectorApply_eq]
      change householder w * P ∈ Matrix.unitaryGroup (Fin n) ℝ ∧
        householder w * R = householder w * P * X ∧
          ∀ (i : Fin n) (j : Fin m), (j : ℕ) < k + 1 → (j : ℕ) < (i : ℕ) →
            (householder w * R) i j = 0
      refine ⟨mul_mem (householder_householderTail_mem_unitaryGroup _ _) hP,
        by rw [hR, Matrix.mul_assoc], ?_⟩
      intro i j hj hij
      change (householder w *ᵥ (fun t ↦ R t j)) i = 0
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
      · have hfix : householder w *ᵥ (fun t ↦ R t j) = fun t ↦ R t j := by
          apply householder_mulVec_eq_self_of_apply_eq_zero
          intro t ht
          have htk : k ≤ (t : ℕ) := by
            by_contra! h
            exact ht (householderTail_apply_of_lt (fun t ↦ R t p) h)
          exact hT t j hj' (hj'.trans_le htk)
        rw [hfix]
        exact hT i j hj' hij
      · have he : j = p := Fin.ext hj'
        subst j
        exact householder_householderTail_mulVec_apply_of_gt _ (hj'.symm ▸ hij)
    · simp only [denseHouseholderTriangularize, dite_eq_right hk]
      refine ⟨hP, hR, ?_⟩
      intro i j _ hij
      exact hT i j (j.isLt.trans_le (Nat.le_of_not_lt hk)) hij

/-- The counted triangularization gives an exact dense real QR factorization. -/
theorem denseHouseholderTriangularize_isQR {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    let out := (denseHouseholderTriangularize X m).1
    IsQR X (star out.1) out.2 := by
  obtain ⟨hP, hR, hT⟩ := denseHouseholderTriangularize_invariant X m
  exact ⟨Unitary.star_mem hP, fun i j hij ↦ hT i j j.isLt (by simpa using hij),
    by rw [hR, ← Matrix.mul_assoc, Unitary.star_mul_self_of_mem hP, Matrix.one_mul]⟩

/-- The counted rectangular QR with no more columns than rows costs at
most twenty-six times the cube of the row dimension. -/
theorem denseHouseholderTriangularize_operations_le {n m : ℕ} (hm : m ≤ n) (hn : 1 ≤ n)
    (X : Matrix (Fin n) (Fin m) ℝ) :
    (denseHouseholderTriangularize X m).2 ≤ 26 * n ^ 3 := by
  have hstep : (n + m) * (4 * n + 1) + (6 * n + 10) ≤ 26 * n ^ 2 := by
    have hprod := Nat.mul_le_mul_right (4 * n + 1) hm
    have hnn : n ≤ n ^ 2 := by simpa only [mul_one, pow_two] using Nat.mul_le_mul_left n hn
    nlinarith only [hprod, hn, hnn, hm]
  have hk (k : ℕ) : (denseHouseholderTriangularize X k).2 ≤ k * (26 * n ^ 2) := by
    induction k with
    | zero => simp [denseHouseholderTriangularize]
    | succ k ih =>
      by_cases hkm : k < m
      · simp only [denseHouseholderTriangularize, dite_eq_left hkm]
        nlinarith only [ih, hstep]
      · simp only [denseHouseholderTriangularize, dite_eq_right hkm]
        nlinarith only [ih, Nat.zero_le (n ^ 2)]
  calc
    _ ≤ m * (26 * n ^ 2) := hk m
    _ ≤ n * (26 * n ^ 2) := Nat.mul_le_mul_right _ hm
    _ = _ := by ring

end Matrix
