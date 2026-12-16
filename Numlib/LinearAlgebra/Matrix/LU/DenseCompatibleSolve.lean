import Numlib.LinearAlgebra.Matrix.LeastSquares
import Numlib.LinearAlgebra.Matrix.LU.RectangularPivot
import Mathlib.Data.List.OfFn
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Counted dense elimination for compatible rectangular systems
-/

open WithLp
open scoped Matrix

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

section Elimination

variable {K : Type*} [Field K] [DecidableEq K]

private noncomputable def denseFindPivot (A : Matrix m n K) : Option (m × n) :=
  (List.ofFn (Fintype.equivFin (m × n)).symm).find? (fun ij ↦ decide (A ij.1 ij.2 ≠ 0))

private theorem denseFindPivot_ne_zero {A : Matrix m n K} {ij : m × n}
    (h : denseFindPivot A = some ij) : A ij.1 ij.2 ≠ 0 := by
  unfold denseFindPivot at h
  have h' := List.find?_some (p := fun v : m × n ↦ decide (A v.1 v.2 ≠ 0)) h
  exact of_decide_eq_true h'

private theorem denseFindPivot_eq_none {A : Matrix m n K} (h : denseFindPivot A = none) :
    A = 0 := by
  funext i j
  have hm : (i, j) ∈ List.ofFn (Fintype.equivFin (m × n)).symm :=
    List.mem_ofFn.mpr ⟨Fintype.equivFin (m × n) (i, j), Equiv.symm_apply_apply _ _⟩
  have hz := List.find?_eq_none.mp h (i, j) hm
  change A i j = 0
  by_contra hz'
  exact hz (decide_eq_true hz')

private noncomputable def densePivotBackSubstitution [DecidableEq n] (A : Matrix m n K) (b : m → K)
    (p : m) (q : n) (z : {j : n // j ≠ q} → K) : n → K := by
  let a := (b p - ∑ j : {j : n // j ≠ q}, A p j * z j) / A p q
  exact fun j ↦ if hj : j = q then a else z ⟨j, hj⟩

omit [Fintype m] [DecidableEq K] in
private theorem densePivotBackSubstitution_correct [DecidableEq n] (A : Matrix m n K) (b : m → K)
    (p : m) (q : n) (h : A p q ≠ 0) (z : {j : n // j ≠ q} → K)
    (hz : A.pivotComplement p q *ᵥ z = A.pivotRhs b p q) :
    A *ᵥ densePivotBackSubstitution A b p q z = b := by
  obtain ⟨x, ⟨hx, hrest⟩, _⟩ := existsUnique_mulVec_eq_of_pivotComplement A b p q h z hz
  suffices he : densePivotBackSubstitution A b p q z = x by rw [he, hx]
  funext j
  by_cases hj : j = q
  · subst j
    have hp := congrFun hx p
    simp only [mulVec_apply_eq_sum] at hp
    rw [← Finset.add_sum_erase _ (fun j => A p j * x j) (Finset.mem_univ q)] at hp
    have he : ∑ j : {j : n // j ≠ q}, A p j * z j =
        ∑ j ∈ Finset.univ.erase q, A p j * x j := by
      calc
        _ = ∑ j : {j : n // j ≠ q}, A p j * x j :=
          Finset.sum_congr rfl (fun j _ ↦ congrArg (fun v ↦ A p j * v) (hrest j).symm)
        _ = _ := (Finset.sum_subtype (p := fun j => j ≠ q) (Finset.univ.erase q)
          (fun j => by simp) (fun j => A p j * x j)).symm
    simp only [densePivotBackSubstitution, dite_true]
    rw [he, div_eq_iff h]
    rw [mul_comm (x q)]
    linear_combination -hp
  · simpa [densePivotBackSubstitution, hj] using (hrest ⟨j, hj⟩).symm

private noncomputable def denseCompatibleSolveAux (depth : ℕ) {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n K) (b : m → K) :
    Option (n → K) × ℕ := by
  classical
  let M := Fintype.card m
  let N := Fintype.card n
  cases depth with
  | zero => exact (if b = 0 then some 0 else none, M)
  | succ d =>
    exact match denseFindPivot A with
      | none => (if b = 0 then some 0 else none, M * N + M)
      | some (p, q) =>
        let out := denseCompatibleSolveAux d (A.pivotComplement p q) (A.pivotRhs b p q)
        (out.1.map (densePivotBackSubstitution A b p q),
          out.2 + (4 * M * N + 4 * M + 2 * N + 2))
termination_by depth

private theorem denseCompatibleSolveAux_correct (depth : ℕ) {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n K) (b : m → K)
    (hd : Fintype.card n ≤ depth) :
    (∀ x, (denseCompatibleSolveAux depth A b).1 = some x → A *ᵥ x = b) ∧
      ((∃ x, A *ᵥ x = b) → (denseCompatibleSolveAux depth A b).1.isSome) := by
  classical
  induction depth generalizing m n with
  | zero =>
    have hc : Fintype.card n = 0 := by omega
    let : IsEmpty n := Fintype.card_eq_zero_iff.mp hc
    have hm (x : n → K) : A *ᵥ x = 0 := by
      funext i
      simp [mulVec_apply_eq_sum]
    rw [denseCompatibleSolveAux]
    simp only
    by_cases hb : b = 0
    · simp [hb, hm]
    · simp [hb, hm, Ne.symm hb]
  | succ d ih =>
    rw [denseCompatibleSolveAux]
    simp only
    cases hp : denseFindPivot A with
    | none =>
      have hA := denseFindPivot_eq_none hp
      rw [hA]
      by_cases hb : b = 0
      · simp [hb]
      · simp [hb, Ne.symm hb]
    | some pq =>
      rcases pq with ⟨p, q⟩
      have hp₀ := denseFindPivot_ne_zero hp
      have hc : Fintype.card {j : n // j ≠ q} ≤ d := by
        have h := Fintype.card_subtype_lt (p := fun j : n ↦ j ≠ q) (not_not_intro rfl)
        omega
      obtain ⟨hs, he⟩ := ih (A.pivotComplement p q) (A.pivotRhs b p q) hc
      set out := (denseCompatibleSolveAux d (A.pivotComplement p q) (A.pivotRhs b p q)).1
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hx
        exact densePivotBackSubstitution_correct A b p q hp₀ z (hs z hz)
      · rintro ⟨x, hx⟩
        have hz := ((A.mulVec_eq_iff_pivotComplement b x p q hp₀).mp hx).2
        simpa only [Option.isSome_map] using he ⟨_, hz⟩

private theorem denseCompatibleSolveAux_operations_le (depth D : ℕ) {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n K) (b : m → K)
    (hM : Fintype.card m ≤ D) (hN : Fintype.card n ≤ D) (hD : 1 ≤ D) :
    (denseCompatibleSolveAux depth A b).2 ≤ 12 * D ^ 2 * (depth + 1) := by
  classical
  have hDN : D ≤ D ^ 2 := by nlinarith only [Nat.mul_le_mul_left D hD]
  have hMN : Fintype.card m * Fintype.card n ≤ D ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hM hN
  induction depth generalizing m n with
  | zero =>
    rw [denseCompatibleSolveAux]
    change Fintype.card m ≤ 12 * D ^ 2 * (0 + 1)
    nlinarith only [hM, hDN]
  | succ d ih =>
    rw [denseCompatibleSolveAux]
    dsimp only
    cases hp : denseFindPivot A with
    | none =>
      have hT : 12 * D ^ 2 ≤ 12 * D ^ 2 * (d + 1 + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      nlinarith only [hT, hMN, hM, hDN]
    | some pq =>
      rcases pq with ⟨p, q⟩
      have hpD : Fintype.card {i : m // i ≠ p} ≤ D :=
        (Fintype.card_subtype_le _).trans hM
      have hqD : Fintype.card {j : n // j ≠ q} ≤ D :=
        (Fintype.card_subtype_le _).trans hN
      have hProd : Fintype.card {i : m // i ≠ p} * Fintype.card {j : n // j ≠ q} ≤ D ^ 2 :=
        (Nat.mul_le_mul hpD hqD).trans_eq (pow_two D).symm
      have h := ih (A.pivotComplement p q) (A.pivotRhs b p q) hpD hqD hProd
      change (denseCompatibleSolveAux d (A.pivotComplement p q) (A.pivotRhs b p q)).2 +
        (4 * Fintype.card m * Fintype.card n + 4 * Fintype.card m + 2 * Fintype.card n + 2) ≤ _
      have hsum : 4 * Fintype.card m * Fintype.card n + 4 * Fintype.card m +
          2 * Fintype.card n + 2 ≤ 12 * D ^ 2 := by
        nlinarith only [hMN, hM, hN, hDN, hD]
      exact (Nat.add_le_add h hsum).trans_eq (by ring)

/-- Dense rectangular elimination searches for a nonzero entry and applies
the Schur complement until no pivot remains. Free coordinates are set to
zero. The arithmetic charge includes pivot searches, all row updates and
back-substitution. -/
noncomputable def denseCompatibleSolve (A : Matrix m n K) (b : m → K) :
    Option (n → K) × ℕ := denseCompatibleSolveAux (Fintype.card n) A b

/-- Every solution returned by the counted elimination satisfies the
original rectangular system. -/
theorem denseCompatibleSolve_correct {A : Matrix m n K} {b : m → K} {x : n → K}
    (h : (denseCompatibleSolve A b).1 = some x) : A *ᵥ x = b :=
  (denseCompatibleSolveAux_correct (Fintype.card n) A b le_rfl).1 _ h

/-- The counted elimination succeeds exactly for compatible right-hand sides. -/
theorem denseCompatibleSolve_isSome_iff (A : Matrix m n K) (b : m → K) :
    (denseCompatibleSolve A b).1.isSome ↔ ∃ x, A *ᵥ x = b := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
    exact ⟨x, denseCompatibleSolve_correct hx⟩
  · exact (denseCompatibleSolveAux_correct (Fintype.card n) A b le_rfl).2

/-- If both matrix dimensions are at most D, rectangular elimination costs
at most 24D³ arithmetic operations and comparisons. -/
theorem denseCompatibleSolve_operations_le {D : ℕ} (A : Matrix m n K) (b : m → K)
    (hM : Fintype.card m ≤ D) (hN : Fintype.card n ≤ D) (hD : 1 ≤ D) :
    (denseCompatibleSolve A b).2 ≤ 24 * D ^ 3 := by
  refine (denseCompatibleSolveAux_operations_le (Fintype.card n) D A b hM hN hD).trans ?_
  calc
    _ ≤ 12 * D ^ 2 * (2 * D) := by
      gcongr
      omega
    _ = _ := by ring

section Map

variable {L : Type*} [Field L] [DecidableEq L]

private theorem denseFindPivot_map (f : K →+* L) (A : Matrix m n K) :
    denseFindPivot (A.map f) = denseFindPivot A := by
  classical
  unfold denseFindPivot
  congr 1
  funext ij
  change decide (f (A ij.1 ij.2) ≠ 0) = decide (A ij.1 ij.2 ≠ 0)
  by_cases h : A ij.1 ij.2 = 0 <;> simp [h]

omit [Fintype m] [Fintype n] [DecidableEq K] [DecidableEq L] in
private theorem pivotComplement_map_dense (f : K →+* L) (A : Matrix m n K) (p : m) (q : n) :
    (A.map f).pivotComplement p q = (A.pivotComplement p q).map f := by
  ext i j
  change f (A i j) - (f (A i q) / f (A p q)) * f (A p j) =
    f (A i j - (A i q / A p q) * A p j)
  rw [map_sub, map_mul, map_div₀]

omit [Fintype m] [Fintype n] [DecidableEq K] [DecidableEq L] in
private theorem pivotRhs_map_dense (f : K →+* L) (A : Matrix m n K) (b : m → K)
    (p : m) (q : n) : (A.map f).pivotRhs (fun i ↦ f (b i)) p q =
      fun i ↦ f (A.pivotRhs b p q i) := by
  ext i
  simp only [Matrix.pivotRhs, Matrix.map_apply, map_sub, map_mul, map_div₀]

omit [Fintype m] [DecidableEq K] [DecidableEq L] in
private theorem densePivotBackSubstitution_map [DecidableEq n] (f : K →+* L)
    (A : Matrix m n K) (b : m → K) (p : m) (q : n) (z : {i : n // i ≠ q} → K) :
    densePivotBackSubstitution (A.map f) (fun i ↦ f (b i)) p q (fun j ↦ f (z j)) =
      fun j ↦ f (densePivotBackSubstitution A b p q z j) := by
  ext j
  by_cases h : j = q <;>
    simp [densePivotBackSubstitution, h, map_sub, map_sum, map_mul, map_div₀]

omit [DecidableEq K] [DecidableEq L] in
private theorem map_rhs_eq_zero {m : Type*} (f : K →+* L) (b : m → K) :
    (fun i ↦ f (b i)) = 0 ↔ b = 0 := by
  constructor
  · intro h
    funext i
    exact (map_eq_zero_iff f f.injective).1 (congrFun h i)
  · intro h
    rw [h]
    funext i
    exact map_zero f

private theorem denseCompatibleSolveAux_map (depth : ℕ) (f : K →+* L)
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n K) (b : m → K) :
    denseCompatibleSolveAux depth (A.map f) (fun i ↦ f (b i)) =
      let out := denseCompatibleSolveAux depth A b
      (out.1.map (fun x j ↦ f (x j)), out.2) := by
  classical
  induction depth generalizing m n with
  | zero =>
    rw [denseCompatibleSolveAux, denseCompatibleSolveAux]
    by_cases h : b = 0
    · simp [h, Pi.zero_def]
    · have h' := mt (map_rhs_eq_zero f b).1 h
      simp [h, h']
  | succ d ih =>
    rw [denseCompatibleSolveAux, denseCompatibleSolveAux]
    simp only [denseFindPivot_map]
    cases hp : denseFindPivot A with
    | none =>
      by_cases h : b = 0
      · simp [h, Pi.zero_def]
      · have h' := mt (map_rhs_eq_zero f b).1 h
        simp [h, h']
    | some pq =>
      rcases pq with ⟨p, q⟩
      let out := denseCompatibleSolveAux d (A.pivotComplement p q) (A.pivotRhs b p q)
      let next := denseCompatibleSolveAux d ((A.map f).pivotComplement p q)
        ((A.map f).pivotRhs (fun i ↦ f (b i)) p q)
      let charge :=
        4 * Fintype.card m * Fintype.card n + 4 * Fintype.card m + 2 * Fintype.card n + 2
      change (next.1.map (densePivotBackSubstitution (A.map f) (fun i ↦ f (b i)) p q),
        next.2 + charge) = ((out.1.map (densePivotBackSubstitution A b p q)).map _, out.2 + charge)
      have he : next = (out.1.map (fun x j ↦ f (x j)), out.2) := by
        dsimp only [next]
        rw [pivotComplement_map_dense, pivotRhs_map_dense, ih]
      rw [he]
      change ((out.1.map _).map _, _) = ((out.1.map _).map _, _)
      cases h : out.1 with
      | none => rfl
      | some z => simp only [Option.map_some, densePivotBackSubstitution_map]

/-- The same pivots, arithmetic count, and back-substitution are used after
an embedding into a larger field. -/
theorem denseCompatibleSolve_map (f : K →+* L) (A : Matrix m n K) (b : m → K) :
    denseCompatibleSolve (A.map f) (fun i ↦ f (b i)) =
      let out := denseCompatibleSolve A b
      (out.1.map (fun x j ↦ f (x j)), out.2) :=
  denseCompatibleSolveAux_map (Fintype.card n) f A b

end Map

end Elimination

/-- Compute the minimum-norm solution of a compatible system by solving
the Gram system on its image. The cost includes forming the Gram matrix
and multiplying the auxiliary solution by the transpose. -/
noncomputable def denseCompatibleMinNormSolve (A : Matrix m n ℝ) (b : m → ℝ) :
    Option (n → ℝ) × ℕ :=
  let M := Fintype.card m
  let N := Fintype.card n
  let out := denseCompatibleSolve (A * Aᵀ) b
  (out.1.map (fun y ↦ Aᵀ *ᵥ y), out.2 + (2 * M ^ 2 * N + 2 * M * N))

/-- The Gram system has the original image, so on a compatible right-hand
side the counted output is the Moore–Penrose solution. -/
theorem denseCompatibleMinNormSolve_eq [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (hb : ∃ x, A *ᵥ x = b) :
    (denseCompatibleMinNormSolve A b).1 = some (A.pinv *ᵥ b) := by
  classical
  let G := A * Aᵀ
  have hG : (toEuclideanLin G).range = (toEuclideanLin A).range := by
    change (toEuclideanLin (A * Aᵀ)).range = _
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_mul,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.range_self_comp_adjoint]
  have hr : (toLp 2 b : EuclideanSpace ℝ m) ∈ (toEuclideanLin A).range := by
    obtain ⟨x, hx⟩ := hb
    exact ⟨toLp 2 x, congrArg (toLp 2) hx⟩
  rw [← hG] at hr
  obtain ⟨u, hu⟩ := hr
  have hGb : G *ᵥ u.ofLp = b := congrArg WithLp.ofLp hu
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
    ((denseCompatibleSolve_isSome_iff G b).2 ⟨u.ofLp, hGb⟩)
  have hgy := denseCompatibleSolve_correct hy
  have hp : A.pinv * G = Aᵀ := by
    have h := congrArg Matrix.conjTranspose (Aᴴ.conjTranspose_mul_mul_pinv)
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, pinv_conjTranspose] at h
    change A.pinv * (A * Aᵀ) = Aᵀ
    rw [← Matrix.mul_assoc]
    simpa only [conjTranspose_eq_transpose_of_trivial] using h
  change (denseCompatibleSolve G b).1.map _ = _
  rw [hy]
  rw [← hgy, mulVec_mulVec, hp]
  rfl

/-- Failure of the minimum-norm solve detects an inconsistent right-hand side. -/
theorem denseCompatibleMinNormSolve_isSome_iff
    (A : Matrix m n ℝ) (b : m → ℝ) :
    (denseCompatibleMinNormSolve A b).1.isSome ↔ ∃ x, A *ᵥ x = b := by
  classical
  constructor
  · intro h
    change ((denseCompatibleSolve (A * Aᵀ) b).1.map _).isSome at h
    rw [Option.isSome_map] at h
    obtain ⟨y, hy⟩ := (denseCompatibleSolve_isSome_iff (A * Aᵀ) b).1 h
    exact ⟨Aᵀ *ᵥ y, (mulVec_mulVec _ _ _).trans hy⟩
  · intro h
    rw [denseCompatibleMinNormSolve_eq A b h]
    rfl

/-- The minimum-norm solve includes one cubic elimination and the dense
Gram and transpose products. -/
theorem denseCompatibleMinNormSolve_operations_le {D : ℕ} (A : Matrix m n ℝ) (b : m → ℝ)
    (hM : Fintype.card m ≤ D) (hN : Fintype.card n ≤ D) (hD : 1 ≤ D) :
    (denseCompatibleMinNormSolve A b).2 ≤ 28 * D ^ 3 := by
  have h := denseCompatibleSolve_operations_le (A * Aᵀ) b hM hM hD
  have hr : (Fintype.card m) ^ 2 * Fintype.card n ≤ D ^ 3 := by
    rw [show D ^ 3 = D ^ 2 * D from pow_succ _ _]
    exact Nat.mul_le_mul (by gcongr) hN
  have hs : Fintype.card m * Fintype.card n ≤ D ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hM hN
  have hD' : D ^ 2 ≤ D ^ 3 := by nlinarith only [Nat.mul_le_mul_left (D ^ 2) hD]
  change (denseCompatibleSolve (A * Aᵀ) b).2 +
    (2 * (Fintype.card m) ^ 2 * Fintype.card n + 2 * Fintype.card m * Fintype.card n) ≤ _
  nlinarith only [h, hr, hs, hD']

end Matrix
