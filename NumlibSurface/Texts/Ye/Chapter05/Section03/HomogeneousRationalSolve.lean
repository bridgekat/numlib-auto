/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.ListedRationalSolve
import Numlib.NumericalLinearAlgebra.Direct.DenseCompatibleSolve
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousDyadicChart

/-!
# Ye, Section 5.3.2: Rational homogeneous Newton directions

For integer data, the Newton system of (HSDP) of [ye1997interior] at a rational point is solved by
exact rational elimination. The direction is the exact Newton direction, has polynomial width, and
costs cubic work.

## Main results

* `Ye.homogeneousRationalNewtonDirection_spec`: the rational solve gives the Newton direction.
* `Ye.homogeneousRationalListedNewtonDirection_width`: the width of the direction.
* `Ye.homogeneousListedNewtonQuery_operations_le`: the cost of a Newton query.
-/

open Matrix Set

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private abbrev Free (m : Type*) := m ⊕ Unit
private abbrev Positive (n : Type*) := n ⊕ Unit
private abbrev Row (m n : Type*) := Free m ⊕ Positive n
private abbrev Col (m n : Type*) := HomogeneousSupportColumn m n

omit [Fintype m] [Fintype n] in
/-- Decode the packed rational homogeneous coordinates and augmented slack. -/
def homogeneousDecodeRationalPoint (z : Col m n → ℚ) : HomogeneousSelfDualPoint m n :=
  homogeneousSelfDualOfSkewCoordinates (fun i ↦ (z (.inl i) : ℝ)) (fun j ↦ (z (.inr j) : ℝ))

private def rationalSkew [DecidableEq n] (I : IntegerLinearProgram m n) :
    Matrix (Row m n) (Row m n) ℚ :=
  ((homogeneousIntegerAffineMatrixNative I).submatrix id Sum.inl).map (Int.castRingHom ℚ)

private theorem rationalSkew_map [DecidableEq n] (I : IntegerLinearProgram m n) :
    (rationalSkew I).map (Rat.castHom ℝ) =
      homogeneousSelfDualSkewMatrix I.toLinearProgram
        (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) := by
  ext i j
  have h := congrFun (congrFun (homogeneousIntegerSupportConstraintMatrix_map_eq I ∅)
    (.inl i)) (.inl j)
  rw [homogeneousSupportConstraintMatrix_apply] at h
  change ((homogeneousIntegerAffineMatrix I i (.inl j) : ℤ) : ℝ) = _ at h
  simpa only [rationalSkew, homogeneousIntegerAffineMatrixNative_eq, Matrix.map_apply,
    Matrix.submatrix_apply, id_eq, Rat.coe_castHom, Int.coe_castRingHom, Rat.cast_intCast] using! h

private def rationalNewtonResidual (q : Col m n → ℚ) (γ : ℚ) (i : Positive n) : ℚ :=
  γ * q (.inl (.inl (.inr ()))) - q (.inl (.inr i)) * q (.inr i)

private def rationalNewtonMatrix [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (q : Col m n → ℚ) : Matrix (Row m n) (Row m n) ℚ :=
  rationalSkew I + diagonal
    (Sum.elim (0 : Free m → ℚ) (fun i ↦ q (.inr i) / q (.inl (.inr i))))

private def rationalNewtonRhs (q : Col m n → ℚ) (γ : ℚ) : Row m n → ℚ :=
  Sum.elim (0 : Free m → ℚ) fun i ↦ rationalNewtonResidual q γ i / q (.inl (.inr i))

private def rationalDirectionFromSolution (q : Col m n → ℚ) (γ : ℚ) (v : Row m n → ℚ) :
    Col m n → ℚ :=
  Sum.elim v fun i ↦ (rationalNewtonResidual q γ i - q (.inr i) * v (.inr i)) / q (.inl (.inr i))

/-- Build and solve the rational skew Newton system using an exact square solver,
then recover the complementary slack direction. -/
def homogeneousRationalNewtonDirection [DecidableEq m] [DecidableEq n]
    (solve : Matrix (Row m n) (Row m n) ℚ → (Row m n → ℚ) → Option (Row m n → ℚ))
    (I : IntegerLinearProgram m n) (q : Col m n → ℚ) (γ : ℚ) : Option (Col m n → ℚ) :=
  (solve (rationalNewtonMatrix I q) (rationalNewtonRhs q γ)).map
    (rationalDirectionFromSolution q γ)

omit [Fintype m] [Fintype n] in
private theorem rationalNewtonPrimal_cast (q : Col m n → ℚ) (i : Positive n) :
    hsdAugmentedPrimal (homogeneousDecodeRationalPoint q) i = (q (.inl (.inr i)) : ℝ) := by
  cases i <;> rfl

omit [Fintype m] [Fintype n] in
private theorem rationalNewtonSlack_cast (q : Col m n → ℚ) (i : Positive n) :
    homogeneousSelfDualSkewSlack (homogeneousDecodeRationalPoint q) i = (q (.inr i) : ℝ) :=
  congrFun (homogeneousSelfDualSkewSlack_ofSkewCoordinates _ _) i

private theorem rationalNewtonMatrix_map [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (q : Col m n → ℚ) :
    (rationalNewtonMatrix I q).map (Rat.castHom ℝ) =
      homogeneousSelfDualNewtonMatrix I.toLinearProgram
        (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1)
        (homogeneousDecodeRationalPoint q) := by
  ext i j
  have hk := congrArg (fun A : Matrix (Row m n) (Row m n) ℝ ↦ A i j) (rationalSkew_map I)
  change (rationalSkew I i j : ℝ) = _ at hk
  simp only [rationalNewtonMatrix, homogeneousSelfDualNewtonMatrix, Matrix.map_apply,
    Matrix.add_apply, Rat.coe_castHom, Rat.cast_add]
  rw [hk]
  by_cases he : i = j
  · subst j
    cases i <;> simp [rationalNewtonPrimal_cast, rationalNewtonSlack_cast]
  · simp [he]

private theorem rationalNewtonMatrix_injective [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (q : Col m n → ℚ)
    (hq : homogeneousDecodeRationalPoint q ∈ homogeneousSelfDualInterior I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1)) :
    Function.Injective (rationalNewtonMatrix I q).mulVecLin := by
  let o := homogeneousSelfDualOffsets I.toLinearProgram 1 0 1
  let A := rationalNewtonMatrix I q
  let f := Rat.castHom ℝ
  have hg : o.gap ≠ 0 := by
    dsimp only [o]
    rw [homogeneousSelfDualOffsets_unitStart]
    change (Fintype.card n : ℝ) + 1 ≠ 0
    positivity
  have hinj : Function.Injective (A.map f).mulVecLin := by
    change Function.Injective ((rationalNewtonMatrix I q).map (Rat.castHom ℝ)).mulVecLin
    rw [rationalNewtonMatrix_map]
    exact homogeneousSelfDualNewtonMatrix_injective hA hg hq
  change Function.Injective A.mulVecLin
  intro v w he
  change A *ᵥ v = A *ᵥ w at he
  have hvw : A.map f *ᵥ (fun j ↦ f (v j)) = A.map f *ᵥ (fun j ↦ f (w j)) := by
    funext i
    change (A.map f *ᵥ (f ∘ v)) i = (A.map f *ᵥ (f ∘ w)) i
    rw [← f.map_mulVec A v, ← f.map_mulVec A w, he]
  exact funext fun i ↦ f.injective (congrFun (hinj hvw) i)

/-- Any compatible rational solver returns the exact homogeneous Newton direction
at an interior point of the integer unit-start embedding. -/
theorem homogeneousRationalNewtonDirection_spec [DecidableEq m] [DecidableEq n]
    (solve : Matrix (Row m n) (Row m n) ℚ → (Row m n → ℚ) → Option (Row m n → ℚ))
    (hsolve : ∀ A b, (∃ v, A *ᵥ v = b) → ∃ v, solve A b = some v ∧ A *ᵥ v = b)
    (I : IntegerLinearProgram m n) (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (q : Col m n → ℚ) (γ : ℚ)
    (hq : homogeneousDecodeRationalPoint q ∈ homogeneousSelfDualInterior I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1)) :
    ∃ d, homogeneousRationalNewtonDirection solve I q γ = some d ∧
      let p := homogeneousDecodeRationalPoint q
      homogeneousSelfDualNewtonSystem I.toLinearProgram
        (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1)
        p γ (homogeneousSelfDualMean p) (homogeneousDecodeRationalPoint d) := by
  let P := I.toLinearProgram
  let o := homogeneousSelfDualOffsets P 1 0 1
  let p := homogeneousDecodeRationalPoint q
  let A := rationalNewtonMatrix I q
  let b := rationalNewtonRhs q γ
  let f := Rat.castHom ℝ
  have hi' := rationalNewtonMatrix_injective I hA q hq
  obtain ⟨z, hz, hzEq⟩ := hsolve A b
    (LinearMap.injective_iff_surjective.mp hi' b)
  let d := rationalDirectionFromSolution q γ z
  refine ⟨d, ?_, ?_⟩
  · change (solve A b).map (rationalDirectionFromSolution q γ) = _
    rw [hz]
    rfl
  have hqLP : p ∈ homogeneousSelfDualLP P o :=
    ⟨hq.1, fun i ↦ (hq.2.1 i).le, hq.2.2.1.le, fun i ↦ (hq.2.2.2.1 i).le, hq.2.2.2.2.le⟩
  have hm : homogeneousSelfDualMean p = (q (.inl (.inl (.inr ()))) : ℝ) :=
    homogeneousSelfDualMean_eq_theta_of_unitStart hqLP
  let r (i : Positive n) := (γ : ℝ) * homogeneousSelfDualMean p -
    hsdAugmentedPrimal p i * homogeneousSelfDualSkewSlack p i
  have hr (i : Positive n) : (rationalNewtonResidual q γ i : ℝ) = r i := by
    simp only [rationalNewtonResidual, r, p, hm, rationalNewtonPrimal_cast,
      rationalNewtonSlack_cast, Rat.cast_sub, Rat.cast_mul]
  let zR (i : Row m n) : ℝ := z i
  have hAcast := rationalNewtonMatrix_map I q
  change A.map f = homogeneousSelfDualNewtonMatrix P o p at hAcast
  have hb : (fun i ↦ f (b i)) =
      Sum.elim (0 : Free m → ℝ) (fun i ↦ r i / hsdAugmentedPrimal p i) := by
    funext i
    cases i <;> simp [b, rationalNewtonRhs, f, hr, p, rationalNewtonPrimal_cast]
  have hreal : homogeneousSelfDualNewtonMatrix P o p *ᵥ zR =
      Sum.elim (0 : Free m → ℝ) (fun i ↦ r i / hsdAugmentedPrimal p i) := by
    rw [← hAcast, ← hb]
    funext i
    change (A.map f *ᵥ (f ∘ z)) i = f (b i)
    rw [← f.map_mulVec A z, hzEq]
  have hd : homogeneousDecodeRationalPoint d = homogeneousSelfDualDirectionFromSolution p r zR := by
    have hs (i : Positive n) : ((d (.inr i) : ℚ) : ℝ) =
        (r i - homogeneousSelfDualSkewSlack p i * zR (.inr i)) / hsdAugmentedPrimal p i := by
      simp only [d, rationalDirectionFromSolution, Sum.elim_inr, Rat.cast_sub, Rat.cast_mul,
        Rat.cast_div, hr, p, rationalNewtonPrimal_cast, rationalNewtonSlack_cast, zR]
    exact congrArg (homogeneousSelfDualOfSkewCoordinates zR) (funext hs)
  change homogeneousSelfDualNewtonSystem P o p γ (homogeneousSelfDualMean p)
    (homogeneousDecodeRationalPoint d)
  rw [hd]
  obtain ⟨hAff, hComp⟩ := homogeneousSelfDualDirectionFromSolution_spec hq r zR hreal
  exact ⟨hAff, fun i ↦ hComp (.inl i), hComp (.inr ())⟩

/-- The deterministic dense compatible solver gives the exact rational Newton direction. -/
theorem homogeneousRationalDenseNewtonDirection_spec [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (q : Col m n → ℚ) (γ : ℚ)
    (hq : homogeneousDecodeRationalPoint q ∈ homogeneousSelfDualInterior I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1)) :
    ∃ d, homogeneousRationalNewtonDirection (fun A b ↦ (denseCompatibleSolve A b).1) I q γ =
      some d ∧
      let p := homogeneousDecodeRationalPoint q
      homogeneousSelfDualNewtonSystem I.toLinearProgram
        (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1)
        p γ (homogeneousSelfDualMean p) (homogeneousDecodeRationalPoint d) := by
  apply homogeneousRationalNewtonDirection_spec _ ?_ I hA q γ hq
  intro A b h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((denseCompatibleSolve_isSome_iff A b).2 h)
  exact ⟨v, hv, denseCompatibleSolve_correct hv⟩

private theorem rationalNewtonPrimal_ne_zero (I : IntegerLinearProgram m n)
    (q : Col m n → ℚ)
    (hq : homogeneousDecodeRationalPoint q ∈ homogeneousSelfDualInterior I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1)) (i : Positive n) :
    q (.inl (.inr i)) ≠ 0 := by
  have hpos : 0 < hsdAugmentedPrimal (homogeneousDecodeRationalPoint q) i := by
    cases i with
    | inl j => exact hq.2.1 j
    | inr u => exact hq.2.2.1
  rw [rationalNewtonPrimal_cast] at hpos
  exact (Rat.cast_pos.mp hpos).ne'

omit [Fintype m] [Fintype n] in
private theorem rationalNewtonResidual_width (q : Col m n → ℚ) (γ : ℚ) (Q G : ℕ)
    (hQ : ∀ i, RatBinaryWidth Q (q i)) (hG : RatBinaryWidth G γ) (i : Positive n) :
    RatBinaryWidth (G + 3 * Q + 1) (rationalNewtonResidual q γ i) := by
  have hγ := (hG.mul_with_intermediate (hQ (.inl (.inl (.inr ()))))).2.2
  have hXS := ((hQ (.inl (.inr i))).mul_with_intermediate (hQ (.inr i))).2.2
  have h := (hγ.add_sub_with_intermediate hXS).2.2.2.2.2.2
  convert h using 1
  · omega
  · rfl

/-- A uniform width for the assembled Newton matrix and right-hand side. -/
def homogeneousRationalNewtonInputWidth (I : IntegerLinearProgram m n) (Q G : ℕ) : ℕ :=
  homogeneousIntegerAffineInputWidth I + G + 4 * Q + 2

private theorem rationalNewtonMatrix_width [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (q : Col m n → ℚ) (Q G : ℕ)
    (hQ : ∀ i, RatBinaryWidth Q (q i))
    (hq : homogeneousDecodeRationalPoint q ∈ homogeneousSelfDualInterior I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1)) (i j : Row m n) :
    RatBinaryWidth (homogeneousRationalNewtonInputWidth I Q G) (rationalNewtonMatrix I q i j) := by
  let W := homogeneousIntegerAffineInputWidth I
  have hK : RatBinaryWidth W (rationalSkew I i j) := by
    constructor
    · simpa [rationalSkew, homogeneousIntegerAffineMatrixNative_eq, Matrix.map_apply,
        Matrix.submatrix_apply] using
        (homogeneousIntegerAffineInputWidth_bounds I).2.1 i (.inl j)
    · simpa [rationalSkew, Matrix.map_apply, Matrix.submatrix_apply] using
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := W))
  have hz : RatBinaryWidth (2 * Q) 0 := by
    norm_num [RatBinaryWidth, one_le_pow₀]
  have hd : RatBinaryWidth (2 * Q)
      (diagonal (Sum.elim (0 : Free m → ℚ)
        (fun i ↦ q (.inr i) / q (.inl (.inr i)))) i j) := by
    by_cases h : i = j
    · subst j
      rw [diagonal_apply_eq]
      cases i with
      | inl j => exact hz
      | inr j =>
          exact (((hQ (.inr j)).div_with_intermediate (hQ (.inl (.inr j)))
            (rationalNewtonPrimal_ne_zero I q hq j)).2.2).mono (by omega)
    · simpa [diagonal_apply, h] using hz
  refine (hK.add_sub_with_intermediate hd).2.2.2.2.2.1.mono ?_
  unfold homogeneousRationalNewtonInputWidth
  omega

private theorem rationalNewtonRhs_width (I : IntegerLinearProgram m n) (q : Col m n → ℚ)
    (γ : ℚ) (Q G : ℕ) (hQ : ∀ i, RatBinaryWidth Q (q i)) (hG : RatBinaryWidth G γ)
    (hq : homogeneousDecodeRationalPoint q ∈ homogeneousSelfDualInterior I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1)) (i : Row m n) :
    RatBinaryWidth (homogeneousRationalNewtonInputWidth I Q G) (rationalNewtonRhs q γ i) := by
  cases i with
  | inl i =>
      change RatBinaryWidth _ 0
      norm_num [RatBinaryWidth, one_le_pow₀]
  | inr i =>
      change RatBinaryWidth _ (rationalNewtonResidual q γ i / q (.inl (.inr i)))
      refine (((rationalNewtonResidual_width q γ Q G hQ hG i).div_with_intermediate
        (hQ (.inl (.inr i))) (rationalNewtonPrimal_ne_zero I q hq i)).2.2).mono ?_
      unfold homogeneousRationalNewtonInputWidth
      omega

/-- Width of the exact listed Newton direction including slack recovery. -/
def homogeneousRationalNewtonDirectionWidth (I : IntegerLinearProgram m n) (Q G : ℕ) : ℕ :=
  let N := Fintype.card (Row m n)
  let U := homogeneousRationalNewtonInputWidth I Q G
  let S := (N + 1) ^ 2 * (N * (N + 1) * (2 * U + 3) + 1)
  G + 5 * Q + S + 2

/-- The rational direction produced by listed Gaussian elimination has polynomial
width, including both recovered slack and the direct Newton solution. -/
theorem homogeneousRationalListedNewtonDirection_width [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (hA : LinearIndependent ℝ I.toLinearProgram.A)
    (q : Col m n → ℚ) (γ : ℚ) (Q G : ℕ) (hQ : ∀ i, RatBinaryWidth Q (q i))
    (hG : RatBinaryWidth G γ)
    (hq : homogeneousDecodeRationalPoint q ∈ homogeneousSelfDualInterior I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1))
    (rows : List (Row m n)) (hrows : ∀ i : Row m n, i ∈ rows) :
    ∃ d, homogeneousRationalNewtonDirection
        (fun A b ↦ (listedRationalCompatibleSolve A b rows rows).1) I q γ = some d ∧
      ∀ i, RatBinaryWidth (homogeneousRationalNewtonDirectionWidth I Q G) (d i) := by
  let A := rationalNewtonMatrix I q
  let b := rationalNewtonRhs q γ
  let U := homogeneousRationalNewtonInputWidth I Q G
  let N := Fintype.card (Row m n)
  let S := (N + 1) ^ 2 * (N * (N + 1) * (2 * U + 3) + 1)
  have hdet : A.det ≠ 0 :=
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp
      (Matrix.mulVec_injective_iff_isUnit.mp (rationalNewtonMatrix_injective I hA q hq))))
  obtain ⟨x, hx, _, hX⟩ := listedRationalSquareSolve_ratWidth A b rows hrows U
    (rationalNewtonMatrix_width I q Q G hQ hq) (rationalNewtonRhs_width I q γ Q G hQ hG hq) hdet
  change ∀ i, RatBinaryWidth S (x i) at hX
  let d := rationalDirectionFromSolution q γ x
  refine ⟨d, ?_, ?_⟩
  · change ((listedRationalCompatibleSolve A b rows rows).1.map
      (rationalDirectionFromSolution q γ)) = some d
    rw [hx]
    rfl
  · intro i
    change RatBinaryWidth (G + 5 * Q + S + 2) (d i)
    cases i with
    | inl i => exact (hX i).mono (by omega)
    | inr i =>
        have hr := rationalNewtonResidual_width q γ Q G hQ hG i
        have hs := ((hQ (.inr i)).mul_with_intermediate (hX (.inr i))).2.2
        have hn := (hr.add_sub_with_intermediate hs).2.2.2.2.2.2
        exact ((hn.div_with_intermediate (hQ (.inl (.inr i)))
          (rationalNewtonPrimal_ne_zero I q hq i)).2.2).mono (by omega)

/-- Each listed Newton elimination and back-substitution operand has the
width computed from the predictor or corrector system. -/
def HomogeneousListedNewtonWithin [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (q : Col m n → ℚ) (γ : ℚ) (Q G : ℕ)
    (rows : List (Row m n)) : Prop :=
  let N := Fintype.card (Row m n)
  let U := homogeneousRationalNewtonInputWidth I Q G
  ListedRationalEliminationWithin (rationalEliminationOperationWidth N N U)
    N (rationalNewtonMatrix I q) (rationalNewtonRhs q γ) rows rows

/-- The assembled predictor or corrector system fits the width certificate
for every listed elimination and back-substitution operand. -/
theorem homogeneousRationalListedNewton_eliminationWidth [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (q : Col m n → ℚ) (γ : ℚ) (Q G : ℕ)
    (hQ : ∀ i, RatBinaryWidth Q (q i)) (hG : RatBinaryWidth G γ)
    (hq : homogeneousDecodeRationalPoint q ∈ homogeneousSelfDualInterior I.toLinearProgram
      (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1))
    (rows : List (Row m n)) (hrows : ∀ i : Row m n, i ∈ rows) :
    HomogeneousListedNewtonWithin I q γ Q G rows :=
  listedRationalCompatibleSolve_eliminationWidth _ _ rows rows hrows hrows _
    (rationalNewtonMatrix_width I q Q G hQ hq) (rationalNewtonRhs_width I q γ Q G hQ hG hq)

/-- An assembled rational Newton query with the listed solve's arithmetic
charge and a bound for matrix assembly and complementary slack recovery. -/
def homogeneousListedNewtonQuery [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (q : Col m n → ℚ) (γ : ℚ) (rows : List (Row m n)) :
    Option (Col m n → ℚ) × ℕ :=
  let result := listedRationalCompatibleSolve (rationalNewtonMatrix I q)
    (rationalNewtonRhs q γ) rows rows
  let N := Fintype.card (Row m n)
  (result.1.map (rationalDirectionFromSolution q γ), result.2 + 16 * (N + 1) ^ 3)

/-- The counted Newton query performs the same exact rational solve and recovery. -/
theorem homogeneousListedNewtonQuery_result [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (q : Col m n → ℚ) (γ : ℚ) (rows : List (Row m n)) :
    (homogeneousListedNewtonQuery I q γ rows).1 =
      homogeneousRationalNewtonDirection (fun A b ↦ (listedRationalCompatibleSolve A b rows rows).1)
        I q γ := rfl

/-- Cubic work for the counted listed Newton query in its complete index order. -/
theorem homogeneousListedNewtonQuery_operations_le [DecidableEq m] [DecidableEq n]
    (I : IntegerLinearProgram m n) (q : Col m n → ℚ) (γ : ℚ) (rows : List (Row m n))
    {D : ℕ} (hr : rows.length ≤ D) (hN : Fintype.card (Row m n) ≤ D) (hD : 1 ≤ D) :
    (homogeneousListedNewtonQuery I q γ rows).2 ≤ 40 * (D + 1) ^ 3 := by
  have h := listedRationalCompatibleSolve_operations_le (rationalNewtonMatrix I q)
    (rationalNewtonRhs q γ) rows rows hr hr hN hD
  have hN' : 16 * (Fintype.card (Row m n) + 1) ^ 3 ≤ 16 * (D + 1) ^ 3 := by gcongr
  have hD' : 24 * D ^ 3 ≤ 24 * (D + 1) ^ 3 := by gcongr; omega
  change (listedRationalCompatibleSolve (rationalNewtonMatrix I q)
    (rationalNewtonRhs q γ) rows rows).2 + 16 * (Fintype.card (Row m n) + 1) ^ 3 ≤ _
  linarith only [h, hN', hD']

end Ye
