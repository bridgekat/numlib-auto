import Numlib.NumericalLinearAlgebra.Direct.DenseCompatibleSolve
import NumlibSurface.Ye.Chapter05.Section03.HomogeneousDyadicChart

/-!
# Ye, §5.3.2. Deterministic rational homogeneous Newton directions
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

private noncomputable def rationalSkew (I : IntegerLinearProgram m n) :
    Matrix (Row m n) (Row m n) ℚ :=
  ((homogeneousIntegerAffineMatrix I).submatrix id Sum.inl).map (Int.castRingHom ℚ)

private theorem rationalSkew_map (I : IntegerLinearProgram m n) :
    (rationalSkew I).map (Rat.castHom ℝ) =
      homogeneousSelfDualSkewMatrix I.toLinearProgram
        (homogeneousSelfDualOffsets I.toLinearProgram 1 0 1) := by
  ext i j
  have h := congrFun (congrFun (homogeneousIntegerSupportConstraintMatrix_map_eq I ∅)
    (.inl i)) (.inl j)
  rw [homogeneousSupportConstraintMatrix_apply] at h
  change ((homogeneousIntegerAffineMatrix I i (.inl j) : ℤ) : ℝ) = _ at h
  simpa only [rationalSkew, Matrix.map_apply, Matrix.submatrix_apply, id_eq, Rat.coe_castHom,
    Int.coe_castRingHom, Rat.cast_intCast] using! h

private def rationalNewtonResidual (q : Col m n → ℚ) (γ : ℚ) (i : Positive n) : ℚ :=
  γ * q (.inl (.inl (.inr ()))) - q (.inl (.inr i)) * q (.inr i)

private noncomputable def rationalNewtonMatrix [DecidableEq m] [DecidableEq n]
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
noncomputable def homogeneousRationalNewtonDirection [DecidableEq m] [DecidableEq n]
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
  have hg : o.gap ≠ 0 := by
    dsimp only [o]
    rw [homogeneousSelfDualOffsets_unitStart]
    change (Fintype.card n : ℝ) + 1 ≠ 0
    positivity
  have hinj : Function.Injective (A.map f).mulVecLin := by
    change Function.Injective ((rationalNewtonMatrix I q).map (Rat.castHom ℝ)).mulVecLin
    rw [rationalNewtonMatrix_map]
    exact homogeneousSelfDualNewtonMatrix_injective hA hg hq
  have hi' : Function.Injective A.mulVecLin := by
    intro v w he
    change A *ᵥ v = A *ᵥ w at he
    have hvw : A.map f *ᵥ (fun j ↦ f (v j)) = A.map f *ᵥ (fun j ↦ f (w j)) := by
      funext i
      change (A.map f *ᵥ (f ∘ v)) i = (A.map f *ᵥ (f ∘ w)) i
      rw [← f.map_mulVec A v, ← f.map_mulVec A w, he]
    exact funext fun i ↦ f.injective (congrFun (hinj hvw) i)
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

end Ye
