/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousListedChartSolve
import NumlibSurface.Texts.Ye.Chapter09.Section03.EncodedPhaseIOracle
import NumlibSurface.Texts.Ye.Chapter09.Section03.IntegerOptimalPhaseIQuery

/-!
# Ye, Section 9.3.3: Exact rational outputs for the Phase I LP queries

Each linear-programming query of the Phase I procedure in §9.3.3 of [ye1997interior] is
answered in exact rational arithmetic: either the primal optimum is decoded from the homogeneous
solution, or the Farkas multiplier is normalized. The outputs satisfy exact optimality or the
normalized Farkas conditions, and their binary widths are bounded polynomially.
-/

open Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

local notation "Row" => (m ⊕ Unit) ⊕ (n ⊕ Unit)
local notation "Col" => HomogeneousSupportColumn m n

/-- Decode the primal optimum or normalize the Farkas multiplier in rational arithmetic. -/
def homogeneousRationalPhaseIOutput (I : IntegerLinearProgram m n) (z : Col → ℚ) :
    (n → ℚ) ⊕ (m → ℚ) :=
  let τ := z (.inl (.inr (.inr ())))
  if 0 < τ then .inl fun j ↦ z (.inl (.inr (.inl j))) / τ
  else
    let y : m → ℚ := fun i ↦ z (.inl (.inl (.inl i)))
    let a := (fun i ↦ (I.b i : ℚ)) ⬝ᵥ y
    .inr fun i ↦ y i / a

/-- For a query with no improving ray, the rational output satisfies exact
optimality or the normalized primal Farkas conditions. -/
theorem homogeneousRationalPhaseIOutput_sound (I : IntegerLinearProgram m n) (z : Col → ℚ)
    (hz : IsHomogeneousTerminationSolution I.toLinearProgram (homogeneousDecodeRationalPoint z))
    (hray : ∀ d, I.toLinearProgram.A *ᵥ d = 0 → 0 ≤ d →
      0 ≤ I.toLinearProgram.c ⬝ᵥ d) :
    match homogeneousRationalPhaseIOutput I z with
    | .inl x => (fun j ↦ (x j : ℝ)) ∈ I.toLinearProgram.primalOptimal
    | .inr y => I.toLinearProgram.Aᵀ *ᵥ (fun i ↦ (y i : ℝ)) ≤ 0 ∧
      I.toLinearProgram.b ⬝ᵥ (fun i ↦ (y i : ℝ)) = 1 := by
  let p := homogeneousDecodeRationalPoint z
  let τ := z (.inl (.inr (.inr ())))
  have hτ : p.tau = (τ : ℝ) := rfl
  change IsHomogeneousTerminationSolution _ p at hz
  by_cases h : 0 < τ
  · have hpτ : 0 < p.tau := hτ.symm ▸ Rat.cast_pos.mpr h
    have hp := (homogeneousSelfDual_recover hz.1 hz.2.1 hpτ).1
    simp only [homogeneousRationalPhaseIOutput, show 0 < z (.inl (.inr (.inr ()))) from h,
      ite_true, Rat.cast_div]
    convert hp using 1
    funext i
    change (p.x i / p.tau) = p.tau⁻¹ * p.x i
    rw [div_eq_inv_mul]
  · have hpτ : p.tau ≤ 0 := hτ.symm ▸ Rat.cast_nonpos.mpr (le_of_not_gt h)
    have hpκ : 0 < p.kappa := by
      have hsum := hz.2.2 (Sum.inr ())
      change 0 < p.tau + p.kappa at hsum
      linarith only [hsum, hpτ]
    rcases homogeneousSelfDual_certificate hz.1 hz.2.1 hpκ with hF | ⟨hA, hp₀, hbad⟩
    · let y : m → ℚ := fun i ↦ z (.inl (.inl (.inl i)))
      let a := (fun i ↦ (I.b i : ℚ)) ⬝ᵥ y
      have ha : (a : ℝ) = I.toLinearProgram.b ⬝ᵥ p.y := by
        simp only [a, dotProduct, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
        rfl
      have hae : 0 < (a : ℝ) := ha.symm ▸ hF.2
      have he : (fun i ↦ ((y i / a : ℚ) : ℝ)) = (a : ℝ)⁻¹ • p.y := by
        funext i
        rw [Rat.cast_div, div_eq_inv_mul]
        rfl
      simp only [homogeneousRationalPhaseIOutput, show ¬ 0 < z (.inl (.inr (.inr ()))) from h,
        ite_false]
      change I.toLinearProgram.Aᵀ *ᵥ (fun i ↦ ((y i / a : ℚ) : ℝ)) ≤ 0 ∧
        I.toLinearProgram.b ⬝ᵥ (fun i ↦ ((y i / a : ℚ) : ℝ)) = 1
      rw [he, mulVec_smul, dotProduct_smul, smul_eq_mul, ← ha, inv_mul_cancel₀ hae.ne']
      exact ⟨smul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hae.le) hF.1, rfl⟩
    · exact (not_lt_of_ge (hray p.x hA hp₀) hbad).elim

variable [DecidableEq m] [DecidableEq n]

/-- The output condition for a rational query with no improving ray. -/
def EncodedLinearProgram.IsRationalPhaseIAnswer (D : EncodedLinearProgram m n) :
    ((n → ℚ) ⊕ (m → ℚ)) → Prop
  | .inl x => (fun j ↦ (x j : ℝ)) ∈ D.toLinearProgram.primalOptimal
  | .inr y => D.toLinearProgram.Aᵀ *ᵥ (fun i ↦ (y i : ℝ)) ≤ 0 ∧
      D.toLinearProgram.b ⬝ᵥ (fun i ↦ (y i : ℝ)) = 1

private def rationalPhaseIRecover (D : EncodedLinearProgram m n) (z : Col → ℚ) :
    (n → ℚ) ⊕ (m → ℚ) :=
  (homogeneousRationalPhaseIOutput D.toIntegerLinearProgram z).map id fun y i ↦
    (D.commonDenominator : ℚ) * y i

private theorem rationalPhaseIRecover_sound (D : EncodedLinearProgram m n) (z : Col → ℚ)
    (hsol : IsHomogeneousTerminationSolution D.toIntegerLinearProgram.toLinearProgram
      (homogeneousDecodeRationalPoint z))
    (hray : ∀ d, D.toIntegerLinearProgram.toLinearProgram.A *ᵥ d = 0 → 0 ≤ d →
      0 ≤ D.toIntegerLinearProgram.toLinearProgram.c ⬝ᵥ d) :
    D.IsRationalPhaseIAnswer (rationalPhaseIRecover D z) := by
  unfold rationalPhaseIRecover
  have h := homogeneousRationalPhaseIOutput_sound D.toIntegerLinearProgram z hsol hray
  cases hx : homogeneousRationalPhaseIOutput D.toIntegerLinearProgram z with
  | inl x =>
    simp only [hx] at h
    change (fun i ↦ (x i : ℝ)) ∈ D.toLinearProgram.primalOptimal
    rwa [D.toIntegerLinearProgram_primalOptimal] at h
  | inr y =>
    simp only [hx] at h
    have he : (fun i ↦ (((D.commonDenominator : ℚ) * y i : ℚ) : ℝ)) =
        (D.commonDenominator : ℝ) • (fun i ↦ (y i : ℝ)) := by
      ext i
      simp [Rat.cast_mul]
    change D.toLinearProgram.Aᵀ *ᵥ (fun i ↦ (((D.commonDenominator : ℚ) * y i : ℚ) : ℝ)) ≤ 0 ∧ _
    rw [he]
    exact (D.toIntegerLinearProgram_primalFarkas_iff _).mp h

/-- Run the rational HSD solver for an integerized query and decode its
original rational optimum or normalized separator. -/
noncomputable def encodedRationalPhaseIQuery (D : EncodedLinearProgram m n)
    (solve : Matrix Row Row ℚ → (Row → ℚ) → Option (Row → ℚ))
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix D.toIntegerLinearProgram)
      homogeneousIntegerAffineRhs) : Option ((n → ℚ) ⊕ (m → ℚ)) :=
  (homogeneousEncodedSolve solve D.toIntegerLinearProgram C).map (rationalPhaseIRecover D)

/-- The integerized query returns a rational optimum of the original LP or
its normalized rational Farkas multiplier. -/
theorem encodedRationalPhaseIQuery_correct [Nonempty n] (D : EncodedLinearProgram m n)
    (solve : Matrix Row Row ℚ → (Row → ℚ) → Option (Row → ℚ))
    (hsolve : ∀ A b, (∃ v, A *ᵥ v = b) → ∃ v, solve A b = some v ∧ A *ᵥ v = b)
    (hA : LinearIndependent ℝ D.toIntegerLinearProgram.toLinearProgram.A)
    (C : IntegerAffineChart (homogeneousIntegerAffineMatrix D.toIntegerLinearProgram)
      homogeneousIntegerAffineRhs)
    (hC : let L := homogeneousIntegerAffineChartWidth D.toIntegerLinearProgram
      (C.denominator : ℝ) ≤ 2 ^ L ∧ (∀ i, |(C.origin i : ℝ)| ≤ 2 ^ L) ∧
        ∀ i j, |(C.directions i j : ℝ)| ≤ 2 ^ L)
    (hray : ∀ d, D.toIntegerLinearProgram.toLinearProgram.A *ᵥ d = 0 → 0 ≤ d →
      0 ≤ D.toIntegerLinearProgram.toLinearProgram.c ⬝ᵥ d) :
    ∃ ans, encodedRationalPhaseIQuery D solve C = some ans ∧
      match ans with
      | .inl x => (fun j ↦ (x j : ℝ)) ∈ D.toLinearProgram.primalOptimal
      | .inr y => D.toLinearProgram.Aᵀ *ᵥ (fun i ↦ (y i : ℝ)) ≤ 0 ∧
        D.toLinearProgram.b ⬝ᵥ (fun i ↦ (y i : ℝ)) = 1 := by
  obtain ⟨z, hz, hsol⟩ := homogeneousEncodedSolve_spec solve hsolve
    D.toIntegerLinearProgram hA C hC
  exact ⟨rationalPhaseIRecover D z, by simp [encodedRationalPhaseIQuery, hz],
    rationalPhaseIRecover_sound D z hsol hray⟩

/-- Run the rational query with the chart computed from the integerized LP. -/
def encodedRationalPhaseIQueryWithListedChart (D : EncodedLinearProgram m n)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) : Option ((n → ℚ) ⊕ (m → ℚ)) :=
  (homogeneousEncodedSolveWithListedChart D.toIntegerLinearProgram rows hrows).map
    (rationalPhaseIRecover D)

/-- The computed-chart rational query recovers an exact answer for the
original encoded LP. -/
theorem encodedRationalPhaseIQueryWithListedChart_correct [Nonempty n]
    (D : EncodedLinearProgram m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows)
    (hray : ∀ d, D.toIntegerLinearProgram.toLinearProgram.A *ᵥ d = 0 → 0 ≤ d →
      0 ≤ D.toIntegerLinearProgram.toLinearProgram.c ⬝ᵥ d) :
    ∃ ans, encodedRationalPhaseIQueryWithListedChart D rows hrows = some ans ∧
      D.IsRationalPhaseIAnswer ans := by
  obtain ⟨z, hz, hsol⟩ := homogeneousEncodedSolveWithListedChart_spec D.toIntegerLinearProgram
    (D.toIntegerLinearProgram_rowIndependent hA) rows hrows
  exact ⟨rationalPhaseIRecover D z, by simp [encodedRationalPhaseIQueryWithListedChart, hz],
    rationalPhaseIRecover_sound D z hsol hray⟩

/-- The cap equality eliminates all nonzero nonnegative recession directions. -/
theorem phaseICoordinateQuery_toInteger_noRay (D : EncodedLinearProgram m n) (i : n ⊕ Unit)
    {d : n ⊕ Unit → ℝ}
    (hd : (D.phaseICoordinateQuery i).toIntegerLinearProgram.toLinearProgram.A *ᵥ d = 0)
    (h₀ : 0 ≤ d) : d = 0 := by
  let Q := D.phaseICoordinateQuery i
  have hD : (Q.commonDenominator : ℝ) ≠ 0 := by
    exact_mod_cast Q.commonDenominator_pos.ne'
  change Q.toIntegerLinearProgram.toLinearProgram.A *ᵥ d = 0 at hd
  rw [Q.toIntegerLinearProgram_A, smul_mulVec] at hd
  have hq : Q.toLinearProgram.A *ᵥ d = 0 := (smul_eq_zero.mp hd).resolve_left hD
  have hrow (j : n ⊕ Unit) : (D.phaseICapped.A (Sum.inr ()) j).value = 1 := by
    change ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 1
    norm_num
  have hs : ∑ j, d j = 0 := by
    have hz := congrFun hq (Sum.inr ())
    change (∑ j, (D.phaseICapped.A (Sum.inr ()) j).value * d j) = 0 at hz
    simpa only [hrow, one_mul] using hz
  exact funext fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ h₀ k)).1 hs j
    (Finset.mem_univ j)

local notation "CapRow" => ((m ⊕ Unit) ⊕ Unit) ⊕ ((n ⊕ Unit) ⊕ Unit)

omit [DecidableEq m] in
private theorem rationalPhaseICoordinateAnswer_optimal (D : EncodedLinearProgram m n)
    (i : n ⊕ Unit) (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hfeas : D.toLinearProgram.primalFeasible.Nonempty)
    {ans : ((n ⊕ Unit) → ℚ) ⊕ ((m ⊕ Unit) → ℚ)}
    (hcert : (D.phaseICoordinateQuery i).IsRationalPhaseIAnswer ans) :
    ∃ x : n ⊕ Unit → ℚ,
      let v := fun j ↦ (x j : ℝ)
      ans = Sum.inl x ∧ v ∈ D.phaseICapped.toLinearProgram.primalFeasible ∧
      ∀ w ∈ D.phaseICapped.toLinearProgram.primalFeasible, w i ≤ v i := by
  let Q := D.phaseICoordinateQuery i
  cases ans with
  | inl x =>
    have hx : (fun j ↦ (x j : ℝ)) ∈ Q.toLinearProgram.primalOptimal := hcert
    refine ⟨x, rfl, hx.1, fun w hw ↦ ?_⟩
    have h := hx.2 hw
    change Q.toLinearProgram.primalObjective (fun j ↦ (x j : ℝ)) ≤
      Q.toLinearProgram.primalObjective w at h
    rw [D.phaseICoordinateQuery_objective, D.phaseICoordinateQuery_objective, neg_le_neg_iff] at h
    exact h
  | inr y =>
    obtain ⟨w, hw, _⟩ := D.phaseICapped_has_positiveSlack hA hfeas
    have hw' : w ∈ Q.toLinearProgram.primalFeasible := hw
    have hy : Q.toLinearProgram.Aᵀ *ᵥ (fun i ↦ (y i : ℝ)) ≤ 0 ∧
        Q.toLinearProgram.b ⬝ᵥ (fun i ↦ (y i : ℝ)) = 1 := hcert
    have h := (farkas_nonnegative_theorem_1_9 Q.toLinearProgram.A Q.toLinearProgram.b).1
      ⟨w, hw'.1, hw'.2⟩ _ hy.1
    linarith only [h, hy.2]

/-- On feasible input the rational query computes a maximizer of the
requested coordinate on the common capped Phase I set. -/
theorem encodedRationalPhaseICoordinateQuery_feasible (D : EncodedLinearProgram m n)
    (i : n ⊕ Unit) (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hfeas : D.toLinearProgram.primalFeasible.Nonempty)
    (solve : Matrix CapRow CapRow ℚ → (CapRow → ℚ) → Option (CapRow → ℚ))
    (hsolve : ∀ A b, (∃ x, A *ᵥ x = b) → ∃ x, solve A b = some x ∧ A *ᵥ x = b)
    (C : IntegerAffineChart
      (homogeneousIntegerAffineMatrix (D.phaseICoordinateQuery i).toIntegerLinearProgram)
      homogeneousIntegerAffineRhs)
    (hC :
      let L := homogeneousIntegerAffineChartWidth (D.phaseICoordinateQuery i).toIntegerLinearProgram
      (C.denominator : ℝ) ≤ 2 ^ L ∧ (∀ j, |(C.origin j : ℝ)| ≤ 2 ^ L) ∧
        ∀ j k, |(C.directions j k : ℝ)| ≤ 2 ^ L) :
    ∃ x : n ⊕ Unit → ℚ,
      let v := fun j ↦ (x j : ℝ)
      encodedRationalPhaseIQuery (D.phaseICoordinateQuery i) solve C = some (Sum.inl x) ∧
      v ∈ D.phaseICapped.toLinearProgram.primalFeasible ∧
      ∀ w ∈ D.phaseICapped.toLinearProgram.primalFeasible, w i ≤ v i := by
  let Q := D.phaseICoordinateQuery i
  have hQA : Function.Surjective Q.toLinearProgram.A.mulVecLin := D.phaseICapped_surjective hA
  have hray (d : n ⊕ Unit → ℝ) (hd : Q.toIntegerLinearProgram.toLinearProgram.A *ᵥ d = 0)
      (h₀ : 0 ≤ d) : 0 ≤ Q.toIntegerLinearProgram.toLinearProgram.c ⬝ᵥ d := by
    have he := phaseICoordinateQuery_toInteger_noRay D i hd h₀
    rw [he, dotProduct_zero]
  obtain ⟨ans, he, hcert⟩ := encodedRationalPhaseIQuery_correct Q solve hsolve
    (Q.toIntegerLinearProgram_rowIndependent hQA) C hC hray
  obtain ⟨x, rfl, hf, hm⟩ := rationalPhaseICoordinateAnswer_optimal D i hA hfeas hcert
  exact ⟨x, he, hf, hm⟩

/-- Average the rational coordinate maximizers with one common weight. -/
def phaseIRationalAverage (x : (n ⊕ Unit) → (n ⊕ Unit) → ℚ) (j : n ⊕ Unit) : ℚ :=
  (Fintype.card (n ⊕ Unit) : ℚ)⁻¹ * ∑ i, x i j

omit [DecidableEq m] [DecidableEq n] in
/-- The average of the coordinate maximizers is feasible, has positive
cap slack, and is positive on every coordinate that can be positive. -/
theorem phaseIRationalAverage_spec (D : EncodedLinearProgram m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hfeas : D.toLinearProgram.primalFeasible.Nonempty)
    (x : (n ⊕ Unit) → (n ⊕ Unit) → ℚ)
    (hx : ∀ i, (fun j ↦ (x i j : ℝ)) ∈ D.phaseICapped.toLinearProgram.primalFeasible)
    (hmax : ∀ i w, w ∈ D.phaseICapped.toLinearProgram.primalFeasible → w i ≤ (x i i : ℝ)) :
    let v := fun j ↦ (phaseIRationalAverage x j : ℝ)
    v ∈ D.phaseICapped.toLinearProgram.primalFeasible ∧
      0 < v (Sum.inr ()) ∧
      (∀ i : n, v (Sum.inl i) = 0 ↔ ∀ u ∈ D.toLinearProgram.primalFeasible, u i = 0) := by
  intro v
  let N := Fintype.card (n ⊕ Unit)
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from Fintype.card_pos)
  have he (j : n ⊕ Unit) : v j = (N : ℝ)⁻¹ * ∑ i, (x i j : ℝ) := by
    simp only [v, N, phaseIRationalAverage, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast,
      Rat.cast_sum]
  have hmean : v = ∑ i : n ⊕ Unit, (N : ℝ)⁻¹ • (fun j ↦ (x i j : ℝ)) := by
    ext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] using he j
  have hsum : ∑ _i : n ⊕ Unit, (N : ℝ)⁻¹ = 1 := by
    simp [hN.ne', ← show N = Fintype.card (n ⊕ Unit) from rfl]
  have hv : v ∈ D.phaseICapped.toLinearProgram.primalFeasible := by
    rw [hmean]
    exact D.phaseICapped.toLinearProgram.polyhedral_primalFeasible.convex.sum_mem
      (fun _ _ ↦ inv_nonneg.mpr hN.le) hsum (fun i _ ↦ hx i)
  have hpos (i : n ⊕ Unit) {w : n ⊕ Unit → ℝ}
      (hw : w ∈ D.phaseICapped.toLinearProgram.primalFeasible) (hi : 0 < w i) : 0 < v i := by
    rw [he]
    exact mul_pos (inv_pos.mpr hN) (Finset.sum_pos' (fun j _ ↦ (hx j).2 i)
      ⟨i, Finset.mem_univ _, hi.trans_le (hmax i w hw)⟩)
  obtain ⟨w, hw, hs⟩ := D.phaseICapped_has_positiveSlack hA hfeas
  refine ⟨hv, hpos _ hw hs, fun i ↦ ⟨?_, ?_⟩⟩
  · intro hi u hu
    by_contra hn
    obtain ⟨z, hz, hzi⟩ := D.phaseICapped_exists_pos_of_feasible_pos hA hu
      (lt_of_le_of_ne (hu.2 i) (Ne.symm hn))
    exact (hpos (Sum.inl i) hz hzi).ne' hi
  · intro hh
    exact hh _ ((D.mem_phaseICapped_iff v).1 hv).1

private def rationalPhaseICappedStartFromProbes
    (probe : n ⊕ Unit → Option (((n ⊕ Unit) → ℚ) ⊕ ((m ⊕ Unit) → ℚ)))
    (indices : List (n ⊕ Unit) := []) :
    Option (n ⊕ Unit → ℚ) :=
  match probe (Sum.inr ()) with
  | some (.inl _) =>
    let cached := materializeListed indices probe
    some (phaseIRationalAverage fun i ↦
      match cached i with
      | some (.inl v) => v
      | _ => 0)
  | _ => none

/-- Execute the capped Phase I probes and form the rational feasible start
when the first capped problem is feasible. -/
noncomputable def encodedRationalPhaseICappedStart (D : EncodedLinearProgram m n)
    (solve : Matrix CapRow CapRow ℚ → (CapRow → ℚ) → Option (CapRow → ℚ))
    (chart : ∀ i, IntegerAffineChart
      (homogeneousIntegerAffineMatrix (D.phaseICoordinateQuery i).toIntegerLinearProgram)
      homogeneousIntegerAffineRhs) : Option (n ⊕ Unit → ℚ) :=
  rationalPhaseICappedStartFromProbes fun i ↦
    encodedRationalPhaseIQuery (D.phaseICoordinateQuery i) solve (chart i)

/-- The actual rational capped Phase I routine supplies a maximum-support
feasible start with positive cap slack. -/
theorem encodedRationalPhaseICappedStart_feasible (D : EncodedLinearProgram m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hfeas : D.toLinearProgram.primalFeasible.Nonempty)
    (solve : Matrix CapRow CapRow ℚ → (CapRow → ℚ) → Option (CapRow → ℚ))
    (hsolve : ∀ A b, (∃ x, A *ᵥ x = b) → ∃ x, solve A b = some x ∧ A *ᵥ x = b)
    (chart : ∀ i, IntegerAffineChart
      (homogeneousIntegerAffineMatrix (D.phaseICoordinateQuery i).toIntegerLinearProgram)
      homogeneousIntegerAffineRhs)
    (hchart : ∀ i,
      let L := homogeneousIntegerAffineChartWidth (D.phaseICoordinateQuery i).toIntegerLinearProgram
      ((chart i).denominator : ℝ) ≤ 2 ^ L ∧ (∀ j, |((chart i).origin j : ℝ)| ≤ 2 ^ L) ∧
        ∀ j k, |((chart i).directions j k : ℝ)| ≤ 2 ^ L) :
    ∃ x : n ⊕ Unit → ℚ,
      let v := fun j ↦ (x j : ℝ)
      encodedRationalPhaseICappedStart D solve chart = some x ∧
      v ∈ D.phaseICapped.toLinearProgram.primalFeasible ∧ 0 < v (Sum.inr ()) ∧
      ∀ i : n, v (Sum.inl i) = 0 ↔ ∀ u ∈ D.toLinearProgram.primalFeasible, u i = 0 := by
  choose x hx hf hm using fun i =>
    encodedRationalPhaseICoordinateQuery_feasible D i hA hfeas solve hsolve (chart i) (hchart i)
  refine ⟨phaseIRationalAverage x, ?_, phaseIRationalAverage_spec D hA hfeas x hf hm⟩
  unfold encodedRationalPhaseICappedStart rationalPhaseICappedStartFromProbes
  dsimp only
  simp only [materializeListed_eq, hx]

private def rationalPhaseIWithFallback (start : Option (n ⊕ Unit → ℚ))
    (query : Unit → Option ((n → ℚ) ⊕ (m → ℚ))) : Option (((n ⊕ Unit) → ℚ) ⊕ (m → ℚ)) :=
  match start with
  | some x => some (.inl x)
  | none => (query ()).bind fun ans ↦
    match ans with
    | .inr y => some (.inr y)
    | .inl _ => none

/-- Complete rational Phase I by using the original query for an
infeasibility certificate when the capped coordinate probes cannot start. -/
noncomputable def encodedRationalPhaseI (D : EncodedLinearProgram m n)
    (solveCap : Matrix CapRow CapRow ℚ → (CapRow → ℚ) → Option (CapRow → ℚ))
    (chartCap : ∀ i, IntegerAffineChart
      (homogeneousIntegerAffineMatrix (D.phaseICoordinateQuery i).toIntegerLinearProgram)
      homogeneousIntegerAffineRhs)
    (solve : Matrix Row Row ℚ → (Row → ℚ) → Option (Row → ℚ))
    (chart : IntegerAffineChart (homogeneousIntegerAffineMatrix D.toIntegerLinearProgram)
      homogeneousIntegerAffineRhs) : Option (((n ⊕ Unit) → ℚ) ⊕ (m → ℚ)) :=
  rationalPhaseIWithFallback (encodedRationalPhaseICappedStart D solveCap chartCap)
    (fun _ ↦ encodedRationalPhaseIQuery D solve chart)

/-- A successful capped start is the returned feasible Phase I output. -/
theorem encodedRationalPhaseI_of_cappedStart (D : EncodedLinearProgram m n)
    (solveCap : Matrix CapRow CapRow ℚ → (CapRow → ℚ) → Option (CapRow → ℚ))
    (chartCap : ∀ i, IntegerAffineChart
      (homogeneousIntegerAffineMatrix (D.phaseICoordinateQuery i).toIntegerLinearProgram)
      homogeneousIntegerAffineRhs)
    (solve : Matrix Row Row ℚ → (Row → ℚ) → Option (Row → ℚ))
    (chart : IntegerAffineChart (homogeneousIntegerAffineMatrix D.toIntegerLinearProgram)
      homogeneousIntegerAffineRhs)
    {x : (n ⊕ Unit) → ℚ} (h : encodedRationalPhaseICappedStart D solveCap chartCap = some x) :
    encodedRationalPhaseI D solveCap chartCap solve chart = some (Sum.inl x) := by
  simp [encodedRationalPhaseI, rationalPhaseIWithFallback, h]

/-- On infeasible input the complete rational Phase I procedure reaches its
original query and returns the normalized original Farkas multiplier. -/
theorem encodedRationalPhaseI_infeasible [Nonempty n] (D : EncodedLinearProgram m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hinf : ¬ D.toLinearProgram.primalFeasible.Nonempty)
    (solveCap : Matrix CapRow CapRow ℚ → (CapRow → ℚ) → Option (CapRow → ℚ))
    (hsolveCap : ∀ A b, (∃ x, A *ᵥ x = b) → ∃ x, solveCap A b = some x ∧ A *ᵥ x = b)
    (chartCap : ∀ i, IntegerAffineChart
      (homogeneousIntegerAffineMatrix (D.phaseICoordinateQuery i).toIntegerLinearProgram)
      homogeneousIntegerAffineRhs)
    (hchartCap : ∀ i,
      let L := homogeneousIntegerAffineChartWidth (D.phaseICoordinateQuery i).toIntegerLinearProgram
      ((chartCap i).denominator : ℝ) ≤ 2 ^ L ∧ (∀ j, |((chartCap i).origin j : ℝ)| ≤ 2 ^ L) ∧
        ∀ j k, |((chartCap i).directions j k : ℝ)| ≤ 2 ^ L)
    (solve : Matrix Row Row ℚ → (Row → ℚ) → Option (Row → ℚ))
    (hsolve : ∀ A b, (∃ x, A *ᵥ x = b) → ∃ x, solve A b = some x ∧ A *ᵥ x = b)
    (chart : IntegerAffineChart (homogeneousIntegerAffineMatrix D.toIntegerLinearProgram)
      homogeneousIntegerAffineRhs)
    (hchart : let L := homogeneousIntegerAffineChartWidth D.toIntegerLinearProgram
      (chart.denominator : ℝ) ≤ 2 ^ L ∧ (∀ j, |(chart.origin j : ℝ)| ≤ 2 ^ L) ∧
        ∀ j k, |(chart.directions j k : ℝ)| ≤ 2 ^ L)
    (hray : ∀ d, D.toIntegerLinearProgram.toLinearProgram.A *ᵥ d = 0 → 0 ≤ d →
      0 ≤ D.toIntegerLinearProgram.toLinearProgram.c ⬝ᵥ d) :
    ∃ y : m → ℚ,
      encodedRationalPhaseI D solveCap chartCap solve chart = some (Sum.inr y) ∧
      D.toLinearProgram.Aᵀ *ᵥ (fun i ↦ (y i : ℝ)) ≤ 0 ∧
      D.toLinearProgram.b ⬝ᵥ (fun i ↦ (y i : ℝ)) = 1 := by
  let i : n ⊕ Unit := Sum.inr ()
  let Q := D.phaseICoordinateQuery i
  have hQA : Function.Surjective Q.toLinearProgram.A.mulVecLin := D.phaseICapped_surjective hA
  have hrayCap (d : n ⊕ Unit → ℝ) (hd : Q.toIntegerLinearProgram.toLinearProgram.A *ᵥ d = 0)
      (h₀ : 0 ≤ d) : 0 ≤ Q.toIntegerLinearProgram.toLinearProgram.c ⬝ᵥ d := by
    rw [phaseICoordinateQuery_toInteger_noRay D i hd h₀, dotProduct_zero]
  obtain ⟨cap, hcap, hstatus⟩ := encodedRationalPhaseIQuery_correct Q solveCap hsolveCap
    (Q.toIntegerLinearProgram_rowIndependent hQA) (chartCap i) (hchartCap i) hrayCap
  have hno : encodedRationalPhaseICappedStart D solveCap chartCap = none := by
    unfold encodedRationalPhaseICappedStart rationalPhaseICappedStartFromProbes
    change (match encodedRationalPhaseIQuery Q solveCap (chartCap i) with
      | some (.inl _) => _ | _ => _) = none
    rw [hcap]
    cases cap with
    | inl x =>
      have hx : (fun j ↦ (x j : ℝ)) ∈ Q.toLinearProgram.primalOptimal := hstatus
      exact (hinf ⟨_, ((D.mem_phaseICapped_iff _).1 hx.1).1⟩).elim
    | inr y => rfl
  obtain ⟨ans, hret, hcert⟩ := encodedRationalPhaseIQuery_correct D solve hsolve
    (D.toIntegerLinearProgram_rowIndependent hA) chart hchart hray
  cases ans with
  | inl x => exact (hinf ⟨_, hcert.1⟩).elim
  | inr y =>
    refine ⟨y, ?_, hcert⟩
    simp [encodedRationalPhaseI, rationalPhaseIWithFallback, hno, hret]

/-- Apply the rational coordinate probes with a computed chart for each query. -/
def encodedRationalPhaseICappedStartWithListedCharts (D : EncodedLinearProgram m n)
    (rows : List CapRow) (hrows : ∀ i : CapRow, i ∈ rows) : Option (n ⊕ Unit → ℚ) :=
  let indices := rows.filterMap fun j ↦ match j with
    | .inr (.inl i) => some i
    | _ => none
  rationalPhaseICappedStartFromProbes
    (fun i ↦ encodedRationalPhaseIQueryWithListedChart (D.phaseICoordinateQuery i) rows hrows)
    indices

/-- Computing the query charts inside the rational Phase I procedure still
returns the maximum-support capped feasible point with positive cap slack. -/
theorem encodedRationalPhaseICappedStartWithListedCharts_feasible (D : EncodedLinearProgram m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (hfeas : D.toLinearProgram.primalFeasible.Nonempty)
    (rows : List CapRow) (hrows : ∀ i : CapRow, i ∈ rows) :
    ∃ x : n ⊕ Unit → ℚ,
      let v := fun j ↦ (x j : ℝ)
      encodedRationalPhaseICappedStartWithListedCharts D rows hrows = some x ∧
      v ∈ D.phaseICapped.toLinearProgram.primalFeasible ∧ 0 < v (Sum.inr ()) ∧
      ∀ i : n, v (Sum.inl i) = 0 ↔ ∀ u ∈ D.toLinearProgram.primalFeasible, u i = 0 := by
  have hprobe (i : n ⊕ Unit) : ∃ x : n ⊕ Unit → ℚ,
      encodedRationalPhaseIQueryWithListedChart (D.phaseICoordinateQuery i) rows hrows =
        some (Sum.inl x) ∧
      (fun j ↦ (x j : ℝ)) ∈ D.phaseICapped.toLinearProgram.primalFeasible ∧
      ∀ w ∈ D.phaseICapped.toLinearProgram.primalFeasible, w i ≤ (x i : ℝ) := by
    let Q := D.phaseICoordinateQuery i
    have hQA : Function.Surjective Q.toLinearProgram.A.mulVecLin := D.phaseICapped_surjective hA
    have hray (d : n ⊕ Unit → ℝ) (hd : Q.toIntegerLinearProgram.toLinearProgram.A *ᵥ d = 0)
        (h₀ : 0 ≤ d) : 0 ≤ Q.toIntegerLinearProgram.toLinearProgram.c ⬝ᵥ d := by
      rw [phaseICoordinateQuery_toInteger_noRay D i hd h₀, dotProduct_zero]
    obtain ⟨ans, hret, hcert⟩ :=
      encodedRationalPhaseIQueryWithListedChart_correct Q hQA rows hrows hray
    obtain ⟨x, rfl, hf, hm⟩ := rationalPhaseICoordinateAnswer_optimal D i hA hfeas hcert
    exact ⟨x, hret, hf, hm⟩
  choose x hx hf hm using hprobe
  refine ⟨phaseIRationalAverage x, ?_, phaseIRationalAverage_spec D hA hfeas x hf hm⟩
  unfold encodedRationalPhaseICappedStartWithListedCharts rationalPhaseICappedStartFromProbes
  dsimp only
  simp only [materializeListed_eq, hx]

/-- Run both branches of rational Phase I with automatically computed affine charts. -/
def encodedRationalPhaseIWithListedCharts (D : EncodedLinearProgram m n)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) :
    Option (((n ⊕ Unit) → ℚ) ⊕ (m → ℚ)) :=
  rationalPhaseIWithFallback (encodedRationalPhaseICappedStartWithListedCharts D rowsCap hrowsCap)
    (fun _ ↦ encodedRationalPhaseIQueryWithListedChart D rows hrows)

/-- The computed-chart Phase I routine returns a maximum-support capped start
or proves infeasibility with a normalized rational separator of the original system. -/
theorem encodedRationalPhaseIWithListedCharts_correct [Nonempty n] (D : EncodedLinearProgram m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows)
    (hray : ∀ d, D.toIntegerLinearProgram.toLinearProgram.A *ᵥ d = 0 → 0 ≤ d →
      0 ≤ D.toIntegerLinearProgram.toLinearProgram.c ⬝ᵥ d) :
    ∃ ans, encodedRationalPhaseIWithListedCharts D rowsCap hrowsCap rows hrows = some ans ∧
      match ans with
      | .inl x =>
        let v := fun j ↦ (x j : ℝ)
        v ∈ D.phaseICapped.toLinearProgram.primalFeasible ∧ 0 < v (Sum.inr ()) ∧
          ∀ i : n, v (Sum.inl i) = 0 ↔ ∀ u ∈ D.toLinearProgram.primalFeasible, u i = 0
      | .inr y =>
        (¬ D.toLinearProgram.primalFeasible.Nonempty) ∧
        D.toLinearProgram.Aᵀ *ᵥ (fun i ↦ (y i : ℝ)) ≤ 0 ∧
        D.toLinearProgram.b ⬝ᵥ (fun i ↦ (y i : ℝ)) = 1 := by
  classical
  by_cases hfeas : D.toLinearProgram.primalFeasible.Nonempty
  · obtain ⟨x, hret, hx⟩ :=
      encodedRationalPhaseICappedStartWithListedCharts_feasible D hA hfeas rowsCap hrowsCap
    refine ⟨.inl x, ?_, hx⟩
    simp [encodedRationalPhaseIWithListedCharts, rationalPhaseIWithFallback, hret]
  · let i : n ⊕ Unit := Sum.inr ()
    let Q := D.phaseICoordinateQuery i
    have hQA : Function.Surjective Q.toLinearProgram.A.mulVecLin := D.phaseICapped_surjective hA
    have hcRay (d : n ⊕ Unit → ℝ) (hd : Q.toIntegerLinearProgram.toLinearProgram.A *ᵥ d = 0)
        (h₀ : 0 ≤ d) : 0 ≤ Q.toIntegerLinearProgram.toLinearProgram.c ⬝ᵥ d := by
      rw [phaseICoordinateQuery_toInteger_noRay D i hd h₀, dotProduct_zero]
    obtain ⟨cap, hcap, hc⟩ :=
      encodedRationalPhaseIQueryWithListedChart_correct Q hQA rowsCap hrowsCap hcRay
    have hnone : encodedRationalPhaseICappedStartWithListedCharts D rowsCap hrowsCap = none := by
      unfold encodedRationalPhaseICappedStartWithListedCharts rationalPhaseICappedStartFromProbes
      change (match encodedRationalPhaseIQueryWithListedChart Q rowsCap hrowsCap with
        | some (.inl _) => _ | _ => _) = none
      rw [hcap]
      cases cap with
      | inl x =>
        have hx : (fun j ↦ (x j : ℝ)) ∈ Q.toLinearProgram.primalOptimal := hc
        exact (hfeas ⟨_, ((D.mem_phaseICapped_iff _).1 hx.1).1⟩).elim
      | inr y => rfl
    obtain ⟨ans, hans, hcert⟩ :=
      encodedRationalPhaseIQueryWithListedChart_correct D hA rows hrows hray
    cases ans with
    | inl x => exact (hfeas ⟨_, hcert.1⟩).elim
    | inr y =>
      refine ⟨.inr y, ?_, hfeas, hcert⟩
      simp [encodedRationalPhaseIWithListedCharts, rationalPhaseIWithFallback, hnone, hans]

/-- Width after dividing through by the homogeneous scale or by the
certificate pairing with the integer right-hand side. -/
def homogeneousRationalPhaseIOutputWidth (M B Q : ℕ) : ℕ :=
  2 * Q + (B + Q + 1) * M

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- Both normalization branches have polynomial width in the homogeneous
coordinates and the integer right-hand side. -/
theorem homogeneousRationalPhaseIOutput_width (I : IntegerLinearProgram m n)
    (z : Col → ℚ) (B Q : ℕ) (hz : ∀ j, RatBinaryWidth Q (z j))
    (hb : ∀ i, RatBinaryWidth B (I.b i : ℚ)) :
    let W := homogeneousRationalPhaseIOutputWidth (Fintype.card m) B Q
    match homogeneousRationalPhaseIOutput I z with
    | .inl x => ∀ j, RatBinaryWidth W (x j)
    | .inr y => ∀ i, RatBinaryWidth W (y i) := by
  intro W
  let τ := z (.inl (.inr (.inr ())))
  unfold homogeneousRationalPhaseIOutput
  dsimp only
  by_cases hτ : 0 < τ
  · rw [ite_eq_left hτ]
    intro j
    exact ((hz (.inl (.inr (.inl j)))).div_with_intermediate (hz _) hτ.ne').2.2.mono (by
      dsimp [W, homogeneousRationalPhaseIOutputWidth]
      omega)
  · rw [ite_eq_right hτ]
    let y : m → ℚ := fun i ↦ z (.inl (.inl (.inl i)))
    let a := (fun i ↦ (I.b i : ℚ)) ⬝ᵥ y
    have hay (i : m) := ((hb i).mul_with_intermediate (hz (.inl (.inl (.inl i))))).2.2
    have ha : RatBinaryWidth ((B + Q + 1) * Fintype.card m) a := by
      simpa only [a, dotProduct, y, Finset.card_univ] using
        ratBinaryWidth_sum Finset.univ (fun i ↦ (I.b i : ℚ) * y i) (B + Q) (fun i _ ↦ hay i)
    intro i
    change RatBinaryWidth W (y i / a)
    by_cases h : a = 0
    · rw [h, div_zero]
      norm_num [RatBinaryWidth, one_le_pow₀]
    · exact ((hz (.inl (.inl (.inl i)))).div_with_intermediate ha h).2.2.mono (by
        dsimp [W, homogeneousRationalPhaseIOutputWidth]
        omega)

/-- Uniform rational width of either result from an executable Phase I query. -/
def encodedRationalPhaseIQueryOutputWidth (D : EncodedLinearProgram m n) : ℕ :=
  D.bitSize + homogeneousRationalPhaseIOutputWidth (Fintype.card m) D.bitSize
    (homogeneousEncodedSolveOutputWidth D.toIntegerLinearProgram)

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- An entrywise rational width bound for either branch of a Phase I answer. -/
def RationalPhaseIAnswerWithin (W : ℕ) : (n → ℚ) ⊕ (m → ℚ) → Prop
  | .inl x => ∀ j, RatBinaryWidth W (x j)
  | .inr y => ∀ i, RatBinaryWidth W (y i)

/-- The actual answer, including the scaling back to the original equations,
has the polynomial query output width. -/
theorem encodedRationalPhaseIQueryWithListedChart_outputWidth (D : EncodedLinearProgram m n)
    (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) {ans : (n → ℚ) ⊕ (m → ℚ)}
    (hans : encodedRationalPhaseIQueryWithListedChart D rows hrows = some ans) :
    RationalPhaseIAnswerWithin (encodedRationalPhaseIQueryOutputWidth D) ans := by
  let I := D.toIntegerLinearProgram
  let Q := homogeneousEncodedSolveOutputWidth I
  let S := homogeneousRationalPhaseIOutputWidth (Fintype.card m) D.bitSize Q
  unfold encodedRationalPhaseIQueryWithListedChart at hans
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hans
  have hq : ∀ j, RatBinaryWidth Q (z j) :=
    homogeneousEncodedSolveWithListedChart_outputWidth I
      (D.toIntegerLinearProgram_rowIndependent hA) rows hrows hz
  have hb (i : m) := ratBinaryWidth_intCast _ (D.toIntegerLinearProgram_b_abs_le i)
  have hd : RatBinaryWidth D.bitSize (D.commonDenominator : ℚ) := by
    have hD : |(((D.commonDenominator : ℤ) : ℝ))| ≤ 2 ^ D.bitSize := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact D.commonDenominator_le_pow
    have h := ratBinaryWidth_intCast (D.commonDenominator : ℤ) hD
    simpa only [Int.cast_natCast] using h
  have h := homogeneousRationalPhaseIOutput_width I z D.bitSize Q hq hb
  unfold rationalPhaseIRecover
  cases hout : homogeneousRationalPhaseIOutput D.toIntegerLinearProgram z with
  | inl x =>
    rw [show homogeneousRationalPhaseIOutput I z = .inl x from hout] at h
    intro j
    exact (h j).mono (by change S ≤ D.bitSize + S; omega)
  | inr y =>
    rw [show homogeneousRationalPhaseIOutput I z = .inr y from hout] at h
    exact fun i ↦ (hd.mul_with_intermediate (h i)).2.2

/-- Uniform query output width in the original rational input length. -/
def encodedRationalPhaseIQueryOutputWidthForBits (m n : Type*) [Fintype m] [Fintype n]
    (B : ℕ) : ℕ :=
  let M := Fintype.card m
  let N := Fintype.card n
  let Z := (M * N + M + N) * (B + 1)
  B + homogeneousRationalPhaseIOutputWidth M B (homogeneousEncodedSolveOutputWidthForBits m n Z)

/-- A query input-size upper bound can be used in the polynomial output estimate. -/
theorem encodedRationalPhaseIQueryOutputWidth_le_of_bitSize (D : EncodedLinearProgram m n)
    {B : ℕ} (hB : D.bitSize ≤ B) :
    encodedRationalPhaseIQueryOutputWidth D ≤
      encodedRationalPhaseIQueryOutputWidthForBits m n B := by
  let M := Fintype.card m
  let N := Fintype.card n
  let Z := (M * N + M + N) * (B + 1)
  have hI : D.toIntegerLinearProgram.bitSize ≤ Z :=
    D.toIntegerLinearProgram_bitSize_le.trans (by dsimp [Z, M, N]; gcongr)
  have hQ := homogeneousEncodedSolveOutputWidth_le_of_bitSize D.toIntegerLinearProgram hI
  dsimp only [encodedRationalPhaseIQueryOutputWidth, encodedRationalPhaseIQueryOutputWidthForBits,
    homogeneousRationalPhaseIOutputWidth]
  gcongr

omit [DecidableEq n] in
/-- A sum of bounded-width rational probes and their common averaging weight
uses a width linear in the number of probes. -/
theorem phaseIRationalAverage_width (x : (n ⊕ Unit) → (n ⊕ Unit) → ℚ) (B : ℕ)
    (hx : ∀ i j, RatBinaryWidth B (x i j)) (j : n ⊕ Unit) :
    let N := Fintype.card (n ⊕ Unit)
    RatBinaryWidth (N + (B + 1) * N) (phaseIRationalAverage x j) := by
  intro N
  have hN : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast N.lt_two_pow_self.le
  have hNZ : (N : ℚ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := n ⊕ Unit)).ne'
  have hn : RatBinaryWidth N (N : ℚ) := by
    have h : |(((N : ℤ) : ℝ))| ≤ 2 ^ N := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact hN
    simpa only [Int.cast_natCast] using ratBinaryWidth_intCast (N : ℤ) h
  have h1 : RatBinaryWidth 0 (1 : ℚ) := by norm_num [RatBinaryWidth]
  have hinv : RatBinaryWidth N ((N : ℚ)⁻¹) := by
    simpa only [zero_add, one_div] using (h1.div_with_intermediate hn hNZ).2.2
  have hsum : RatBinaryWidth ((B + 1) * N) (∑ i, x i j) := by
    simpa only [N, Finset.card_univ] using
      ratBinaryWidth_sum Finset.univ (fun i ↦ x i j) B (fun i _ ↦ hx i j)
  exact (hinv.mul_with_intermediate hsum).2.2

/-- The polynomial width bound after averaging the capped coordinate probes. -/
def encodedRationalPhaseICappedStartWidth (D : EncodedLinearProgram m n) : ℕ :=
  let N := Fintype.card (n ⊕ Unit)
  let Z := D.bitSize + 3 * Fintype.card m + 7 * Fintype.card n + 2 * D.sumCapExponent + 15
  let B := encodedRationalPhaseIQueryOutputWidthForBits (m ⊕ Unit) (n ⊕ Unit) Z
  N + (B + 1) * N

/-- The native capped start has polynomial-width rationals on all coordinates,
including the appended cap slack. -/
theorem encodedRationalPhaseICappedStartWithListedCharts_outputWidth
    (D : EncodedLinearProgram m n) (hA : Function.Surjective D.toLinearProgram.A.mulVecLin)
    (rows : List CapRow) (hrows : ∀ i : CapRow, i ∈ rows) {x : (n ⊕ Unit) → ℚ}
    (hx : encodedRationalPhaseICappedStartWithListedCharts D rows hrows = some x) :
    ∀ j, RatBinaryWidth (encodedRationalPhaseICappedStartWidth D) (x j) := by
  let Z := D.bitSize + 3 * Fintype.card m + 7 * Fintype.card n + 2 * D.sumCapExponent + 15
  let B := encodedRationalPhaseIQueryOutputWidthForBits (m ⊕ Unit) (n ⊕ Unit) Z
  let probe (i : n ⊕ Unit) := encodedRationalPhaseIQueryWithListedChart
    (D.phaseICoordinateQuery i) rows hrows
  let v (i : n ⊕ Unit) : (n ⊕ Unit) → ℚ := match probe i with
    | some (.inl u) => u
    | _ => 0
  have hv (i j : n ⊕ Unit) : RatBinaryWidth B (v i j) := by
    unfold v
    cases hprobe : probe i with
    | none => norm_num [RatBinaryWidth, one_le_pow₀]
    | some a =>
      cases a with
      | inl u =>
        let Q := D.phaseICoordinateQuery i
        have hQ : Q.bitSize ≤ Z := (D.phaseICoordinateQuery_bitSize i).le.trans
          D.phaseICapped_bitSize_le
        have hW := encodedRationalPhaseIQueryWithListedChart_outputWidth Q
          (D.phaseICapped_surjective hA) rows hrows hprobe
        exact (hW j).mono (encodedRationalPhaseIQueryOutputWidth_le_of_bitSize Q hQ)
      | inr y => norm_num [RatBinaryWidth, one_le_pow₀]
  have he : x = phaseIRationalAverage v := by
    unfold encodedRationalPhaseICappedStartWithListedCharts rationalPhaseICappedStartFromProbes
      at hx
    simp only [materializeListed_eq] at hx
    change (match probe (.inr ()) with
      | some (.inl _) => some (phaseIRationalAverage v)
      | _ => none) = some x at hx
    cases h : probe (.inr ()) with
    | none => simp [h] at hx
    | some a => cases a <;> simp_all
  rw [he]
  exact phaseIRationalAverage_width v B hv

/-- A feasible answer of the complete query sequence is the returned capped start. -/
theorem encodedRationalPhaseIWithListedCharts_start_eq_of_inl (D : EncodedLinearProgram m n)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) {x : (n ⊕ Unit) → ℚ}
    (hx : encodedRationalPhaseIWithListedCharts D rowsCap hrowsCap rows hrows = some (.inl x)) :
    encodedRationalPhaseICappedStartWithListedCharts D rowsCap hrowsCap = some x := by
  unfold encodedRationalPhaseIWithListedCharts rationalPhaseIWithFallback at hx
  cases h : encodedRationalPhaseICappedStartWithListedCharts D rowsCap hrowsCap with
  | some u =>
    simp only [h, Option.some.injEq, Sum.inl.injEq] at hx
    rw [hx]
  | none =>
    rw [h] at hx
    cases hQ : encodedRationalPhaseIQueryWithListedChart D rows hrows with
    | none => simp [hQ] at hx
    | some ans => cases ans <;> simp [hQ] at hx

/-- Allow denominator clearing at each use of an integer coefficient, and
bound the work of scaling the final primal or Farkas answer. -/
def rationalPhaseIQueryScalingBudget (M N : ℕ) : ℕ :=
  16 * (M * N + M + N + 1) ^ 2

/-- Execute the listed query and charge arithmetic for the homogeneous
solve, coefficient clearing, and normalization of the recovered answer. -/
def encodedRationalPhaseIQueryWithWork (D : EncodedLinearProgram m n)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) :
    Option ((n → ℚ) ⊕ (m → ℚ)) × ℕ :=
  let run := homogeneousEncodedSolveWithListedChartWithWork D.toIntegerLinearProgram rows hrows
  (run.1.map (rationalPhaseIRecover D),
    (run.2 + 1) * rationalPhaseIQueryScalingBudget (Fintype.card m) (Fintype.card n))

/-- The arithmetic charge preserves the exact primal or Farkas answer. -/
theorem encodedRationalPhaseIQueryWithWork_result (D : EncodedLinearProgram m n)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) :
    (encodedRationalPhaseIQueryWithWork D rows hrows).1 =
      encodedRationalPhaseIQueryWithListedChart D rows hrows := by
  unfold encodedRationalPhaseIQueryWithWork encodedRationalPhaseIQueryWithListedChart
  dsimp only
  rw [homogeneousEncodedSolveWithListedChartWithWork_result]

/-- The query charge is polynomial in the dimensions, row order length,
and a bound on the rational input's encoding length. -/
def rationalPhaseIQueryWorkBudget (M N L B : ℕ) : ℕ :=
  let D := 3 * L + M + 3 * N + 6
  let Z := (M * N + M + N) * (B + 1)
  (homogeneousNativeSolveWorkBudget D (N + 1) Z + 1) * rationalPhaseIQueryScalingBudget M N

/-- Bound the arithmetic charge of a query at any upper bound for the
row order length and rational input size. -/
theorem encodedRationalPhaseIQueryWithWork_operations_le (D : EncodedLinearProgram m n)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) {L B : ℕ}
    (hr : rows.length ≤ L) (hB : D.bitSize ≤ B) :
    (encodedRationalPhaseIQueryWithWork D rows hrows).2 ≤
      rationalPhaseIQueryWorkBudget (Fintype.card m) (Fintype.card n) L B := by
  let M := Fintype.card m
  let N := Fintype.card n
  let H := 3 * L + M + 3 * N + 6
  let Z := (M * N + M + N) * (B + 1)
  have hD : 1 ≤ H := by dsimp [H]; omega
  have hrowsD : 3 * rows.length + 1 ≤ H := by dsimp [H]; omega
  have hRow : Fintype.card Row ≤ H := by
    simp only [Fintype.card_sum, Fintype.card_unit, H, M, N]
    omega
  have hCol : Fintype.card Col ≤ H := by
    simp only [HomogeneousSupportColumn, Fintype.card_sum, Fintype.card_unit, H, M, N]
    omega
  have hFace : Fintype.card (HomogeneousSupportRow m n) ≤ H := by
    simp only [HomogeneousSupportRow, Fintype.card_sum, Fintype.card_unit, H, M, N]
    omega
  have hI : D.toIntegerLinearProgram.bitSize ≤ Z :=
    D.toIntegerLinearProgram_bitSize_le.trans (by dsimp [Z, M, N]; gcongr)
  have h := homogeneousEncodedSolveWithListedChartWithWork_operations_le
    D.toIntegerLinearProgram rows hrows hD hrowsD hRow hCol hFace hI
  simpa only [encodedRationalPhaseIQueryWithWork, rationalPhaseIQueryWorkBudget,
    Fintype.card_sum, Fintype.card_unit, H, M, N, Z] using
    Nat.mul_le_mul_right (rationalPhaseIQueryScalingBudget M N) (Nat.add_le_add_right h 1)

private def sumProbeWork {α β : Type*} (indices : List α) (probe : α → β × ℕ) : ℕ :=
  (indices.map fun i ↦ (probe i).2).sum

private theorem sumProbeWork_le {α β : Type*} (indices : List α) (probe : α → β × ℕ)
    {W : ℕ} (hW : ∀ i, (probe i).2 ≤ W) : sumProbeWork indices probe ≤ indices.length * W := by
  induction indices with
  | nil => simp [sumProbeWork]
  | cons i tail ih =>
    simpa only [sumProbeWork, List.map_cons, List.sum_cons, List.length_cons,
      Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (hW i) ih

/-- Run the capped feasibility guard before building the array of
coordinate probes, and charge the queries and final coordinate averages. -/
def encodedRationalPhaseICappedStartWithWork (D : EncodedLinearProgram m n)
    (rows : List CapRow) (hrows : ∀ i : CapRow, i ∈ rows) :
    Option (n ⊕ Unit → ℚ) × ℕ :=
  let indices := rows.filterMap fun j ↦ match j with
    | .inr (.inl i) => some i
    | _ => none
  let probe := fun i ↦ encodedRationalPhaseIQueryWithWork (D.phaseICoordinateQuery i) rows hrows
  let guard := probe (.inr ())
  match guard.1 with
  | some (.inl _) =>
    let items := indices.map fun i ↦ (i, probe i)
    let cached := fun i ↦ match items.find? (fun item ↦ decide (item.1 = i)) with
      | some item => item.2.1
      | none => (probe i).1
    let x := phaseIRationalAverage fun i ↦ match cached i with
      | some (.inl v) => v
      | _ => 0
    (some x, guard.2 + (items.map fun item ↦ item.2.2).sum + 32 * (rows.length + 1) ^ 2)
  | _ => (none, guard.2 + 1)

/-- The counted probe array gives the same capped start as the listed queries. -/
theorem encodedRationalPhaseICappedStartWithWork_result
    (D : EncodedLinearProgram m n)
    (rows : List CapRow) (hrows : ∀ i : CapRow, i ∈ rows) :
    (encodedRationalPhaseICappedStartWithWork D rows hrows).1 =
      encodedRationalPhaseICappedStartWithListedCharts D rows hrows := by
  unfold encodedRationalPhaseICappedStartWithWork encodedRationalPhaseICappedStartWithListedCharts
    rationalPhaseICappedStartFromProbes
  dsimp only
  simp only [← encodedRationalPhaseIQueryWithWork_result _ rows hrows]
  generalize hg : (encodedRationalPhaseIQueryWithWork (D.phaseICoordinateQuery (.inr ()))
    rows hrows).1 = guard
  rcases guard with (_ | u | y)
  · rfl
  · dsimp only
    apply congrArg some
    apply congrArg phaseIRationalAverage
    funext i
    simp only [materializeListed, List.find?_map, Function.comp_def]
    generalize List.find? (fun j ↦ decide (j = i)) (rows.filterMap fun j ↦ match j with
      | .inr (.inl a) => some a
      | _ => none) = found
    cases found <;> rfl
  · rfl

/-- Execute the original query only when the capped start fails. Its charge
then includes the unsuccessful cap-slack query and the original-system query. -/
def encodedRationalPhaseIWithWork (D : EncodedLinearProgram m n)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) :
    Option (((n ⊕ Unit) → ℚ) ⊕ (m → ℚ)) × ℕ :=
  let start := encodedRationalPhaseICappedStartWithWork D rowsCap hrowsCap
  match start.1 with
  | some x => (some (.inl x), start.2)
  | none =>
    let fallback := encodedRationalPhaseIQueryWithWork D rows hrows
    (rationalPhaseIWithFallback none (fun _ ↦ fallback.1), start.2 + fallback.2)

/-- Accumulating arithmetic work preserves both exact exits of Phase I. -/
theorem encodedRationalPhaseIWithWork_result (D : EncodedLinearProgram m n)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) :
    (encodedRationalPhaseIWithWork D rowsCap hrowsCap rows hrows).1 =
      encodedRationalPhaseIWithListedCharts D rowsCap hrowsCap rows hrows := by
  unfold encodedRationalPhaseIWithWork encodedRationalPhaseIWithListedCharts
  dsimp only
  rw [← encodedRationalPhaseICappedStartWithWork_result]
  split <;> simp [rationalPhaseIWithFallback, encodedRationalPhaseIQueryWithWork_result, *]

/-- Phase I charges at most one capped query per listed positive index,
the cap-slack query, one original query, and quadratic averaging work. -/
def rationalPhaseIWorkBudget (M N LCap L B S : ℕ) : ℕ :=
  let Z := B + 3 * M + 7 * N + 2 * S + 15
  (LCap + 1) * rationalPhaseIQueryWorkBudget (M + 1) (N + 1) LCap Z +
    32 * (LCap + 1) ^ 2 + rationalPhaseIQueryWorkBudget M N L B

/-- The arithmetic charge of the executable Phase I has a polynomial
bound in the input width, dimensions, row order lengths, and cap exponent. -/
theorem encodedRationalPhaseIWithWork_operations_le (D : EncodedLinearProgram m n)
    (rowsCap : List CapRow) (hrowsCap : ∀ i : CapRow, i ∈ rowsCap)
    (rows : List Row) (hrows : ∀ i : Row, i ∈ rows) {LCap L B S : ℕ}
    (hCap : rowsCap.length ≤ LCap) (hRows : rows.length ≤ L) (hB : D.bitSize ≤ B)
    (hS : D.sumCapExponent ≤ S) :
    (encodedRationalPhaseIWithWork D rowsCap hrowsCap rows hrows).2 ≤
      rationalPhaseIWorkBudget (Fintype.card m) (Fintype.card n) LCap L B S := by
  let M := Fintype.card m
  let N := Fintype.card n
  let Z := B + 3 * M + 7 * N + 2 * S + 15
  let W := rationalPhaseIQueryWorkBudget (M + 1) (N + 1) LCap Z
  let A := 32 * (LCap + 1) ^ 2
  let P := (LCap + 1) * W + A
  have hZ (i : n ⊕ Unit) : (D.phaseICoordinateQuery i).bitSize ≤ Z :=
    (D.phaseICoordinateQuery_bitSize i).le.trans (D.phaseICapped_bitSize_le.trans (by
      dsimp [Z, M, N]
      omega))
  let probe : (n ⊕ Unit) → Option (((n ⊕ Unit) → ℚ) ⊕ ((m ⊕ Unit) → ℚ)) × ℕ := fun i ↦
    encodedRationalPhaseIQueryWithWork (D.phaseICoordinateQuery i) rowsCap hrowsCap
  have hProbe (i : n ⊕ Unit) : (probe i).2 ≤ W := by
    simpa only [probe, W, M, N, Fintype.card_sum, Fintype.card_unit] using
      encodedRationalPhaseIQueryWithWork_operations_le (D.phaseICoordinateQuery i)
        rowsCap hrowsCap hCap (hZ i)
  have hStart : (encodedRationalPhaseICappedStartWithWork D rowsCap hrowsCap).2 ≤ P := by
    let indices := rowsCap.filterMap fun j ↦ match j with
      | .inr (.inl i) => some i
      | _ => none
    have hi : indices.length ≤ LCap := (List.length_filterMap_le _ _).trans hCap
    have hs := (sumProbeWork_le indices probe hProbe).trans (Nat.mul_le_mul_right W hi)
    have ha : 32 * (rowsCap.length + 1) ^ 2 ≤ A := by dsimp [A]; gcongr
    have ha₁ : 1 ≤ A := Nat.succ_le_iff.mpr (by dsimp [A]; positivity)
    have hg := hProbe (.inr ())
    unfold encodedRationalPhaseICappedStartWithWork
    dsimp only [P]
    rw [Nat.add_mul, Nat.one_mul]
    split
    · simp only [List.map_map, Function.comp_def]
      change (probe (.inr ())).2 + sumProbeWork indices probe + 32 * (rowsCap.length + 1) ^ 2 ≤
        LCap * W + W + A
      omega
    · change (probe (.inr ())).2 + 1 ≤ LCap * W + W + A
      omega
  have hOriginal := encodedRationalPhaseIQueryWithWork_operations_le D rows hrows hRows hB
  unfold encodedRationalPhaseIWithWork
  dsimp only [rationalPhaseIWorkBudget]
  split
  · exact hStart.trans (Nat.le_add_right _ _)
  · exact Nat.add_le_add hStart hOriginal

end Ye
