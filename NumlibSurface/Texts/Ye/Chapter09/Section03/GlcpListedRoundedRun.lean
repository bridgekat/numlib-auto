/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.GlcpDenseRoundedRun
import NumlibSurface.Texts.Ye.Chapter09.Section03.ListedRationalSolve

/-!
# Ye, Section 9.3.3: Native exact rational stationarity on a fixed affine chart

The rounded GLCP runner on a fixed affine chart uses an explicit rational pivot order and stores
each gradient and rounded iterate in its column order. At its stopping point it certifies the
absolute gap test or exact rational relative stationarity, as in Theorem 9.23 of
[ye1997interior].
-/

open Matrix WithLp

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
  [DecidableEq m] [DecidableEq n] [DecidableEq d]

local notation "I" => n ⊕ n ⊕ d

/-- The rounded GLCP runner with explicit rational pivot ordering. -/
def glcpListedRoundedRun (rows : List m) (a : m × I → BinaryRational) (v : BinaryRational)
    {T : Matrix m I ℤ} {b : m → ℤ} (chart : IntegerAffineChart T b)
    (L H J : ℕ) (ε : ℚ) (w₀ : I → BinaryRational) (k : ℕ) : I → BinaryRational :=
  glcpChartRoundedRun chart L H J ε v.toRat (glcpListedEncodedGradient rows a v) w₀ k

/-- The rounded rational runner stores each gradient and rounded iterate in
its supplied column order to avoid computing the same values repeatedly. -/
def glcpListedRoundedRunBuffered (rows : List m) (cols : List I)
    (a : m × I → BinaryRational) (v : BinaryRational)
    {T : Matrix m I ℤ} {b : m → ℤ} (chart : IntegerAffineChart T b)
    (L H J : ℕ) (ε : ℚ) (w₀ : I → BinaryRational) : ℕ → I → BinaryRational
  | 0 => materializeListed cols w₀
  | k + 1 =>
    let w := glcpListedRoundedRunBuffered rows cols a v chart L H J ε w₀ k
    let g := materializeListed cols (glcpListedEncodedGradient rows a v w)
    if glcpChartContinue ε w g then
      materializeListed cols (glcpChartDyadicStep chart (Fintype.card I + L + (H + 2 * k + 1) + J)
        (fun i ↦ (w i).toRat) g v.toRat)
    else w

/-- Storing the iterates and directions preserves the rounded trajectory. -/
theorem glcpListedRoundedRunBuffered_eq (rows : List m) (cols : List I)
    (a : m × I → BinaryRational) (v : BinaryRational)
    {T : Matrix m I ℤ} {b : m → ℤ} (chart : IntegerAffineChart T b)
    (L H J : ℕ) (ε : ℚ) (w₀ : I → BinaryRational) (k : ℕ) :
    glcpListedRoundedRunBuffered rows cols a v chart L H J ε w₀ k =
      glcpListedRoundedRun rows a v chart L H J ε w₀ k := by
  induction k with
  | zero => exact materializeListed_eq cols w₀
  | succ k ih =>
    unfold glcpListedRoundedRun at *
    rw [glcpListedRoundedRunBuffered, glcpChartRoundedRun, ih]
    simp only [materializeListed_eq]
    split <;> rfl

/-- A listed rounded run stays at its stopping iterate through any later
integer horizon. -/
theorem glcpListedRoundedRun_stays_at_stop (rows : List m) (a : m × I → BinaryRational)
    (v : BinaryRational) {T : Matrix m I ℤ} {b : m → ℤ} (chart : IntegerAffineChart T b)
    (L H J : ℕ) (ε : ℚ) (w₀ : I → BinaryRational) (k fuel : ℕ) (hk : k ≤ fuel)
    (hstop : let w := glcpListedRoundedRun rows a v chart L H J ε w₀ k
      glcpChartContinue ε w (glcpListedEncodedGradient rows a v w) = false) :
    glcpListedRoundedRun rows a v chart L H J ε w₀ fuel =
      glcpListedRoundedRun rows a v chart L H J ε w₀ k := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  unfold glcpListedRoundedRun at hstop ⊢
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Nat.add_succ, glcpChartRoundedRun]
    dsimp only
    rw [ih, hstop]
    rfl

private def glcpListedRoundedLoop (rows : List m) (cols : List I)
    (a : m × I → BinaryRational) (v : BinaryRational)
    {T : Matrix m I ℤ} {b : m → ℤ} (chart : IntegerAffineChart T b)
    (L H J : ℕ) (ε : ℚ) (k : ℕ) (w : I → BinaryRational) : ℕ → I → BinaryRational
  | 0 => w
  | fuel + 1 =>
    let g := materializeListed cols (glcpListedEncodedGradient rows a v w)
    if glcpChartContinue ε w g then
      let z := materializeListed cols
        (glcpChartDyadicStep chart (Fintype.card I + L + (H + 2 * k + 1) + J)
          (fun i ↦ (w i).toRat) g v.toRat)
      glcpListedRoundedLoop rows cols a v chart L H J ε (k + 1) z fuel
    else w

private theorem glcpListedRoundedLoop_eq (rows : List m) (cols : List I)
    (a : m × I → BinaryRational) (v : BinaryRational)
    {T : Matrix m I ℤ} {b : m → ℤ} (chart : IntegerAffineChart T b)
    (L H J : ℕ) (ε : ℚ) (w₀ : I → BinaryRational) (k fuel : ℕ) :
    let run := glcpListedRoundedRunBuffered rows cols a v chart L H J ε w₀
    glcpListedRoundedLoop rows cols a v chart L H J ε k (run k) fuel = run (k + fuel) := by
  intro run
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    let w := run k
    let g := materializeListed cols (glcpListedEncodedGradient rows a v w)
    let z := materializeListed cols
      (glcpChartDyadicStep chart (Fintype.card I + L + (H + 2 * k + 1) + J)
        (fun i ↦ (w i).toRat) g v.toRat)
    change (if glcpChartContinue ε w g then
      glcpListedRoundedLoop rows cols a v chart L H J ε (k + 1) z fuel else w) =
        run (k + (fuel + 1))
    cases ht : glcpChartContinue ε w g
    · simp only [Bool.false_eq_true, ite_false]
      have hstop : glcpChartContinue ε (glcpListedRoundedRun rows a v chart L H J ε w₀ k)
          (glcpListedEncodedGradient rows a v (glcpListedRoundedRun rows a v chart L H J ε w₀ k))
          = false := by
        simpa only [g, w, run, materializeListed_eq, glcpListedRoundedRunBuffered_eq] using ht
      simpa only [w, run, glcpListedRoundedRunBuffered_eq] using
        (glcpListedRoundedRun_stays_at_stop rows a v chart L H J ε w₀
          k (k + (fuel + 1)) (by omega) hstop).symm
    · simp only [ite_true]
      have hz : run (k + 1) = z := by
        dsimp only [run]
        rw [glcpListedRoundedRunBuffered]
        exact ite_eq_left (by simpa only [g, w, run] using ht)
      rw [← hz, ih, show k + 1 + fuel = k + (fuel + 1) by omega]

/-- Execute the buffered rounded run up to a natural horizon, returning
immediately when the stopping comparisons succeed. -/
def glcpListedRoundedSolve (rows : List m) (cols : List I) (a : m × I → BinaryRational)
    (v : BinaryRational) {T : Matrix m I ℤ} {b : m → ℤ} (chart : IntegerAffineChart T b)
    (L H J : ℕ) (ε : ℚ) (w₀ : I → BinaryRational) (fuel : ℕ) : I → BinaryRational :=
  glcpListedRoundedLoop rows cols a v chart L H J ε 0 (materializeListed cols w₀) fuel

/-- Early return computes the same point as continuing the frozen trace. -/
theorem glcpListedRoundedSolve_eq (rows : List m) (cols : List I) (a : m × I → BinaryRational)
    (v : BinaryRational) {T : Matrix m I ℤ} {b : m → ℤ} (chart : IntegerAffineChart T b)
    (L H J : ℕ) (ε : ℚ) (w₀ : I → BinaryRational) (fuel : ℕ) :
    glcpListedRoundedSolve rows cols a v chart L H J ε w₀ fuel =
      glcpListedRoundedRun rows a v chart L H J ε w₀ fuel := by
  have he := glcpListedRoundedLoop_eq rows cols a v chart L H J ε w₀ 0 fuel
  have hzero : glcpListedRoundedRunBuffered rows cols a v chart L H J ε w₀ 0 =
      materializeListed cols w₀ := by rw [glcpListedRoundedRunBuffered]
  simp only [Nat.zero_add, hzero] at he
  exact he.trans (glcpListedRoundedRunBuffered_eq rows cols a v chart L H J ε w₀ fuel)

private def glcpListedRoundedLoopWithWork (rows : List m) (cols : List I)
    (a : m × I → BinaryRational) (v : BinaryRational)
    {T : Matrix m I ℤ} {b : m → ℤ} (chart : IntegerAffineChart T b)
    (L H J : ℕ) (ε : ℚ) (k : ℕ) (w : I → BinaryRational) : ℕ → (I → BinaryRational) × ℕ
  | 0 => (w, 0)
  | fuel + 1 =>
    let out := glcpListedEncodedProjection rows a w v
    let g := materializeListed cols ((out.1.map Prod.snd).getD (fun _ ↦ ⟨0, 1, Nat.one_pos⟩))
    let W := out.2 + 256 * (Fintype.card I + 1) ^ 5
    if glcpChartContinue ε w g then
      let z := materializeListed cols
        (glcpChartDyadicStep chart (Fintype.card I + L + (H + 2 * k + 1) + J)
          (fun i ↦ (w i).toRat) g v.toRat)
      let rest := glcpListedRoundedLoopWithWork rows cols a v chart L H J ε (k + 1) z fuel
      (rest.1, W + rest.2)
    else (w, W)

private theorem glcpListedRoundedLoopWithWork_result (rows : List m) (cols : List I)
    (a : m × I → BinaryRational) (v : BinaryRational)
    {T : Matrix m I ℤ} {b : m → ℤ} (chart : IntegerAffineChart T b)
    (L H J : ℕ) (ε : ℚ) (k : ℕ) (w : I → BinaryRational) (fuel : ℕ) :
    (glcpListedRoundedLoopWithWork rows cols a v chart L H J ε k w fuel).1 =
      glcpListedRoundedLoop rows cols a v chart L H J ε k w fuel := by
  induction fuel generalizing k w with
  | zero => rfl
  | succ fuel ih =>
    rw [glcpListedRoundedLoopWithWork, glcpListedRoundedLoop]
    let g := materializeListed cols (glcpListedEncodedGradient rows a v w)
    let z := materializeListed cols
      (glcpChartDyadicStep chart (Fintype.card I + L + (H + 2 * k + 1) + J)
        (fun i ↦ (w i).toRat) g v.toRat)
    let W := (glcpListedEncodedProjection rows a w v).2 + 256 * (Fintype.card I + 1) ^ 5
    let out := glcpListedRoundedLoopWithWork rows cols a v chart L H J ε (k + 1) z fuel
    change (if glcpChartContinue ε w g then (out.1, W + out.2) else (w, W)).1 =
      if glcpChartContinue ε w g then
        glcpListedRoundedLoop rows cols a v chart L H J ε (k + 1) z fuel else w
    by_cases h : glcpChartContinue ε w g = true
    · rw [ite_eq_left h, ite_eq_left h]
      exact ih _ _
    · rw [ite_eq_right h, ite_eq_right h]

private theorem glcpListedRoundedLoopWithWork_operations_le (rows : List m) (cols : List I)
    (a : m × I → BinaryRational) (v : BinaryRational)
    {T : Matrix m I ℤ} {b : m → ℤ} (chart : IntegerAffineChart T b)
    (L H J : ℕ) (ε : ℚ) (k : ℕ) (w : I → BinaryRational) (fuel : ℕ)
    (hr : Fintype.card m ≤ rows.length)
    (hD : 1 ≤ max rows.length (Fintype.card I)) :
    let W := 47 * (max rows.length (Fintype.card I)) ^ 3 + 256 * (Fintype.card I + 1) ^ 5
    (glcpListedRoundedLoopWithWork rows cols a v chart L H J ε k w fuel).2 ≤ fuel * W := by
  intro W
  induction fuel generalizing k w with
  | zero => simp [glcpListedRoundedLoopWithWork]
  | succ fuel ih =>
    rw [glcpListedRoundedLoopWithWork, show (fuel + 1) * W = fuel * W + W from Nat.succ_mul _ _]
    let step := (glcpListedEncodedProjection rows a w v).2 + 256 * (Fintype.card I + 1) ^ 5
    let g := materializeListed cols (glcpListedEncodedGradient rows a v w)
    let z := materializeListed cols
      (glcpChartDyadicStep chart (Fintype.card I + L + (H + 2 * k + 1) + J)
        (fun i ↦ (w i).toRat) g v.toRat)
    let out := glcpListedRoundedLoopWithWork rows cols a v chart L H J ε (k + 1) z fuel
    change (if glcpChartContinue ε w g then (out.1, step + out.2) else (w, step)).2 ≤ _
    have hp : step ≤ W := Nat.add_le_add_right
      (glcpListedEncodedProjection_operations_le rows hr a w v hD) _
    split
    · exact (Nat.add_le_add hp (ih (k + 1) z)).trans_eq (Nat.add_comm _ _)
    · exact hp.trans (Nat.le_add_left _ _)

/-- The native rounded solve with a charge for its listed projection and
the remaining arithmetic in each executed comparison and reconstruction. -/
def glcpListedRoundedSolveWithWork (rows : List m) (cols : List I) (a : m × I → BinaryRational)
    (v : BinaryRational) {T : Matrix m I ℤ} {b : m → ℤ} (chart : IntegerAffineChart T b)
    (L H J : ℕ) (ε : ℚ) (w₀ : I → BinaryRational) (fuel : ℕ) : (I → BinaryRational) × ℕ :=
  glcpListedRoundedLoopWithWork rows cols a v chart L H J ε 0 (materializeListed cols w₀) fuel

/-- Work accounting returns the same point as the native rounded solve. -/
theorem glcpListedRoundedSolveWithWork_result (rows : List m) (cols : List I)
    (a : m × I → BinaryRational) (v : BinaryRational)
    {T : Matrix m I ℤ} {b : m → ℤ} (chart : IntegerAffineChart T b)
    (L H J : ℕ) (ε : ℚ) (w₀ : I → BinaryRational) (fuel : ℕ) :
    (glcpListedRoundedSolveWithWork rows cols a v chart L H J ε w₀ fuel).1 =
      glcpListedRoundedSolve rows cols a v chart L H J ε w₀ fuel :=
  glcpListedRoundedLoopWithWork_result rows cols a v chart L H J ε 0 _ fuel

/-- Work is bounded by the number of allowed trials times the per-trial budget. -/
theorem glcpListedRoundedSolveWithWork_operations_le (rows : List m) (cols : List I)
    (a : m × I → BinaryRational) (v : BinaryRational)
    {T : Matrix m I ℤ} {b : m → ℤ} (chart : IntegerAffineChart T b)
    (L H J : ℕ) (ε : ℚ) (w₀ : I → BinaryRational) (fuel : ℕ)
    (hr : Fintype.card m ≤ rows.length) (hD : 1 ≤ max rows.length (Fintype.card I)) :
    let W := 47 * (max rows.length (Fintype.card I)) ^ 3 + 256 * (Fintype.card I + 1) ^ 5
    (glcpListedRoundedSolveWithWork rows cols a v chart L H J ε w₀ fuel).2 ≤ fuel * W :=
  glcpListedRoundedLoopWithWork_operations_le rows cols a v chart L H J ε 0 _ fuel hr hD

/-- With its native rational projector, the
first stopping iterate gives a small gap or an approximate KKT certificate
with the actual rational multiplier computed by the routine. -/
theorem glcpListedRoundedRun_stops [Nonempty n]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {a : ℝ}
    (rows : List m) (hrows : ∀ i : m, i ∈ rows)
    (ha : a ≠ 0) {T : Matrix m I ℤ} {b : m → ℤ}
    (hT : T.map (Int.castRingHom ℝ) = a • glcpPotentialConstraint A B C)
    (hb : (fun i ↦ (b i : ℝ)) = a • q) (chart : IntegerAffineChart T b)
    (A₀ : m × I → BinaryRational)
    (hA₀ : ∀ i j, (A₀ (i, j)).value = glcpPotentialConstraint A B C i j)
    {ρ R₀ : ℝ} (hρ : 0 < ρ) (ε : ℚ) (hε : 0 < (ε : ℝ))
    (v : BinaryRational) (hν : v.value = (Fintype.card n : ℝ) + ρ)
    (hparam : let N : ℝ := 2 * Fintype.card n + Fintype.card d
      N + Real.sqrt N ≤ v.value * (ε : ℝ))
    (w₀ : I → BinaryRational) (hp₀ : glcpInteriorStart A B C q (glcpEncodedPoint w₀))
    (L H R J U : ℕ)
    (hDen : (chart.denominator : ℝ) ≤ 2 ^ L)
    (hOrigin : ∀ i, |(chart.origin i : ℝ)| ≤ 2 ^ L)
    (hDir : ∀ i j, |(chart.directions i j : ℝ)| ≤ 2 ^ L)
    (hpL : ∀ i, ((2 : ℝ) ^ H)⁻¹ ≤ (w₀ i).value)
    (hwU : ∀ i, (w₀ i).bitSize ≤ U)
    (hcap : ∀ u, glcpInteriorStart A B C q u → ∀ i, |glcpPotentialCoordinates u i| ≤ (2 : ℝ) ^ R)
    (hJ : ((2 : ℝ) ^ J)⁻¹ ≤
      (glcpRelativeRoundingTolerance v.toRat (Fintype.card n) (Fintype.card d) : ℝ))
    (hbound : glcpFreeBlockBound A B C q R₀) :
    let gradient := glcpListedEncodedGradient rows A₀ v
    let w := glcpListedRoundedRun rows A₀ v chart L H J ε w₀
    let p := fun k ↦ glcpEncodedPoint (w k)
    ∃ k ≤ glcpRoundedPotentialIterationBound (p 0) ρ R₀ ε v.toRat,
      glcpChartContinue ε (w k) (gradient (w k)) = false ∧
      (∀ j < k, glcpChartContinue ε (w j) (gradient (w j)) = true) ∧
      glcpInteriorStart A B C q (p k) ∧
      (glcpObjective (p k) < ε ∨
        ∃ (z : m → BinaryRational) (g : I → BinaryRational),
          (glcpListedEncodedProjection rows A₀ (w k) v).1 = some (z, g) ∧
          IsApproxGlcpKKTPoint A B C q (p k)
            (fun i ↦ (glcpScaledEncodedMultiplier v (w k) z i : ℝ)) ε) ∧
      (∀ i, (w k i).bitSize ≤ glcpRoundedEntryWidth U L (Fintype.card I) H J R k) ∧
        ∀ j i, (w j i).bitSize ≤ glcpRoundedEntryWidth U L (Fintype.card I) H J R j := by
  classical
  intro gradient w p
  have hν₀ : 0 ≤ v.toRat := by
    apply (Rat.cast_nonneg (K := ℝ)).mp
    rw [BinaryRational.toRat_cast, hν]
    positivity
  have hg (x : I → BinaryRational) (hp : glcpInteriorStart A B C q (glcpEncodedPoint x)) (i : I) :
      (gradient x i).value = glcpPotentialProjectedGradient A B C (glcpEncodedPoint x) ρ i := by
    dsimp only [gradient]
    rw [glcpListedEncodedGradient_eq rows hrows]
    exact (glcpDenseEncodedGradient_correct A B C _ ρ (glcpObjective_pos hp.2.1 hp.2.2.1)
      A₀ x v hA₀ (fun j ↦ (glcpEncodedPoint_coordinates x j).symm) hν i).1
  have hparam' : let N : ℝ := 2 * Fintype.card n + Fintype.card d
      N + Real.sqrt N ≤ (v.toRat : ℝ) * (ε : ℝ) := by
    rw [BinaryRational.toRat_cast]
    exact hparam
  obtain ⟨k, hk, hstop, hprior, hp, hcert, hwidth⟩ := glcpChartRoundedRun_stops
    ha hT hb chart hρ ε hε ((BinaryRational.toRat_cast v).trans hν) hν₀ hparam' w₀ hp₀ L H R J U
    hDen hOrigin hDir hpL hwU hcap hJ hbound gradient hg
  obtain ⟨htrace, _⟩ := glcpChartRoundedRun_spec ha hT hb chart ε
    ((BinaryRational.toRat_cast v).trans hν) hν₀ w₀ hp₀ L H R J U
    hDen hOrigin hDir hpL hwU hcap hJ gradient hg
  refine ⟨k, hk, hstop, hprior, hp, hcert.imp id ?_, hwidth, fun j i ↦ ((htrace j).2 i).2⟩
  intro hKKT
  have hΔ := glcpObjective_pos hp.2.1 hp.2.2.1
  obtain ⟨z, g, hzg, hn, _⟩ := glcpListedEncodedProjection_correct rows hrows A B C (p k) ρ hΔ A₀
    (w k) v hA₀ (fun j ↦ (glcpEncodedPoint_coordinates (w k) j).symm) hν
  refine ⟨z, g, hzg, ?_⟩
  have he : (fun i ↦ (glcpScaledEncodedMultiplier v (w k) z i : ℝ)) =
      (glcpObjective (p k) / (Fintype.card n + ρ)) • (fun i ↦ (z i).value) := by
    have hgap : (glcpEncodedComplementarityGap (w k)).value = glcpObjective (p k) := by
      rw [glcpEncodedComplementarityGap_value]
      rfl
    funext i
    simp only [glcpScaledEncodedMultiplier, Rat.cast_mul, Rat.cast_div, BinaryRational.toRat_cast,
      hgap, hν]
    rfl
  rw [he]
  exact glcpApproxKKT_of_scaledGram hp hKKT _ hn


end Ye
