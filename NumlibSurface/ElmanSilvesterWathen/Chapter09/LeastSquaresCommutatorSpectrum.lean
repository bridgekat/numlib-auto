/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.MacroelementLSCInvertibility
import NumlibSurface.ElmanSilvesterWathen.Chapter09.SmallWindPCDAnnulus

/-! # The full rank mass-based least-squares commutator -/

open Matrix

namespace ElmanSilvesterWathen.Chapter09

noncomputable section

local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

local macro "enorm" ppSpace A:term:max ppSpace x:term:max : term =>
  `(√(energy $A $x))

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

omit [DecidableEq p] in
/-- The LSC divergence Laplacian is positive definite on a full rank
pressure gauge when the velocity weighting is positive definite. -/
theorem pressureDivergenceLaplacian_posDef_of_injective {T : Matrix n n ℝ}
    (hT : T.PosDef) (B : Matrix p n ℝ) (hB : Function.Injective Bᵀ.mulVec) :
    (pressureDivergenceLaplacian T B).PosDef := by
  have h := (posDef_inv_iff.mpr hT).conjTranspose_mul_mul_same hB
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose,
    ← Matrix.mul_assoc, pressureDivergenceLaplacian] using h

omit [DecidableEq p] in
/-- The middle LSC factor is the momentum form evaluated on the two
mass-scaled transpose-divergence lifts. -/
theorem pressureCommutatorCompressed_pair {T : Matrix n n ℝ} (hT : T.PosDef)
    (F : Matrix n n ℝ) (B : Matrix p n ℝ) (x y : p → ℝ) :
    y ⬝ᵥ (pressureCommutatorCompressed T F B *ᵥ x) =
      (T⁻¹ *ᵥ (Bᵀ *ᵥ y)) ⬝ᵥ (F *ᵥ (T⁻¹ *ᵥ (Bᵀ *ᵥ x))) := by
  have hSym : (T⁻¹)ᵀ = T⁻¹ := by
    rw [transpose_nonsing_inv]
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      congrArg (fun X : Matrix n n ℝ => X⁻¹) hT.isHermitian
  simpa only [transpose_mul, hSym, ← mulVec_mulVec, Matrix.mul_assoc,
    pressureCommutatorCompressed] using lscCompression_pair (B * T⁻¹) F x y

omit [DecidableEq p] in
/-- The velocity weight measures the lift in precisely the pressure
divergence-Laplacian energy. -/
theorem pressureDivergenceLaplacian_lift_energy {T : Matrix n n ℝ} (hT : T.PosDef)
    (B : Matrix p n ℝ) (x : p → ℝ) :
    energy T (T⁻¹ *ᵥ (Bᵀ *ᵥ x)) = energy (pressureDivergenceLaplacian T B) x := by
  rw [pressureDivergenceLaplacian, lscCompression_pair,
    mulVec_nonsing_inv_mulVec hT.isUnit, dotProduct_comm]

/-- **Equation (9.45)** of [elman2014finite]. For an accretive momentum matrix
and full rank gauged divergence, the middle factor has positive definite
Hermitian part and all factors of the LSC pressure stage are invertible. -/
theorem leastSquaresCommutator_factors_of_injective {T F : Matrix n n ℝ}
    (hT : T.PosDef) (B : Matrix p n ℝ) (hB : Function.Injective Bᵀ.mulVec)
    (hF : ∀ x, x ≠ 0 → 0 < energy F x) :
    (pressureDivergenceLaplacian T B).PosDef ∧
      (pressureCommutatorCompressed T F B).hermitianPart.PosDef ∧
      IsUnit (leastSquaresCommutatorPreconditioner T F B) := by
  have hG := pressureDivergenceLaplacian_posDef_of_injective hT B hB
  have hC : (pressureCommutatorCompressed T F B).hermitianPart.PosDef := by
    apply (posDef_hermitianPart_iff_forall_dotProduct_mulVec_pos _).mpr
    intro x hx
    have hb : Bᵀ *ᵥ x ≠ 0 := fun h => hx (hB (h.trans (mulVec_zero _).symm))
    have hlift : T⁻¹ *ᵥ (Bᵀ *ᵥ x) ≠ 0 := by
      intro h
      exact hb ((mulVec_injective_iff_isUnit.mpr (posDef_inv_iff.mpr hT).isUnit)
        (h.trans (mulVec_zero _).symm))
    simpa only [star_trivial, RCLike.re_to_real, pressureCommutatorCompressed_pair hT F B] using
      hF _ hlift
  have hu := isUnit_of_posDef_hermitianPart hC
  exact ⟨hG, hC, (hG.isUnit.mul (isUnit_nonsing_inv_iff.mpr hu)).mul hG.isUnit⟩

private theorem lsc_mass_cauchySchwarz {k : Type*} [Fintype k] {G : Matrix k k ℝ}
    (hG : G.PosDef) (x y : k → ℝ) :
    x ⬝ᵥ (G *ᵥ y) ≤ enorm G x * enorm G y := by
  refine (le_abs_self _).trans ?_
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  have hn (q : k → ℝ) : 0 ≤ energy G q := by simpa using hG.posSemidef.dotProduct_mulVec_nonneg q
  rw [sq_abs, mul_pow, Real.sq_sqrt (hn x), Real.sq_sqrt (hn y), pow_two]
  simpa only [star_trivial] using hG.star_dotProduct_mulVec_mul_le x y

private theorem lsc_compressed_transport_bounds {T F : Matrix n n ℝ} (hT : T.PosDef)
    (B : Matrix p n ℝ) (hG : (pressureDivergenceLaplacian T B).PosDef)
    {η L : ℝ} (hL : 0 < L)
    (hcoer : ∀ x, η * energy T x ≤ energy F x)
    (hcont : ∀ x y, (y ⬝ᵥ (F *ᵥ x)) ^ 2 ≤ L ^ 2 * energy T x * energy T y)
    (x : p → ℝ) :
    let G := pressureDivergenceLaplacian T B
    let C := pressureCommutatorCompressed T F B
    let y := (G⁻¹ * C) *ᵥ x
    η * enorm G x ≤ enorm G y ∧ enorm G y ≤ L * enorm G x := by
  intro G C y
  have hy : G *ᵥ y = C *ᵥ x := by
    rw [show y = (G⁻¹ * C) *ᵥ x from rfl, ← mulVec_mulVec]
    exact mulVec_nonsing_inv_mulVec hG.isUnit _
  have hn (q : p → ℝ) : 0 ≤ energy G q := by simpa using hG.posSemidef.dotProduct_mulVec_nonneg q
  have hs (q : p → ℝ) : enorm G q ^ 2 = energy G q := Real.sq_sqrt (hn q)
  have hpair (u : p → ℝ) : u ⬝ᵥ (C *ᵥ x) =
      (T⁻¹ *ᵥ (Bᵀ *ᵥ u)) ⬝ᵥ (F *ᵥ (T⁻¹ *ᵥ (Bᵀ *ᵥ x))) :=
    pressureCommutatorCompressed_pair hT F B x u
  have hdiag : η * energy G x ≤ x ⬝ᵥ (C *ᵥ x) := by
    rw [hpair, ← pressureDivergenceLaplacian_lift_energy hT B]
    exact hcoer _
  have hupper := hcont (T⁻¹ *ᵥ (Bᵀ *ᵥ x)) (T⁻¹ *ᵥ (Bᵀ *ᵥ y))
  rw [← hpair, pressureDivergenceLaplacian_lift_energy hT B,
    pressureDivergenceLaplacian_lift_energy hT B, ← hy, ← hs x, ← hs y] at hupper
  have hupper' : enorm G y * enorm G y ≤ (L * enorm G x) * enorm G y := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    convert hupper using 1 <;> ring
  have hxy : x ⬝ᵥ (C *ᵥ x) ≤ enorm G x * enorm G y := by
    rw [← hy]
    exact lsc_mass_cauchySchwarz hG x y
  have hlower := hdiag.trans hxy
  constructor
  · by_cases hx : enorm G x = 0
    · simp [hx]
    · have hx' : 0 < enorm G x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hx)
      apply le_of_mul_le_mul_left _ hx'
      calc
        _ = η * enorm G x ^ 2 := by ring
        _ = η * energy G x := congrArg (η * ·) (hs x)
        _ ≤ _ := hlower
  · by_cases hz : enorm G y = 0
    · rw [hz]; positivity
    · exact le_of_mul_le_mul_right hupper' (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz))

/-- A full rank mass-based LSC on the unstabilized fluid block has a
spectral annulus using any positive momentum coercivity and continuity
constants in the weighting metric. -/
theorem leastSquaresCommutator_spectrum_annulus {T F : Matrix n n ℝ}
    (hT : T.PosDef) (B : Matrix p n ℝ) (hB : Function.Injective Bᵀ.mulVec)
    {η L : ℝ} (hη : 0 < η) (hL : 0 < L)
    (hcoer : ∀ x, η * energy T x ≤ energy F x)
    (hcont : ∀ x y, (y ⬝ᵥ (F *ᵥ x)) ^ 2 ≤ L ^ 2 * energy T x * energy T y)
    {z : ℂ} (hz : z ∈ spectrum ℂ (complexify
      (navierStokesSystemMatrix F B 0 *
        (navierStokesBlockTriangular F B (leastSquaresCommutatorPreconditioner T F B))⁻¹))) :
    min 1 (η * (η / L ^ 2)) ≤ ‖z‖ ∧ ‖z‖ ≤ max 1 (L / η) := by
  let G := pressureDivergenceLaplacian T B
  let C := pressureCommutatorCompressed T F B
  have hpos (x : n → ℝ) (hx : x ≠ 0) : 0 < energy F x := by
    have ht : 0 < energy T x := by simpa using hT.dotProduct_mulVec_pos hx
    exact (mul_pos hη ht).trans_le (hcoer x)
  obtain ⟨hG, hC, _⟩ := leastSquaresCommutator_factors_of_injective hT B hB hpos
  have hS (x : p → ℝ) : (1 : ℝ) ^ 2 * energy G x ≤
      energy (Chapter03.stokesPressureSchur T B) x ∧
      energy (Chapter03.stokesPressureSchur T B) x ≤ (1 : ℝ) ^ 2 * energy G x := by
    change 1 ^ 2 * energy G x ≤ energy G x ∧ energy G x ≤ 1 ^ 2 * energy G x
    simp
  change z ∈ spectrum ℂ (complexify (navierStokesSystemMatrix F B 0 *
    (navierStokesBlockTriangular F B (pressureConvectionDiffusionPreconditioner G C G))⁻¹)) at hz
  simpa only [one_pow, mul_one, mul_one_div] using
    (pcd_triangular_spectrum_annulus hT hG B hη hL zero_le_one hcoer hcont hS G C hG.isUnit
      (isUnit_of_posDef_hermitianPart hC) hη hL.le zero_lt_one
      (lsc_compressed_transport_bounds hT B hG hL hcoer hcont) hz).2

section FiniteWeights

open scoped InnerProductSpace Matrix.Norms.L2Operator

private theorem lsc_weight_euclidean_upper {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℝ) (x : k → ℝ) :
    energy A x ≤ ‖A‖ * (x ⬝ᵥ x) := by
  let u := WithLp.toLp 2 x
  let v := WithLp.toLp 2 (A *ᵥ x)
  have hdot : ⟪u, v⟫_ℝ = energy A x := by
    rw [PiLp.inner_apply]
    simp only [u, v, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      dotProduct, mul_comm]
  rw [← hdot, dotProduct_self_eq_norm_sq]
  refine (real_inner_le_norm u v).trans ?_
  change ‖u‖ * ‖v‖ ≤ ‖A‖ * ‖u‖ ^ 2
  calc
    _ ≤ ‖u‖ * (‖A‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left (l2_opNorm_mulVec A u) (norm_nonneg u)
    _ = _ := by ring

private theorem lsc_weight_euclidean_lower {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : A.PosDef) (x : k → ℝ) :
    x ⬝ᵥ x ≤ max 1 ‖A⁻¹‖ * energy A x := by
  by_cases hx : x = 0
  · simp [hx]
  let y := A⁻¹ *ᵥ x
  have hy : A *ᵥ y = x := mulVec_nonsing_inv_mulVec hA.isUnit x
  have hyy : energy A y = energy A⁻¹ x := by rw [hy, dotProduct_comm]
  have hx' : 0 < x ⬝ᵥ x := by
    rw [dotProduct_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr (by simpa using hx)) 2
  have hAx : 0 ≤ energy A x := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg x
  have hcs : (x ⬝ᵥ x) * (x ⬝ᵥ x) ≤ energy A x * energy A⁻¹ x := by
    have h := hA.star_dotProduct_mulVec_mul_le x y
    simp only [star_trivial] at h
    rwa [hyy, hy] at h
  have hi : energy A⁻¹ x ≤ max 1 ‖A⁻¹‖ * (x ⬝ᵥ x) :=
    (lsc_weight_euclidean_upper _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hx'.le)
  apply le_of_mul_le_mul_right _ hx'
  exact hcs.trans ((mul_le_mul_of_nonneg_left hi hAx).trans_eq (by ring))

/-- On each fixed finite velocity space there are positive mass comparison
constants and a finite stiffness-to-weight bound. The construction uses
Euclidean matrix norms and retains their dependence on the chosen space. -/
theorem lsc_weight_energy_comparisons {k : Type*} [Fintype k]
    {T Q : Matrix k k ℝ} (hT : T.PosDef) (hQ : Q.PosDef) (A : Matrix k k ℝ) :
    ∃ m₀ > 0, ∃ m₁ > 0, ∃ a ≥ 0,
      (∀ x, m₀ * energy T x ≤ energy Q x ∧ energy Q x ≤ m₁ * energy T x) ∧
        (∀ x, energy A x ≤ a * energy T x) := by
  classical
  let t := max 1 ‖T‖
  let ti := max 1 ‖T⁻¹‖
  let q := max 1 ‖Q‖
  let qi := max 1 ‖Q⁻¹‖
  have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  have hti : 0 < ti := zero_lt_one.trans_le (le_max_left _ _)
  have hq : 0 < q := zero_lt_one.trans_le (le_max_left _ _)
  have hqi : 0 < qi := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨(t * qi)⁻¹, by positivity, q * ti, mul_pos hq hti,
    ‖A‖ * ti, mul_nonneg (norm_nonneg _) hti.le, fun x => ?_, fun x => ?_⟩
  · have hx : 0 ≤ x ⬝ᵥ x := by rw [dotProduct_self_eq_norm_sq]; positivity
    constructor
    · apply (inv_mul_le_iff₀ (mul_pos ht hqi)).mpr
      calc
        energy T x ≤ t * (x ⬝ᵥ x) := (lsc_weight_euclidean_upper T x).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)
        _ ≤ t * (qi * energy Q x) :=
          mul_le_mul_of_nonneg_left (lsc_weight_euclidean_lower hQ x) ht.le
        _ = (t * qi) * energy Q x := by ring
    · calc
        energy Q x ≤ q * (x ⬝ᵥ x) := (lsc_weight_euclidean_upper Q x).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)
        _ ≤ q * (ti * energy T x) :=
          mul_le_mul_of_nonneg_left (lsc_weight_euclidean_lower hT x) hq.le
        _ = (q * ti) * energy T x := by ring
  · calc
      energy A x ≤ ‖A‖ * (x ⬝ᵥ x) := lsc_weight_euclidean_upper A x
      _ ≤ ‖A‖ * (ti * energy T x) :=
        mul_le_mul_of_nonneg_left (lsc_weight_euclidean_lower hT x) (norm_nonneg _)
      _ = (‖A‖ * ti) * energy T x := by ring

end FiniteWeights

end

end ElmanSilvesterWathen.Chapter09
