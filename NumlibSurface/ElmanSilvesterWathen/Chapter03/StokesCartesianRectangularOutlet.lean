/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCartesianEnvelopeTents

/-! # Small positive pressure Schur modes at a fitted rectangular outlet -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Matrix SobolevMultiIndex TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2
private abbrev RectCells (nx ny : ℕ) := Fin (nx + 1) × Fin (ny + 1)

/-- The pressure mass matrix for congruent rectangular piecewise constant cells. -/
def stokesQ1P0CartesianRectangularMass (nx ny : ℕ) (hx hy : ℝ) :
    Matrix (RectCells nx ny) (RectCells nx ny) ℝ :=
  (hx * hy) • 1

/-- The coefficient quadratic is the physical cellwise-constant pressure mass. -/
theorem stokesQ1P0CartesianRectangularMass_physical
    {D : Opens V} {nx ny : ℕ} {hx hy : ℝ}
    (M : PoissonRectangleQ1Mesh D (RectCells nx ny))
    (hw : ∀ i, (M.cells i).width = hx) (hh : ∀ i, (M.cells i).height = hy)
    (p : RectCells nx ny → ℝ) :
    p ⬝ᵥ (stokesQ1P0CartesianRectangularMass nx ny hx hy *ᵥ p) =
      ‖stokesRectanglePZeroExpansion M p‖ ^ 2 := by
  rw [stokesRectanglePZeroExpansion_norm_sq]
  simp only [stokesQ1P0CartesianRectangularMass, hw, hh, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private def rectangularColumnEnvelope (nx ny : ℕ) :
    (Fin (nx + 1) → ℝ) →ₗ[ℝ] RectCells nx ny → ℝ where
  toFun := q1p0CartesianColumnEnvelopePressure
  map_add' f g := by
    funext p
    simp [q1p0CartesianColumnEnvelopePressure, mul_add]
  map_smul' a f := by
    funext p
    simp [q1p0CartesianColumnEnvelopePressure, mul_left_comm]

private theorem rectangularColumnEnvelope_injective (nx ny : ℕ) :
    Function.Injective (rectangularColumnEnvelope nx ny) := by
  intro f g he
  funext i
  have h := congrFun he (i, (0 : Fin (ny + 1)))
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) h

private theorem rectangularColumnEnvelope_mass {nx ny : ℕ} (hx hy : ℝ) (f : Fin (nx + 1) → ℝ) :
    let p := q1p0CartesianColumnEnvelopePressure (ny := ny) f
    p ⬝ᵥ (stokesQ1P0CartesianRectangularMass nx ny hx hy *ᵥ p) =
      (hx * hy * ((ny : ℝ) + 1)) * ∑ i, (f i) ^ 2 := by
  intro p
  have hsign (i : RectCells nx ny) : (q1p0CartesianCheckerboard nx ny i) ^ 2 = 1 := by
    rw [q1p0CartesianCheckerboard, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [stokesQ1P0CartesianRectangularMass, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]
  change (hx * hy) * (∑ i, p i * p i) = _
  simp_rw [← pow_two, p, q1p0CartesianColumnEnvelopePressure, mul_pow, hsign, one_mul]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, ← Finset.mul_sum, mul_assoc]

set_option maxHeartbeats 2400000 in
-- The rectangular stencil work and the mass have the same physical column area factor.
/-- **Remark 3.31** for congruent rectangles with a free right side.
The lowest $k-1$ positive pressure Schur eigenvalues are at most $3/r^2$
when there are $k$ horizontal blocks of $4r$ columns. The vertical cell
count and the two physical cell widths are independent. -/
theorem remark_3_31_rectangularOutlet_tentEnvelope_lowEigenvalue
    {D : Opens V} {nx ny k r : ℕ} (hny : ny ≠ 0)
    (hgrid : nx + 1 = k * (4 * r)) (hk : 2 ≤ k) (hr : 0 < r)
    (M : PoissonRectangleQ1Mesh D (RectCells nx ny)) (R : PoissonRectangleSideRefinement M)
    (P : Fin (nx + 2) → Fin (ny + 2) → V)
    (hP : Function.Injective (fun z : Fin (nx + 2) × Fin (ny + 2) => P z.1 z.2))
    {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy)
    (hw : ∀ i, (M.cells i).width = hx) (hh : ∀ i, (M.cells i).height = hy)
    (hcorner : ∀ i j q, (M.cells (i, j)).vertex q =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] q) :
    have hxcount : nx ≠ 0 := by
      have hmin : 4 * r ≤ k * (4 * r) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hS := stokesQ1P0CartesianOutletSchur_posDef_rectangular
      hxcount hny M R P hP hxpos hypos hw hh hcorner
    have hQ : (stokesQ1P0CartesianRectangularMass nx ny hx hy).PosDef :=
      Matrix.PosDef.one.smul (mul_pos hxpos hypos)
    ∃ i : Fin (Fintype.card (RectCells nx ny)),
      i.val + (k - 1) = Fintype.card (RectCells nx ny) ∧
      0 < pencilEigenvalues hS.1 hQ i ∧ pencilEigenvalues hS.1 hQ i ≤ 3 / (r : ℝ) ^ 2 := by
  intro hxcount hS hQ
  let A := stokesQ1P0CartesianOutletVelocity M P
  let B := stokesQ1P0CartesianOutletDivergence M P
  let S := stokesPressureSchur A B
  let Q := stokesQ1P0CartesianRectangularMass nx ny hx hy
  obtain ⟨E, hE, henv⟩ := exists_q1p0SquareTentEnvelopeSubspace hgrid (by omega) hr
  let L := rectangularColumnEnvelope nx ny
  let U := E.map L
  let eu := Submodule.equivMapOfInjective L (rectangularColumnEnvelope_injective nx ny) E
  have hdim : Module.finrank ℝ U = k - 1 := eu.finrank_eq.symm.trans hE
  have hcard : k - 1 ≤ Fintype.card (RectCells nx ny) := by
    have hd := Submodule.finrank_le U
    rw [hdim] at hd
    simpa [Module.finrank_pi_fintype] using hd
  let i : Fin (Fintype.card (RectCells nx ny)) :=
    ⟨Fintype.card (RectCells nx ny) - (k - 1), by omega⟩
  refine ⟨i, by dsimp [i]; omega, ?_, (isLeast_pencilEigenvalues hS.1 hQ i).2 ?_⟩
  · have hs : pencilEigenvalues hS.1 hQ i ∈ pencilSpectrum S Q := by
      rw [pencilSpectrum_eq_range_pencilEigenvalues hS.1 hQ]
      exact ⟨i, rfl⟩
    obtain ⟨v, hv⟩ := (mem_pencilSpectrum_iff_exists S Q _).mp hs
    have ha : 0 < v ⬝ᵥ (S *ᵥ v) := by simpa only [star_trivial] using hS.dotProduct_mulVec_pos hv.1
    have hb : 0 < v ⬝ᵥ (Q *ᵥ v) := by simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hv.1
    rw [hv.2, dotProduct_smul, smul_eq_mul] at ha
    exact pos_of_mul_pos_left ha hb.le
  · refine ⟨U, ?_, ?_⟩
    · change Module.finrank ℝ U = Fintype.card (RectCells nx ny) - i.val
      rw [hdim]
      dsimp [i]
      omega
    intro p hp hp₀
    obtain ⟨f, hf, rfl⟩ : ∃ f ∈ E, L f = p := hp
    let p := q1p0CartesianColumnEnvelopePressure (ny := ny) f
    obtain ⟨hf₀, _, hjump⟩ := henv f hf
    have hmass : p ⬝ᵥ (Q *ᵥ p) = (hx * hy * ((ny : ℝ) + 1)) * ∑ i, (f i) ^ 2 :=
      rectangularColumnEnvelope_mass hx hy f
    have hpQ : 0 < p ⬝ᵥ (Q *ᵥ p) := by
      change p ≠ 0 at hp₀
      simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hp₀
    change (p ⬝ᵥ (S *ᵥ p)) / (p ⬝ᵥ (Q *ᵥ p)) ≤ 3 / (r : ℝ) ^ 2
    rw [div_le_iff₀ hpQ, hmass]
    calc
      _ ≤ ((3 / 2 : ℝ) * (hx * hy * ((ny : ℝ) + 1))) *
          ∑ i : Fin nx, (f i.castSucc - f i.succ) ^ 2 :=
        stokesQ1P0CartesianOutletEnvelope_schur_le_rectangular
          M R P hP hxpos hypos hw hh hcorner f hf₀
      _ ≤ ((3 / 2 : ℝ) * (hx * hy * ((ny : ℝ) + 1))) *
          ((2 / (r : ℝ) ^ 2) * ∑ i, (f i) ^ 2) :=
        mul_le_mul_of_nonneg_left hjump (by positivity)
      _ = _ := by ring

end

end ElmanSilvesterWathen.Chapter03
