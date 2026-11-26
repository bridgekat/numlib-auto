/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.DrivenCavityReflection
import NumlibSurface.ElmanSilvesterWathen.Chapter07.SquarePoissonRegularity

/-! # Even volume extension across the vertical center of the unit square -/

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter03 Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1
local notation "D" => rectangularCavity (1 / 2) 1
local notation "μG" => volume.restrict (G : Set V)
local notation "μD" => volume.restrict (D : Set V)

private def squareMidlineReflection (x : V) : V :=
  cavityReflection x + planeVector 1 0

private theorem squareMidlineReflection_coords (x : V) :
    squareMidlineReflection x 0 = 1 - x 0 ∧ squareMidlineReflection x 1 = x 1 := by
  obtain ⟨h₀, h₁⟩ := cavityReflection_coordinates x
  simp only [squareMidlineReflection, PiLp.add_apply, h₀, h₁, planeVector_zero_coord,
    planeVector_one_coord, add_zero, and_true]
  ring

private theorem squareMidlineReflection_involutive : Function.Involutive squareMidlineReflection :=
  fun x => by
    apply PiLp.ext
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [(squareMidlineReflection_coords _).1]
      ring
    · simp only [(squareMidlineReflection_coords _).2]

private theorem squareMidlineReflection_measurableEmbedding :
    MeasurableEmbedding squareMidlineReflection :=
  ((AffineIsometryEquiv.vaddConst ℝ (planeVector 1 0)).toHomeomorph.measurableEmbedding).comp
    cavityReflection.toHomeomorph.measurableEmbedding

private theorem squareMidlineReflection_preserving :
    MeasurePreserving squareMidlineReflection μG μG := by
  have hp : MeasurePreserving squareMidlineReflection volume volume :=
    (measurePreserving_add_right volume (planeVector 1 0)).comp cavityReflection.measurePreserving
  have he : squareMidlineReflection ⁻¹' (G : Set V) = (G : Set V) := by
    ext x
    change (_ ∈ Ioo (0 : ℝ) 1 ∧ _ ∈ Ioo (0 : ℝ) 1) ↔
      (x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1)
    rw [(squareMidlineReflection_coords x).1, (squareMidlineReflection_coords x).2]
    simp only [mem_Ioo]
    constructor <;> rintro ⟨⟨h₀, h₁⟩, hy⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, hy⟩
  simpa only [he] using hp.restrict_preimage_emb squareMidlineReflection_measurableEmbedding
    (G : Set V)

private def squareReflectionL2 : poissonL2 G →ₗᵢ[ℝ] poissonL2 G :=
  Lp.compMeasurePreservingₗᵢ ℝ squareMidlineReflection squareMidlineReflection_preserving

private theorem squareReflectionL2_rep (f : poissonL2 G) :
    (squareReflectionL2 f : V → ℝ) =ᵐ[μG] fun x => f (squareMidlineReflection x) :=
  Lp.coeFn_compMeasurePreserving f squareMidlineReflection_preserving

private theorem squareReflectionL2_involutive : Function.Involutive squareReflectionL2 := by
  intro f
  apply Lp.ext
  refine (squareReflectionL2_rep _).trans ?_
  filter_upwards [squareMidlineReflection_preserving.quasiMeasurePreserving.ae
    (squareReflectionL2_rep f)] with x hx
  exact hx.trans (congrArg f (squareMidlineReflection_involutive x))

/-- The mixed-boundary rectangle is the left half of the full Dirichlet square. -/
theorem outflowHalfSquare_le : D ≤ G := by
  intro x hx
  change (x 0 ∈ Ioo (0 : ℝ) (1 / 2)) ∧ x 1 ∈ Ioo (0 : ℝ) 1 at hx
  exact ⟨⟨hx.1.1, hx.1.2.trans (by norm_num)⟩, hx.2⟩

/-- Restriction of square volume data to the physical half rectangle. -/
def outflowHalfSquareVolumeRestriction : poissonL2 G →L[ℝ] poissonL2 D :=
  Lp.monoMeasureL (Measure.restrict_mono outflowHalfSquare_le le_rfl)

private theorem halfZeroExtension_memLp (f : poissonL2 D) :
    MemLp ((D : Set V).indicator f) 2 μG := by
  rw [memLp_indicator_iff_restrict (D).isOpen.measurableSet.nullMeasurableSet,
    Measure.restrict_restrict (D).isOpen.measurableSet, inter_eq_left.mpr outflowHalfSquare_le]
  exact Lp.memLp f

private def halfZeroExtension (f : poissonL2 D) : poissonL2 G :=
  (halfZeroExtension_memLp f).toLp ((D : Set V).indicator f)

private theorem norm_halfZeroExtension (f : poissonL2 D) :
    ‖halfZeroExtension f‖ = ‖f‖ := by
  rw [halfZeroExtension, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict
    (D).isOpen.measurableSet.nullMeasurableSet, Measure.restrict_restrict (D).isOpen.measurableSet,
    inter_eq_left.mpr outflowHalfSquare_le, Lp.norm_def]

private def halfEvenExtension (f : poissonL2 D) : poissonL2 G :=
  halfZeroExtension f + squareReflectionL2 (halfZeroExtension f)

private theorem halfEvenExtension_symmetric (f : poissonL2 D) :
    squareReflectionL2 (halfEvenExtension f) = halfEvenExtension f := by
  rw [halfEvenExtension, map_add, squareReflectionL2_involutive, add_comm]

private theorem halfEvenExtension_restrict (f : poissonL2 D) :
    outflowHalfSquareVolumeRestriction (halfEvenExtension f) = f := by
  let e := halfZeroExtension f
  let R := squareReflectionL2
  have hz : (e : V → ℝ) =ᵐ[μG] (D : Set V).indicator f :=
    (halfZeroExtension_memLp f).coeFn_toLp
  have hμ : μD ≤ μG := Measure.restrict_mono outflowHalfSquare_le le_rfl
  apply Lp.ext
  refine (Lp.coeFn_monoMeasureL hμ (e + R e)).trans ?_
  filter_upwards [ae_mono hμ (Lp.coeFn_add e (R e)), ae_mono hμ hz,
    ae_mono hμ (squareReflectionL2_rep e),
    ae_mono hμ (squareMidlineReflection_preserving.quasiMeasurePreserving.ae hz),
    ae_restrict_mem (D).isOpen.measurableSet] with x hsum hl hr hre hx
  have hx' : squareMidlineReflection x ∉ (D : Set V) := by
    intro h
    have hx₀ : x 0 < (1 : ℝ) / 2 := hx.1.2
    have hr₀ : squareMidlineReflection x 0 < (1 : ℝ) / 2 := h.1.2
    rw [(squareMidlineReflection_coords x).1] at hr₀
    linarith
  rw [hsum, Pi.add_apply, hl]
  change _ + squareReflectionL2 e x = _
  rw [hr, hre, Set.indicator_of_mem hx, Set.indicator_of_notMem hx', add_zero]

private theorem squareReflectionL2_sine (j : ℕ × ℕ) :
    squareReflectionL2 (poissonSquareSineBasis j) =
      (-1 : ℝ) ^ j.1 • poissonSquareSineBasis j := by
  rw [poissonSquareSineBasis_apply]
  apply Lp.ext
  refine (squareReflectionL2_rep _).trans ?_
  filter_upwards [squareMidlineReflection_preserving.quasiMeasurePreserving.ae
    (poissonSquareModeLp_ae_eq false false j), poissonSquareModeLp_ae_eq false false j,
    Lp.coeFn_smul ((-1 : ℝ) ^ j.1) (poissonSquareModeLp false false j)] with x hr hx hs
  rw [hr, hs, Pi.smul_apply, smul_eq_mul, hx]
  simp only [poissonSquareMode, poissonSquareAxisMode, Bool.false_eq_true, ite_false, sinUnitFun,
    (squareMidlineReflection_coords x).1, (squareMidlineReflection_coords x).2]
  rw [show ((j.1 : ℝ) + 1) * Real.pi * (1 - x 0) =
    ((j.1 + 1 : ℕ) : ℝ) * Real.pi - ((j.1 : ℝ) + 1) * Real.pi * x 0 by push_cast; ring,
    Real.sin_nat_mul_pi_sub, pow_succ]
  ring

/-- Every half-rectangle volume load extends evenly to the unit square.
The coefficients with odd horizontal index vanish, so only modes with
zero normal derivative at the outlet contribute to the reflected solve. -/
theorem outflowHalfSquare_even_volume_extension (f : poissonL2 D) :
    ∃ g : poissonL2 G, outflowHalfSquareVolumeRestriction g = f ∧ ‖g‖ ≤ 2 * ‖f‖ ∧
      ∀ j : ℕ × ℕ, Odd j.1 → poissonSquareSineBasis.repr g j = 0 := by
  let g := halfEvenExtension f
  refine ⟨g, halfEvenExtension_restrict f, ?_, fun j hj => ?_⟩
  · change ‖halfZeroExtension f + squareReflectionL2 (halfZeroExtension f)‖ ≤ _
    apply (norm_add_le _ _).trans_eq
    rw [squareReflectionL2.norm_map, norm_halfZeroExtension, two_mul]
  · rw [poissonSquareSineBasis.repr_apply_apply]
    have h := squareReflectionL2.inner_map_map (poissonSquareSineBasis j) g
    rw [squareReflectionL2_sine, hj.neg_one_pow, halfEvenExtension_symmetric,
      real_inner_smul_left, neg_one_mul] at h
    linarith

end

end ElmanSilvesterWathen.Chapter07
