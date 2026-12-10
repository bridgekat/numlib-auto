/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementCorrectionNorm
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementCoefficientEnergy
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularAveragingH1

/-!
# Elman, Silvester and Wathen, Chapter 3: Norm stability of the conservative velocity transfer

This module accompanies Chapter 3 of [elman2014finite]. The conservative rectangular interpolant
uses the vertex averages followed by the normal corrections on macroelement interfaces.
-/

open EuclideanSpace MeasureTheory SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

/-- The conservative rectangular interpolant uses the vertex averages
followed by the normal corrections on macroelement interfaces. -/
def stokesRectangleConservativeVelocityInterpolant
    {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J]
    {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
    (A : StokesRectangleMacroelementPartition (J := J) M R)
    (nodes : StokesRectangleMacroelementNodes A) (f : Fin 2 → V → ℝ) : StokesVelocity Ω :=
  WithLp.toLp 2 fun a => M.q1Interp (stokesRectangleConservativeNodalData A nodes f
    (fun k => poissonRectangleAveragingData M (poissonRectangleDirichletSides M R) (f k)) a)

set_option maxHeartbeats 5500000 in
-- Mesh-local restrictions, macroelement interface coefficients, and the vector Sobolev norm all
-- occur.
/-- The conservative fitted rectangular interpolant is uniformly
bounded in (H^1) on the smooth full-Dirichlet fields, with a constant
depending only on the aspect cap. -/
theorem exists_stokesRectangleConservativeVelocityInterpolant_norm_le
    (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ K > 0, ∀ {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J] [Nonempty I]
      {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
      (A : StokesRectangleMacroelementPartition (J := J) M R)
      (nodes : StokesRectangleMacroelementNodes A)
      (_refs : ∀ j, StokesRectangleMacroelementReference (id : Fin 4 → Fin 4) (fun a => a + 1) A j)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (_hh : M.meshSize ≤ 1)
      (u : StokesVelocity Ω) {f : Fin 2 → V → ℝ} (_hf : ∀ a, ContDiff ℝ 1 (f a))
      (_hu : ∀ a, fn (u a) =ᵐ[volume.restrict (Ω : Set V)] f a)
      (_hz : ∀ a e, e ∈ poissonRectangleDirichletSides M R →
        Set.EqOn (f a) 0 ((M.cells e.1).edge e.2)),
      ‖stokesRectangleConservativeVelocityInterpolant A nodes f‖ ≤ K * ‖u‖ := by
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  obtain ⟨K₀, hK₀, hAvg⟩ :=
    exists_poissonRectangleAveragingInterpolant_H1_norm_le ρ 1 hρ₀ zero_le_one
  let Kc₀ := 8 * (4 + (8 / 3) * ρ) * (256 * (16 * ρ ^ 4 * Real.sqrt ρ) ^ 2)
  let Kc := Real.sqrt Kc₀
  have hKc₀ : 0 ≤ Kc₀ := by dsimp only [Kc₀]; positivity
  have hKc : 0 ≤ Kc := Real.sqrt_nonneg _
  refine ⟨2 * (K₀ + Kc), by positivity, ?_⟩
  intro Ω I J _ _ _ _ M R A nodes refs ha hh u f hf hu hz
  let S := poissonRectangleDirichletSides M R
  let g := fun a => poissonRectangleAveragingData M S (f a)
  let Pairs := (stokesRectangleOrientedMacroelementPairs A : Type _)
  let F (p : Pairs) := stokesRectangleMacroelementPairSides A p.val.1 p.val.2
  let δ (p : Pairs) := stokesRectanglePairFlux A f p.val.1 p.val.2 -
    stokesRectangleNodalPairFlux A p.val.1 p.val.2 g
  let ucell (i : I) (a : Fin 2) := restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume
    (M.cell_le i) (u a)
  let G (i : I) := Real.sqrt (∑ a : Fin 2, gradNorm (ucell i a) ^ 2)
  have hG (i : I) (a b : Fin 2) : Real.sqrt (∫ x in ((M.cells i).cell : Set V),
      (fderiv ℝ (f b) x (EuclideanSpace.single a 1)) ^ 2) ≤ G i := by
    have hrep : fn (ucell i b) =ᵐ[volume.restrict ((M.cells i).cell : Set V)] f b :=
      (fn_restrictL (M.cell_le i) (u b)).trans
        ((hu b).filter_mono (ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl)))
    apply (poissonRectangle_classicalPartial_norm_le_gradNorm _ _ (hf b) hrep a).trans
    apply (sq_le_sq₀ (gradNorm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.single_le_sum (f := fun a => gradNorm (ucell i a) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ b)
  have hGs : (∑ i, G i ^ 2) ≤ ‖u‖ ^ 2 := by
    change (∑ i, Real.sqrt (∑ a : Fin 2, gradNorm (ucell i a) ^ 2) ^ 2) ≤ _
    simp only [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Finset.sum_comm]
    exact Finset.sum_le_sum fun a _ => (poissonRectanglePartition_gradNorm_sq_sum
      M.toPoissonRectanglePartition (u a)).le.trans
        ((sq_le_sq₀ (gradNorm_nonneg _) (norm_nonneg _)).mpr (gradNorm_le_norm (u a)))
  have hU (a : Fin 2) : ‖u a‖ ≤ ‖u‖ := by
    rw [PiLp.norm_eq_of_L2]
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.single_le_sum (f := fun a => ‖u a‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)
  have hCorr (a : Fin 2) : ‖∑ p : Pairs, δ p • M.q1Interp ((nodes p).nodalData a)‖ ≤ Kc * ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hKc (norm_nonneg _))).mp
    have hc := stokesRectangleCorrectionSum_norm_sq_le A nodes δ a hρ₀ ha hh
    have hcoeff := stokesRectangleAveraging_coefficients_energy_le A nodes refs f hf hz hρ ha G hG
    rw [mul_pow, show Kc ^ 2 = Kc₀ from Real.sq_sqrt hKc₀]
    calc
      _ ≤ 8 * (4 + (8 / 3) * ρ) * ∑ p : Pairs,
          (δ p / poissonRectangleInterfaceHatIntegral M R (F p) (nodes p).vertex) ^ 2 := hc
      _ ≤ 8 * (4 + (8 / 3) * ρ) * (256 * (16 * ρ ^ 4 * Real.sqrt ρ) ^ 2 * ∑ i, G i ^ 2) :=
        mul_le_mul_of_nonneg_left hcoeff (by positivity)
      _ = Kc₀ * ∑ i, G i ^ 2 := by dsimp only [Kc₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hGs hKc₀
  let v := stokesRectangleConservativeVelocityInterpolant A nodes f
  have hv (a : Fin 2) : v a = M.q1Interp (g a) +
      ∑ p : Pairs, δ p • M.q1Interp ((nodes p).nodalData a) := by
    let Fa : (Fin 2 → V → ℝ) →ₗ[ℝ] H[Ω] := M.q1InterpLinear.comp (LinearMap.proj a)
    change Fa (g + ∑ p : Pairs, δ p • (nodes p).nodalData) = _
    rw [map_add, map_sum]
    simp only [map_smul]
    rfl
  have hvnorm (a : Fin 2) : ‖v a‖ ≤ (K₀ + Kc) * ‖u‖ := by
    rw [hv a]
    have h := hAvg M R (u a) (hf a) (hu a) (hz a) ha (fun i => (M.size_le_meshSize i).trans hh)
    exact ((norm_add_le _ _).trans (add_le_add
      (h.trans (mul_le_mul_of_nonneg_left (hU a) hK₀.le)) (hCorr a))).trans_eq (by ring)
  change ‖v‖ ≤ (2 * (K₀ + Kc)) * ‖u‖
  have hnon : 0 ≤ (K₀ + Kc) * ‖u‖ := mul_nonneg (add_nonneg hK₀.le hKc) (norm_nonneg _)
  have hbound : 0 ≤ (2 * (K₀ + Kc)) * ‖u‖ :=
    mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hK₀.le hKc)) (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) hbound).mp
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg ‖v a‖)]
  calc
    _ ≤ ∑ _ : Fin 2, ((K₀ + Kc) * ‖u‖) ^ 2 :=
      Finset.sum_le_sum fun a _ => (sq_le_sq₀ (norm_nonneg _) hnon).mpr (hvnorm a)
    _ = 2 * ((K₀ + Kc) * ‖u‖) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    _ ≤ _ := by nlinarith only [sq_nonneg ((K₀ + Kc) * ‖u‖)]

end
end ElmanSilvesterWathen.Chapter03
