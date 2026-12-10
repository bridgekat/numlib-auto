/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementAveragingFluxBound
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementFluxOverlap

/-!
# Elman, Silvester and Wathen, Chapter 3: Total energy of the flux correction coefficients

This module accompanies Chapter 3 of [elman2014finite]. The squared normal correction coefficients
are bounded by the total squared fine-cell derivative bounds with a constant depending only on the
aspect cap.
-/

open EuclideanSpace MeasureTheory TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)

local notation "Pairs" => (stokesRectangleOrientedMacroelementPairs A)
local notation "Sides" => stokesRectangleMacroelementPairSides

set_option maxHeartbeats 2500000 in
-- Each coefficient has a side sum, and the patches and oriented interfaces have independent
-- overlaps.
/-- The squared normal correction coefficients are bounded by the
total squared fine-cell derivative bounds with a constant depending
only on the aspect cap. -/
theorem stokesRectangleAveraging_coefficients_energy_le
    (nodes : StokesRectangleMacroelementNodes A)
    (refs : ∀ j, StokesRectangleMacroelementReference (id : Fin 4 → Fin 4) (fun a => a + 1) A j)
    (f : Fin 2 → V → ℝ) (hf : ∀ a, ContDiff ℝ 1 (f a))
    (hz : ∀ a e, e ∈ poissonRectangleDirichletSides M R →
      Set.EqOn (f a) 0 ((M.cells e.1).edge e.2))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ) (G : I → ℝ)
    (hG : ∀ i (a b : Fin 2), Real.sqrt (∫ x in ((M.cells i).cell : Set V),
      (fderiv ℝ (f b) x (EuclideanSpace.single a 1)) ^ 2) ≤ G i) :
    let g := fun a => poissonRectangleAveragingData M (poissonRectangleDirichletSides M R) (f a)
    let δ := fun p : Pairs => stokesRectanglePairFlux A f p.val.1 p.val.2 -
      stokesRectangleNodalPairFlux A p.val.1 p.val.2 g
    (∑ p : Pairs, (δ p / poissonRectangleInterfaceHatIntegral
      M R (Sides A p.val.1 p.val.2) (nodes p).vertex) ^ 2) ≤
        256 * (16 * ρ ^ 4 * Real.sqrt ρ) ^ 2 * ∑ i, G i ^ 2 := by
  classical
  let g := fun a => poissonRectangleAveragingData M (poissonRectangleDirichletSides M R) (f a)
  let δ (p : Pairs) := stokesRectanglePairFlux A f p.val.1 p.val.2 -
    stokesRectangleNodalPairFlux A p.val.1 p.val.2 g
  let F (p : Pairs) := Sides A p.val.1 p.val.2
  let coef (p : Pairs) := δ p / poissonRectangleInterfaceHatIntegral M R (F p) (nodes p).vertex
  let K := 16 * ρ ^ 4 * Real.sqrt ρ
  let P (i : I) := ∑ j ∈ poissonRectangleVertexPatch M i, G j ^ 2
  have hP (i : I) : 0 ≤ P i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hcard (p : Pairs) : (F p).card ≤ 4 := by
    refine ((nodes p).card_pairSides_le A).trans ?_
    have h := Fintype.card_congr (refs p.val.1).cells
    simp only [Fintype.card_fin, Fintype.card_coe] at h
    exact h.ge
  have hloc (p : Pairs) : coef p ^ 2 ≤ (4 * K ^ 2) * ∑ e ∈ F p, P e.1 := by
    have haBound : ‖coef p‖ ≤ K * ∑ e ∈ F p, Real.sqrt (P e.1) :=
      stokesRectangleAveragingPairFluxDefect_div_le A (nodes p) (refs p.val.1) f hf hz hρ ha G hG
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK
      (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))).mpr haBound
    rw [Real.norm_eq_abs, sq_abs, mul_pow] at hsq
    have hcs : (∑ e ∈ F p, Real.sqrt (P e.1)) ^ 2 ≤
        ((F p).card : ℝ) * ∑ e ∈ F p, P e.1 := by
      simpa [Real.sq_sqrt (hP _)] using
        Finset.sum_mul_sq_le_sq_mul_sq (F p) (fun _ => (1 : ℝ)) (fun e => Real.sqrt (P e.1))
    have hn : 0 ≤ (∑ e ∈ F p, P e.1) := Finset.sum_nonneg fun e _ => hP e.1
    have hc := mul_le_mul_of_nonneg_right (show ((F p).card : ℝ) ≤ 4 by exact_mod_cast hcard p) hn
    exact hsq.trans ((mul_le_mul_of_nonneg_left (hcs.trans hc) (sq_nonneg K)).trans_eq (by ring))
  change (∑ p : Pairs, coef p ^ 2) ≤ (256 * K ^ 2) * ∑ i, G i ^ 2
  have htotal : (∑ p : Pairs, ∑ e ∈ F p, P e.1) ≤ 64 * ∑ i, G i ^ 2 := by
    calc
      _ ≤ ∑ e : I × Fin 4, P e.1 :=
        stokesRectangleOrientedMacroelementPairs_sum_le A _ (fun e => hP e.1)
      _ = 4 * ∑ i, P i := by
        rw [Fintype.sum_prod_type' (fun i (_ : Fin 4) => P i), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
      _ ≤ 4 * (16 * ∑ i, G i ^ 2) := mul_le_mul_of_nonneg_left
        (poissonRectangle_vertexPatch_energy_sum_le M _ (fun _ => sq_nonneg _)) (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ ∑ p : Pairs, (4 * K ^ 2) * ∑ e ∈ F p, P e.1 := Finset.sum_le_sum fun p _ => hloc p
    _ = (4 * K ^ 2) * ∑ p : Pairs, ∑ e ∈ F p, P e.1 := by rw [Finset.mul_sum]
    _ ≤ (4 * K ^ 2) * (64 * ∑ i, G i ^ 2) := mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = _ := by ring

end
end ElmanSilvesterWathen.Chapter03
