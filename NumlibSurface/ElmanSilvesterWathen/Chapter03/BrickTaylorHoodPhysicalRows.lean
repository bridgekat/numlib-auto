/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodMoments
import Numlib.MeasureTheory.Integral.AxisBox

/-! # Physical divergence pairing on a unit Taylor–Hood brick -/

namespace ElmanSilvesterWathen.Chapter03

open EuclideanSpace MeasureTheory Polynomial Set

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The tensor-product quadratic velocity shape on the unit brick. -/
def stokesUnitBrickQ2Shape (a : Fin 3 → Fin 3) (x : V) : ℝ :=
  ∏ i, (stokesUnitP2Polynomial (a i)).eval (x i)

/-- The trilinear pressure shape on the unit brick. -/
def stokesUnitBrickQ1Shape (b : Fin 3 → Fin 2) (x : V) : ℝ :=
  ∏ i, (stokesUnitP1Polynomial (b i)).eval (x i)

private theorem stokesUnitBrickQ2Shape_partial (a : Fin 3 → Fin 3) (x : V) (j : Fin 3) :
    fderiv ℝ (stokesUnitBrickQ2Shape a) x (EuclideanSpace.single j 1) =
      (stokesUnitP2Polynomial (a j)).derivative.eval (x j) *
        ∏ i ∈ Finset.univ.erase j, (stokesUnitP2Polynomial (a i)).eval (x i) := by
  let L (i : Fin 3) : V →L[ℝ] ℝ :=
    (stokesUnitP2Polynomial (a i)).derivative.eval (x i) • EuclideanSpace.proj i
  have hL (i : Fin 3) : HasFDerivAt
      (fun z : V => (stokesUnitP2Polynomial (a i)).eval (z i)) (L i) x := by
    let P : V →L[ℝ] ℝ := EuclideanSpace.proj i
    exact ((stokesUnitP2Polynomial (a i)).hasDerivAt (P x)).comp_hasFDerivAt x P.hasFDerivAt
  have hd := HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ => hL i)
  change HasFDerivAt (stokesUnitBrickQ2Shape a) _ x at hd
  rw [hd.fderiv, sum_apply, Finset.sum_eq_single j]
  · simp [L, mul_comm]
  · intro i _ hi
    simp [L, hi]
  · simp

/-- The physical derivative row on the Cartesian unit brick is the interval
velocity derivative moment times the two tangential pressure moments. -/
theorem stokesUnitBrickQ2Q1Pairing (a : Fin 3 → Fin 3) (b : Fin 3 → Fin 2) (j : Fin 3) :
    (∫ x in (axisBox (d := 3) (fun _ => 0) (fun _ => 1) : Set V),
      fderiv ℝ (stokesUnitBrickQ2Shape a) x (EuclideanSpace.single j 1) *
        stokesUnitBrickQ1Shape b x) =
      (stokesUnitP2P1Derivative (a j) (b j) / 6) *
        ∏ i ∈ Finset.univ.erase j, stokesUnitP2P1Mass (a i) (b i) / 6 := by
  classical
  let f (i : Fin 3) (t : ℝ) : ℝ := (if i = j then
      (stokesUnitP2Polynomial (a i)).derivative.eval t else (stokesUnitP2Polynomial (a i)).eval t) *
    (stokesUnitP1Polynomial (b i)).eval t
  have hf (x : V) : fderiv ℝ (stokesUnitBrickQ2Shape a) x (EuclideanSpace.single j 1) *
      stokesUnitBrickQ1Shape b x = ∏ i, f i (x i) := by
    have hprod : (∏ i, f i (x i)) =
        (∏ i, if i = j then (stokesUnitP2Polynomial (a i)).derivative.eval (x i)
          else (stokesUnitP2Polynomial (a i)).eval (x i)) * stokesUnitBrickQ1Shape b x := by
      exact Finset.prod_mul_distrib
    rw [hprod, stokesUnitBrickQ2Shape_partial,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    simp only [eq_self, ite_true]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [ite_eq_right (Finset.mem_erase.mp hi).1]
  simp_rw [hf]
  rw [integral_axisBox_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · simpa only [f, eq_self, ite_true] using stokesUnitP2P1Derivative_integral (a j) (b j)
  · refine Finset.prod_congr rfl fun i hi => ?_
    simpa only [f, ite_eq_right (Finset.mem_erase.mp hi).1] using
      stokesUnitP2P1Mass_integral (a i) (b i)

end
end ElmanSilvesterWathen.Chapter03
