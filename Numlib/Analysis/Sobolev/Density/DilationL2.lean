/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Density.Dilation

/-!
# Pullback of physical $L^2$ fields under Euclidean dilation
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "μ[" Ω "]" => Measure.restrict (volume : Measure V) (Ω : Set V)
local notation "Z[" Ω "]" => Lp ℝ 2 (Measure.restrict (volume : Measure V) (Ω : Set V))
local notation "dilate[" hL "," Ω "]" =>
  affinePreimage (EuclideanSpace.dilationEquiv (d := d) hL) 0 Ω

namespace MeasureTheory.Lp

variable {L : ℝ} (hL : L ≠ 0)

private def dilationAux {Ω : Opens V} (u : Z[Ω]) : Z[dilate[hL,Ω]] :=
  (memLp_comp_affine (μ := (volume : Measure V)) (EuclideanSpace.dilationEquiv (d := d) hL) 0
    Ω.isOpen.measurableSet (Lp.memLp u)).toLp
      (fun x => u (EuclideanSpace.dilationEquiv hL x + 0))

private theorem coeFn_dilationAux {Ω : Opens V} (u : Z[Ω]) :
    dilationAux hL u =ᵐ[μ[dilate[hL,Ω]]] fun x => u (L • x) := by
  have h : dilationAux hL u =ᵐ[μ[dilate[hL,Ω]]]
      fun x => u (EuclideanSpace.dilationEquiv hL x + 0) :=
    (memLp_comp_affine (μ := (volume : Measure V))
      (EuclideanSpace.dilationEquiv (d := d) hL) 0 Ω.isOpen.measurableSet (Lp.memLp u)).coeFn_toLp
  filter_upwards [h] with x hx
  rw [hx, EuclideanSpace.dilationEquiv_apply, add_zero]

private theorem ae_dilation {Ω : Opens V} {P : V → Prop} (h : ∀ᵐ x ∂μ[Ω], P x) :
    ∀ᵐ x ∂μ[dilate[hL,Ω]], P (L • x) := by
  have hmap := isDiffeoOnWithBoundedJacobian_affine (EuclideanSpace.dilationEquiv (d := d) hL) 0 Ω
  simpa only [EuclideanSpace.dilationEquiv_apply, add_zero] using
    (hmap.ae_comp_restrict (Ω' := dilate[hL,Ω]) (P := P) h)

private def dilationLinear {Ω : Opens V} (hL : L ≠ 0) : Z[Ω] →ₗ[ℝ] Z[dilate[hL,Ω]] where
  toFun := dilationAux hL
  map_add' u v := Lp.ext (by
    filter_upwards [coeFn_dilationAux hL (u + v), coeFn_dilationAux hL u,
      coeFn_dilationAux hL v, coeFn_add (dilationAux hL u) (dilationAux hL v),
      ae_dilation hL (coeFn_add u v)] with x huv hu hv hsum horiginal
    change dilationAux hL (u + v) x = (dilationAux hL u + dilationAux hL v) x
    simpa only [huv, hsum, Pi.add_apply, hu, hv] using horiginal)
  map_smul' a u := Lp.ext (by
    filter_upwards [coeFn_dilationAux hL (a • u), coeFn_dilationAux hL u,
      coeFn_smul a (dilationAux hL u), ae_dilation hL (coeFn_smul a u)]
      with x hau hu hscaled horiginal
    change dilationAux hL (a • u) x = (a • dilationAux hL u) x
    simpa only [hau, hscaled, Pi.smul_apply, hu] using horiginal)

private theorem norm_dilationAux {Ω : Opens V} (u : Z[Ω]) :
    ‖dilationAux hL u‖ = ((ENNReal.ofReal ((|L| ^ d)⁻¹)) ^ ((1 / (2 : ℝ≥0∞)).toReal)).toReal *
      ‖u‖ := by
  have h := eLpNorm_comp_affine (μ := (volume : Measure V))
    (EuclideanSpace.dilationEquiv (d := d) hL) 0 Ω.isOpen.measurableSet (u : V → ℝ) 2
  rw [EuclideanSpace.det_dilationEquiv, abs_inv, abs_pow] at h
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_dilationAux hL u), ← ENNReal.toReal_mul]
  congr 1
  have hset : (dilate[hL,Ω] : Set V) = (fun x : V => L • x) ⁻¹' (Ω : Set V) := by
    ext x
    simp [affinePreimage]
  simpa only [EuclideanSpace.dilationEquiv_apply, add_zero, hset] using h

/-- The continuous pullback of a physical $L^2$ function under dilation. -/
def dilationL2 {Ω : Opens V} (hL : L ≠ 0) : Z[Ω] →L[ℝ] Z[dilate[hL,Ω]] :=
  (dilationLinear hL).mkContinuous _ (fun u => (norm_dilationAux hL u).le)

/-- The physical $L^2$ pullback acts by composition almost everywhere. -/
theorem coeFn_dilationL2 {Ω : Opens V} (u : Z[Ω]) :
    dilationL2 hL u =ᵐ[μ[dilate[hL,Ω]]] fun x => u (L • x) :=
  coeFn_dilationAux hL u

end MeasureTheory.Lp
end
