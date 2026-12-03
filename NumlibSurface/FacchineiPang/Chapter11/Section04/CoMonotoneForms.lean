/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Affine
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Bounds
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.CoMonotoneForms

/-!
# Co-monotone implicit complementarity examples
-/

open Set
open Complementarity Complementarity.InteriorPoint
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter11

variable {ι Z : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "E" => V × V × Z

/-- Proposition 11.4.18(a) of [facchinei2003finite]. -/
theorem proposition_11_4_18_a [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {f : V × Z → V} {g : V × Z → Z}
    (hm : ∀ p q : V × Z, p.1 ∈ nonnegOrthant ι → q.1 ∈ nonnegOrthant ι →
      0 ≤ ⟪p.1 - q.1, f p - f q⟫ + ⟪p.2 - q.2, g p - g q⟫) :
    IsCoMonotoneOn
      (fun p : E => WithLp.toLp 2 (f (p.1, p.2.2) - p.2.1, g (p.1, p.2.2))) (nonnegPairs ι) := by
  apply (isCoMonotoneOn_of_monotone_mixedGraph hm).mono
  exact fun _ hp => ⟨hp.1, mem_univ _⟩

/-- Proposition 11.4.18(b) of [facchinei2003finite]. -/
theorem proposition_11_4_18_b [TopologicalSpace Z] {F G : Z → V}
    (hm : ∀ z z', 0 ≤ ⟪F z - F z', G z - G z'⟫) :
    IsCoMonotoneOn (fun p : E => WithLp.toLp 2 (p.1 - F p.2.2, p.2.1 - G p.2.2)) univ :=
  isCoMonotoneOn_of_jointlyMonotone hm

section Affine

variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Proposition 11.4.18(c) of [facchinei2003finite]. Eliminating the
nonsingular free block leaves a column-monotone pair. -/
theorem proposition_11_4_18_c
    (A₁ B₁ : (ι → ℝ) →ₗ[ℝ] Z) (A₂ B₂ : (ι → ℝ) →ₗ[ℝ] V)
    (C₁ : Z ≃ₗ[ℝ] Z) (C₂ : Z →ₗ[ℝ] V) (q₁ : Z) (q₂ : V)
    (hm : IsColumnMonotonePair
      (A₂ - C₂.comp (C₁.symm.toLinearMap.comp A₁))
      (B₂ - C₂.comp (C₁.symm.toLinearMap.comp B₁))) :
    IsCoMonotoneOn
      (fun p : E => WithLp.toLp 2
        (q₁ + (A₁ (WithLp.ofLp p.1) + B₁ (WithLp.ofLp p.2.1) + C₁ p.2.2),
          q₂ + (A₂ (WithLp.ofLp p.1) + B₂ (WithLp.ofLp p.2.1) + C₂ p.2.2))) univ := by
  let J := (WithLp.linearEquiv 2 ℝ (Z × V)).symm.toLinearMap
  let L := affineLinearPart (J.comp (A₁.prod A₂)) (J.comp (B₁.prod B₂))
    (J.comp (C₁.toLinearMap.prod C₂))
  have hL (p : E) : WithLp.ofLp (L p) =
      (A₁ (WithLp.ofLp p.1) + B₁ (WithLp.ofLp p.2.1) + C₁ p.2.2,
        A₂ (WithLp.ofLp p.1) + B₂ (WithLp.ofLp p.2.1) + C₂ p.2.2) := by
    rw [affineLinearPart_apply]
    rfl
  have he : (fun p : E => WithLp.toLp 2
        (q₁ + (A₁ (WithLp.ofLp p.1) + B₁ (WithLp.ofLp p.2.1) + C₁ p.2.2),
          q₂ + (A₂ (WithLp.ofLp p.1) + B₂ (WithLp.ofLp p.2.1) + C₂ p.2.2))) =
      (fun p => WithLp.toLp 2 (q₁, q₂) + L p) := by
    funext p
    change _ = WithLp.toLp 2 ((q₁, q₂) + WithLp.ofLp (L p))
    rw [hL]
    rfl
  rw [he]
  apply isCoMonotoneOn_affine_of_nonneg_kernel L _
  intro p hp
  let u := WithLp.ofLp p.1
  let v := WithLp.ofLp p.2.1
  have h₁ : A₁ u + B₁ v + C₁ p.2.2 = 0 :=
    (congrArg Prod.fst (hL p)).symm.trans (by rw [hp]; rfl)
  have h₂ : A₂ u + B₂ v + C₂ p.2.2 = 0 :=
    (congrArg Prod.snd (hL p)).symm.trans (by rw [hp]; rfl)
  have h₃ : C₂ (C₁.symm (A₁ u)) + C₂ (C₁.symm (B₁ v)) + C₂ p.2.2 = 0 := by
    simpa only [map_add, LinearEquiv.symm_apply_apply, map_zero] using
      congrArg (fun y => C₂ (C₁.symm y)) h₁
  have h₄ : (A₂ - C₂.comp (C₁.symm.toLinearMap.comp A₁)) u +
      (B₂ - C₂.comp (C₁.symm.toLinearMap.comp B₁)) v = 0 := by
    change (A₂ u - C₂ (C₁.symm (A₁ u))) + (B₂ v - C₂ (C₁.symm (B₁ v))) = 0
    exact (by
      have hh := congrArg₂ (· - ·) h₂ h₃
      convert hh using 1 <;> abel)
  rw [inner_eq_sum_coordProduct]
  exact hm _ _ h₄

end Affine

end FacchineiPang.Chapter11
