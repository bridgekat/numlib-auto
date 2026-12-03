/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.EquiMonotone
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Nonconvex positive range of an equi-monotone field
-/

open Set
open Complementarity.InteriorPoint

namespace FacchineiPang.Chapter11

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "Z" => EuclideanSpace ℝ (Fin 0)
local notation "E" => V × V × Z

/-- The polynomial implicit field of Example 11.4.15. -/
def example_11_4_15_field (p : E) : ℝ × ℝ :=
  (p.1 0 + p.1 1, p.1 0 + p.1 1 + p.1 1 ^ 3)

/-- Example 11.4.15 of [facchinei2003finite]. The polynomial field is
equi-monotone, but its strictly positive range is nonconvex. -/
theorem example_11_4_15 :
    IsEquiMonotoneOn example_11_4_15_field univ ∧
      ¬ Convex ℝ (example_11_4_15_field '' interior (domain (Fin 2) Z)) := by
  constructor
  · intro p _ q _ he
    have h₀ := congrArg Prod.fst he
    have h₁ := congrArg Prod.snd he
    change p.1 0 + p.1 1 = q.1 0 + q.1 1 at h₀
    change p.1 0 + p.1 1 + p.1 1 ^ 3 = q.1 0 + q.1 1 + q.1 1 ^ 3 at h₁
    have ha : p.1 1 = q.1 1 :=
      (Odd.strictMono_pow (R := ℝ) (show Odd (3 : ℕ) by decide)).injective
        (by linarith only [h₀, h₁])
    have hb : p.1 0 = q.1 0 := by linarith only [h₀, ha]
    have hEq : p.1 = q.1 := by
      ext i
      fin_cases i
      · exact hb
      · exact ha
    rw [hEq, sub_self, inner_zero_left]
  · intro h
    let p : E := (WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, 1], 0)
    let q : E := (WithLp.toLp 2 ![1, 9], WithLp.toLp 2 ![1, 1], 0)
    have hp : p ∈ interior (domain (Fin 2) Z) := by
      apply mem_interior_domain_iff.mpr
      constructor <;> intro i <;> fin_cases i <;> norm_num [p]
    have hq : q ∈ interior (domain (Fin 2) Z) := by
      apply mem_interior_domain_iff.mpr
      constructor <;> intro i <;> fin_cases i <;> norm_num [q]
    have hi : (2, 3) ∈ example_11_4_15_field '' interior (domain (Fin 2) Z) := by
      exact ⟨p, hp, by norm_num [example_11_4_15_field, p]⟩
    have hj : (10, 739) ∈ example_11_4_15_field '' interior (domain (Fin 2) Z) := by
      exact ⟨q, hq, by norm_num [example_11_4_15_field, q]⟩
    have hm : ((6, 371) : ℝ × ℝ) = midpoint ℝ (2, 3) (10, 739) := by
      rw [midpoint_eq_smul_add]
      ext <;> norm_num
    obtain ⟨r, hr, her⟩ := h.midpoint_mem hi hj
    have her' : example_11_4_15_field r = (6, 371) := her.trans hm.symm
    have hsum : r.1 0 + r.1 1 = 6 := congrArg Prod.fst her'
    have hcube : r.1 0 + r.1 1 + r.1 1 ^ 3 = 371 := congrArg Prod.snd her'
    have hpos : 0 < r.1 0 := (mem_interior_domain_iff.mp hr).1 0
    have hlt : r.1 1 < (6 : ℝ) := by linarith only [hsum, hpos]
    have hb := (Odd.strictMono_pow (R := ℝ) (show Odd (3 : ℕ) by decide)) hlt
    norm_num at hb
    linarith only [hsum, hcube, hb]

end FacchineiPang.Chapter11
