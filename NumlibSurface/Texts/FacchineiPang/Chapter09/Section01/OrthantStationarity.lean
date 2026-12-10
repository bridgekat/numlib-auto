/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.OrthantStationarity
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.Regularity

/-!
# Stationarity of the constrained Fischer–Burmeister merit

Source: [facchinei2003finite], Volume II, §9.1.8, p. 845.
-/

open Complementarity InnerProductSpace Set

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Stationarity for problem (9.1.53), minimizing the FB merit on the nonnegative orthant. -/
abbrev equation_9_1_53_stationary (F : E → E) (x : E) : Prop :=
  IsNonlinearSolution (gradient (fischerBurmeisterMerit F)) x

/-- Theorem 9.1.38. A constrained stationary point of the FB merit solves the NCP
exactly when it satisfies FB regularity. -/
theorem theorem_9_1_38 {Ω : Set E} {F : E → E} {x : E} (hΩ : IsOpen Ω)
    (hOrthant : nonnegOrthant (Fin n) ⊆ Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hx : equation_9_1_53_stationary F x) :
    Chapter01.definition_1_1_5 F x ↔ definition_9_1_13 F x := by
  have hxΩ := hOrthant (mem_nonnegOrthant_iff.mpr fun i ↦ (isNonlinearSolution_iff.mp hx i).1)
  exact isNonlinearSolution_iff_isFischerBurmeisterRegular_of_orthantStationary
    ((hF.contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt one_ne_zero) hx

end FacchineiPang.Chapter09
