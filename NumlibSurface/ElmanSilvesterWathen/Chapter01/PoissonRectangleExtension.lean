/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section05
import Numlib.Analysis.Sobolev.Extension.AxisBoxExtension

/-!
# Elman, Silvester and Wathen, Chapter 1: Sobolev extension on physical rectangles

This module accompanies Chapter 1 of [elman2014finite]. A physical rectangle has Sobolev extension
for all orders and exponents.
-/

open EuclideanSpace Set TopologicalSpace
namespace ElmanSilvesterWathen.Chapter01

noncomputable section

/-- A physical rectangle has Sobolev extension for all orders and exponents. -/
theorem PoissonRectangle.isSobolevExtensionDomainAll (T : PoissonRectangle) :
    IsSobolevExtensionDomainAll 2 T.cell := by
  let a : Fin 2 → ℝ := ![T.center 0 - T.width / 2, T.center 1 - T.height / 2]
  let b : Fin 2 → ℝ := ![T.center 0 + T.width / 2, T.center 1 + T.height / 2]
  have hab (k : Fin 2) : a k < b k := by
    have hw := T.width_pos
    have hh := T.height_pos
    fin_cases k <;> dsimp [a, b] <;> linarith
  have he : T.cell = axisBox a b := by
    ext x
    rw [PoissonRectangle.cell, mem_rect]
    change _ ↔ x ∈ axisBox a b
    rw [mem_axisBox, Fin.forall_fin_two]
    simp [a, b, and_assoc]
  exact he.symm ▸ isSobolevExtensionDomainAll_axisBox a b hab

end
end ElmanSilvesterWathen.Chapter01
