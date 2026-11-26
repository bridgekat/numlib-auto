/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Order.Interval.Set.Monotone
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodTensorGrid

/-! # Coordinates of actual physical tensor brick nodes -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3

namespace StokesBrickTaylorHoodTensorGrid

variable {Ω : Opens V} {I : Type*} {M : PoissonBrickMesh Ω I} {nx ny nz : ℕ}
  (G : StokesBrickTaylorHoodTensorGrid M nx ny nz)

local notation "Fine" => StokesBrickFineTensorIndex nx ny nz
local notation "ord[" i "]" => stokesBrickFineTensorCoord i
local notation "ncell" => stokesBrickFineTensorCount nx ny nz

/-- The physical sequence obtained by inserting one midpoint between each two knots. -/
def refinedKnot (a : Fin 3) (r : ℕ) : ℝ :=
  if r % 2 = 0 then G.knot a (r / 2)
  else (G.knot a (r / 2) + G.knot a (r / 2 + 1)) / 2

/-- An even refined ordinal is an original knot. -/
theorem refinedKnot_even (a : Fin 3) (n : ℕ) :
    G.refinedKnot a (2 * n) = G.knot a n := by
  rw [refinedKnot, ite_eq_left (by omega), show 2 * n / 2 = n by omega]

/-- An odd refined ordinal is the physical midpoint of consecutive knots. -/
theorem refinedKnot_odd (a : Fin 3) (n : ℕ) :
    G.refinedKnot a (2 * n + 1) = (G.knot a n + G.knot a (n + 1)) / 2 := by
  rw [refinedKnot, ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]

/-- The refined sequence is strictly ordered through the final physical knot. -/
theorem refinedKnot_strictMonoOn (a : Fin 3) :
    StrictMonoOn (G.refinedKnot a) (Iic (2 * ncell a)) := by
  apply strictMonoOn_Iic_of_lt_succ
  intro r hr
  change G.refinedKnot a r < G.refinedKnot a (r + 1)
  let n := r / 2
  have hkn := G.knot_lt a (show n < n + 1 by omega)
    (show n + 1 ≤ ncell a by dsimp [n]; omega)
  by_cases h : r % 2 = 0
  · rw [show r = 2 * n by dsimp [n]; omega, G.refinedKnot_even, G.refinedKnot_odd]
    linarith only [hkn]
  · rw [show r = 2 * n + 1 by dsimp [n]; omega, G.refinedKnot_odd,
      show 2 * n + 1 + 1 = 2 * (n + 1) by omega, G.refinedKnot_even]
    linarith only [hkn]

private theorem node_coordinate {d : ℕ} (N : PoissonBrickNodalFamily d)
    (i : Fine) (b : Fin 3 → Fin (d + 1)) (a : Fin 3) :
    (M.nodalAssembly N).node (G.cells i) b a =
      G.lower i a + ((N.axis (b a) + 1) / 2) * G.width i a := by
  let x := (M.nodalAssembly N).node (G.cells i) b
  have href : poissonBrickCoords (M.linear (G.cells i)) (M.origin (G.cells i)) x a =
      N.axis (b a) := by
    change poissonBrickCoords (M.linear (G.cells i)) (M.origin (G.cells i))
      (N.node (M.linear (G.cells i)) (M.origin (G.cells i)) b) a = _
    rw [PoissonBrickNodalFamily.node, poissonBrickCoords_apply_map]
    rfl
  have hc := G.coords_eq i x a
  rw [href] at hc
  change N.axis (b a) = 2 * ((x a - G.lower i a) / G.width i a) - 1 at hc
  have hd : (x a - G.lower i a) / G.width i a = (N.axis (b a) + 1) / 2 := by linarith only [hc]
  have he := (div_eq_iff (G.width_pos i a).ne').1 hd
  change x a = _
  linarith only [he]

/-- Each actual trilinear node has its three original knot coordinates. -/
theorem q1_node_coordinate (i : Fine) (b : Fin 3 → Fin 2) (a : Fin 3) :
    (M.nodalAssembly poissonQ1BrickFamily).node (G.cells i) b a =
      G.knot a (ord[i] a + (b a).val) := by
  rw [G.node_coordinate]
  generalize b a = j
  fin_cases j <;> norm_num [poissonQ1BrickFamily, q1Axis, lower, width]

/-- Each actual triquadratic node has its three refined knot coordinates. -/
theorem q2_node_coordinate (i : Fine) (b : Fin 3 → Fin 3) (a : Fin 3) :
    (M.nodalAssembly poissonQ2BrickFamily).node (G.cells i) b a =
      G.refinedKnot a (2 * ord[i] a + (b a).val) := by
  rw [G.node_coordinate]
  generalize b a = j
  fin_cases j
  · change G.lower i a + (((-1 : ℝ) + 1) / 2) * G.width i a =
      G.refinedKnot a (2 * ord[i] a + 0)
    rw [Nat.add_zero, G.refinedKnot_even]
    norm_num [lower]
  · change G.lower i a + (((0 : ℝ) + 1) / 2) * G.width i a =
      G.refinedKnot a (2 * ord[i] a + 1)
    rw [G.refinedKnot_odd]
    simp only [width, lower]
    ring
  · change G.lower i a + (((1 : ℝ) + 1) / 2) * G.width i a =
      G.refinedKnot a (2 * ord[i] a + 2)
    rw [show 2 * ord[i] a + 2 = 2 * (ord[i] a + 1) by omega, G.refinedKnot_even]
    norm_num [width]

/-- Equality of actual triquadratic node coordinates detects their refined ordinals. -/
theorem q2_node_ordinal_eq {i j : Fine} {b c : Fin 3 → Fin 3}
    (h : (M.nodalAssembly poissonQ2BrickFamily).node (G.cells i) b =
      (M.nodalAssembly poissonQ2BrickFamily).node (G.cells j) c) (a : Fin 3) :
    2 * ord[i] a + (b a).val = 2 * ord[j] a + (c a).val := by
  have he := congrArg (fun x : V => x a) h
  rw [G.q2_node_coordinate, G.q2_node_coordinate] at he
  have hi := stokesBrickFineTensorCoord_lt i a
  have hj := stokesBrickFineTensorCoord_lt j a
  have hb := (b a).isLt
  have hc := (c a).isLt
  have hi' : 2 * ord[i] a + (b a).val ≤ 2 * ncell a := by omega
  have hj' : 2 * ord[j] a + (c a).val ≤ 2 * ncell a := by omega
  exact (G.refinedKnot_strictMonoOn a).injOn hi' hj' he

end StokesBrickTaylorHoodTensorGrid
end
end ElmanSilvesterWathen.Chapter03
