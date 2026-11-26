/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPlateCover

/-! # Constructing the physical plate tests from nodal incidences -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3

private theorem unitQ1_eq_ref (b : Fin 2) (t : ℝ) :
    (Lagrange.basis Finset.univ q1Axis b).eval (2 * t - 1) =
      (stokesUnitP1Polynomial b).eval t := by
  rw [Lagrange.eval_basis_eq_prod]
  fin_cases b
  · erw [show Finset.univ.erase (0 : Fin 2) = {1} by decide]
    norm_num [q1Axis, stokesUnitP1Polynomial]
    ring
  · erw [show Finset.univ.erase (1 : Fin 2) = {0} by decide]
    norm_num [q1Axis, stokesUnitP1Polynomial]

private theorem unitQ2_eq_ref (b : Fin 3) (t : ℝ) :
    (Lagrange.basis Finset.univ q2Axis b).eval (2 * t - 1) =
      (stokesUnitP2Polynomial b).eval t := by
  rw [Lagrange.eval_basis_eq_prod]
  fin_cases b
  · erw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide]
    norm_num [q2Axis, stokesUnitP2Polynomial]
    ring
  · erw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide]
    norm_num [q2Axis, stokesUnitP2Polynomial]
    ring
  · erw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide]
    norm_num [q2Axis, stokesUnitP2Polynomial, Polynomial.eval_pow]
    ring

variable {Ω : Opens V} {I : Type*} (M : PoissonBrickMesh Ω I)

/-- The actual centered brick Q₂ basis is the unit-interval product in
the normalized Cartesian physical coordinates. -/
theorem stokesBrickQ2Shape_eq_normalized_of_coords (e : I) (b : Fin 3 → Fin 3)
    (lo h : Fin 3 → ℝ) (x : V)
    (hc : ∀ k, poissonBrickCoords (M.linear e) (M.origin e) x k =
      2 * stokesBrickUnitCoordinates lo h x k - 1) :
    (M.nodalAssembly poissonQ2BrickFamily).shape e b x =
      stokesUnitBrickQ2Shape b (stokesBrickUnitCoordinates lo h x) := by
  change TensorLagrange.shape q2Axis b (poissonBrickCoords (M.linear e) (M.origin e) x) = _
  unfold TensorLagrange.shape stokesUnitBrickQ2Shape
  exact Finset.prod_congr rfl fun k _ => by rw [hc k, unitQ2_eq_ref]

local notation "E₁" => M.nodalAssembly poissonQ1BrickFamily
local notation "E₂" => M.nodalAssembly poissonQ2BrickFamily
local notation "K" i => (M.partition.cell i : Set V)

/-- A free physical quadratic hat restricts to the indicated incident local
shape, or to zero when the cell has no occurrence of its node. -/
theorem stokesBrickTaylorHoodNodalHat_eqOn_of_incidence
    (z : (E₂).freeNodes) (e : I) (o : Option (Fin 3 → Fin 3))
    (ho : ∀ b, (E₂).node e b = (z : V) ↔ o = some b) :
    EqOn ((E₂).nodalHat z) (o.elim 0 ((E₂).shape e)) (K e) := by
  classical
  have hdata (b : Fin 3 → Fin 3) :
      (E₂).freeData (Pi.single z 1) ((E₂).node e b) = if o = some b then 1 else 0 := by
    by_cases h : (E₂).node e b = (z : V)
    · rw [h, (E₂).freeData_at _ z, Pi.single_eq_same, ite_eq_left ((ho b).1 h)]
    · rw [ite_eq_right (fun hb => h ((ho b).2 hb))]
      by_cases hz : (E₂).node e b ∈ (E₂).freeNodes
      · let x : (E₂).freeNodes := ⟨_, hz⟩
        have hx : x ≠ z := fun h' => h (congrArg Subtype.val h')
        exact ((E₂).freeData_at (Pi.single z 1) x).trans (Pi.single_eq_of_ne hx 1)
      · exact (E₂).freeData_eqOn_zero (Pi.single z 1) hz
  intro x hx
  unfold AffineNodalAssembly.nodalHat
  rw [(E₂).interpolate_eqOn _ e (subset_closure hx), nodalInterp_apply]
  simp only [hdata]
  cases o with
  | none => simp
  | some b => simp

set_option maxHeartbeats 2000000 in
-- Pass from the centered brick chart and local node incidences to the physical hat restrictions.
/-- A physical Taylor–Hood plate certificate constructed from Cartesian
chart identities and actual pressure and velocity node incidences. The
shape restrictions and the off-plate zero tests follow from nodal assembly. -/
def StokesBrickTaylorHoodPlatePatch.ofNodalIncidences
    (cell : (Fin 2 × Fin 2) ↪ I) (w : StokesBrickPlateWidths) (lo : (Fin 2 × Fin 2) → Fin 3 → ℝ)
    (hc : ∀ c, M.partition.cell (cell c) =
      axisBox (lo c) (lo c + ![w.thin, w.first c.1, w.second c.2]))
    (hchart : ∀ c x, x ∈ (M.partition.cell (cell c) : Set V) → ∀ k,
      poissonBrickCoords (M.linear (cell c)) (M.origin (cell c)) x k =
        2 * stokesBrickUnitCoordinates (lo c) ![w.thin, w.first c.1, w.second c.2] x k - 1)
    (vertex : Fin 2 → Fin 3 → Fin 3 → (E₁).nodes)
    (hv : ∀ c (b : Fin 3 → Fin 2), (E₁).nodeIndex (cell c) b =
      vertex (b 0) (stokesTwoCellQ1Vertex c.1 (b 1)) (stokesTwoCellQ1Vertex c.2 (b 2)))
    (test : Fin 3 → Fin 3 → (E₂).freeNodes)
    (hon : ∀ i j c b, (E₂).node (cell c) b = (test i j : V) ↔
      stokesBrickPlateLocalNode i j c = some b)
    (hoff : ∀ i j e, e ∉ range cell → ∀ b, (E₂).node e b ≠ (test i j : V)) :
    StokesBrickTaylorHoodPlatePatch M where
  cell := cell
  width := w
  lower := lo
  cell_eq := hc
  vertex := vertex
  vertex_eq := hv
  pressure_shape c b x hx := by
    change TensorLagrange.shape q1Axis b
      (poissonBrickCoords (M.linear (cell c)) (M.origin (cell c)) x) = _
    unfold TensorLagrange.shape stokesUnitBrickQ1Shape
    exact Finset.prod_congr rfl fun k _ => by rw [hchart c x hx k, unitQ1_eq_ref]
  test := test
  test_on i j c := by
    refine (stokesBrickTaylorHoodNodalHat_eqOn_of_incidence M _ _ _ (hon i j c)).trans ?_
    cases stokesBrickPlateLocalNode i j c with
    | none => intro x _; rfl
    | some a =>
      intro x hx
      exact stokesBrickQ2Shape_eq_normalized_of_coords M (cell c) a _ _ x (hchart c x hx)
  test_off i j e he :=
    stokesBrickTaylorHoodNodalHat_eqOn_of_incidence M _ _ none fun b =>
      iff_of_false (hoff i j e he b) (fun h => by cases h)

end
end ElmanSilvesterWathen.Chapter03
