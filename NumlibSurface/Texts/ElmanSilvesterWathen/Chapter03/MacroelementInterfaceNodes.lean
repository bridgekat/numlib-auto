/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementBoundaryFlux
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleInterfaceCorrection

/-!
# Elman, Silvester and Wathen, Chapter 3: Nodal corrections on physical macroelement interfaces

This module accompanies Chapter 3 of [elman2014finite]. The two endpoints give a linear outward flux
of a fitted nodal velocity.
-/

open EuclideanSpace MeasureTheory TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "E[" I "]" => I × Fin 4
local notation "normalCoord" => (![1, 0, 1, 0] : Fin 4 → Fin 2)
local notation "sides" => stokesRectangleMacroelementPairSides

variable {Ω : Opens V} {I J : Type*} [Fintype I] [LinearOrder J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)

/-- The two endpoints give a linear outward flux of a fitted nodal velocity. -/
def stokesRectangleNodalSideFlux (e : E[I]) : (Fin 2 → V → ℝ) →ₗ[ℝ] ℝ where
  toFun g :=
    let P := (poissonRectangleSideEndpoints M e).1
    let Q := (poissonRectangleSideEndpoints M e).2
    let k := normalCoord e.2
    poissonRectangleSideNormalSign e.2 * (‖Q - P‖ * ((g k P + g k Q) / 2))
  map_add' g h := by dsimp only [Pi.add_apply]; ring
  map_smul' c g := by dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Flux of the fitted nodal velocity across an oriented macroelement interface. -/
def stokesRectangleNodalPairFlux (j k : J) : (Fin 2 → V → ℝ) →ₗ[ℝ] ℝ :=
  ∑ e ∈ sides A j k, stokesRectangleNodalSideFlux (M := M) e

omit [LinearOrder J] in
/-- Agreement between the nodal formula and the physical arclength integral. -/
theorem stokesRectangleNodalPairFlux_eq_integral (j k : J) (v : Fin 2 → V → ℝ) :
    stokesRectangleNodalPairFlux A j k v =
      ∑ e ∈ sides A j k, stokesRectangleSideFlux M (fun a => M.glued (v a)) e := by
  unfold stokesRectangleNodalPairFlux
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun e _ => (stokesRectangleSideFlux_glued R v e).symm

/-- A physical interior node of a straight macroelement interface supplies
a pure normal correction. Other interfaces through that node must have
a perpendicular normal component. -/
structure StokesRectangleInterfaceNode (j k : J) where
  vertex : M.Vertex
  side : Fin 4
  free : vertex.val ∉ M.essentialSides (poissonRectangleDirichletSides M R)
  incident : ∃ e ∈ sides A j k, (poissonRectangleSideEndpoints M e).1 = vertex.val ∨
    (poissonRectangleSideEndpoints M e).2 = vertex.val
  same_side : ∀ e ∈ sides A j k, e.2 = side
  isolated_normal : ∀ a b (_hab : a < b) e, e ∈ sides A a b →
    normalCoord e.2 = normalCoord side →
    ((poissonRectangleSideEndpoints M e).1 = vertex.val ∨
      (poissonRectangleSideEndpoints M e).2 = vertex.val) → a = j ∧ b = k

variable {A}

open Classical in
/-- Data for the globally fitted unit-normal interface correction. -/
def StokesRectangleInterfaceNode.nodalData {j k : J} (d : StokesRectangleInterfaceNode A j k) :
    Fin 2 → V → ℝ :=
  fun a x => if a = normalCoord d.side then
    poissonRectangleSideNormalSign d.side /
      poissonRectangleInterfaceHatIntegral M R (sides A j k) d.vertex *
      (if x = d.vertex.val then 1 else 0) else 0

/-- No exterior endpoint receives a correction from an interior interface node. -/
theorem StokesRectangleInterfaceNode.nodalData_zero_of_essential {j k : J}
    (d : StokesRectangleInterfaceNode A j k) (a : Fin 2) {x : V}
    (hx : x ∈ M.essentialSides (poissonRectangleDirichletSides M R)) : d.nodalData a x = 0 := by
  have hne : x ≠ d.vertex.val := fun h => d.free (h ▸ hx)
  classical
  simp [StokesRectangleInterfaceNode.nodalData, hne]

/-- The correction for an interface has unit flux through that interface. -/
theorem StokesRectangleInterfaceNode.nodalPairFlux_self {j k : J}
    (d : StokesRectangleInterfaceNode A j k) :
    stokesRectangleNodalPairFlux A j k d.nodalData = 1 := by
  classical
  let F := sides A j k
  let t := d.vertex
  let s := poissonRectangleSideNormalSign d.side
  let L := poissonRectangleInterfaceHatIntegral M R F t
  have hL : 0 < L := poissonRectangleInterfaceHatIntegral_pos M R F t d.incident
  have hs' (a : Fin 4) : poissonRectangleSideNormalSign a * poissonRectangleSideNormalSign a =
      1 := by
    fin_cases a <;> norm_num [poissonRectangleSideNormalSign]
  have hs := hs' d.side
  unfold stokesRectangleNodalPairFlux
  rw [LinearMap.sum_apply]
  calc
    _ = ∑ e ∈ F, L⁻¹ * (∫ x, poissonRectangleSideTrace M R e
      (poissonRectangleQ1VertexHat M t :
        SobolevEuclidean 2 1 2 Ω) x ∂poissonRectangleSideMeasure M e) := by
      refine Finset.sum_congr rfl fun e he => ?_
      have ha : e.2 = d.side := d.same_side e he
      rw [poissonRectangleQ1VertexHat_side_integral M R]
      let P := (poissonRectangleSideEndpoints M e).1
      let Q := (poissonRectangleSideEndpoints M e).2
      change poissonRectangleSideNormalSign e.2 *
        (‖Q - P‖ * ((d.nodalData (normalCoord e.2) P + d.nodalData (normalCoord e.2) Q) / 2)) =
        L⁻¹ * (‖Q - P‖ / 2 * ((if P = t.val then 1 else 0) + (if Q = t.val then 1 else 0)))
      rw [ha]
      simp only [StokesRectangleInterfaceNode.nodalData, ite_true]
      change s * (‖Q - P‖ * ((s / L * _ + s / L * _) / 2)) = _
      calc
        _ = (s * s) * (L⁻¹ * (‖Q - P‖ / 2 *
            ((if P = t.val then 1 else 0) + (if Q = t.val then 1 else 0)))) := by
          dsimp only [t]
          ring
        _ = _ := by rw [hs, one_mul]
    _ = L⁻¹ * L := by rw [← Finset.mul_sum]; rfl
    _ = _ := inv_mul_cancel₀ hL.ne'

/-- The same nodal correction has no flux across any different
canonically oriented macroelement interface. -/
theorem StokesRectangleInterfaceNode.nodalPairFlux_other {j k a b : J}
    (d : StokesRectangleInterfaceNode A j k) (hab : a < b) (hne : (a, b) ≠ (j, k)) :
    stokesRectangleNodalPairFlux A a b d.nodalData = 0 := by
  classical
  unfold stokesRectangleNodalPairFlux
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun e he => ?_
  let P := (poissonRectangleSideEndpoints M e).1
  let Q := (poissonRectangleSideEndpoints M e).2
  by_cases h : normalCoord e.2 = normalCoord d.side
  · have hPQ : P ≠ d.vertex.val ∧ Q ≠ d.vertex.val := by
      constructor
      · intro hp
        exact hne (Prod.ext (d.isolated_normal a b hab e he h (Or.inl hp)).1
          (d.isolated_normal a b hab e he h (Or.inl hp)).2)
      · intro hq
        exact hne (Prod.ext (d.isolated_normal a b hab e he h (Or.inr hq)).1
          (d.isolated_normal a b hab e he h (Or.inr hq)).2)
    change poissonRectangleSideNormalSign e.2 *
      (‖Q - P‖ * ((d.nodalData (normalCoord e.2) P + d.nodalData (normalCoord e.2) Q) / 2)) = 0
    simp [StokesRectangleInterfaceNode.nodalData, h, hPQ.1, hPQ.2]
  · change poissonRectangleSideNormalSign e.2 *
      (‖Q - P‖ * ((d.nodalData (normalCoord e.2) P + d.nodalData (normalCoord e.2) Q) / 2)) = 0
    simp [StokesRectangleInterfaceNode.nodalData, h]

end
end ElmanSilvesterWathen.Chapter03
