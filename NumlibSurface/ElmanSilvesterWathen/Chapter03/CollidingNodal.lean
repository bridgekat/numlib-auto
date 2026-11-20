/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section05
import NumlibSurface.ElmanSilvesterWathen.Chapter03.Section01

/-!
# Nodal lifts for the colliding-flow reference problem

The analytic velocity components and stream function provide nodal data
for the conforming rectangular interpolants, including their Dirichlet
boundary values.
-/

open MeasureTheory Set SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
private abbrev collidingSquare : Opens V := ⟨squareDomain, isOpen_squareDomain⟩

local notation "Ω" => collidingSquare

/-- **Example 3.1.4** of [elman2014finite]. The nodal velocity components
and stream function on a fitted square mesh give conforming Dirichlet lifts. -/
def colliding_gridBoundaryInterpolation {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) : (Fin 2 → M.q1Space) × M.q1Space :=
  (fun k => M.q1NodalInterpolation (fun x => collidingVelocity x.val k),
    M.q1NodalInterpolation (fun x => collidingStream x.val))

/-- The continuous representatives of the lifts take the analytic
colliding-flow velocity and stream values at every mesh node, including
the boundary nodes. -/
theorem colliding_gridBoundaryInterpolation_representatives {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) :
    ∃ U : Fin 2 → V → ℝ, ∃ ψ : V → ℝ,
      (∀ k, ContinuousOn (U k) (closure (Ω : Set V))) ∧
      ContinuousOn ψ (closure (Ω : Set V)) ∧
      (∀ k, fn ((colliding_gridBoundaryInterpolation M).1 k).val =ᵐ[
        volume.restrict (Ω : Set V)] U k) ∧
      fn (colliding_gridBoundaryInterpolation M).2.val =ᵐ[volume.restrict (Ω : Set V)] ψ ∧
      ∀ x : M.Vertex, (∀ k, U k x.val = collidingVelocity x.val k) ∧
        ψ x.val = collidingStream x.val := by
  have hu (k : Fin 2) :=
    M.q1NodalInterpolation_hasRepresentative (fun x => collidingVelocity x.val k)
  choose U hc hr hn using hu
  obtain ⟨ψ, hψ, hψr, hψn⟩ := M.q1NodalInterpolation_hasRepresentative
    (fun x => collidingStream x.val)
  exact ⟨U, ψ, hc, hψ, hr, hψr, fun x => ⟨fun k => hn k x, hψn x⟩⟩

end
end ElmanSilvesterWathen.Chapter03
