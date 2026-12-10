/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.Danskin
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Danskin's theorem for the VI merit analysis
-/

open Set
open scoped Topology

namespace FacchineiPang.Chapter10

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin m)

/-- **Theorem 10.2.1** of [facchinei2003finite]. Under local attainment and
boundedness of the maximizing points, the right directional derivative is the
largest active partial derivative. When the maximizing point is unique, one
linear functional gives the two-sided directional derivatives. The real value
represents the book's extended supremum on the neighborhood of attainment. -/
theorem theorem_10_2_1 {Ω N : Set E} {K : Set Y} {f : E → Y → ℝ} {D : E → Y → E} {x : E}
    (hΩ : IsOpen Ω) (hK : IsClosed K) (hf : ContinuousOn (Function.uncurry f) (Ω ×ˢ K))
    (hd : ∀ p ∈ Ω, ∀ y ∈ K, HasGradientAt (fun z => f z y) (D p y) p)
    (hD : ContinuousOn (Function.uncurry D) (Ω ×ˢ K))
    (hN : N ∈ 𝓝 x) (hNΩ : N ⊆ Ω) (hM : ∀ p ∈ N, (Danskin.maximizers f K p).Nonempty)
    (hB : Bornology.IsBounded (⋃ p ∈ N, Danskin.maximizers f K p)) :
    (∀ d, HasRightLineDerivAt (Danskin.value f K)
        (sSup ((fun y => inner ℝ (D x y) d) '' Danskin.maximizers f K x)) x d) ∧
      (∀ y, Danskin.maximizers f K x = {y} →
        ∀ d, HasLineDerivAt ℝ (Danskin.value f K) (inner ℝ (D x y) d) x d) := by
  let L := fun p y => InnerProductSpace.toDual ℝ E (D p y)
  have hdL : ∀ p ∈ Ω, ∀ y ∈ K, HasFDerivAt (fun z => f z y) (L p y) p :=
    fun p hp y hy => hasGradientAt_iff_hasFDerivAt.mp (hd p hp y hy)
  have hL : ContinuousOn (Function.uncurry L) (Ω ×ˢ K) :=
    (InnerProductSpace.toDual ℝ E).continuous.comp_continuousOn hD
  exact ⟨Danskin.hasRightLineDerivAt_value hΩ hK hf hdL hL hN hNΩ hM hB,
    fun _ hy => Danskin.hasLineDerivAt_value_of_unique hΩ hK hf hdL hL hN hNΩ hM hB hy⟩

end FacchineiPang.Chapter10
