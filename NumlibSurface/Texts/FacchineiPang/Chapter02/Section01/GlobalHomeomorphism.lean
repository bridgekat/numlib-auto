/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Topology.LocalHomeomorphism.OpenImage
import Numlib.Topology.LocalHomeomorphism.Proper

/-!
# Global inversion for a norm-coercive map

Section 2.1.2 of [facchinei2003finite] characterizes global homeomorphisms of Euclidean
space by norm-coercivity and local inversion. Properness gives the covering needed to
pass from local to global inversion.
-/

open Filter

namespace FacchineiPang.Chapter02

/-- **Theorem 2.1.10** of [facchinei2003finite], using open local charts. A continuous
Euclidean self-map is a global homeomorphism exactly when its norm tends to infinity as
its argument escapes bounded sets and it is a local homeomorphism.

`IsLocalHomeomorph` includes openness of the image of each local chart. Invariance of
domain (Theorem 2.1.11) gives that openness for the local restrictions of Definition 2.1.9(a). -/
theorem theorem_2_1_10_open_charts {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : Continuous f) :
    IsHomeomorph f ↔
      Tendsto (fun x ↦ ‖f x‖) (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop ∧
        IsLocalHomeomorph f :=
  isHomeomorph_iff_tendsto_norm_atTop_and_isLocalHomeomorph hf

/-- A global homeomorphism satisfies the norm condition and the local homeomorphism
condition phrased with the subspace topology of its image. -/
theorem theorem_2_1_10_necessary {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : IsHomeomorph f) :
    Tendsto (fun x ↦ ‖f x‖) (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop ∧
      ∀ x, IsLocalHomeomorphAtOn Set.univ f x := by
  obtain ⟨hn, hl⟩ := (theorem_2_1_10_open_charts f hf.continuous).1 hf
  exact ⟨hn, fun x ↦ hl.isLocalHomeomorphOn.isLocalHomeomorphAtOn isOpen_univ (Set.mem_univ x)⟩

/-- With the open-image property of invariance of domain for $f$, the formulation in terms
of local homeomorphisms onto their subtype images gives the global criterion. -/
theorem theorem_2_1_10_of_open_image {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : Continuous f)
    (himage : ∀ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U → Set.InjOn f U → IsOpen (f '' U)) :
    IsHomeomorph f ↔
      Tendsto (fun x ↦ ‖f x‖) (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop ∧
        ∀ x, IsLocalHomeomorphAtOn Set.univ f x := by
  rw [theorem_2_1_10_open_charts f hf, isLocalHomeomorph_iff_isLocalHomeomorphOn_univ,
    isLocalHomeomorphOn_iff_isLocalHomeomorphAtOn_of_open_image isOpen_univ (fun U _ ↦ himage U)]
  simp only [Set.mem_univ, forall_const]

end FacchineiPang.Chapter02
