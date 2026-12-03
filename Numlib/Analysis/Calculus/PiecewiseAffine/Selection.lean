/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Numlib.Analysis.Calculus.PiecewiseAffine

/-!
# An affine piece on an open set

If a finite family of affine maps supplies the value of a single affine map at each
point of a nonempty open set, one member of the family is that map. A distinct affine
map can be avoided on a smaller nonempty open set, which allows an induction on the family.
-/

open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous affine map that selects one of finitely many continuous affine values on
an open set belongs to the family as soon as the open set is nonempty. -/
theorem ContinuousAffineMap.mem_finset_of_eqOn_open {f : E →ᴬ[ℝ] F} {S : Finset (E →ᴬ[ℝ] F)}
    {U : Set E} (ho : IsOpen U) (hn : U.Nonempty)
    (h : ∀ x ∈ U, ∃ p ∈ S, f x = p x) : f ∈ S := by
  classical
  induction S using Finset.induction_on generalizing U with
  | empty =>
      obtain ⟨x, hx⟩ := hn
      obtain ⟨p, hp, _⟩ := h x hx
      exact (Finset.notMem_empty p hp).elim
  | insert p T _ ih =>
      by_cases hp : f = p
      · exact hp.symm ▸ Finset.mem_insert_self p T
      let V := U ∩ {x | f x ≠ p x}
      have hVo : IsOpen V := ho.inter (isOpen_ne_fun f.cont p.cont)
      have hVn : V.Nonempty := by
        by_contra hnV
        have he : EqOn f p U := by
          intro x hx
          by_contra hne
          exact hnV ⟨x, hx, hne⟩
        have hspan : affineSpan ℝ U = ⊤ := ho.affineSpan_eq_top hn
        have he' : f.toAffineMap = p.toAffineMap := AffineMap.ext_on hspan he
        exact hp (ContinuousAffineMap.ext fun x ↦ congrArg (fun g : E →ᵃ[ℝ] F ↦ g x) he')
      refine Finset.mem_insert_of_mem (ih hVo hVn fun x hx ↦ ?_)
      obtain ⟨q, hq, he⟩ := h x hx.1
      rcases Finset.mem_insert.1 hq with rfl | hqT
      · exact (hx.2 he).elim
      · exact ⟨q, hqT, he⟩
