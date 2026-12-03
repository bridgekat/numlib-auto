/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# The axiomatic Brouwer degree

The normalization, additivity and homotopy invariance specification follows
[facchinei2003finite]. Maps are represented by total functions, with all continuity
and extensionality conditions imposed only on the closure of the degree domain.
-/

open Bornology Set
open scoped Pointwise

namespace BrouwerDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An admissible degree triple consists of a bounded open set, a map continuous
on its closure, and a target outside the image of its boundary. -/
def Admissible (f : E → E) (U : Set E) (p : E) : Prop :=
  IsOpen U ∧ IsBounded U ∧ ContinuousOn f (closure U) ∧ p ∉ f '' frontier U

end BrouwerDegree

/-- A topological degree assigns integers to admissible triples and satisfies
normalization, additivity and homotopy invariance. The congruence field lets
total representatives stand for maps defined on the closure of the domain. -/
structure BrouwerDegree (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  value : (E → E) → Set E → E → ℤ
  congr : ∀ {f g U p}, BrouwerDegree.Admissible f U p → BrouwerDegree.Admissible g U p →
    EqOn f g (closure U) → value f U p = value g U p
  normalization : ∀ {U p}, IsOpen U → IsBounded U → p ∈ U → value id U p = 1
  additivity : ∀ {f U p}, BrouwerDegree.Admissible f U p → ∀ {U₁ U₂ : Set E},
    U₁ ⊆ U → U₂ ⊆ U → IsOpen U₁ → IsOpen U₂ → Disjoint U₁ U₂ →
    (∀ x ∈ closure U, f x = p → x ∈ U₁ ∪ U₂) →
    value f U p = value f U₁ p + value f U₂ p
  homotopy_invariance : ∀ {U : Set E} {H : ℝ × E → E} {p : ℝ → E},
    IsOpen U → IsBounded U → ContinuousOn H (Icc 0 1 ×ˢ closure U) →
    ContinuousOn p (Icc 0 1) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, H (t, x) ≠ p t) →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      value (fun x => H (s, x)) U (p s) = value (fun x => H (t, x)) U (p t)

namespace BrouwerDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (d : BrouwerDegree E) {U V : Set E} {f g : E → E} {p : E}

/-- The degree on the empty domain is zero. -/
theorem value_empty (f : E → E) (p : E) : d.value f ∅ p = 0 := by
  have h : Admissible f ∅ p := by
    simp [Admissible]
  have hzero := d.additivity h (U₁ := ∅) (U₂ := ∅) (by simp) (by simp)
    isOpen_empty isOpen_empty (by simp) (by simp)
  omega

/-- Excision preserves the degree if the smaller open set contains every preimage of
the target in the original open domain. -/
theorem excision (h : Admissible f U p) (hV : V ⊆ U) (ho : IsOpen V)
    (hv : ∀ x ∈ U, f x = p → x ∈ V) : d.value f U p = d.value f V p := by
  rw [d.additivity h hV (empty_subset U) ho isOpen_empty (disjoint_empty V)]
  · rw [d.value_empty, add_zero]
  · intro x hx he
    rw [union_empty]
    by_cases hxu : x ∈ U
    · exact hv x hxu he
    · have hb : x ∈ frontier U := by
        rw [frontier, h.1.interior_eq]
        exact ⟨hx, hxu⟩
      exact (h.2.2.2 ⟨x, hb, he⟩).elim

/-- A nonzero degree yields a preimage of the target in the open domain. -/
theorem exists_preimage_of_value_ne_zero (h : Admissible f U p) (hn : d.value f U p ≠ 0) :
    ∃ x ∈ U, f x = p := by
  by_contra! hnone
  apply hn
  rw [d.excision h (V := ∅) (empty_subset U) isOpen_empty]
  · exact d.value_empty f p
  · intro x hx he
    exact (hnone x hx he).elim

/-- If the target is outside the closure of the image, the degree vanishes. -/
theorem value_eq_zero_of_notMem_closure_image (h : Admissible f U p)
    (hp : p ∉ closure (f '' U)) : d.value f U p = 0 := by
  by_contra hn
  obtain ⟨x, hx, rfl⟩ := d.exists_preimage_of_value_ne_zero h hn
  exact hp (subset_closure (mem_image_of_mem _ hx))

/-- Translating the target to zero has the same effect as subtracting it from the map. -/
theorem value_sub_target (h : Admissible f U p) :
    d.value f U p = d.value (fun x => f x - p) U 0 := by
  let H (q : ℝ × E) := f q.2 - q.1 • p
  let Q (t : ℝ) := (1 - t) • p
  have hf : ContinuousOn (fun q : ℝ × E => f q.2) (Icc 0 1 ×ˢ closure U) :=
    h.2.2.1.comp continuousOn_snd fun _ hq => hq.2
  have hH : ContinuousOn H (Icc 0 1 ×ˢ closure U) :=
    hf.sub (continuousOn_fst.smul continuousOn_const)
  have hQ : Continuous Q := (continuous_const.sub continuous_id).smul continuous_const
  have havoid (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ frontier U) :
      H (t, x) ≠ Q t := by
    intro he
    apply h.2.2.2
    refine ⟨x, hx, ?_⟩
    change f x - t • p = (1 - t) • p at he
    calc
      f x = (f x - t • p) + t • p := (sub_add_cancel _ _).symm
      _ = (1 - t) • p + t • p := by rw [he]
      _ = p := by rw [← add_smul, sub_add_cancel, one_smul]
  have he := d.homotopy_invariance h.1 h.2.1 hH hQ.continuousOn havoid
    0 (by simp) 1 (by simp)
  simpa only [H, Q, zero_smul, sub_zero, one_smul, sub_self] using he

/-- The degree is determined by the boundary values of the map. -/
theorem value_eq_of_eqOn_frontier (h : Admissible f U p) (hg : ContinuousOn g (closure U))
    (heq : EqOn f g (frontier U)) :
    d.value f U p = d.value g U p := by
  let H (q : ℝ × E) := (1 - q.1) • f q.2 + q.1 • g q.2
  have hf : ContinuousOn (fun q : ℝ × E => f q.2) (Icc 0 1 ×ˢ closure U) :=
    h.2.2.1.comp continuousOn_snd fun _ hq => hq.2
  have hg' : ContinuousOn (fun q : ℝ × E => g q.2) (Icc 0 1 ×ˢ closure U) :=
    hg.comp continuousOn_snd fun _ hq => hq.2
  have hH : ContinuousOn H (Icc 0 1 ×ˢ closure U) :=
    ((continuousOn_const.sub continuousOn_fst).smul hf).add (continuousOn_fst.smul hg')
  have hav (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ frontier U) :
      H (t, x) ≠ p := by
    intro hh
    apply h.2.2.2
    refine ⟨x, hx, ?_⟩
    change (1 - t) • f x + t • g x = p at hh
    rwa [← heq hx, ← add_smul, sub_add_cancel, one_smul] at hh
  have hh := d.homotopy_invariance h.1 h.2.1 hH (continuousOn_const (c := p)) hav
    0 (by simp) 1 (by simp)
  simpa only [H, sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add] using hh

/-- Disjoint open sets whose union is the domain give domain decomposition for the degree. -/
theorem value_disjoint_union (h : Admissible f U p) {U₁ U₂ : Set E}
    (h₁ : IsOpen U₁) (h₂ : IsOpen U₂) (hd : Disjoint U₁ U₂) (he : U₁ ∪ U₂ = U) :
    d.value f U p = d.value f U₁ p + d.value f U₂ p := by
  refine d.additivity h (he ▸ subset_union_left) (he ▸ subset_union_right) h₁ h₂ hd ?_
  intro x hx hp
  rw [he]
  by_contra hnot
  have hb : x ∈ frontier U := by
    rw [frontier, h.1.interior_eq]
    exact ⟨hx, hnot⟩
  exact h.2.2.2 ⟨x, hb, hp⟩

end BrouwerDegree
