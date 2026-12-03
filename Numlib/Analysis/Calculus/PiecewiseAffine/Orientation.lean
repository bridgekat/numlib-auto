/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Numlib.Analysis.Calculus.PiecewiseAffine

/-!
# Coherent orientation

A coherently oriented piecewise affine map has a finite family of pieces whose linear
parts all have determinants of a common nonzero sign. This gives norm divergence at
infinity and finite fibers, since all selected affine pieces are injective.
-/

open Set Filter Bornology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coherent orientation means that the affine pieces can be chosen to have all positive
determinants or all negative determinants. -/
def IsCoherentlyOriented [FiniteDimensional ℝ E] (f : E → E) : Prop :=
  Continuous f ∧ ∃ S : Finset (E →ᴬ[ℝ] E), (∀ x, ∃ p ∈ S, f x = p x) ∧
    ((∀ p ∈ S, 0 < p.toAffineMap.linear.det) ∨ (∀ p ∈ S, p.toAffineMap.linear.det < 0))

variable [FiniteDimensional ℝ E]

/-- A coherently oriented map is piecewise affine. -/
theorem IsCoherentlyOriented.isPiecewiseAffine {f : E → E} (hf : IsCoherentlyOriented f) :
    IsPiecewiseAffine f := by
  obtain ⟨hc, S, hS, _⟩ := hf
  exact ⟨hc, S, hS⟩

private theorem IsCoherentlyOriented.exists_injective_pieces {f : E → E}
    (hf : IsCoherentlyOriented f) :
    ∃ S : Finset (E →ᴬ[ℝ] E), (∀ x, ∃ p ∈ S, f x = p x) ∧
      ∀ p ∈ S, Function.Injective p := by
  obtain ⟨_, S, hS, hsign⟩ := hf
  refine ⟨S, hS, fun p hp => p.toAffineMap.linear_injective_iff.mp ?_⟩
  rw [← LinearMap.ker_eq_bot]
  by_contra hne
  have hz := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne
  rcases hsign with hpos | hneg
  · exact (hpos p hp).ne' hz
  · exact (hneg p hp).ne hz

/-- The norm of a coherently oriented map diverges to infinity as the input escapes
every bounded set. -/
theorem IsCoherentlyOriented.tendsto_norm_cobounded_atTop {f : E → E}
    (hf : IsCoherentlyOriented f) : Tendsto (fun x => ‖f x‖) (cobounded E) atTop := by
  obtain ⟨S, hS, hi⟩ := hf.exists_injective_pieces
  refine tendsto_atTop.2 fun r => ?_
  have hb : ∀ᶠ x in cobounded E, ∀ p ∈ S, r ≤ ‖p x‖ := by
    refine S.eventually_all.mpr fun p hp => ?_
    obtain ⟨_, ha⟩ :=
      AffineMap.antilipschitzWith_of_finiteDimensional (f := p.toAffineMap) (hi p hp)
    exact (_root_.tendsto_norm_cobounded_atTop.comp ha.tendsto_cobounded).eventually_ge_atTop r
  exact hb.mono fun x hx => by
    obtain ⟨p, hp, he⟩ := hS x
    rw [he]
    exact hx p hp

/-- A coherently oriented map has finite fibers. -/
theorem IsCoherentlyOriented.finite_preimage_singleton {f : E → E}
    (hf : IsCoherentlyOriented f) (q : E) : (f ⁻¹' {q}).Finite := by
  obtain ⟨S, hS, hi⟩ := hf.exists_injective_pieces
  refine
    (S.finite_toSet.biUnion fun p hp => (finite_singleton q).preimage (hi p hp).injOn).subset ?_
  intro x hx
  obtain ⟨p, hp, he⟩ := hS x
  exact mem_iUnion₂.mpr ⟨p, hp, by simpa only [mem_preimage, ← he] using hx⟩
