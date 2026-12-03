/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Order.LeftRightNhds
import Numlib.Analysis.Calculus.PiecewiseAffine.Orientation

/-!
# Coherent orientation of an exact local model

On a ray approaching the base point a selected affine piece can occur only
if it also agrees with the original map at the base point. Positive
homogeneity identifies the derivative on the whole ray with the linear part
of that piece.
-/

open Filter Set
open scoped Topology

/-- A positively homogeneous, continuous local model of a coherently oriented map
inherits coherent orientation. -/
theorem IsCoherentlyOriented.of_eventuallyEq_translated_homogeneous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → E} (hf : IsCoherentlyOriented f) (hg : Continuous g)
    (hs : ∀ (t : ℝ), 0 ≤ t → ∀ d, g (t • d) = t • g d) (x : E)
    (he : f =ᶠ[𝓝 x] fun y => f x + g (y - x)) : IsCoherentlyOriented g := by
  classical
  obtain ⟨hc, S, hS, hsign⟩ := hf
  let L (p : E →ᴬ[ℝ] E) := p.contLinear.toContinuousAffineMap
  refine ⟨hg, S.image L, ?_, ?_⟩
  · intro d
    have hnear : ∀ᶠ y in 𝓝 x, ∀ p ∈ S, f y = p y → f x = p x := by
      refine S.eventually_all.mpr fun p _ => ?_
      by_cases hp : f x = p x
      · exact Eventually.of_forall fun _ _ => hp
      · have ho : ∀ᶠ y in 𝓝 x, f y ≠ p y := (isOpen_ne_fun hc p.cont).mem_nhds hp
        exact ho.mono fun _ hn h => (hn h).elim
    let R : ℝ → E := fun t => x + t • d
    have hR : Continuous R := by fun_prop
    have hR₀ : R 0 = x := by simp [R]
    have ht : Tendsto R (𝓝[>] 0) (𝓝 x) :=
      hR₀ ▸ (hR.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨hnear', he'⟩, ht₀⟩ := ((ht.eventually (hnear.and he)).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    obtain ⟨p, hp, hy⟩ := hS (R t)
    have hx := hnear' p hp hy
    have hg' : f (R t) - f x = t • g d := by
      rw [he']
      dsimp [R]
      rw [add_sub_cancel_left, add_sub_cancel_left, hs t ht₀.le]
    have hL : p (R t) - p x = t • p.contLinear d := by
      have hl (z : E) : p z = p.contLinear z + p 0 := congrFun p.decomp z
      rw [hl (R t), hl x]
      dsimp [R]
      rw [map_add, map_smul, add_sub_add_right_eq_sub, add_sub_cancel_left]
    rw [hy, hx, hL] at hg'
    refine ⟨L p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
    have hcancel : ∀ z : E, t⁻¹ • (t • z) = z := fun z => inv_smul_smul₀ ht₀.ne' z
    simpa only [L, ContinuousLinearMap.coe_toContinuousAffineMap, hcancel] using
      congrArg (fun z : E => t⁻¹ • z) hg'.symm
  · rcases hsign with hp | hn
    · exact Or.inl fun q hq => by
        obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hq
        exact hp p hp'
    · exact Or.inr fun q hq => by
        obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hq
        exact hn p hp'
