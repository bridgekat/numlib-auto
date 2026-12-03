/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Numlib.Analysis.Calculus.PiecewiseAffine

/-!
# Global Lipschitz bounds for piecewise affine maps

Near a point, an affine piece can occur only when it agrees with the map at that point.
A common Lipschitz bound for the affine family gives a bound from each point to nearby
points and then, by continuous induction along a segment, to every other point.
-/

open Set Filter
open scoped Topology NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous selection from a finite family of affine maps on a finite-dimensional
space is globally Lipschitz. -/
theorem IsPiecewiseAffine.exists_lipschitzWith [FiniteDimensional ℝ E] {f : E → F}
    (hf : IsPiecewiseAffine f) : ∃ K : ℝ≥0, LipschitzWith K f := by
  classical
  obtain ⟨hcont, S, hS⟩ := hf
  choose k hk using fun p : E →ᴬ[ℝ] F => p.toAffineMap.lipschitzWith_of_finiteDimensional
  let K := S.sup k
  have hK (p : E →ᴬ[ℝ] F) (hp : p ∈ S) : LipschitzWith K p :=
    (hk p).weaken (Finset.le_sup hp)
  have hlocal (x : E) : ∀ᶠ y in 𝓝 x, dist (f x) (f y) ≤ K * dist x y := by
    have ha : ∀ᶠ y in 𝓝 x, ∀ p ∈ S, f y = p y → f x = p x := by
      refine S.eventually_all.mpr fun p _ => ?_
      by_cases hp : f x = p x
      · exact Eventually.of_forall fun _ _ => hp
      · have he : ∀ᶠ y in 𝓝 x, f y ≠ p y := (isOpen_ne_fun hcont p.cont).mem_nhds hp
        exact he.mono fun _ hne heq => (hne heq).elim
    filter_upwards [ha] with y hy
    obtain ⟨p, hp, hep⟩ := hS y
    rw [hy p hp hep, hep]
    exact (hK p hp).dist_le_mul x y
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  let g : ℝ → E := fun t => x + t • (y - x)
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 = x := by simp [g]
  have hg1 : g 1 = y := by simp [g]
  have hgdist (t u : ℝ) :
      dist (g t) (g u) = |u - t| * dist x y := by
    rw [dist_comm (g t), dist_eq_norm, dist_comm x, dist_eq_norm]
    have he : g u - g t = (u - t) • (y - x) := by dsimp [g]; module
    rw [he, norm_smul, Real.norm_eq_abs]
  let T := {t : ℝ | dist (f x) (f (g t)) ≤ K * t * dist x y}
  have hT : IsClosed T := isClosed_le (continuous_const.dist (hcont.comp hg)) (by fun_prop)
  have h0 : 0 ∈ T := by simp [T, hg0]
  have h1 : (1 : ℝ) ∈ T := by
    refine (hT.inter isClosed_Icc).mem_of_ge_of_forall_exists_gt h0 zero_le_one ?_
    intro t ht
    have hev : ∀ᶠ u in 𝓝[>] t, dist (f (g t)) (f (g u)) ≤ K * dist (g t) (g u) :=
      ((hg.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).eventually (hlocal (g t))
    have hnear : ∀ᶠ u in 𝓝[>] t, u ∈ Ioo t 1 := Ioo_mem_nhdsGT ht.2.2
    obtain ⟨u, hu, hub⟩ := (hnear.and hev).exists
    have htT : dist (f x) (f (g t)) ≤ K * t * dist x y := ht.1
    rw [hgdist, abs_of_nonneg (sub_nonneg.mpr hu.1.le)] at hub
    refine ⟨u, ?_, hu.1, hu.2.le⟩
    change dist (f x) (f (g u)) ≤ K * u * dist x y
    calc
      _ ≤ dist (f x) (f (g t)) + dist (f (g t)) (f (g u)) := dist_triangle _ _ _
      _ ≤ K * t * dist x y + K * ((u - t) * dist x y) := add_le_add htT hub
      _ = _ := by ring
  simpa only [T, mem_ofPred_eq, hg1, mul_one] using h1
