/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Order.IntermediateValue
import Numlib.Analysis.Calculus.PiecewiseAffine.Orientation

/-!
# Coherent orientation on a line

A common nonzero determinant sign gives a uniform positive lower slope
bound after choosing the corresponding orientation of the target line.
-/

open Filter Set
open scoped Topology

private theorem det_linearMap_real (L : ℝ →ₗ[ℝ] ℝ) : LinearMap.det L = L 1 := by
  have he : L = L 1 • LinearMap.id := by
    apply LinearMap.ext
    intro x
    have hx := L.map_smul x (1 : ℝ)
    simpa [mul_comm] using hx
  calc
    _ = LinearMap.det (L 1 • LinearMap.id : ℝ →ₗ[ℝ] ℝ) :=
      congrArg LinearMap.det he
    _ = _ := by simp

private theorem injective_of_signed_slope {f : ℝ → ℝ} (hc : Continuous f)
    {S : Finset (ℝ →ᴬ[ℝ] ℝ)} (hS : ∀ x, ∃ p ∈ S, f x = p x) (s : ℝ)
    (hs : ∀ p ∈ S, 0 < s * p.toAffineMap.linear 1) : Function.Injective f := by
  obtain ⟨p₀, hp₀, -⟩ := hS 0
  obtain ⟨pmin, hpmin, hmin⟩ :=
    S.exists_min_image (fun p => s * p.toAffineMap.linear 1) ⟨p₀, hp₀⟩
  let a := s * pmin.toAffineMap.linear 1
  have ha : 0 < a := hs pmin hpmin
  have ha₀ (p : ℝ →ᴬ[ℝ] ℝ) (hp : p ∈ S) : a ≤ s * p.toAffineMap.linear 1 :=
    hmin p hp
  let g : ℝ → ℝ := fun x => s * f x - a * x
  have hg : Continuous g := by fun_prop
  have hlocal (x : ℝ) : ∀ᶠ y in 𝓝[>] x, g x ≤ g y := by
    have hnear : ∀ᶠ y in 𝓝 x, ∀ p ∈ S, f y = p y → f x = p x := by
      refine S.eventually_all.mpr fun p _ => ?_
      by_cases he : f x = p x
      · exact Eventually.of_forall fun _ _ => he
      · have hn : ∀ᶠ y in 𝓝 x, f y ≠ p y := (isOpen_ne_fun hc p.cont).mem_nhds he
        exact hn.mono fun _ hne h => (hne h).elim
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (a := x) (s := Ioi x)] with y hy hxy
    obtain ⟨p, hp, he⟩ := hS y
    have hdecomp (z : ℝ) : p z = z * p.toAffineMap.linear 1 + p 0 := by
      have h := p.toAffineMap.linear.map_smul z (1 : ℝ)
      have h' : p z = p.toAffineMap.linear z + p 0 := congrFun p.decomp z
      simp only [smul_eq_mul, mul_one] at h
      rw [h', h]
    have hnonneg := mul_nonneg (sub_nonneg.mpr (ha₀ p hp)) (sub_nonneg.mpr hxy.le)
    dsimp [g]
    rw [hy p hp he, he, hdecomp x, hdecomp y]
    nlinarith only [hnonneg]
  have hmono : Monotone g := by
    intro x y hxy
    let T := {t | g x ≤ g t}
    have hT : IsClosed T := isClosed_le continuous_const hg
    have hx : x ∈ T := by
      change g x ≤ g x
      exact le_rfl
    exact (hT.inter isClosed_Icc).mem_of_ge_of_forall_exists_gt hx hxy fun t ht => by
      have htT : g x ≤ g t := ht.1
      have hnear : ∀ᶠ u in 𝓝[>] t, u ∈ Ioo t y := Ioo_mem_nhdsGT ht.2.2
      obtain ⟨u, hu, htu⟩ := (hnear.and (hlocal t)).exists
      exact ⟨u, htT.trans htu, hu.1, hu.2.le⟩
  have hstrict : StrictMono (fun x => s * f x) := by
    intro x y hxy
    have h := hmono hxy.le
    change s * f x - a * x ≤ s * f y - a * y at h
    linarith [mul_pos ha (sub_pos.mpr hxy)]
  intro x y h
  exact hstrict.injective (congrArg (fun z => s * z) h)

private theorem injective_coherentlyOriented_real {f : ℝ → ℝ} (hf : IsCoherentlyOriented f) :
    Function.Injective f := by
  obtain ⟨hc, S, hS, hsign⟩ := hf
  rcases hsign with hp | hn
  · refine injective_of_signed_slope hc hS 1 fun p hpS => ?_
    simpa only [det_linearMap_real, one_mul] using hp p hpS
  · refine injective_of_signed_slope hc hS (-1) fun p hpS => ?_
    simpa only [det_linearMap_real, neg_mul, one_mul, neg_pos] using hn p hpS

/-- A coherently oriented map on a real one-dimensional space is injective. -/
theorem IsCoherentlyOriented.injective_of_finrank_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → E} (hf : IsCoherentlyOriented f)
    (hd : Module.finrank ℝ E = 1) : Function.Injective f := by
  classical
  let eₗ := LinearEquiv.ofFinrankEq E ℝ (hd.trans (Module.finrank_self ℝ).symm)
  let e : E ≃L[ℝ] ℝ := eₗ.toContinuousLinearEquiv
  let g : ℝ → ℝ := fun t => e (f (e.symm t))
  obtain ⟨hc, S, hS, hdet⟩ := hf
  let T (p : E →ᴬ[ℝ] E) : ℝ →ᴬ[ℝ] ℝ :=
    e.toContinuousLinearMap.toContinuousAffineMap.comp
      (p.comp e.symm.toContinuousLinearMap.toContinuousAffineMap)
  have hT (p : E →ᴬ[ℝ] E) : (T p).toAffineMap.linear.det = p.toAffineMap.linear.det := by
    exact LinearMap.det_conj p.toAffineMap.linear e.toLinearEquiv
  have hg : IsCoherentlyOriented g := by
    refine ⟨e.continuous.comp (hc.comp e.symm.continuous), S.image T, ?_, ?_⟩
    · intro t
      obtain ⟨p, hp, he⟩ := hS (e.symm t)
      exact ⟨T p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, congrArg e he⟩
    · rcases hdet with hpos | hneg
      · refine Or.inl fun p hp => ?_
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        simpa only [hT] using hpos q hq
      · refine Or.inr fun p hp => ?_
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        simpa only [hT] using hneg q hq
  intro x y h
  have he : g (e x) = g (e y) := by
    simpa only [g, e.symm_apply_apply] using congrArg e h
  exact e.injective (injective_coherentlyOriented_real hg he)
