import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Numlib.Analysis.Analytic.TransverseQuadraticArcs

/-!
# Coordinate-free multiplicity-two planar curve selection
-/

open Filter Set Topology

namespace RealAnalyticGeometry

private noncomputable def planeDirectionMap (v : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (v.2, -v.1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v

private theorem planeDirectionMap_injective {v : ℝ × ℝ} (hv : v ≠ 0) :
    Function.Injective (planeDirectionMap v) := by
  refine (injective_iff_map_eq_zero (planeDirectionMap v)).mpr ?_
  intro z hz
  have h₁ : z.1 * v.2 + z.2 * v.1 = 0 := congrArg Prod.fst hz
  have h₂ : z.1 * (-v.1) + z.2 * v.2 = 0 := congrArg Prod.snd hz
  have hden : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := by
    intro h
    have h₁v : v.1 = 0 := by nlinarith only [h, sq_nonneg v.2]
    have h₂v : v.2 = 0 := by nlinarith only [h, sq_nonneg v.1]
    exact hv (Prod.ext h₁v h₂v)
  have hz₁ : z.1 * (v.1 ^ 2 + v.2 ^ 2) = 0 := by
    linear_combination v.2 * h₁ - v.1 * h₂
  have hz₂ : z.2 * (v.1 ^ 2 + v.2 ^ 2) = 0 := by
    linear_combination v.1 * h₁ + v.2 * h₂
  exact Prod.ext ((mul_eq_zero.mp hz₁).resolve_right hden)
    ((mul_eq_zero.mp hz₂).resolve_right hden)

/-- A nonzero first or second derivative along one line gives analytic curve selection for
a punctured semianalytic germ contained in the corresponding analytic level set. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_directional_order_le_two
    {S : Set (ℝ × ℝ)} (hS : IsSemianalytic S) {x : ℝ × ℝ}
    (hcl : x ∈ closure S) (hmiss : x ∉ S)
    {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f x)
    (hlevel : ∀ᶠ z in 𝓝[S] x, f z = f x) {v : ℝ × ℝ} (hv : v ≠ 0)
    (horder : deriv (fun t : ℝ ↦ f (x + t • v)) 0 ≠ 0 ∨
      deriv (deriv (fun t : ℝ ↦ f (x + t • v))) 0 ≠ 0) :
    HasAnalyticArcWithinAt S x := by
  let L := planeDirectionMap v
  let e := (LinearEquiv.ofInjectiveEndo L.toLinearMap
    (planeDirectionMap_injective hv)).toContinuousLinearEquiv
  let A := e.toHomeomorph.trans (Homeomorph.addLeft x)
  have he (z : ℝ × ℝ) : A z = x + L z := rfl
  have hA : AnalyticOnNhd ℝ A univ := by
    intro z _
    change AnalyticAt ℝ (fun w ↦ x + L w) z
    exact analyticAt_const.add (L.analyticAt z)
  have hA₀ : A (0, 0) = x := by rw [he, show (0, 0) = (0 : ℝ × ℝ) from rfl, map_zero, add_zero]
  let T := A ⁻¹' S
  have hT := hS.preimage hA
  have hclT : (0, 0) ∈ closure T :=
    A.isOpenMap.preimage_closure_subset_closure_preimage (show A (0, 0) ∈ closure S by rwa [hA₀])
  have hmissT : (0, 0) ∉ T := by
    change A (0, 0) ∉ S
    rwa [hA₀]
  let F : ℝ × ℝ → ℝ := f ∘ A
  have hF : AnalyticAt ℝ F (0, 0) := hf.comp_of_eq (hA _ (mem_univ _)) hA₀
  have hAt : Tendsto A (𝓝 ((0, 0) : ℝ × ℝ)) (𝓝 x) := by
    simpa only [hA₀] using (A.continuous.continuousAt (x := (0, 0))).tendsto
  have hAT : Tendsto A (𝓝[T] ((0, 0) : ℝ × ℝ)) (𝓝[S] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hAt.mono_left nhdsWithin_le_nhds, ?_⟩
    exact self_mem_nhdsWithin
  have hFT : ∀ᶠ z in 𝓝[T] ((0, 0) : ℝ × ℝ), F z = F (0, 0) := by
    simpa only [F, Function.comp_apply, hA₀] using hAT.eventually hlevel
  have hline : (fun y : ℝ ↦ F (0, y)) = (fun t : ℝ ↦ f (x + t • v)) := by
    funext t
    simp [F, he, L, planeDirectionMap, ContinuousLinearMap.smulRight_apply]
  have hd : deriv (fun y : ℝ ↦ F (0, y)) 0 ≠ 0 ∨
      deriv (fun y : ℝ ↦ deriv (fun t : ℝ ↦ F (0, t)) y) 0 ≠ 0 := by
    rw [hline]
    exact horder
  have harc := hT.hasAnalyticArcWithinAt_of_transverse_order_le_two hclT hmissT hF hFT hd
  rw [← hA₀]
  exact harc.mapsTo hA (fun _ hz ↦ hz)

private theorem line_derivatives {f : ℝ × ℝ → ℝ} {x v : ℝ × ℝ}
    (hf : AnalyticAt ℝ f x) :
    deriv (fun t : ℝ ↦ f (x + t • v)) 0 = fderiv ℝ f x v ∧
      deriv (deriv (fun t : ℝ ↦ f (x + t • v))) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
  let ℓ (t : ℝ) := x + t • v
  have hdℓ (t : ℝ) : HasDerivAt ℓ v t := by
    simpa [ℓ] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hℓ₀ : ℓ 0 = x := by simp [ℓ]
  have hℓ : Tendsto ℓ (𝓝 0) (𝓝 x) := by
    simpa only [hℓ₀] using (hdℓ 0).continuousAt.tendsto
  have hd₀ := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hdℓ 0) hℓ₀.symm
  have hd : deriv (f ∘ ℓ) =ᶠ[𝓝 0] fun t ↦ fderiv ℝ f (ℓ t) v := by
    filter_upwards [hℓ.eventually hf.eventually_analyticAt] with t ht
    exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hdℓ t)).deriv
  have hF := hf.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hdℓ 0) hℓ₀.symm
  have hΓ := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hF
  exact ⟨hd₀.deriv, (hΓ.congr_of_eventuallyEq hd).deriv⟩

/-- A planar analytic level germ with a nonzero first or second Fréchet derivative admits
analytic curve selection on every punctured semianalytic subset. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_nonzero_first_or_second_fderiv
    {S : Set (ℝ × ℝ)} (hS : IsSemianalytic S) {x : ℝ × ℝ}
    (hcl : x ∈ closure S) (hmiss : x ∉ S)
    {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f x)
    (hlevel : ∀ᶠ z in 𝓝[S] x, f z = f x)
    (horder : fderiv ℝ f x ≠ 0 ∨ fderiv ℝ (fderiv ℝ f) x ≠ 0) :
    HasAnalyticArcWithinAt S x := by
  rcases horder with hfirst | hsecond
  · obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ f x v ≠ 0 := by
      by_contra! hn
      exact hfirst (ContinuousLinearMap.ext hn)
    have hv₀ : v ≠ 0 := by
      rintro rfl
      exact hv (map_zero _)
    exact hS.hasAnalyticArcWithinAt_of_directional_order_le_two hcl hmiss hf hlevel hv₀
      (Or.inl ((line_derivatives hf).1.trans_ne hv))
  · let B := fderiv ℝ (fderiv ℝ f) x
    have hs : IsSymmSndFDerivAt ℝ f x := hf.contDiffAt.isSymmSndFDerivAt_of_omega
    obtain ⟨v, hv⟩ : ∃ v, B v v ≠ 0 := by
      by_contra! hn
      apply hsecond
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro w
      change B u w = 0
      have h := hn (u + w)
      have hsymm : B u w = B w u := hs u w
      simp only [map_add, add_apply, hn u, hn w, ← hsymm] at h
      linarith only [h]
    have hv₀ : v ≠ 0 := by
      rintro rfl
      exact hv (by simp [B])
    exact hS.hasAnalyticArcWithinAt_of_directional_order_le_two hcl hmiss hf hlevel hv₀
      (Or.inr ((line_derivatives hf).2.trans_ne hv))

end RealAnalyticGeometry
