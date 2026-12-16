/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Local coordinates in the fibers of a submersion
-/

open ContinuousLinearMap Filter
open scoped Topology

namespace ContDiffAt

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [completeE : CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [completeF : CompleteSpace F]

include completeE completeF in
/-- Near a zero of a smooth map with split-surjective derivative, the map's
value and the kernel component of the displacement give local coordinates. -/
theorem exists_fiber_coordinates_of_rightInverse {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 1 f x) (hx : f x = 0) {R : F →L[ℝ] E}
    (hR : (fderiv ℝ f x).comp R = ContinuousLinearMap.id ℝ F) :
    let D := fderiv ℝ f x
    let V := ContinuousLinearMap.id ℝ E - R.comp D
    ∃ Φ : F × E → E, ContDiffAt ℝ 1 Φ (0, 0) ∧ Φ (0, 0) = x ∧
      HasFDerivAt Φ (R.comp (ContinuousLinearMap.fst ℝ F E) +
        V.comp (ContinuousLinearMap.snd ℝ F E)) (0, 0) ∧
      (∀ᶠ w in 𝓝 (0, 0), f (Φ w) = w.1) ∧
      (∀ᶠ y in 𝓝 x, Φ (f y, V (y - x)) = y) ∧
      ∀ᶠ w in 𝓝 (0, 0), ∃ lift : E → F × E, ContinuousAt lift (Φ w) ∧
        lift (Φ w) = w ∧ (∀ᶠ y in 𝓝 (Φ w), Φ (lift y) = y) := by
  let D := fderiv ℝ f x
  let V := ContinuousLinearMap.id ℝ E - R.comp D
  let U := F × E
  let J : U →L[ℝ] F := ContinuousLinearMap.fst ℝ F E
  let K : U →L[ℝ] E := ContinuousLinearMap.snd ℝ F E
  let M : U × F →L[ℝ] E :=
    K.comp (ContinuousLinearMap.fst ℝ U F) + R.comp (ContinuousLinearMap.snd ℝ U F)
  let H (w : U × F) := f (x + M w) - J w.1
  have hM₀ : x + M (0, 0) = x := by
    change x + M 0 = x
    rw [map_zero, add_zero]
  have hH : ContDiffAt ℝ 1 H ((0, 0), 0) := by
    have hc : ContDiffAt ℝ 1 f (x + M (0, 0)) := hM₀.symm ▸ hf
    have ht : ContDiffAt ℝ 1 (fun w : U × F => x + M w) ((0, 0), 0) :=
      contDiffAt_const.add M.contDiff.contDiffAt
    exact (hc.comp ((0, 0), 0) ht).sub
      (J.comp (ContinuousLinearMap.fst ℝ U F)).contDiff.contDiffAt
  have hH₀ : H ((0, 0), 0) = 0 := by
    change f (x + M (0, 0)) - J 0 = 0
    rw [hM₀, hx, map_zero, sub_self]
  have hD : fderiv ℝ H ((0, 0), 0) =
      D.comp M - J.comp (ContinuousLinearMap.fst ℝ U F) := by
    have hM₀' : x + M ((0, 0), 0) = x := by
      rw [Prod.mk_zero_zero, Prod.mk_zero_zero, map_zero, add_zero]
    have hd : HasFDerivAt f D (x + M ((0, 0), 0)) := by
      rw [hM₀']
      exact (hf.differentiableAt one_ne_zero).hasFDerivAt
    have h1 : HasFDerivAt (fun w : U × F => x + M w) M ((0, 0), 0) :=
      M.hasFDerivAt.const_add x
    have h2 : HasFDerivAt (fun w : U × F => f (x + M w)) (D.comp M) ((0, 0), 0) :=
      HasFDerivAt.comp (g := f) (f := fun w : U × F => x + M w) (g' := D) (f' := M)
        (x := ((0, 0), 0)) hd h1
    have h3 : HasFDerivAt H (D.comp M - J.comp (ContinuousLinearMap.fst ℝ U F)) ((0, 0), 0) :=
      h2.sub (J.comp (ContinuousLinearMap.fst ℝ U F)).hasFDerivAt
    exact h3.fderiv
  have hr : (fderiv ℝ H ((0, 0), 0)).comp (ContinuousLinearMap.inr ℝ U F) =
      ContinuousLinearMap.id ℝ F := by
    rw [hD]
    apply ContinuousLinearMap.ext
    intro u
    have he : D (R u) = u := congrArg (fun L : F →L[ℝ] F => L u) hR
    change D (K 0 + R u) - J 0 = u
    rw [map_zero, map_zero, zero_add, sub_zero, he]
  have hl : (fderiv ℝ H ((0, 0), 0)).comp (ContinuousLinearMap.inl ℝ U F) =
      D.comp K - J := by
    rw [hD]
    apply ContinuousLinearMap.ext
    intro w
    change D (K w + R 0) - J w = D (K w) - J w
    simp only [map_zero, add_zero]
  have hInv : ((fderiv ℝ H ((0, 0), 0)).comp
      (ContinuousLinearMap.inr ℝ U F)).IsInvertible := by
    rw [hr]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ F)
  let ψ := hH.implicitFunction one_ne_zero hInv
  have hψ₀ : ψ (0, 0) = 0 := hH.implicitFunction_apply_self one_ne_zero hInv
  have hψc := hH.contDiffAt_implicitFunction one_ne_zero hInv
  have hψd : HasFDerivAt ψ (J - D.comp K) (0, 0) := by
    have H := (hH.hasStrictFDerivAt_implicitFunction one_ne_zero hInv).hasFDerivAt
    rw [hr, hl] at H
    simpa using H
  let Φ (w : U) := x + w.2 + R (ψ w)
  refine ⟨Φ, (contDiffAt_const.add contDiffAt_snd).add
    (R.contDiff.contDiffAt.comp _ hψc), by simp [Φ, hψ₀], ?_, ?_, ?_, ?_⟩
  · have hΦ : HasFDerivAt Φ (K + R.comp (J - D.comp K)) (0, 0) :=
      (K.hasFDerivAt.const_add x).add (R.hasFDerivAt.comp _ hψd)
    convert hΦ using 1
    apply ContinuousLinearMap.ext
    intro w
    change R w.1 + (w.2 - R (D w.2)) = w.2 + R (w.1 - D w.2)
    rw [map_sub]
    abel
  · filter_upwards [hH.eventually_apply_implicitFunction one_ne_zero hInv] with w hw
    have he : H (w, ψ w) = 0 := hw.trans hH₀
    apply sub_eq_zero.mp
    change f (x + (w.2 + R (ψ w))) - w.1 = 0 at he
    simpa only [Φ, add_assoc] using he
  · let p (y : E) : U × F := ((f y, V (y - x)), D (y - x))
    have hp₀ : p x = ((0, 0), 0) := by simp [p, hx]
    have hpc : ContinuousAt p x := (hf.continuousAt.prodMk
      (V.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const))).prodMk
        (D.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const))
    have hp : Tendsto p (𝓝 x) (𝓝 ((0, 0), 0)) := hp₀ ▸ hpc.tendsto
    filter_upwards [hp.eventually (hH.eventually_apply_eq_iff_implicitFunction
      one_ne_zero hInv)] with y hy
    have he : x + M (p y) = y := by
      change x + ((y - x - R (D (y - x))) + R (D (y - x))) = y
      abel
    have hy₀ : H (p y) = H ((0, 0), 0) := by
      change f (x + M (p y)) - f y = H ((0, 0), 0)
      rw [he, hH₀, sub_self]
    have hval : ψ (f y, V (y - x)) = D (y - x) := hy.mp hy₀
    change x + (V (y - x) + R (D (y - x))) = y at he
    change x + V (y - x) + R (ψ (f y, V (y - x))) = y
    rw [hval, add_assoc]
    exact he
  · let Z : Set (U × F) := {w | H w = H ((0, 0), 0) ↔ ψ w.1 = w.2}
    have hZ : Z ∈ 𝓝 ((0, 0), 0) :=
      hH.eventually_apply_eq_iff_implicitFunction one_ne_zero hInv
    have hpair : Tendsto (fun w : U => (w, ψ w)) (𝓝 (0, 0)) (𝓝 ((0, 0), 0)) := by
      have hψT : Tendsto ψ (𝓝 (0, 0)) (𝓝 (ψ (0, 0))) := hψc.continuousAt.tendsto
      rw [hψ₀] at hψT
      exact tendsto_id.prodMk_nhds hψT
    have hΦT : Tendsto Φ (𝓝 (0, 0)) (𝓝 x) := by
      have hc : ContinuousAt Φ (0, 0) := (continuousAt_const.add continuous_snd.continuousAt).add
        (R.continuous.continuousAt.comp hψc.continuousAt)
      simpa only [Φ, hψ₀, zero_add, add_zero, map_zero] using hc.tendsto
    have hfe : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y := hf.eventually (by decide)
    filter_upwards [hpair.eventually (interior_mem_nhds.mpr hZ),
      hH.eventually_apply_implicitFunction one_ne_zero hInv, hΦT.eventually hfe]
      with w hwZ hwH hwc
    let p (y : E) : U × F := ((f y, w.2 + V (y - Φ w)), ψ w + D (y - Φ w))
    have hfw : f (Φ w) = w.1 := by
      have He : H (w, ψ w) = 0 := hwH.trans hH₀
      change f (x + (w.2 + R (ψ w))) - w.1 = 0 at He
      simpa only [Φ, add_assoc] using sub_eq_zero.mp He
    have hp₀ : p (Φ w) = (w, ψ w) := by
      rcases w with ⟨u, v⟩
      simp [p, hfw]
    have hfwc : ContDiffAt ℝ 1 f (Φ w) := hwc
    have hpc : ContinuousAt p (Φ w) := (hfwc.continuousAt.prodMk
      (continuousAt_const.add (V.continuous.continuousAt.comp
        (continuousAt_id.sub continuousAt_const)))).prodMk
          (continuousAt_const.add (D.continuous.continuousAt.comp
            (continuousAt_id.sub continuousAt_const)))
    refine ⟨fun y => (p y).1, continuous_fst.continuousAt.comp hpc, congrArg Prod.fst hp₀, ?_⟩
    have hp : Tendsto p (𝓝 (Φ w)) (𝓝 (w, ψ w)) := hp₀ ▸ hpc.tendsto
    filter_upwards [hp.eventually (isOpen_interior.mem_nhds hwZ)] with y hy
    have he : x + M (p y) = y := by
      change x + ((w.2 + (y - Φ w - R (D (y - Φ w)))) + R (ψ w + D (y - Φ w))) = y
      rw [map_add]
      dsimp only [Φ]
      abel
    have hy₀ : H (p y) = H ((0, 0), 0) := by
      change f (x + M (p y)) - f y = H ((0, 0), 0)
      rw [he, hH₀, sub_self]
    have hval := (show p y ∈ Z from interior_subset hy).mp hy₀
    change x + (p y).1.2 + R (ψ (p y).1) = y
    rw [hval, add_assoc]
    exact he

end ContDiffAt
