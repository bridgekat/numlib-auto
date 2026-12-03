/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Numlib.Nonlinear.Newton.LinearApproximation
import Numlib.Nonlinear.Newton.UniformModelRemainder

/-!
# Linear Newton models of a pointwise minimum
-/

open Filter Set Topology

namespace Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → ℝ} {a : E}
variable {Tf Tg : E → Set (E →L[ℝ] ℝ)}

/-- The linear models of the active minimum branch, including both sets at ties. -/
noncomputable def minLinearModels (f g : E → ℝ) (Tf Tg : E → Set (E →L[ℝ] ℝ))
    (x : E) : Set (E →L[ℝ] ℝ) :=
  if f x < g x then Tf x else if g x < f x then Tg x else Tf x ∪ Tg x

/-- Minimum-model memberships record an active branch. -/
theorem mem_minLinearModels_iff {x : E} {A : E →L[ℝ] ℝ} :
    A ∈ minLinearModels f g Tf Tg x ↔
      (f x ≤ g x ∧ A ∈ Tf x) ∨ (g x ≤ f x ∧ A ∈ Tg x) := by
  unfold minLinearModels
  rcases lt_trichotomy (f x) (g x) with h | h | h
  · simp [h, h.le, h.not_ge]
  · simp [h]
  · simp [h, h.le, h.not_ge, not_lt_of_ge h.le]

/-- A minimum of two locally Lipschitz functions admits the models of the
active branches. Strong models on both branches give a strong model. -/
theorem IsLinearApproximationAt.min_linearModels
    (hf : IsLinearApproximationAt f Tf a) (hg : IsLinearApproximationAt g Tg a)
    (hfl : LocallyLipschitz f) (hgl : LocallyLipschitz g) :
    let T := minLinearModels f g Tf Tg
    IsLinearApproximationAt (fun x => min (f x) (g x)) T a ∧
      (StrongApproximationAt f (fun x => (fun A : E →L[ℝ] ℝ => (A : E → ℝ)) '' Tf x) a →
        StrongApproximationAt g (fun x => (fun A : E →L[ℝ] ℝ => (A : E → ℝ)) '' Tg x) a →
        StrongApproximationAt (fun x => min (f x) (g x))
          (fun x => (fun A : E →L[ℝ] ℝ => (A : E → ℝ)) '' T x) a) := by
  let T := minLinearModels f g Tf Tg
  let M (S : E → Set (E →L[ℝ] ℝ)) (x : E) := (fun A : E →L[ℝ] ℝ => (A : E → ℝ)) '' S x
  have hne (x : E) : (T x).Nonempty := by
    unfold T minLinearModels
    split_ifs
    · exact hf.nonempty x
    · exact hg.nonempty x
    · exact (hf.nonempty x).mono subset_union_left
  have hc (x : E) : IsCompact (T x) := by
    unfold T minLinearModels
    split_ifs
    · exact hf.compact x
    · exact hg.compact x
    · exact (hf.compact x).union (hg.compact x)
  have hNear {u v : E → ℝ} (hu : Continuous u) (hv : Continuous v) :
      ∀ᶠ x in 𝓝 a, u x ≤ v x → u a ≤ v a := by
    by_cases h : u a ≤ v a
    · exact Eventually.of_forall fun _ _ => h
    · have hl : ∀ᶠ x in 𝓝 a, v x < u x :=
        (hv.continuousAt (x := a)).eventually_lt (hu.continuousAt (x := a)) (lt_of_not_ge h)
      exact hl.mono fun _ hx hle => False.elim (hx.not_ge hle)
  have hF := hNear hfl.continuous hgl.continuous
  have hG := hNear hgl.continuous hfl.continuous
  have hUHC : UpperHemicontinuousAt T a := by
    rw [upperHemicontinuousAt_iff]
    intro S hS
    obtain ⟨O, hO, hTO, hOS⟩ := mem_nhdsSet_iff_exists.mp hS
    have hbranchF : ∀ᶠ x in 𝓝 a, f x ≤ g x → Tf x ⊆ O := by
      by_cases h : f a ≤ g a
      · have hsub : Tf a ⊆ O := fun A hA =>
          hTO (mem_minLinearModels_iff.mpr (Or.inl ⟨h, hA⟩))
        exact ((upperHemicontinuousAt_iff.mp hf.upperHemicontinuousAt) O
          (hO.mem_nhdsSet.mpr hsub)).mono fun _ hx _ => subset_of_mem_nhdsSet hx
      · exact hF.mono fun _ hx hle => (h (hx hle)).elim
    have hbranchG : ∀ᶠ x in 𝓝 a, g x ≤ f x → Tg x ⊆ O := by
      by_cases h : g a ≤ f a
      · have hsub : Tg a ⊆ O := fun A hA =>
          hTO (mem_minLinearModels_iff.mpr (Or.inr ⟨h, hA⟩))
        exact ((upperHemicontinuousAt_iff.mp hg.upperHemicontinuousAt) O
          (hO.mem_nhdsSet.mpr hsub)).mono fun _ hx _ => subset_of_mem_nhdsSet hx
      · exact hG.mono fun _ hx hle => (h (hx hle)).elim
    filter_upwards [hbranchF, hbranchG] with x hxF hxG
    refine mem_of_superset (hO.mem_nhdsSet.mpr ?_) hOS
    intro A hA
    rcases mem_minLinearModels_iff.mp hA with ⟨hle, hAf⟩ | ⟨hle, hAg⟩
    · exact hxF hle hAf
    · exact hxG hle hAg
  have hLift {C : E → ℝ}
      (hFb : ∀ᶠ x in 𝓝 a, ∀ A ∈ M Tf x, ‖f x + A (a - x) - f a‖ ≤ C x)
      (hGb : ∀ᶠ x in 𝓝 a, ∀ A ∈ M Tg x, ‖g x + A (a - x) - g a‖ ≤ C x) :
      ∀ᶠ x in 𝓝 a, ∀ A ∈ M T x,
        ‖min (f x) (g x) + A (a - x) - min (f a) (g a)‖ ≤ C x := by
    filter_upwards [hF, hG, hFb, hGb] with x hxF hxG hFb' hGb'
    rintro _ ⟨A, hA, rfl⟩
    rcases mem_minLinearModels_iff.mp hA with ⟨hle, hAf⟩ | ⟨hle, hAg⟩
    · rw [min_eq_left hle, min_eq_left (hxF hle)]
      exact hFb' _ (mem_image_of_mem _ hAf)
    · rw [min_eq_right hle, min_eq_right (hxG hle)]
      exact hGb' _ (mem_image_of_mem _ hAg)
  have hM0 : ∀ᶠ x in 𝓝 a, ∀ A ∈ M T x, A 0 = 0 := by
    refine Eventually.of_forall fun x A hA => ?_
    obtain ⟨B, _, heq⟩ := hA
    rw [← heq]
    exact map_zero B
  have hLin := approximationAt_of_eventually_norm_remainder_le
    (G := fun x => min (f x) (g x)) (A := M T)
    (Eventually.of_forall fun x => (hne x).image _) hM0
    (fun _ hε => hLift (hf.approximation.eventually_norm_remainder_le hε)
      (hg.approximation.eventually_norm_remainder_le hε))
  refine ⟨⟨(hfl.min hgl) a, hLin, hne, hc, hUHC⟩, ?_⟩
  rintro ⟨C, hC, hFb⟩ ⟨D, hD, hGb⟩
  have hCev := hFb.mono fun x hx A hA => (hx.2 A hA).2.trans
    (mul_le_mul_of_nonneg_right (le_max_left C D) (sq_nonneg _))
  have hDev := hGb.mono fun x hx A hA => (hx.2 A hA).2.trans
    (mul_le_mul_of_nonneg_right (le_max_right C D) (sq_nonneg _))
  exact ⟨max C D, hC.trans_le (le_max_left _ _),
    (hM0.and (hLift hCev hDev)).mono fun x hx =>
      ⟨(hne x).image _, fun A hA => ⟨hx.1 A hA, hx.2 A hA⟩⟩⟩

end Newton
