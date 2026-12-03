/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Numlib.Nonlinear.Newton.LinearApproximation
import Numlib.Nonlinear.Newton.UniformModelRemainder
import Numlib.Topology.Semicontinuity.CompactModels

/-!
# Linear Newton models of paired functions
-/

open Filter Set Topology

namespace Newton

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {f : E → F} {g : E → H} {a : E}
variable {Tf : E → Set (E →L[ℝ] F)} {Tg : E → Set (E →L[ℝ] H)}

/-- Pair one linear model of each component. -/
def pairLinearModels (Tf : E → Set (E →L[ℝ] F)) (Tg : E → Set (E →L[ℝ] H))
    (x : E) : Set (E →L[ℝ] F × H) :=
  (fun p : (E →L[ℝ] F) × (E →L[ℝ] H) => p.1.prod p.2) '' (Tf x ×ˢ Tg x)

private theorem continuous_opProd :
    Continuous (fun p : (E →L[ℝ] F) × (E →L[ℝ] H) => p.1.prod p.2) := by
  have heq : (fun p : (E →L[ℝ] F) × (E →L[ℝ] H) => p.1.prod p.2) =
      fun p => (ContinuousLinearMap.inl ℝ F H).comp p.1 +
        (ContinuousLinearMap.inr ℝ F H).comp p.2 := by
    funext p
    ext x <;> simp
  rw [heq]
  exact (continuous_const.clm_comp continuous_fst).add (continuous_const.clm_comp continuous_snd)

/-- Pairing linear Newton models preserves approximation and strong
approximation, with the product norm. -/
theorem IsLinearApproximationAt.pair_linearModels (hf : IsLinearApproximationAt f Tf a)
    (hg : IsLinearApproximationAt g Tg a) (hfl : LocallyLipschitz f) (hgl : LocallyLipschitz g) :
    let T := pairLinearModels Tf Tg
    IsLinearApproximationAt (fun x => (f x, g x)) T a ∧
      (StrongApproximationAt f (fun x => (fun A : E →L[ℝ] F => (A : E → F)) '' Tf x) a →
        StrongApproximationAt g (fun x => (fun B : E →L[ℝ] H => (B : E → H)) '' Tg x) a →
        StrongApproximationAt (fun x => (f x, g x))
          (fun x => (fun A : E →L[ℝ] F × H => (A : E → F × H)) '' T x) a) := by
  let T := pairLinearModels Tf Tg
  let M (x : E) := (fun A : E →L[ℝ] F × H => (A : E → F × H)) '' T x
  have hne (x : E) : (T x).Nonempty := ((hf.nonempty x).prod (hg.nonempty x)).image _
  have hcmp (x : E) : IsCompact (T x) :=
    ((hf.compact x).prod (hg.compact x)).image continuous_opProd
  have hUHC : UpperHemicontinuousAt T a :=
    ((hf.upperHemicontinuousAt.prod_sets_of_isCompact hg.upperHemicontinuousAt
      (hf.compact a) (hg.compact a)).continuous_image
      ((hf.compact a).prod (hg.compact a))) (continuous_opProd.comp continuous_snd)
  have hMne : ∀ᶠ x in 𝓝 a, (M x).Nonempty :=
    Eventually.of_forall fun x => (hne x).image _
  have hMz : ∀ᶠ x in 𝓝 a, ∀ A ∈ M x, A 0 = 0 := by
    refine Eventually.of_forall fun x A hA => ?_
    obtain ⟨B, _, heq⟩ := hA
    rw [← heq]
    exact map_zero B
  have hlinear : ApproximationAt (fun x => (f x, g x)) M a := by
    apply approximationAt_of_eventually_norm_remainder_le hMne hMz
    intro ε hε
    filter_upwards [hf.approximation.eventually_norm_remainder_le hε,
      hg.approximation.eventually_norm_remainder_le hε] with x hxF hxG
    rintro _ ⟨_, ⟨⟨A, B⟩, ⟨hA, hB⟩, rfl⟩, rfl⟩
    exact max_le (hxF A (mem_image_of_mem _ hA)) (hxG B (mem_image_of_mem _ hB))
  refine ⟨⟨(hfl.prodMk hgl) a, hlinear, hne, hcmp, hUHC⟩, ?_⟩
  rintro ⟨C, hC, hF⟩ ⟨D, hD, hG⟩
  refine ⟨max C D, hC.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hF, hG, hMz] with x hxF hxG hx0
  refine ⟨(hne x).image _, fun M' hM' => ⟨hx0 M' hM', ?_⟩⟩
  obtain ⟨_, ⟨⟨A, B⟩, ⟨hA, hB⟩, rfl⟩, rfl⟩ := hM'
  have ha := ((hxF.2 A (mem_image_of_mem _ hA)).2).trans
    (mul_le_mul_of_nonneg_right (le_max_left C D) (sq_nonneg _))
  have hb := ((hxG.2 B (mem_image_of_mem _ hB)).2).trans
    (mul_le_mul_of_nonneg_right (le_max_right C D) (sq_nonneg _))
  exact max_le ha hb

end Newton
