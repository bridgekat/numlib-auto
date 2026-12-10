/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Numlib.Nonlinear.Newton.SmoothLinearModel
import NumlibSurface.Texts.FacchineiPang.Chapter07.Section05.LinearModelCalculus

/-!
# Section 7.5. Arithmetic on scalar linear Newton models
-/

open Filter Newton Set Topology

namespace FacchineiPang.Chapter07

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Row" => E →L[ℝ] ℝ
local notation "Pair" => ℝ × ℝ
local notation "fstL" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "sndL" => ContinuousLinearMap.snd ℝ ℝ ℝ

variable {f g : E → ℝ} {a : E}

/-- Compose the paired scalar models with the derivative of an outer operation. -/
noncomputable def scalarPairLinearModels (f g : E → ℝ) (Tf Tg : E → Set Row)
    (q : Pair → ℝ) : E → Set Row :=
  composeLinearModels (fun x => (f x, g x)) (pairLinearModels Tf Tg)
    (fun p => {fderiv ℝ q p})

/-- The model operators are the outer derivative applied to a pair of selected rows. -/
theorem scalarPairLinearModels_eq {Tf Tg : E → Set Row} (q : Pair → ℝ) (x : E) :
    scalarPairLinearModels f g Tf Tg q x =
      (fun p : Row × Row => (fderiv ℝ q (f x, g x)).comp (p.1.prod p.2)) ''
        (Tf x ×ˢ Tg x) := by
  apply Set.ext
  intro A
  change A ∈ composeLinearModels (fun x => (f x, g x)) (pairLinearModels Tf Tg)
    (fun p => {fderiv ℝ q p}) x ↔ _
  unfold composeLinearModels pairLinearModels
  constructor
  · rintro ⟨⟨B, C⟩, ⟨hB, ⟨⟨D, H⟩, hDH, rfl⟩⟩, rfl⟩
    change B = fderiv ℝ q (f x, g x) at hB
    subst B
    exact ⟨(D, H), hDH, rfl⟩
  · rintro ⟨⟨D, H⟩, hDH, rfl⟩
    exact ⟨(fderiv ℝ q (f x, g x), D.prod H),
      ⟨mem_singleton _, mem_image_of_mem _ hDH⟩, rfl⟩

/-- Applying a smooth scalar operation to a paired function preserves the
linear Newton model order. The operation needs to be smooth near the base
value of the pair. -/
theorem scalarPairLinearModels_smooth {Tf Tg : E → Set Row} {q : Pair → ℝ}
    (hq : ContDiffAt ℝ 2 q (f a, g a))
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    (hTf : definition_7_5_13 f Tf a) (hTg : definition_7_5_13 g Tg a) :
    let T := scalarPairLinearModels f g Tf Tg q
    definition_7_5_13 (fun x => q (f x, g x)) T a ∧
      (definition_7_5_13_strong f Tf a → definition_7_5_13_strong g Tg a →
        definition_7_5_13_strong (fun x => q (f x, g x)) T a) := by
  obtain ⟨hp, hps⟩ := hTf.pair_linearModels hTg hf hg
  obtain ⟨hql, hqs⟩ := Newton.ContDiffAt.strong_linearApproximationAt_fderiv hq
  obtain ⟨hlin, hs⟩ := hp.comp_linearModels hql
  refine ⟨hlin, fun hF hG => ⟨hlin, hs (hps hF.2 hG.2) ?_⟩⟩
  simpa only [image_singleton] using hqs

/-- **Corollary 7.5.18(a)** of [facchinei2003finite], for the sum of scalar
linear Newton models. -/
theorem corollary_7_5_18_a {Tf Tg : E → Set Row} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    (hTf : definition_7_5_13 f Tf a) (hTg : definition_7_5_13 g Tg a) :
    let T x := (fun p : Row × Row => p.1 + p.2) '' (Tf x ×ˢ Tg x)
    definition_7_5_13 (fun x => f x + g x) T a ∧
      (definition_7_5_13_strong f Tf a → definition_7_5_13_strong g Tg a →
        definition_7_5_13_strong (fun x => f x + g x) T a) := by
  let q (p : Pair) := p.1 + p.2
  have hq : ContDiffAt ℝ 2 q (f a, g a) := contDiffAt_fst.add contDiffAt_snd
  have hd (p : Pair) : fderiv ℝ q p = fstL + sndL :=
    ((fstL).hasFDerivAt.add (sndL).hasFDerivAt).fderiv
  have heq : scalarPairLinearModels f g Tf Tg q =
      fun x => (fun p : Row × Row => p.1 + p.2) '' (Tf x ×ˢ Tg x) := by
    funext x
    rw [scalarPairLinearModels_eq, hd]
    rfl
  simpa only [heq] using scalarPairLinearModels_smooth hq hf hg hTf hTg

/-- **Corollary 7.5.18(b)** of [facchinei2003finite], for scalar multiplication. -/
theorem corollary_7_5_18_b {Tf : E → Set Row} (c : ℝ) (hTf : definition_7_5_13 f Tf a) :
    let T x := (fun H : Row => c • H) '' Tf x
    definition_7_5_13 (fun x => c * f x) T a ∧
      (definition_7_5_13_strong f Tf a → definition_7_5_13_strong (fun x => c * f x) T a) := by
  let L := c • ContinuousLinearMap.id ℝ ℝ
  have hq : ContDiffAt ℝ 2 L (f a) := L.contDiff.contDiffAt
  obtain ⟨hl, hs⟩ := Newton.ContDiffAt.strong_linearApproximationAt_fderiv hq
  have hder (y : ℝ) : fderiv ℝ L y = L := L.hasFDerivAt.fderiv
  simp only [hder] at hl hs
  have heq : composeLinearModels f Tf (fun _ => {L}) =
      fun x => (fun H : Row => c • H) '' Tf x := by
    funext x
    apply Set.ext
    intro A
    unfold composeLinearModels
    constructor
    · rintro ⟨⟨B, H⟩, ⟨hB, hH⟩, rfl⟩
      refine ⟨H, hH, ?_⟩
      change B = L at hB
      subst B
      rfl
    · rintro ⟨H, hH, rfl⟩
      refine ⟨(L, H), ⟨mem_singleton _, hH⟩, ?_⟩
      rfl
  have hfun : (L : ℝ → ℝ) ∘ f = fun x => c * f x := by
    funext x
    change c • f x = c * f x
    exact smul_eq_mul c (f x)
  obtain ⟨hl', hs'⟩ := hTf.comp_linearModels hl
  refine ⟨?_, fun hF => ⟨?_, ?_⟩⟩
  · simpa only [heq, hfun] using hl'
  · simpa only [heq, hfun] using hl'
  · simpa only [heq, hfun] using hs' hF.2
      (by simpa only [image_singleton] using hs)

/-- **Corollary 7.5.18(c)** of [facchinei2003finite], for multiplication of
two scalar functions and their linear Newton models. -/
theorem corollary_7_5_18_c {Tf Tg : E → Set Row} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    (hTf : definition_7_5_13 f Tf a) (hTg : definition_7_5_13 g Tg a) :
    let T x := (fun p : Row × Row => g x • p.1 + f x • p.2) '' (Tf x ×ˢ Tg x)
    definition_7_5_13 (fun x => f x * g x) T a ∧
      (definition_7_5_13_strong f Tf a → definition_7_5_13_strong g Tg a →
        definition_7_5_13_strong (fun x => f x * g x) T a) := by
  let q (p : Pair) := p.1 * p.2
  have hq : ContDiffAt ℝ 2 q (f a, g a) := contDiffAt_fst.mul contDiffAt_snd
  have hd (p : Pair) : fderiv ℝ q p = p.2 • fstL + p.1 • sndL := by
    have h := ((fstL).hasFDerivAt (x := p)).mul (sndL).hasFDerivAt
    exact h.fderiv.trans (add_comm _ _)
  have heq : scalarPairLinearModels f g Tf Tg q =
      fun x => (fun p : Row × Row => g x • p.1 + f x • p.2) '' (Tf x ×ˢ Tg x) := by
    funext x
    rw [scalarPairLinearModels_eq, hd]
    rfl
  simpa only [heq] using scalarPairLinearModels_smooth hq hf hg hTf hTg

/-- **Corollary 7.5.18(d)** of [facchinei2003finite] with the derivative's
squared denominator. The explicit model operators apply wherever the
denominator is nonzero. -/
theorem corollary_7_5_18_d_corrected {Tf Tg : E → Set Row}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    (hTf : definition_7_5_13 f Tf a) (hTg : definition_7_5_13 g Tg a) (ha : g a ≠ 0) :
    let T := scalarPairLinearModels f g Tf Tg (fun p => p.1 / p.2)
    (∀ x, g x ≠ 0 → T x =
      (fun p : Row × Row => ((g x) ^ 2)⁻¹ • (g x • p.1 - f x • p.2)) '' (Tf x ×ˢ Tg x)) ∧
    definition_7_5_13 (fun x => f x / g x) T a ∧
      (definition_7_5_13_strong f Tf a → definition_7_5_13_strong g Tg a →
        definition_7_5_13_strong (fun x => f x / g x) T a) := by
  let q (p : Pair) := p.1 / p.2
  have hq : ContDiffAt ℝ 2 q (f a, g a) := contDiffAt_fst.div contDiffAt_snd ha
  refine ⟨?_, scalarPairLinearModels_smooth hq hf hg hTf hTg⟩
  intro x hx
  have hd (p : Pair) (hp : p.2 ≠ 0) :
      fderiv ℝ q p = (p.2 ^ 2)⁻¹ • (p.2 • fstL - p.1 • sndL) := by
    have hInv : HasFDerivAt (fun y : Pair => y.2⁻¹) (-(p.2 ^ 2)⁻¹ • sndL) p := by
      have h := (hasFDerivAt_inv hp).comp p ((sndL).hasFDerivAt (x := p))
      have heq : (ContinuousLinearMap.toSpanSingleton ℝ (-(p.2 ^ 2)⁻¹)).comp sndL =
          -(p.2 ^ 2)⁻¹ • sndL := by
        apply ContinuousLinearMap.ext
        intro v
        change v.2 * -(p.2 ^ 2)⁻¹ = -(p.2 ^ 2)⁻¹ * v.2
        exact mul_comm _ _
      rw [heq] at h
      exact h
    have h := ((fstL).hasFDerivAt (x := p)).mul hInv
    have heq : q = (⇑fstL) * (fun y : Pair => y.2⁻¹) := by
      funext z
      exact div_eq_mul_inv _ _
    rw [heq, h.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    change p.1 * (-(p.2 ^ 2)⁻¹ * v.2) + p.2⁻¹ * v.1 =
      (p.2 ^ 2)⁻¹ * (p.2 * v.1 - p.1 * v.2)
    field_simp
    ring
  rw [scalarPairLinearModels_eq, hd (f x, g x) hx]
  rfl

end FacchineiPang.Chapter07
