/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Domain.Simplex

/-!
# Sobolev extension on Euclidean coordinate boxes

Successive reflections across both ends of each coordinate interval
extend a Sobolev function from the open unit box to a larger box.
A smooth cutoff provides an extension to the whole space. An invertible
diagonal affine map transfers the result to any nondegenerate box.
This extends the square construction in Chapter 9, Remark 9 of
[brezis2011functional] to all finite dimensions.
-/

open MeasureTheory Set TopologicalSpace Function
open scoped ENNReal InnerProductSpace

noncomputable section

namespace EuclideanSpace

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-- An open box with independent lower and upper coordinate endpoints. -/
def axisBox (a b : Fin d → ℝ) : Opens V :=
  ⟨⋂ i : Fin d, (fun x : V => x i) ⁻¹' Ioo (a i) (b i),
    isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)⟩

/-- Membership in an open box is given by the coordinate inequalities. -/
@[simp] theorem mem_axisBox {a b : Fin d → ℝ} {x : V} :
    x ∈ axisBox a b ↔ ∀ i : Fin d, a i < x i ∧ x i < b i := by
  change x ∈ (⋂ i : Fin d, (fun y : V => y i) ⁻¹' Ioo (a i) (b i)) ↔ _
  simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Ioo]

/-- The closure of an open box is contained in the product of its closed
coordinate intervals. -/
theorem closure_axisBox_subset (a b : Fin d → ℝ) {x : V}
    (hx : x ∈ closure (axisBox a b : Set V)) (i : Fin d) : x i ∈ Icc (a i) (b i) := by
  have hclosed : IsClosed ((fun y : V => y i) ⁻¹' Icc (a i) (b i)) :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  apply closure_minimal (t := (fun y : V => y i) ⁻¹' Icc (a i) (b i)) _ hclosed hx
  intro y hy
  exact Ioo_subset_Icc_self ((mem_axisBox.1 hy) i)

/-- Open boxes in finite-dimensional Euclidean space are bounded. -/
theorem axisBox_isBounded (a b : Fin d → ℝ) :
    Bornology.IsBounded (axisBox a b : Set V) := by
  let s : Set V := WithLp.ofLp ⁻¹' Set.univ.pi (fun i => Icc (a i) (b i))
  have hs : IsCompact s := (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)
  refine hs.isBounded.subset fun x hx => Set.mem_pi.mpr fun i _ => ?_
  exact Ioo_subset_Icc_self ((mem_axisBox.1 hx) i)

end EuclideanSpace

section BoxExtension

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "box" => EuclideanSpace.axisBox
local notation "W[" Ω "]" => SobolevEuclidean d 1 p Ω

private theorem mem_axisBox_coe {a b : Fin d → ℝ} {x : V} :
    x ∈ (box a b : Set V) ↔ ∀ i, a i < x i ∧ x i < b i := EuclideanSpace.mem_axisBox

private theorem box_reflection (a b : Fin d → ℝ) (i : Fin d) (hs : a i = -b i) :
    hyperplaneReflection (EuclideanSpace.single i (1 : ℝ)) '' (box a b : Set V) = box a b := by
  refine (show Function.Involutive (hyperplaneReflection (EuclideanSpace.single i (1 : ℝ))) from
    fun x => hyperplaneReflection_hyperplaneReflection _ x).image_eq_of_forall_mem_iff ?_
  intro x
  simp only [mem_axisBox_coe, hyperplaneReflection_single_apply]
  constructor <;> intro hx j <;> by_cases h : j = i
  · subst j
    have hi := hx i
    simp only [ite_true] at hi
    exact ⟨by linarith only [hi.2, hs], by linarith only [hi.1, hs]⟩
  · simpa only [h, ite_false] using hx j
  · subst j
    have hi := hx i
    simp only [ite_true]
    exact ⟨by linarith only [hi.2, hs], by linarith only [hi.1, hs]⟩
  · simpa only [h, ite_false] using hx j

private def boxExtensionStep (p : ℝ≥0∞) [Fact (1 ≤ p)] (D E : Opens V) : Prop :=
  ∃ S : SobolevEuclidean d 1 p D →L[ℝ] SobolevEuclidean d 1 p E,
    ∀ u : SobolevEuclidean d 1 p D,
    SobolevMultiIndex.fn (S u) =ᵐ[volume.restrict (D : Set V)] SobolevMultiIndex.fn u

private theorem boxExtensionStep_trans {D E F : Opens V} (hDE : D ≤ E)
    (h₁ : boxExtensionStep p D E) (h₂ : boxExtensionStep p E F) :
    boxExtensionStep p D F := by
  obtain ⟨S, hS⟩ := h₁
  obtain ⟨T, hT⟩ := h₂
  have hμ : (volume : Measure V).restrict (D : Set V) ≤ volume.restrict (E : Set V) :=
    Measure.restrict_mono (SetLike.coe_subset_coe.2 hDE) le_rfl
  exact ⟨T.comp S, fun u => ((hT (S u)).filter_mono (ae_mono hμ)).trans (hS u)⟩

private theorem boxExtensionStep_lower (a b : Fin d → ℝ) (i : Fin d)
    (ha : a i = 0) (hb : b i = 1) :
    boxExtensionStep p (box a b) (box (Function.update a i (-1)) b) := by
  let R := box (Function.update a i (-1)) b
  have hR : hyperplaneReflection (EuclideanSpace.single i (1 : ℝ)) '' (R : Set V) = R :=
    box_reflection _ _ i (by simp [hb])
  have hhalf : (posHalf (EuclideanSpace.single i (1 : ℝ)) R : Set V) =
      (fun x : V => x + 0) ⁻¹' (box a b : Set V) := by
    ext x
    simp only [coe_posHalf, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, add_zero,
      R, mem_axisBox_coe, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    constructor
    · rintro ⟨hx, hi⟩ j
      by_cases hj : j = i
      · subst j
        exact ⟨by rwa [ha], (hx i).2⟩
      · simpa only [Function.update_of_ne hj] using hx j
    · intro hx
      have hi := (hx i).1
      rw [ha] at hi
      refine ⟨fun j => ?_, hi⟩
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact ⟨by linarith, (hx i).2⟩
      · simpa only [Function.update_of_ne hj] using hx j
  obtain ⟨S, _, _, hS⟩ := SobolevEuclidean.exists_reflectionStep (p := p)
    (v := EuclideanSpace.single i (1 : ℝ)) (c := 0) (by simp) hR hhalf
    (Ω₁ := R) (by simp)
  exact ⟨S, fun u => (hS u).1⟩

private theorem boxExtensionStep_upper (a b : Fin d → ℝ) (i : Fin d)
    (ha : a i = -1) (hb : b i = 1) :
    boxExtensionStep p (box a b) (box a (Function.update b i 3)) := by
  let w := EuclideanSpace.single i (1 : ℝ)
  let R := box (Function.update a i (-2)) (Function.update b i 2)
  have hR : hyperplaneReflection (-w) '' (R : Set V) = R := by
    rw [hyperplaneReflection_neg]
    exact box_reflection _ _ i (by simp)
  have hhalf : (posHalf (-w) R : Set V) = (fun x : V => x + w) ⁻¹' (box a b : Set V) := by
    ext x
    simp only [coe_posHalf, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, R,
      mem_axisBox_coe, inner_neg_right, w, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul, PiLp.add_apply, PiLp.single_apply]
    constructor
    · rintro ⟨hx, hi⟩ j
      by_cases hj : j = i
      · subst j
        have hj := hx i
        simp only [Function.update_self] at hj
        simp only [ha, hb, ite_true]
        exact ⟨by linarith [hj.1], by linarith⟩
      · simpa only [Function.update_of_ne hj, hj, ite_false, add_zero] using hx j
    · intro hx
      have hi := hx i
      simp only [ha, hb, ite_true] at hi
      refine ⟨fun j => ?_, by linarith [hi.2]⟩
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self]
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
      · simpa only [Function.update_of_ne hj, hj, ite_false, add_zero] using hx j
  have htranslated : (box a (Function.update b i 3) : Set V) =
      (fun x : V => x + -w) ⁻¹' (R : Set V) := by
    ext x
    simp only [Set.mem_preimage, R, mem_axisBox_coe, w, PiLp.add_apply,
      PiLp.neg_apply, PiLp.single_apply]
    constructor <;> intro hx j <;> by_cases hj : j = i
    · subst j
      have hj := hx i
      simp only [Function.update_self, ha, ite_true] at hj ⊢
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    · simpa only [Function.update_of_ne hj, hj, ite_false, neg_zero, add_zero] using hx j
    · subst j
      have hj := hx i
      simp only [Function.update_self, ha, ite_true] at hj ⊢
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    · simpa only [Function.update_of_ne hj, hj, ite_false, neg_zero, add_zero] using hx j
  obtain ⟨S, _, _, hS⟩ := SobolevEuclidean.exists_reflectionStep (p := p)
    (v := -w) (c := w) (by simp [w]) hR hhalf htranslated
  exact ⟨S, fun u => (hS u).1⟩

private def extendedUnitBox (d r : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  box (fun i => if (i : ℕ) < r then -1 else 0)
    (fun i => if (i : ℕ) < r then 3 else 1)

private theorem extendedUnitBox_mono (d : ℕ) : Monotone (extendedUnitBox d) := by
  intro r s hrs x hx
  have hmem := EuclideanSpace.mem_axisBox.1 hx
  apply EuclideanSpace.mem_axisBox.2
  intro i
  have hi := hmem i
  by_cases hr : (i : ℕ) < r
  · have hs : (i : ℕ) < s := hr.trans_le hrs
    simpa only [hr, hs, ite_true] using hi
  · by_cases hs : (i : ℕ) < s
    · simp only [hr, ite_false] at hi
      simp only [hs, ite_true]
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    · simpa only [hr, hs, ite_false] using hi

private theorem extendedUnitBox_step (r : ℕ) (hr : r < d) :
    boxExtensionStep p (extendedUnitBox d r) (extendedUnitBox d (r + 1)) := by
  let a (j : Fin d) : ℝ := if (j : ℕ) < r then -1 else 0
  let b (j : Fin d) : ℝ := if (j : ℕ) < r then 3 else 1
  let i : Fin d := ⟨r, hr⟩
  let a' := Function.update a i (-1)
  have ha : a i = 0 := by simp [a, i]
  have hb : b i = 1 := by simp [b, i]
  have hle : box a b ≤ box a' b := by
    intro x hx
    have hmem := EuclideanSpace.mem_axisBox.1 hx
    apply EuclideanSpace.mem_axisBox.2
    intro j
    by_cases hj : j = i
    · subst j
      have hi := hmem i
      simp only [ha] at hi
      exact ⟨by simp only [a', Function.update_self]; linarith [hi.1], hi.2⟩
    · simpa only [a', Function.update_of_ne hj] using hmem j
  have hx := boxExtensionStep_trans hle (boxExtensionStep_lower (p := p) a b i ha hb)
    (boxExtensionStep_upper (p := p) a' b i (by simp [a']) hb)
  have hupdate (v w : ℝ) :
      Function.update (fun j : Fin d => if (j : ℕ) < r then v else w) i v =
        fun j : Fin d => if (j : ℕ) < r + 1 then v else w := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [i]
    · have hn : (j : ℕ) ≠ r := fun hh => hj (Fin.ext hh)
      have hiff : ((j : ℕ) < r + 1) = ((j : ℕ) < r) := propext (by omega)
      simp only [Function.update_of_ne hj, hiff]
  have heA : a' = fun j : Fin d => if (j : ℕ) < r + 1 then -1 else 0 := hupdate (-1) 0
  have heB : Function.update b i 3 = fun j : Fin d => if (j : ℕ) < r + 1 then 3 else 1 :=
    hupdate 3 1
  rw [heA, heB] at hx
  exact hx

private theorem extendedUnitBox_extension (r : ℕ) (hr : r ≤ d) :
    boxExtensionStep p (extendedUnitBox d 0) (extendedUnitBox d r) := by
  induction r with
  | zero =>
      exact ⟨ContinuousLinearMap.id ℝ _, fun _ => Filter.EventuallyEq.rfl⟩
  | succ r ih =>
      exact boxExtensionStep_trans (extendedUnitBox_mono d (Nat.zero_le r))
        (ih (Nat.le_of_succ_le hr)) (extendedUnitBox_step r (Nat.lt_of_succ_le hr))

private theorem isSobolevExtensionDomain_extendedUnitBox :
    IsSobolevExtensionDomain d p (extendedUnitBox d 0) := by
  let D := extendedUnitBox d 0
  let R := extendedUnitBox d d
  obtain ⟨S, hS⟩ := extendedUnitBox_extension (p := p) d le_rfl
  have hDc : IsCompact (closure (D : Set V)) :=
    (EuclideanSpace.axisBox_isBounded _ _).isCompact_closure
  have hRc : IsCompact (closure (R : Set V)) :=
    (EuclideanSpace.axisBox_isBounded _ _).isCompact_closure
  have hsub : closure (D : Set V) ⊆ R := by
    intro x hx
    apply EuclideanSpace.mem_axisBox.2
    intro i
    have hi := EuclideanSpace.closure_axisBox_subset (d := d) _ _ hx i
    simp only [Nat.not_lt_zero, ite_false, i.isLt, ite_true] at hi ⊢
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  obtain ⟨ψ, hψ, hψ1, hψsupp, _⟩ := hDc.exists_contDiff_eqOn_one R.isOpen hsub
  have hψc : HasCompactSupport ψ :=
    IsCompact.of_isClosed_subset hRc (isClosed_tsupport ψ) (hψsupp.trans subset_closure)
  have hcut : IsSobolevCutoff R ψ := IsSobolevCutoff.of_hasCompactSupport hψ hψc hψsupp
  let E := SobolevMultiIndex.extendZeroMulL ℝ
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis p volume hcut
  refine ⟨(E.comp S).comp (Submodule.subtypeL ⊤), fun u => ?_⟩
  have hle : volume.restrict (D : Set V) ≤ volume.restrict (R : Set V) :=
    Measure.restrict_mono (SetLike.coe_subset_coe.2 (extendedUnitBox_mono d (Nat.zero_le d))) le_rfl
  have h := (SobolevMultiIndex.fn_extendZeroMulL_restrict hcut (S u.val)).filter_mono (ae_mono hle)
  have h1 : SobolevMultiIndex.fn (E (S u.val)) =ᵐ[volume.restrict (D : Set V)]
      SobolevMultiIndex.fn (S u.val) := by
    filter_upwards [h, ae_restrict_mem D.isOpen.measurableSet] with x hx hxD
    rw [hx, hψ1 (subset_closure hxD), Pi.one_apply, one_smul]
  exact h1.trans (hS u.val)

end BoxExtension

/-- The open unit box in every finite Euclidean dimension is an extension
domain for all first-order Sobolev exponents. -/
theorem isSobolevExtensionDomainAll_axisUnitBox (d : ℕ) :
    IsSobolevExtensionDomainAll d (EuclideanSpace.axisBox (fun _ => 0) (fun _ => 1)) := by
  intro p _
  have he : extendedUnitBox d 0 = EuclideanSpace.axisBox (fun _ => 0) (fun _ => 1) := by
    simp [extendedUnitBox]
  rw [← he]
  exact isSobolevExtensionDomain_extendedUnitBox

namespace EuclideanSpace

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-- An open coordinate box is convex, with no nondegeneracy condition. -/
theorem convex_axisBox (a b : Fin d → ℝ) : Convex ℝ (axisBox a b : Set V) := by
  intro x hx y hy s t hs ht hst
  apply mem_axisBox.2
  intro i
  have hi := (convex_Ioo (𝕜 := ℝ) (a i) (b i))
    (show x i ∈ Ioo (a i) (b i) from mem_axisBox.1 hx i)
    (show y i ∈ Ioo (a i) (b i) from mem_axisBox.1 hy i) hs ht hst
  simpa only [PiLp.add_apply, PiLp.smul_apply, Set.mem_Ioo] using hi

/-- If all intervals are nondegenerate, the product of their closed
intervals describes the closure of the open coordinate box. -/
theorem mem_closure_axisBox_iff (a b : Fin d → ℝ) (hab : ∀ i, a i < b i) {x : V} :
    x ∈ closure (axisBox a b : Set V) ↔ ∀ i, x i ∈ Icc (a i) (b i) := by
  refine ⟨closure_axisBox_subset a b, fun hx => ?_⟩
  let c : V := WithLp.toLp 2 (fun i => (a i + b i) / 2)
  let f (t : ℝ) := t • x + (1 - t) • c
  have hf : Continuous f := (continuous_id.smul continuous_const).add
    ((continuous_const.sub continuous_id).smul continuous_const)
  have hsub : f '' Ioo (0 : ℝ) 1 ⊆ (axisBox a b : Set V) := by
    rintro y ⟨t, ht, rfl⟩
    apply mem_axisBox.2
    intro i
    have hc₁ : 0 < c i - a i := by
      change 0 < (a i + b i) / 2 - a i
      linarith only [hab i]
    have hc₂ : 0 < b i - c i := by
      change 0 < b i - (a i + b i) / 2
      linarith only [hab i]
    have hlow := add_pos_of_nonneg_of_pos
      (mul_nonneg ht.1.le (sub_nonneg.mpr (hx i).1))
      (mul_pos (sub_pos.mpr ht.2) hc₁)
    have hhigh := add_pos_of_nonneg_of_pos
      (mul_nonneg ht.1.le (sub_nonneg.mpr (hx i).2))
      (mul_pos (sub_pos.mpr ht.2) hc₂)
    change a i < t * x i + (1 - t) * c i ∧ t * x i + (1 - t) * c i < b i
    constructor <;> nlinarith only [hlow, hhigh]
  have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; simp
  have h := closure_mono hsub (image_closure_subset_closure_image hf (mem_image_of_mem f h1))
  simpa [f] using h

/-- Every nondegenerate open coordinate box admits extension of
first-order Sobolev functions for all exponents. -/
theorem isSobolevExtensionDomainAll_axisBox (a b : Fin d → ℝ) (hab : ∀ i, a i < b i) :
    IsSobolevExtensionDomainAll d (axisBox a b) := by
  let e : V ≃ₗ[ℝ] (Fin d → ℝ) := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  let L : V ≃L[ℝ] V := (e.trans ((LinearEquiv.piCongrRight
    (fun i => LinearEquiv.smulOfNeZero ℝ ℝ (b i - a i) (sub_pos.mpr (hab i)).ne')).trans
      e.symm)).toContinuousLinearEquiv
  let c : V := WithLp.toLp 2 a
  apply (isSobolevExtensionDomainAll_axisUnitBox d).of_image_affine L c
  have hcoord (x : V) (i : Fin d) : (L x + c) i = (b i - a i) * x i + a i := rfl
  have hm (x : V) :
      L x + c ∈ axisBox a b ↔ x ∈ axisBox (fun _ => 0) (fun _ => 1) := by
    simp only [mem_axisBox, hcoord]
    constructor
    · intro hx i
      have h := hx i
      have hd := sub_pos.mpr (hab i)
      have hlt : (b i - a i) * x i < (b i - a i) * 1 := by linarith only [h.2]
      exact ⟨(mul_pos_iff_of_pos_left hd).1 (by linarith only [h.1]),
        lt_of_mul_lt_mul_left hlt hd.le⟩
    · intro hx i
      have h := hx i
      have hd := sub_pos.mpr (hab i)
      exact ⟨by linarith only [mul_pos hd h.1],
        by linarith only [mul_lt_mul_of_pos_left h.2 hd]⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hm y).2 hy
  · intro hx
    let y := L.symm (x - c)
    have hy : L y + c = x := by simp [y]
    exact ⟨y, (hm y).1 (hy ▸ hx), hy⟩

end EuclideanSpace

end
