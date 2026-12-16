/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section04

/-!
# Ye, Section 4.7: Mixed potential line-search attainment

On the strictly positive primal and slack ray of [ye1997interior], a negative
direction coordinate bounds the feasible ray. Either the ray reaches the
positive tolerance or the log potential attains a minimum at a strictly
feasible point.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {n : Type*} [Fintype n]

/-- Along an affine ray in the positive primal and slack coordinates, a negative
direction component bounds the admissible parameter. A positive gap tolerance can
then be reached or the potential attains a minimum over the strictly feasible ray.
The complementarity products along this ray may be quadratic. -/
theorem exists_gap_le_or_isMinOn_pairedPotentialRay (x s dx ds : n → ℝ)
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hneg : (∃ i, dx i < 0) ∨ ∃ i, ds i < 0) {ρ ε : ℝ} (hε : 0 < ε) :
    let u := fun t : ℝ ↦ x + t • dx
    let v := fun t : ℝ ↦ s + t • ds
    let S : Set ℝ := {t | 0 ≤ t ∧ (∀ i, 0 < u t i) ∧ ∀ i, 0 < v t i}
    let f := fun t ↦ lpPrimalDualPotential ρ (u t) (v t)
    (∃ t ∈ S, u t ⬝ᵥ v t ≤ ε) ∨ ∃ t ∈ S, IsMinOn f S t := by
  intro u v S f
  let w := fun (t : ℝ) i ↦ u t i * v t i
  let g := fun t ↦ u t ⬝ᵥ v t
  let β : ℝ := Fintype.card n + ρ
  have h0 : 0 ∈ S := by
    change 0 ≤ (0 : ℝ) ∧ (∀ i, 0 < (x + (0 : ℝ) • dx) i) ∧
      ∀ i, 0 < (s + (0 : ℝ) • ds) i
    simpa only [zero_smul, add_zero] using ⟨le_rfl, hx, hs⟩
  obtain ⟨T, hT⟩ : ∃ T, ∀ t ∈ S, t ≤ T := by
    rcases hneg with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine ⟨x i / (-dx i), fun t ht ↦ (le_div_iff₀ (neg_pos.mpr hi)).2 ?_⟩
      have h : 0 < x i + t * dx i := ht.2.1 i
      nlinarith only [h]
    · refine ⟨s i / (-ds i), fun t ht ↦ (le_div_iff₀ (neg_pos.mpr hi)).2 ?_⟩
      have h : 0 < s i + t * ds i := ht.2.2 i
      nlinarith only [h]
  change (∃ t ∈ S, g t ≤ ε) ∨ ∃ t ∈ S, IsMinOn f S t
  by_cases htol : ∃ t ∈ S, g t ≤ ε
  · exact Or.inl htol
  right
  have hgap (t : ℝ) (ht : t ∈ S) : ε < g t := lt_of_not_ge fun h ↦ htol ⟨t, ht, h⟩
  let γ := f 0
  let K : Set ℝ := {t | 0 ≤ t ∧ (∀ i, 0 ≤ u t i) ∧ (∀ i, 0 ≤ v t i) ∧
    ε ≤ g t ∧ Real.exp (β * Real.log (max ε (g t)) - γ) ≤ ∏ i, w t i}
  have hfun (t : ℝ) : f t = β * Real.log (g t) - ∑ i, Real.log (w t i) := rfl
  have hprod (t : ℝ) (ht : t ∈ S) : Real.log (∏ i, w t i) = ∑ i, Real.log (w t i) :=
    Real.log_prod (fun i _ ↦ (mul_pos (ht.2.1 i) (ht.2.2 i)).ne')
  have hmem (t : ℝ) : t ∈ K ↔ t ∈ S ∧ f t ≤ γ := by
    constructor
    · rintro ⟨ht, hu, hv, hg, hP⟩
      have hpos : 0 < ∏ i, w t i := (Real.exp_pos _).trans_le hP
      have hw (i : n) : w t i ≠ 0 :=
        fun hi ↦ hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      have htS : t ∈ S :=
        ⟨ht, fun i ↦ lt_of_le_of_ne (hu i) (fun h ↦ hw i (by simp [w, ← h])),
          fun i ↦ lt_of_le_of_ne (hv i) (fun h ↦ hw i (by simp [w, ← h]))⟩
      refine ⟨htS, ?_⟩
      rw [max_eq_right hg] at hP
      have hlog := (Real.le_log_iff_exp_le hpos).mpr hP
      rw [hprod t htS] at hlog
      rw [hfun]
      linarith only [hlog]
    · rintro ⟨ht, hf⟩
      have hg := (hgap t ht).le
      refine ⟨ht.1, fun i ↦ (ht.2.1 i).le, fun i ↦ (ht.2.2 i).le, hg, ?_⟩
      rw [max_eq_right hg, ← Real.le_log_iff_exp_le (Finset.prod_pos fun i _ ↦
        mul_pos (ht.2.1 i) (ht.2.2 i)), hprod t ht]
      rw [hfun] at hf
      linarith only [hf]
  have hu (i : n) : Continuous (fun t ↦ u t i) := by
    change Continuous (fun t : ℝ ↦ x i + t * dx i)
    fun_prop
  have hv (i : n) : Continuous (fun t ↦ v t i) := by
    change Continuous (fun t : ℝ ↦ s i + t * ds i)
    fun_prop
  have hw (i : n) : Continuous (fun t ↦ w t i) := (hu i).mul (hv i)
  have hg : Continuous g := continuous_finsetSum _ (fun i _ ↦ hw i)
  have hclosed : IsClosed K := by
    have hu' : IsClosed {t : ℝ | ∀ i, 0 ≤ u t i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter (fun i ↦ isClosed_le continuous_const (hu i))
    have hv' : IsClosed {t : ℝ | ∀ i, 0 ≤ v t i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter (fun i ↦ isClosed_le continuous_const (hv i))
    have hlog : Continuous (fun t ↦ Real.log (max ε (g t))) :=
      (continuous_const.max hg).log (fun t ↦ (hε.trans_le (le_max_left ε (g t))).ne')
    have hleft : Continuous (fun t ↦ Real.exp (β * Real.log (max ε (g t)) - γ)) :=
      Real.continuous_exp.comp ((continuous_const.mul hlog).sub continuous_const)
    have hprodC : Continuous (fun t ↦ ∏ i, w t i) :=
      continuous_finsetProd _ (fun i _ ↦ hw i)
    exact isClosed_Ici.inter (hu'.inter (hv'.inter
      ((isClosed_le continuous_const hg).inter (isClosed_le hleft hprodC))))
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset hclosed fun t ht ↦
    ⟨ht.1, hT t ((hmem t).mp ht).1⟩
  have hfc : ContinuousOn f K := by
    have he : f = fun t ↦ β * Real.log (g t) - ∑ i, Real.log (w t i) := funext hfun
    rw [he]
    refine (continuousOn_const.mul (hg.continuousOn.log ?_)).sub ?_
    · exact fun t ht ↦ (hε.trans (hgap t ((hmem t).mp ht).1)).ne'
    · refine continuousOn_finsetSum _ fun i _ ↦ (hw i).continuousOn.log ?_
      intro t ht
      have ht' := ((hmem t).mp ht).1
      exact (mul_pos (ht'.2.1 i) (ht'.2.2 i)).ne'
  obtain ⟨t, ht, hmin⟩ := hK.exists_isMinOn ⟨0, (hmem 0).mpr ⟨h0, le_rfl⟩⟩ hfc
  refine ⟨t, ((hmem t).mp ht).1, isMinOn_iff.mpr fun u hu ↦ ?_⟩
  by_cases hU : f u ≤ γ
  · exact isMinOn_iff.mp hmin u ((hmem u).mpr ⟨hu, hU⟩)
  · exact (((hmem t).mp ht).2.trans (le_of_not_ge hU))

end Ye
