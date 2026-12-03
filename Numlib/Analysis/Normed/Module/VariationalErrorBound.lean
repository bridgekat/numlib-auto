/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact

/-!
# Variational descent and weak sharp minima

On a nonempty closed subset of a proper metric space, the perturbed
objective in Ekeland's variational principle attains its minimum on a
compact sublevel. The strict variational inequality characterizes weak
sharp minima through existence of a sufficiently descending feasible move.
-/

open Metric Set

namespace ErrorBound

variable {X : Type*} [MetricSpace X] [ProperSpace X] {S : Set X} {f : X → ℝ}

/-- The feasible set of minimizers of a real-valued function. -/
def optimalSet (S : Set X) (f : X → ℝ) : Set X :=
  {x ∈ S | f x = sInf (f '' S)}

/-- Weak sharp minima with constant c require attainment of the infimum
and a lower bound of c times distance to the minimizers on the objective gap. -/
def HasWeakSharpMinimaOn (S : Set X) (f : X → ℝ) (c : ℝ) : Prop :=
  (optimalSet S f).Nonempty ∧
    ∀ x ∈ S, c * infDist x (optimalSet S f) ≤ f x - sInf (f '' S)

omit [ProperSpace X] in
private theorem isClosed_optimalSet (hS : IsClosed S) (hf : ContinuousOn f S) :
    IsClosed (optimalSet S f) := by
  exact hf.preimage_isClosed_of_isClosed hS isClosed_singleton

/-- Ekeland's variational principle on a closed subset of a proper metric
space. The point also improves the distance-penalized objective at the
original reference point. -/
theorem exists_ekeland_point (hS : IsClosed S) (hf : ContinuousOn f S)
    (hb : BddBelow (f '' S)) {u : X} (hu : u ∈ S) {c : ℝ} (hc : 0 < c) :
    ∃ z ∈ S, f z + c * dist z u ≤ f u ∧
      ∀ y ∈ S, y ≠ z → f z < f y + c * dist z y := by
  let g (x : X) := f x + c * dist x u
  let C := S ∩ g ⁻¹' Iic (f u)
  have hg : ContinuousOn g S := hf.add
    (continuous_const.mul (continuous_id.dist continuous_const)).continuousOn
  have hCcl : IsClosed C := hg.preimage_isClosed_of_isClosed hS isClosed_Iic
  have huC : u ∈ C := ⟨hu, by change g u ≤ f u; simp [g]⟩
  have hCbd : C ⊆ closedBall u ((f u - sInf (f '' S)) / c) := by
    intro x hx
    have h₀ : sInf (f '' S) ≤ f x := csInf_le hb (mem_image_of_mem f hx.1)
    have hx' : f x + c * dist x u ≤ f u := hx.2
    apply mem_closedBall.mpr ((le_div_iff₀ hc).mpr ?_)
    linarith only [h₀, hx']
  have hC : IsCompact C := (isCompact_closedBall _ _).of_isClosed_subset hCcl hCbd
  obtain ⟨v, hv, hvg⟩ := hC.exists_isMinOn ⟨u, huC⟩ (hg.mono inter_subset_left)
  let U := C ∩ g ⁻¹' {g v}
  have hU : IsCompact U := hC.of_isClosed_subset
    ((hg.mono inter_subset_left).preimage_isClosed_of_isClosed hCcl isClosed_singleton)
    inter_subset_left
  obtain ⟨z, hz, hzf⟩ := hU.exists_isMinOn ⟨v, hv, rfl⟩
    (hf.mono (inter_subset_left.trans inter_subset_left))
  have hZ : z ∈ S := hz.1.1
  have hgz : g z = g v := hz.2
  refine ⟨z, hZ, hz.1.2, fun y hy hyz ↦ ?_⟩
  by_cases hyU : y ∈ U
  · exact ((isMinOn_iff.mp hzf) y hyU).trans_lt
      (lt_add_of_pos_right _ (mul_pos hc (dist_pos.mpr hyz.symm)))
  · have hylt : g z < g y := by
      by_cases hyC : y ∈ C
      · have hvle := (isMinOn_iff.mp hvg) y hyC
        have hne : g y ≠ g v := fun he ↦ hyU ⟨hyC, he⟩
        exact hgz ▸ lt_of_le_of_ne hvle hne.symm
      · have hygt : f u < g y := lt_of_not_ge (fun hl ↦ hyC ⟨hy, hl⟩)
        exact (show g z ≤ f u from hz.1.2).trans_lt hygt
    have htri := mul_le_mul_of_nonneg_left (dist_triangle y z u) hc.le
    rw [dist_comm y z] at htri
    dsimp only [g] at hylt
    linarith only [hylt, htri]

/-- A positive weak sharp minimum constant is equivalent to a feasible
descent step of that size at every point above the infimum. -/
theorem hasWeakSharpMinimaOn_iff_descent (hS : IsClosed S) (hne : S.Nonempty)
    (hf : ContinuousOn f S) (hb : BddBelow (f '' S)) {c : ℝ} (hc : 0 < c) :
    HasWeakSharpMinimaOn S f c ↔
      ∀ x ∈ S, sInf (f '' S) < f x →
        ∃ y ∈ S, y ≠ x ∧ f y + c * dist x y ≤ f x := by
  constructor
  · rintro ⟨hopt, h⟩ x hx hfx
    obtain ⟨y, hy, he⟩ := (isClosed_optimalSet hS hf).exists_infDist_eq_dist hopt x
    have hyf : f y = sInf (f '' S) := hy.2
    have hne : y ≠ x := fun hxy ↦ hfx.ne (hxy ▸ hyf).symm
    refine ⟨y, hy.1, hne, ?_⟩
    have h' := h x hx
    rw [he, ← hyf] at h'
    linarith only [h']
  · intro h
    have hreach (x : X) (hx : x ∈ S) :
        ∃ z ∈ optimalSet S f, f z + c * dist z x ≤ f x := by
      obtain ⟨z, hz, hbz, hstrict⟩ := exists_ekeland_point hS hf hb hx hc
      have hopt : f z = sInf (f '' S) := by
        apply le_antisymm _ (csInf_le hb (mem_image_of_mem f hz))
        by_contra! hp
        obtain ⟨y, hy, hne, hdes⟩ := h z hz hp
        exact (hstrict y hy hne).not_ge hdes
      exact ⟨z, ⟨hz, hopt⟩, hbz⟩
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨(hreach x₀ hx₀).imp (fun _ hy ↦ hy.1), fun x hx ↦ ?_⟩
    obtain ⟨z, hz, hzb⟩ := hreach x hx
    have hd := mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem (x := x) hz) hc.le
    rw [dist_comm x z] at hd
    have hef : f z = sInf (f '' S) := hz.2
    linarith only [hd, hzb, hef]

/-- It suffices to verify the descent condition for arbitrarily close
positive constants below the desired modulus. -/
theorem hasWeakSharpMinimaOn_of_descent_below (hS : IsClosed S) (hne : S.Nonempty)
    (hf : ContinuousOn f S) (hb : BddBelow (f '' S)) {c : ℝ} (hc : 0 < c)
    (h : ∀ a ∈ Ioo 0 c, ∀ x ∈ S, sInf (f '' S) < f x →
      ∃ y ∈ S, y ≠ x ∧ f y + a * dist x y ≤ f x) :
    HasWeakSharpMinimaOn S f c := by
  have hm (a : ℝ) (ha : a ∈ Ioo 0 c) : HasWeakSharpMinimaOn S f a :=
    (hasWeakSharpMinimaOn_iff_descent hS hne hf hb ha.1).mpr (h a ha)
  have hhalf : c / 2 ∈ Ioo 0 c := ⟨half_pos hc, half_lt_self hc⟩
  refine ⟨(hm (c / 2) hhalf).1, fun x hx ↦ ?_⟩
  let d := infDist x (optimalSet S f)
  let gap := f x - sInf (f '' S)
  change c * d ≤ gap
  have hgap : 0 ≤ gap := sub_nonneg.mpr (csInf_le hb (mem_image_of_mem f hx))
  by_cases hd : 0 < d
  · by_contra! hh
    obtain ⟨a, ha₁, ha₂⟩ := exists_between ((div_lt_iff₀ hd).mpr hh)
    have ha : a ∈ Ioo 0 c := ⟨(div_nonneg hgap hd.le).trans_lt ha₁, ha₂⟩
    exact (not_lt_of_ge ((hm a ha).2 x hx)) ((div_lt_iff₀ hd).mp ha₁)
  · have he : d = 0 := le_antisymm (le_of_not_gt hd) infDist_nonneg
    simpa only [he, mul_zero] using hgap

end ErrorBound
