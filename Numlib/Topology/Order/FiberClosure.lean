/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.ContinuousOn

/-!
# Closures of graphs and intervals with continuous endpoints
-/

namespace Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

private theorem closure_image_eq_of_isCompact_closure {s : Set X} (hs : IsCompact (closure s))
    {f : X → Y} (hf : ContinuousOn f (closure s)) :
    closure (f '' s) = f '' closure s :=
  (closure_minimal (image_mono subset_closure) (hs.image_of_continuousOn hf).isClosed).antisymm
    hf.image_closure

/-- A graph with a continuous extension to a compact closure closes to
the graph of that extension. -/
theorem closure_graphOn_of_isCompact_closure [T2Space X] {s : Set X} (hs : IsCompact (closure s))
    {f : X → Y} (hf : ContinuousOn f (closure s)) :
    closure (s.graphOn f) = (closure s).graphOn f := by
  change closure ((fun x => (x, f x)) '' s) = (fun x => (x, f x)) '' closure s
  exact closure_image_eq_of_isCompact_closure hs (continuous_id.continuousOn.prodMk hf)

/-- Over a set with compact closure, an open vertical interval with continuous,
strictly ordered endpoints closes to the closed interval between the extended
endpoints, including fibers where they coincide. -/
theorem closure_open_interval_fibers_of_isCompact_closure [T2Space X]
    {s : Set X} (hs : IsCompact (closure s)) {a b : X → ℝ}
    (ha : ContinuousOn a (closure s)) (hb : ContinuousOn b (closure s))
    (hlt : ∀ x ∈ s, a x < b x) :
    closure {z : X × ℝ | z.1 ∈ s ∧ z.2 ∈ Ioo (a z.1) (b z.1)} =
      {z : X × ℝ | z.1 ∈ closure s ∧ z.2 ∈ Icc (a z.1) (b z.1)} := by
  let f (z : X × ℝ) : X × ℝ := (z.1, a z.1 + z.2 * (b z.1 - a z.1))
  let V := s ×ˢ Ioo (0 : ℝ) 1
  have hV : closure V = closure s ×ˢ Icc (0 : ℝ) 1 := by
    change closure (s ×ˢ Ioo (0 : ℝ) 1) = _
    rw [closure_prod_eq, closure_Ioo zero_ne_one]
  have hcf : ContinuousOn f (closure V) := by
    rw [hV]
    have hm : MapsTo (Prod.fst : X × ℝ → X) (closure s ×ˢ Icc (0 : ℝ) 1) (closure s) :=
      fun _ h => h.1
    have h1 := ha.comp continuous_fst.continuousOn hm
    have h2 := hb.comp continuous_fst.continuousOn hm
    exact continuous_fst.continuousOn.prodMk (h1.add (continuous_snd.continuousOn.mul (h2.sub h1)))
  have hS : {z : X × ℝ | z.1 ∈ s ∧ z.2 ∈ Ioo (a z.1) (b z.1)} = f '' V := by
    ext z
    constructor
    · rintro ⟨hz, hlo, hhi⟩
      have hden : 0 < b z.1 - a z.1 := sub_pos.mpr (hlt _ hz)
      let t := (z.2 - a z.1) / (b z.1 - a z.1)
      have ht : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (sub_pos.mpr hlo) hden, (div_lt_one hden).mpr (sub_lt_sub_right hhi _)⟩
      refine ⟨(z.1, t), ⟨hz, ht⟩, Prod.ext rfl ?_⟩
      change a z.1 + t * (b z.1 - a z.1) = z.2
      rw [div_mul_cancel₀ _ hden.ne']
      abel
    · rintro ⟨⟨x, t⟩, ⟨hx, h₀, h₁⟩, rfl⟩
      have hden := sub_pos.mpr (hlt _ hx)
      refine ⟨hx, lt_add_of_pos_right _ (mul_pos h₀ hden), ?_⟩
      have ht := mul_lt_mul_of_pos_right h₁ hden
      rw [one_mul] at ht
      change a x + t * (b x - a x) < b x
      linarith
  have hle : ∀ x ∈ closure s, a x ≤ b x := by
    let g (x : X) := a x - b x
    have hc : IsClosed (closure s ∩ g ⁻¹' Iic 0) :=
      (ha.sub hb).preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
    have hm : s ⊆ closure s ∩ g ⁻¹' Iic 0 :=
      fun x hx => ⟨subset_closure hx, sub_nonpos.mpr (hlt _ hx).le⟩
    exact fun x hx => sub_nonpos.mp (closure_minimal hm hc hx).2
  rw [hS, closure_image_eq_of_isCompact_closure (hV.symm ▸ hs.prod isCompact_Icc) hcf, hV]
  ext z
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, h₀, h₁⟩, rfl⟩
    have hden := sub_nonneg.mpr (hle _ hx)
    refine ⟨hx, le_add_of_nonneg_right (mul_nonneg h₀ hden), ?_⟩
    have ht := mul_le_mul_of_nonneg_right h₁ hden
    rw [one_mul] at ht
    change a x + t * (b x - a x) ≤ b x
    linarith
  · rintro ⟨hz, hlo, hhi⟩
    by_cases heq : a z.1 = b z.1
    · have hy := le_antisymm (heq.symm ▸ hhi) hlo
      refine ⟨(z.1, 0), ⟨hz, le_rfl, zero_le_one⟩, Prod.ext rfl ?_⟩
      change a z.1 + 0 * (b z.1 - a z.1) = z.2
      simpa only [zero_mul, add_zero] using hy.symm
    · have hden := sub_pos.mpr (lt_of_le_of_ne (hle _ hz) heq)
      let t := (z.2 - a z.1) / (b z.1 - a z.1)
      have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hlo) hden.le,
        (div_le_one hden).mpr (sub_le_sub_right hhi _)⟩
      refine ⟨(z.1, t), ⟨hz, ht⟩, Prod.ext rfl ?_⟩
      change a z.1 + t * (b z.1 - a z.1) = z.2
      rw [div_mul_cancel₀ _ hden.ne']
      abel

end Set
