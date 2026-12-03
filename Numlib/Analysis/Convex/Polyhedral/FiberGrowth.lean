/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.Excess

/-!
# Growth of bounded fibers of polyhedral graphs

Bounded fibers exclude vertical recession directions. Compactness of the
unit directions of a recession cone bounds their norms by their first
coordinates. The compact bases then give an affine growth estimate.
-/

open Bornology Metric Set
open scoped Pointwise

namespace ConvexAnalysis

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

private theorem exists_pos_norm_le_mul_norm_fst (C : PointedCone ℝ (E × H))
    (hC : IsClosed (C : Set (E × H))) (hfst : ∀ d ∈ C, d.1 = 0 → d = 0) :
    ∃ L > (0 : ℝ), ∀ d ∈ C, ‖d‖ ≤ L * ‖d.1‖ := by
  let D : Set (E × H) := (C : Set (E × H)) ∩ sphere 0 1
  have hD : IsCompact D := (isCompact_sphere 0 1).of_isClosed_subset
    (hC.inter isClosed_sphere) inter_subset_right
  have hclosed : IsClosed (Prod.fst '' D) := (hD.image continuous_fst).isClosed
  have h0 : (0 : E) ∉ Prod.fst '' D := by
    rintro ⟨d, hd, hdz⟩
    have hdz' := hfst d hd.1 hdz
    have hm := hd.2
    rw [hdz', mem_sphere, dist_self] at hm
    norm_num at hm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl 0 h0
  refine ⟨ε⁻¹, inv_pos.mpr hε, fun d hd => ?_⟩
  by_cases hz : d = 0
  · subst d
    simp
  · have hnorm := norm_pos_iff.mpr hz
    let u : E × H := ‖d‖⁻¹ • d
    have hu : u ∈ D := by
      refine ⟨C.smul_mem (inv_nonneg.mpr hnorm.le) hd, ?_⟩
      rw [mem_sphere, dist_zero_right]
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnorm.le),
        inv_mul_cancel₀ hnorm.ne']
    have hδ : ε ≤ ‖u.1‖ := by
      by_contra! h
      have hu' : u.1 ∈ ball (0 : E) ε := mem_ball.mpr (by rwa [dist_zero_right])
      exact (hball hu') ⟨u, hu, rfl⟩
    change ε ≤ ‖‖d‖⁻¹ • d.1‖ at hδ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnorm.le),
      inv_mul_eq_div] at hδ
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hε).mpr (by
      rw [mul_comm]
      exact (le_div_iff₀ hnorm).mp hδ)

private theorem Polyhedral.exists_pos_norm_snd_le_mul_add_of_bounded_fibers
    {P : Set (E × H)} (hP : Polyhedral P)
    (hb : ∀ q : E, IsBounded {x | (q, x) ∈ P}) :
    ∃ c > (0 : ℝ), ∀ p ∈ P, ‖p.2‖ ≤ c * (1 + ‖p.1‖) := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun _ h => (notMem_empty _ h).elim⟩
  obtain ⟨B, hB, hBne, heq⟩ := hP.exists_isCompact_add_recessionCone hne
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hB.isBounded
  have hR₀ : 0 ≤ R := by obtain ⟨b, hb⟩ := hBne; exact (norm_nonneg b).trans (hR b hb)
  let D := recessionPointedCone P
  have hD : IsClosed (D : Set (E × H)) := isClosed_recessionCone hP.isClosed
  have hDfst (d : E × H) (hd : d ∈ D) (hzero : d.1 = 0) : d = 0 := by
    obtain ⟨p, hp⟩ := hne
    let S := {x : H | (p.1, x) ∈ P}
    have hS : Polyhedral S := by
      have h := hP.comap_affine (LinearMap.inr ℝ E H) (p.1, 0)
      have he : (fun x : H => LinearMap.inr ℝ E H x + (p.1, 0)) = fun x => (p.1, x) := by
        funext x
        ext <;> simp
      rw [he] at h
      exact h
    have hray : ∀ t : ℝ, 0 ≤ t → p.2 + t • d.2 ∈ S := by
      intro t ht
      have ht' : p + t • d ∈ P := hd p hp t ht
      have he : p + t • d = (p.1, p.2 + t • d.2) := by
        ext <;> simp [hzero]
      change (p.1, p.2 + t • d.2) ∈ P
      rwa [← he]
    have hd₂ := mem_recessionCone_of_exists_ray hS.convex hS.isClosed ⟨p.2, hray⟩
    have hrec := recessionCone_eq_zero_of_isBounded (⟨p.2, hp⟩ : S.Nonempty) (hb p.1)
    rw [hrec, mem_singleton_iff] at hd₂
    exact Prod.ext hzero hd₂
  obtain ⟨L, hL, hLbd⟩ := exists_pos_norm_le_mul_norm_fst D hD hDfst
  let c := 1 + R + L + L * R
  refine ⟨c, by dsimp [c]; positivity, fun p hp => ?_⟩
  obtain ⟨b, hb', d, hd, he⟩ := Set.mem_add.mp (heq ▸ hp)
  have hd₁ : ‖d.1‖ ≤ ‖p.1‖ + R := by
    have hh : d.1 = p.1 - b.1 := by rw [← he, Prod.fst_add, add_sub_cancel_left]
    rw [hh]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_fst_le b).trans (hR b hb')))
  have h₂ : ‖p.2‖ ≤ R + L * (‖p.1‖ + R) := by
    have hp₂ : ‖p.2‖ ≤ ‖b.2‖ + ‖d.2‖ := by
      rw [← he, Prod.snd_add]
      exact norm_add_le _ _
    exact hp₂.trans (add_le_add ((norm_snd_le b).trans (hR b hb'))
      ((norm_snd_le d).trans ((hLbd d hd).trans (mul_le_mul_of_nonneg_left hd₁ hL.le))))
  dsimp only [c]
  nlinarith only [h₂, norm_nonneg p.1, hR₀, hL.le, mul_nonneg hL.le hR₀,
    mul_nonneg hR₀ (norm_nonneg p.1), mul_nonneg (mul_nonneg hL.le hR₀) (norm_nonneg p.1)]

/-- A finite union of polyhedra with bounded fibers has a common affine bound
on every fiber point's norm in terms of the parameter norm. -/
theorem PiecewisePolyhedral.exists_pos_norm_snd_le_mul_add {P : Set (E × H)}
    (hP : PiecewisePolyhedral P) (hb : ∀ q : E, IsBounded {x | (q, x) ∈ P}) :
    ∃ c > (0 : ℝ), ∀ p ∈ P, ‖p.2‖ ≤ c * (1 + ‖p.1‖) := by
  obtain ⟨n, C, hC, rfl⟩ := hP
  have hpiece i := (hC i).exists_pos_norm_snd_le_mul_add_of_bounded_fibers
    (fun q => (hb q).subset (fun _ hx => mem_iUnion.mpr ⟨i, hx⟩))
  choose L hL hLbd using hpiece
  let c := 1 + ∑ i, L i
  refine ⟨c, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hL i).le), ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  have hi' : L i ≤ c := by
    have h := Finset.single_le_sum (fun i _ => (hL i).le) (Finset.mem_univ i)
    dsimp only [c]
    linarith only [h]
  exact (hLbd i p hi).trans (mul_le_mul_of_nonneg_right hi' (by positivity))

end ConvexAnalysis
