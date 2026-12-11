/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section01.DegreeSensitivity

/-!
# Localized sensitivity under parameter perturbations

The normal-map index ensures local solvability when the parameter changes the field
uniformly on the localized feasible set. Compactness forces all localized solutions
to approach the base solution as the parameter approaches its base value.
-/

open Bornology Filter Metric Set
open scoped Topology

namespace FacchineiPang.Chapter05

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)

/-- **Corollary 5.1.5** of [facchinei2003finite]. Under the normal-map index condition and a
uniform parameter bound on $K\cap N$, the localized solution sets are nonempty for all
nearby admissible parameters. Their supremum distance from the base solution converges
to zero. The localization is bounded, as needed for the use of Proposition 5.1.2. -/
theorem corollary_5_1_5 (d : BrouwerDegree E) {K Ω N : Set E} {A U : Set P}
    {F : E × P → E} {p₀ : P} {x : E}
    (hK : IsClosed K) (hconv : Convex ℝ K) (hKΩ : K ⊆ Ω) (hF : ContinuousOn F (Ω ×ˢ A))
    (hp₀ : p₀ ∈ A) (hU : IsOpen U) (hpU : p₀ ∈ U)
    (hN : IsOpen N) (hxN : x ∈ N) (hb : IsBounded N)
    (hx : IsVariationalInequalitySolution (fun y ↦ F (y, p₀)) 0 0 K x)
    (hind : d.index (variationalInequalityNormalMap K (fun y ↦ F (y, p₀))) (x - F (x, p₀)) ≠ 0)
    {L : ℝ} (hL : 0 < L)
    (hLip : ∀ p ∈ U ∩ A, ∀ y ∈ K ∩ N, ‖F (y, p) - F (y, p₀)‖ ≤ L * ‖p - p₀‖)
    (huniq : {y | IsVariationalInequalitySolution (fun w ↦ F (w, p₀)) 0 0 K y} ∩ closure N = {x}) :
    let S (p : P) := {y | IsVariationalInequalitySolution (fun w ↦ F (w, p)) 0 0 K y} ∩ N
    (∃ V ⊆ U, IsOpen V ∧ p₀ ∈ V ∧ ∀ p ∈ V ∩ A, (S p).Nonempty) ∧
      Tendsto (fun p ↦ sSup ((fun y ↦ ‖y - x‖) '' S p)) (𝓝[A] p₀) (𝓝 0) := by
  let S (p : P) := {y | IsVariationalInequalitySolution (fun w ↦ F (w, p)) 0 0 K y} ∩ N
  change (∃ V ⊆ U, IsOpen V ∧ p₀ ∈ V ∧ ∀ p ∈ V ∩ A, (S p).Nonempty) ∧
    Tendsto (fun p ↦ sSup ((fun y ↦ ‖y - x‖) '' S p)) (𝓝[A] p₀) (𝓝 0)
  have hslice (p : P) (hp : p ∈ A) : ContinuousOn (fun y ↦ F (y, p)) Ω :=
    hF.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨hy, hp⟩
  obtain ⟨ε, hε, hsol⟩ :=
    exists_pos_forall_exists_variationalInequalitySolution_of_normalMap_index_ne_zero
      d hK hconv hx (hN.mem_nhds hxN) hind
  let V := U ∩ ball p₀ (ε / L)
  have hV : IsOpen V := hU.inter isOpen_ball
  have hpV : p₀ ∈ V := ⟨hpU, mem_ball_self (div_pos hε hL)⟩
  have hne (p : P) (hp : p ∈ V ∩ A) : (S p).Nonempty := by
    have hpd : L * ‖p - p₀‖ < ε := by
      have hl : dist p p₀ < ε / L := mem_ball.mp hp.1.2
      rw [dist_eq_norm, lt_div_iff₀ hL] at hl
      simpa only [mul_comm] using hl
    obtain ⟨y, hyN, hy⟩ := hsol (fun y ↦ F (y, p))
      ((hslice p hp.2).mono (inter_subset_left.trans hKΩ))
      (fun w hw ↦ (hLip p ⟨hp.1.1, hp.2⟩ w hw).trans_lt hpd)
    exact ⟨y, hy, hyN⟩
  refine ⟨⟨V, inter_subset_left, hV, hpV, hne⟩, ?_⟩
  have hPU : ∀ᶠ p in 𝓝[A] p₀, p ∈ U ∩ A := inter_mem
    (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hpU)) self_mem_nhdsWithin
  have hnear (η : ℝ) (hη : 0 < η) : ∀ᶠ p in 𝓝[A] p₀, ∀ y ∈ S p, ‖y - x‖ < η := by
    by_contra hn
    let Bad (p : P) := ∃ y ∈ S p, η ≤ ‖y - x‖
    have hfreq : ∃ᶠ p in 𝓝[A] p₀, Bad p := by
      change ¬ (∀ᶠ p in 𝓝[A] p₀, ¬ Bad p)
      intro he
      apply hn
      filter_upwards [he] with p hp y hy
      exact lt_of_not_ge fun hh ↦ hp ⟨y, hy, hh⟩
    obtain ⟨p, hplim, hp⟩ := exists_seq_forall_of_frequently (hfreq.and_eventually hPU)
    choose y hy hybad using fun k ↦ (hp k).1
    have hyVI (k : ℕ) : IsVariationalInequalitySolution (fun w ↦ F (w, p k)) 0 0 K (y k) :=
      (hy k).1
    have hyK (k : ℕ) : y k ∈ K := (isVariationalInequalitySolution_zero_zero_iff.mp (hyVI k)).1
    have hlim : Tendsto (fun k ↦ L * ‖p k - p₀‖) atTop (𝓝 0) := by
      have hpl : Tendsto p atTop (𝓝 p₀) := hplim.mono_right nhdsWithin_le_nhds
      simpa only [sub_self, norm_zero, mul_zero] using (hpl.sub_const p₀).norm.const_mul L
    have herror : Tendsto (fun k ↦ F (y k, p k) - F (y k, p₀)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ hLip (p k) (hp k).2 (y k) ⟨hyK k, (hy k).2⟩) hlim)
    have hcompact : IsCompact (K ∩ closure N) := hb.isCompact_closure.inter_left hK
    have hzero (w : E) (hw : w ∈ K ∩ closure N)
        (hwVI : IsVariationalInequalitySolution (fun z ↦ F (z, p₀)) 0 0 K w) : w = x := by
      have hm : w ∈ {z | IsVariationalInequalitySolution (fun v ↦ F (v, p₀)) 0 0 K z} ∩ closure N :=
        ⟨hwVI, hw.2⟩
      rw [huniq] at hm
      exact mem_singleton_iff.mp hm
    have hyx : Tendsto y atTop (𝓝 x) := tendsto_of_isCompact_of_approx_variationalInequalitySolution
      (H := fun k z ↦ F (z, p k)) hK hcompact ((hslice p₀ hp₀).mono (inter_subset_left.trans hKΩ))
      hzero (Eventually.of_forall fun k ↦ ⟨hyK k, subset_closure (hy k).2⟩)
      (Eventually.of_forall hyVI) herror
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hyx η hη).exists
    rw [dist_eq_norm] at hk
    exact (hybad k).not_gt hk
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hPV : ∀ᶠ p in 𝓝[A] p₀, p ∈ V ∩ A := inter_mem
    (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hpV)) self_mem_nhdsWithin
  filter_upwards [hnear (ε / 2) (half_pos hε), hPV] with p hpclose hp
  let T := (fun y ↦ ‖y - x‖) '' S p
  have hT : T.Nonempty := (hne p hp).image _
  have hB : BddAbove T := ⟨ε / 2, by
    rintro _ ⟨y, hy, rfl⟩
    exact (hpclose y hy).le⟩
  have hnonneg : 0 ≤ sSup T := by
    obtain ⟨y, hy⟩ := hne p hp
    exact (norm_nonneg _).trans (le_csSup hB (mem_image_of_mem _ hy))
  have hupper : sSup T ≤ ε / 2 := csSup_le hT (by
    rintro _ ⟨y, hy, rfl⟩
    exact (hpclose y hy).le)
  change dist (sSup T) 0 < ε
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact hupper.trans_lt (half_lt_self hε)

end FacchineiPang.Chapter05
