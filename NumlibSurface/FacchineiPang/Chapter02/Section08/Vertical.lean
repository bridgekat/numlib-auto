/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.Lattice
import Numlib.Analysis.Variational.Inequality.Complementarity.Function
import Numlib.Topology.Degree.Brouwer

/-!
# Existence for vertical complementarity

The growth assumptions in Proposition 2.8.5 bound the roots of the intermediate
homotopy. A degree argument also needs a bounded open test domain within the
domain of the maps that encloses these roots. The counterexample uses an open
interval whose closure is too small for this localization.
-/

open Bornology Set

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem growth_bound_of_vertical_homotopy {F G : E → E} {u x : E} {t L γ : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hγ : 0 < γ) (hLpos : 0 ≤ L) (hGu : ∀ i, 0 ≤ G u i)
    (hL : ‖G x - G u‖ ≤ L * ‖x - u‖)
    (hgrowth : ∃ i, γ * ‖x - u‖ ^ 2 ≤ (F x i - F u i) * (G x i - G u i))
    (hsol : ∀ i, let v := t * F x i + (1 - t) * (G x i - G u i)
      0 ≤ v ∧ G x i * v = 0) : ‖x - u‖ ≤ L * ‖F u‖ / γ := by
  obtain ⟨i, hi⟩ := hgrowth
  let a := G x i - G u i
  let b := t * F x i + (1 - t) * a
  have hb : 0 ≤ b ∧ G x i * b = 0 := hsol i
  have hz : a * b ≤ 0 := by
    change (G x i - G u i) * b ≤ 0
    rw [sub_mul, hb.2, sub_nonpos]
    exact mul_nonneg (hGu i) hb.1
  have hsign : F x i * a ≤ 0 := by
    have hnon : 0 ≤ (1 - t) * a ^ 2 := mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg a)
    have htprod : t * (F x i * a) ≤ 0 := by
      dsimp only [b] at hz
      nlinarith only [hz, hnon]
    exact nonpos_of_mul_nonpos_right (by simpa only [mul_comm t] using htprod) ht
  have hnF : |F u i| ≤ ‖F u‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (F u) i
  have hnG : |a| ≤ ‖G x - G u‖ := by
    simpa only [a, Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (G x - G u) i
  have hg : γ * ‖x - u‖ ^ 2 ≤ (L * ‖F u‖) * ‖x - u‖ := calc
    γ * ‖x - u‖ ^ 2 ≤ (F x i - F u i) * a := hi
    _ ≤ -(F u i * a) := by rw [sub_mul]; linarith
    _ ≤ |F u i| * |a| := by rw [← abs_mul]; exact neg_le_abs _
    _ ≤ ‖F u‖ * ‖G x - G u‖ := mul_le_mul hnF hnG (abs_nonneg _) (norm_nonneg _)
    _ ≤ ‖F u‖ * (L * ‖x - u‖) := mul_le_mul_of_nonneg_left hL (norm_nonneg _)
    _ = (L * ‖F u‖) * ‖x - u‖ := by ring
  by_cases hxu : x = u
  · rw [hxu, sub_self, norm_zero]
    exact div_nonneg (mul_nonneg hLpos (norm_nonneg _)) hγ.le
  · have hn : 0 < ‖x - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxu)
    apply (le_div_iff₀ hγ).mpr
    rw [mul_comm]
    exact (mul_le_mul_iff_of_pos_right hn).mp (by
      calc
        (γ * ‖x - u‖) * ‖x - u‖ = γ * ‖x - u‖ ^ 2 := by ring
        _ ≤ _ := hg)

/-- **Proposition 2.8.5** of [facchinei2003finite], with a degree domain.
The growth bound excludes intermediate boundary zeros. The base map must have
nonzero degree on that domain. -/
theorem proposition_2_8_5_of_nonzero_degree (d : BrouwerDegree E)
    {D U : Set E} {F G : E → E} {u : E} {c L γ : ℝ} (hγ : 0 < γ) (hLpos : 0 ≤ L)
    (hF : ContinuousOn F D) (hG : ContinuousOn G D) (hinj : InjOn G D)
    (ho : IsOpen U) (hb : IsBounded U) (hU : closure U ⊆ D) (hu : u ∈ U)
    (hGu : ∀ i, 0 ≤ G u i)
    (hsize : ∀ x ∈ frontier U, c ≤ ‖x‖ ∧ L * ‖F u‖ / γ < ‖x - u‖)
    (hgrowth : ∀ x ∈ D, (∀ i, 0 ≤ G x i) → c ≤ ‖x‖ →
      ‖G x - G u‖ ≤ L * ‖x - u‖ ∧
        ∃ i, γ * ‖x - u‖ ^ 2 ≤ (F x i - F u i) * (G x i - G u i))
    (hdeg : d.value (fun x => G x - G u) U 0 ≠ 0) :
    ∃ x ∈ closure U, ∀ i, 0 ≤ G x i ∧ 0 ≤ F x i ∧ G x i * F x i = 0 := by
  have hbase : BrouwerDegree.Admissible (fun x => G x - G u) U 0 := by
    refine ⟨ho, hb, (hG.mono hU).sub continuousOn_const, ?_⟩
    rintro ⟨x, hx, he⟩
    have hxu := hinj (hU hx.1) (hU (subset_closure hu)) (sub_eq_zero.mp he)
    exact hx.2 (ho.interior_eq.symm ▸ (hxu.symm ▸ hu))
  let B (t : ℝ) (x : E) := t • F x + (1 - t) • (G x - G u)
  let H (p : ℝ × E) : E := WithLp.toLp 2 (Complementarity.residual
    (fun z => min z.1 z.2) (fun x i => G x i) (fun x i => B p.1 x i) p.2)
  have hform (t : ℝ) (x : E) (i : Fin n) :
      B t x i = t * F x i + (1 - t) * (G x i - G u i) := rfl
  let S := Icc (0 : ℝ) 1 ×ˢ closure U
  have hFs : ContinuousOn (fun p : ℝ × E => F p.2) S :=
    hF.comp continuousOn_snd fun _ h => hU h.2
  have hGs : ContinuousOn (fun p : ℝ × E => G p.2) S :=
    hG.comp continuousOn_snd fun _ h => hU h.2
  have hBs : ContinuousOn (fun p : ℝ × E => B p.1 p.2) S :=
    (continuousOn_fst.smul hFs).add
      ((continuousOn_const.sub continuousOn_fst).smul (hGs.sub continuousOn_const))
  have hH : ContinuousOn H S := by
    apply (PiLp.continuous_toLp 2 _).comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    exact ((PiLp.continuous_apply 2 _ i).comp_continuousOn hGs).inf
      ((PiLp.continuous_apply 2 _ i).comp_continuousOn hBs)
  have hzeros (t : ℝ) (x : E) :
      H (t, x) = 0 ↔ ∀ i, 0 ≤ G x i ∧ 0 ≤ B t x i ∧ G x i * B t x i = 0 := by
    have he : H (t, x) = 0 ↔ Complementarity.residual (fun z => min z.1 z.2)
        (fun y i => G y i) (fun y i => B t y i) x = 0 := by
      change WithLp.toLp 2 _ = WithLp.toLp 2 0 ↔ _
      exact (WithLp.toLp_injective 2).eq_iff
    exact he.trans (Complementarity.isComplementarityFunction_min.residual_eq_zero_iff _ _ _)
  have hstart : (fun x => H (0, x)) = (fun x => G x - G u) := by
    funext x
    apply PiLp.ext
    intro i
    change min (G x i) (B 0 x i) = (G x - G u) i
    rw [hform, zero_mul, sub_zero, one_mul, zero_add, PiLp.sub_apply]
    exact min_eq_right (sub_le_self _ (hGu i))
  by_contra hnone
  have havoid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ frontier U) :
      H (t, x) ≠ 0 := by
    intro he
    have hxc := frontier_subset_closure hx
    have hsol := (hzeros t x).mp he
    rcases ht.1.eq_or_lt with rfl | ht'
    · have he' := congrFun hstart x
      rw [he] at he'
      exact hbase.2.2.2 ⟨x, hx, he'.symm⟩
    rcases ht.2.lt_or_eq with _ | rfl
    · have ⟨hL, hg⟩ := hgrowth x (hU hxc) (fun i => (hsol i).1) (hsize x hx).1
      have hbound := growth_bound_of_vertical_homotopy ht' ht.2 hγ hLpos hGu hL hg
        (fun i => by simpa only [← hform] using (hsol i).2)
      exact (hsize x hx).2.not_ge hbound
    · exact hnone ⟨x, hxc, by simpa only [B, one_smul, sub_self, zero_smul, add_zero] using hsol⟩
  have hhom := d.homotopy_invariance hbase.1 hbase.2.1 hH
    (continuousOn_const (c := (0 : E))) havoid 0 (by simp) 1 (by simp)
  rw [hstart] at hhom
  have hAd : BrouwerDegree.Admissible (fun x => H (1, x)) U (0 : E) := by
    have hp : Continuous (fun x : E => ((1 : ℝ), x)) := continuous_const.prodMk continuous_id
    refine ⟨hbase.1, hbase.2.1, hH.comp hp.continuousOn (fun _ hx => ⟨by simp, hx⟩), ?_⟩
    rintro ⟨x, hx, hzero⟩
    exact havoid 1 (by simp) x hx hzero
  obtain ⟨x, hx, he⟩ := d.exists_preimage_of_value_ne_zero hAd (hhom ▸ hdeg)
  exact hnone ⟨x, subset_closure hx, by
    simpa only [B, one_smul, sub_self, zero_smul, add_zero] using (hzeros 1 x).mp he⟩

/-- The printed form of **Proposition 2.8.5** fails on the bounded open interval
$(0,1)$. Taking both functions to be $x \mapsto x+1$ satisfies both growth
inequalities and gives two strictly positive values on the whole closure. -/
theorem proposition_2_8_5_bounded_domain_counterexample :
    let D := Ioo (0 : ℝ) 1
    let F : ℝ → ℝ := fun x => x + 1
    let G : ℝ → ℝ := fun x => x + 1
    let u : ℝ := 1 / 2
    IsOpen D ∧ u ∈ D ∧ 0 ≤ G u ∧ ContinuousOn F (closure D) ∧
      ContinuousOn G (closure D) ∧ InjOn G (closure D) ∧
      (∀ x ∈ closure D, ‖G x - G u‖ ≤ ‖x - u‖ ∧
        ‖x - u‖ ^ 2 ≤ (F x - F u) * (G x - G u)) ∧
      ¬ ∃ x ∈ closure D, 0 ≤ G x ∧ 0 ≤ F x ∧ G x * F x = 0 := by
  dsimp only
  have hcont : Continuous (fun x : ℝ => x + 1) := continuous_id.add continuous_const
  refine ⟨isOpen_Ioo, by norm_num, by norm_num, hcont.continuousOn, hcont.continuousOn,
    fun _ _ _ _ h => add_right_cancel h, ?_, ?_⟩
  · intro x _
    rw [add_sub_add_right_eq_sub, Real.norm_eq_abs, sq_abs]
    exact ⟨le_rfl, by rw [pow_two]⟩
  · rintro ⟨x, hx, _, _, hz⟩
    have hx0 : 0 ≤ x := (closure_minimal (Ioo_subset_Icc_self (α := ℝ)) isClosed_Icc hx).1
    exact (mul_pos (by linarith : 0 < x + 1) (by linarith : 0 < x + 1)).ne' hz

end FacchineiPang.Chapter02
