/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Existence

/-!
# Kakutani's fixed-point theorem

A closed-graph multifunction on a nonempty compact convex set with nonempty closed convex
values in that set has a fixed point. If there were no fixed point, each point could be
strictly separated from its value by a direction. Compactness makes each such direction
valid in a neighborhood. Summing the directions with continuous nonnegative weights from a
finite open cover gives a continuous field for which a variational inequality solution is
impossible.
-/

open Set Metric
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A compact convex set admits a fixed point of a multifunction with nonempty closed convex
values inside the set and a closed graph over the set. -/
theorem exists_mem_multifunction_of_isClosed_graph {C : Set V} (hne : C.Nonempty)
    (hc : IsCompact C) (hC : Convex ℝ C) {Φ : V → Set V}
    (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x) ∧ Φ x ⊆ C)
    (hg : IsClosed {p : V × V | p.1 ∈ C ∧ p.2 ∈ Φ p.1}) :
    ∃ x ∈ C, x ∈ Φ x := by
  classical
  by_contra! hfix
  let p (x : V) := bestApprox (Φ x) x
  let d (x : V) := x - p x
  have hsep (x : V) (hx : x ∈ C) (y : V) (hy : y ∈ Φ x) : inner ℝ (d x) (y - x) < 0 := by
    obtain ⟨hne', hc', hcv', _⟩ := hΦ x hx
    have hp := bestApprox_mem hne' hc' hcv' x
    have hd : d x ≠ 0 := by
      intro h
      have heq : x = p x := sub_eq_zero.mp h
      exact hfix x hx (Eq.mpr (congrArg (fun z => z ∈ Φ x) heq) hp)
    have hpos := real_inner_self_pos.2 hd
    have hle := inner_sub_bestApprox_le_zero hne' hc' hcv' x y hy
    change inner ℝ (d x) (y - p x) ≤ 0 at hle
    rw [show y - x = y - p x - d x by dsimp only [d]; abel, inner_sub_right]
    exact sub_neg.mpr (hle.trans_lt hpos)
  let G : Set (V × V) := {p : V × V | p.1 ∈ C ∧ p.2 ∈ Φ p.1}
  have hGc : IsCompact G := (hc.prod hc).of_isClosed_subset hg fun _ hp =>
    ⟨hp.1, (hΦ _ hp.1).2.2.2 hp.2⟩
  let U (x : C) := (Prod.fst '' (G ∩ {z : V × V | 0 ≤ inner ℝ (d x) (z.2 - z.1)}))ᶜ
  have hU (x : C) : IsOpen (U x) :=
    isOpen_compl_iff.mpr ((hGc.inter_right (isClosed_le continuous_const
      (continuous_const.inner (continuous_snd.sub continuous_fst)))).image continuous_fst).isClosed
  have hxU (x : C) : (x : V) ∈ U x := by
    rintro ⟨⟨z, y⟩, ⟨⟨hz, hy⟩, hly⟩, (rfl : z = x)⟩
    exact (not_le_of_gt (hsep x hz y hy)) hly
  have hlocal (x : C) {z y : V} (hz : z ∈ C) (hzU : z ∈ U x) (hy : y ∈ Φ z) :
      inner ℝ (d x) (y - z) < 0 := by
    by_contra! h
    exact hzU ⟨(z, y), ⟨⟨hz, hy⟩, h⟩, rfl⟩
  obtain ⟨T, hT⟩ := hc.elim_finite_subcover U hU
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  let w (x : C) (z : V) : ℝ :=
    if (U x)ᶜ.Nonempty then infDist z (U x)ᶜ else 1
  have hwcont (x : C) : Continuous (w x) := by
    by_cases h : (U x)ᶜ.Nonempty
    · simpa only [w, ite_eq_left h] using continuous_infDist_pt (U x)ᶜ
    · simpa only [w, ite_eq_right h] using (continuous_const (y := (1 : ℝ)))
  have hwnonneg (x : C) (z : V) : 0 ≤ w x z := by
    unfold w
    split
    · exact infDist_nonneg
    · exact zero_le_one
  have hwpos (x : C) (z : V) : 0 < w x z ↔ z ∈ U x := by
    by_cases h : (U x)ᶜ.Nonempty
    · simp only [w, ite_eq_left h, ← (hU x).isClosed_compl.notMem_iff_infDist_pos h,
        notMem_compl_iff]
    · have hu (v : V) : v ∈ U x :=
        notMem_compl_iff.mp (fun hv => h ⟨v, hv⟩)
      simp only [w, ite_eq_right h, zero_lt_one, hu z]
  let F (z : V) := ∑ x ∈ T, w x z • d x
  have hF : Continuous F := continuous_finsetSum _ fun x _ => (hwcont x).smul continuous_const
  obtain ⟨z, hz⟩ := (compact_nonempty_setOf_isVariationalInequalitySolution
    hne hc hC hF.continuousOn).1
  obtain ⟨hzC, hzVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hz
  obtain ⟨y, hy⟩ := (hΦ z hzC).1
  have hzy := hzVI y ((hΦ z hzC).2.2.2 hy)
  simp only [F, sum_inner, real_inner_smul_left] at hzy
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hT hzC)
  obtain ⟨hiT, hiz⟩ := mem_iUnion.mp hi
  have hsum : ∑ x ∈ T, w x z * inner ℝ (d x) (y - z) < 0 := by
    apply Finset.sum_neg'
    · intro j _
      rcases eq_or_lt_of_le (hwnonneg j z) with h | h
      · rw [← h, zero_mul]
      · exact (mul_neg_of_pos_of_neg h (hlocal j hzC ((hwpos j z).1 h) hy)).le
    · have h := (hwpos i z).2 hiz
      exact ⟨i, hiT, mul_neg_of_pos_of_neg h (hlocal i hzC hiz hy)⟩
  exact (not_le_of_gt hsum) hzy
