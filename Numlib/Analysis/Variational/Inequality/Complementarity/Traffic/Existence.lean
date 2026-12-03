/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Box
import Numlib.Analysis.Variational.Inequality.Complementarity.Traffic
import Numlib.Analysis.Variational.Inequality.Existence

/-!
# Existence of traffic complementarity solutions

For continuous path costs that are nonnegative and continuous demands that are bounded above,
a reachable network has a solution of the path complementarity problem.

## Proof outline

Solve the variational inequality on a finite box. Choose the upper flow bound greater than
every demand, and the upper cost bound greater than every path cost attainable within the
flow box. A cost on the upper face would force a path for that pair to carry the upper flow,
which forces positive demand slack and contradicts the cost's upper-face sign. A path at
the upper flow bound therefore has zero pair cost and nonnegative path slack. The signs for
the resulting point give complementarity without the artificial bounds.
-/

open Complementarity Set

namespace Traffic

local notation "Vec" => EuclideanSpace ℝ

private def nonnegativeBox {ι : Type*} [Fintype ι] (b : ι → ℝ) : Set (Vec ι) :=
  euclideanBox (fun _ => ((0 : ℝ) : EReal)) (fun i => (b i : EReal))

private theorem mem_nonnegativeBox {ι : Type*} [Fintype ι] {b : ι → ℝ} {x : Vec ι} :
    x ∈ nonnegativeBox b ↔ ∀ i, 0 ≤ x i ∧ x i ≤ b i := by
  simp only [nonnegativeBox, euclideanBox, mem_ofPred_eq, EReal.coe_le_coe_iff]

private theorem isCompact_nonnegativeBox {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    IsCompact (nonnegativeBox b) := by
  have h : nonnegativeBox b = WithLp.ofLp ⁻¹' ((univ : Set ι).pi fun i => Icc 0 (b i)) := by
    ext x
    simp only [mem_nonnegativeBox, mem_preimage, mem_pi, mem_univ, mem_Icc, true_implies]
  rw [h]
  exact (PiLp.homeomorph 2 _).isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem convex_nonnegativeBox {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    Convex ℝ (nonnegativeBox b) := by
  intro x hx y hy a c ha hc hac
  rw [mem_nonnegativeBox] at hx hy ⊢
  intro i
  exact (convex_Icc (0 : ℝ) (b i)) (hx i) (hy i) ha hc hac

private theorem nonempty_nonnegativeBox {ι : Type*} [Fintype ι] {b : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) : (nonnegativeBox b).Nonempty :=
  ⟨0, mem_nonnegativeBox.mpr fun i => by simpa only [PiLp.zero_apply, le_refl, true_and] using hb i⟩

private theorem exists_pos_uniform_upper {ι T : Type*} [Finite ι] {S : Set T} {f : T → ι → ℝ}
    (hf : ∀ i, ∃ b, ∀ x ∈ S, f x i ≤ b) : ∃ r > 0, ∀ x ∈ S, ∀ i, f x i < r := by
  classical
  let _ := Fintype.ofFinite ι
  choose b hb using hf
  refine ⟨(∑ i, |b i|) + 1, ?_, fun x hx i => ?_⟩
  · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one
  · have hs := Finset.single_le_sum (f := fun j => |b j|)
      (fun j _ => abs_nonneg (b j)) (Finset.mem_univ i)
    exact ((hb i x hx).trans ((le_abs_self _).trans hs)).trans_lt (lt_add_one _)

private theorem realBox_signs {ι : Type*} [Fintype ι]
    {F : Vec ι → Vec ι} {x : Vec ι} {b : ι → ℝ}
    (hb : ∀ i, 0 < b i) (hx : IsVariationalInequalitySolution F 0 0 (nonnegativeBox b) x) :
    (∀ i, 0 ≤ x i ∧ x i ≤ b i) ∧
      ∀ i, (x i = 0 → 0 ≤ F x i) ∧ (0 < x i → x i < b i → F x i = 0) ∧
        (x i = b i → F x i ≤ 0) := by
  have hb' (i : ι) : ((0 : ℝ) : EReal) < (b i : EReal) := EReal.coe_lt_coe_iff.mpr (hb i)
  have h := (isVariationalInequalitySolution_zero_zero_iff_box (F := F) (x := x) hb').mp hx
  simpa only [EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff, EReal.coe_eq_coe_iff] using h

variable {P W : Type*} [Fintype P] [Fintype W] [DecidableEq W]

private theorem continuousOn_residual {od : P → W} {C : Vec P → Vec P} {d : Vec W → Vec W}
    (hC : ContinuousOn C (nonnegOrthant P)) (hd : ContinuousOn d (nonnegOrthant W)) :
    ContinuousOn (residual od C d) (nonnegOrthant (P ⊕ W)) := by
  have hp : Continuous (@flowBlock P W) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => PiLp.continuous_apply 2 _ (Sum.inl p))
  have hw : Continuous (@costBlock P W) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun w => PiLp.continuous_apply 2 _ (Sum.inr w))
  have hCp := hC.comp hp.continuousOn
    (show MapsTo flowBlock (nonnegOrthant (P ⊕ W)) (nonnegOrthant P) from fun _ hx p => hx (.inl p))
  have hdp := hd.comp hw.continuousOn
    (show MapsTo costBlock (nonnegOrthant (P ⊕ W)) (nonnegOrthant W) from fun _ hx w => hx (.inr w))
  have hAgg : Continuous (aggregateFlow od) := by
    unfold aggregateFlow
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun w => ?_)
    exact continuous_finsetSum _ fun p _ => PiLp.continuous_apply 2 _ p
  change ContinuousOn (fun x => WithLp.toLp 2 (WithLp.ofLp (residual od C d x)))
    (nonnegOrthant (P ⊕ W))
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun j => ?_)
  rcases j with p | w
  · simp only [residual_apply_inl]
    exact ((PiLp.continuous_apply 2 _ p).comp_continuousOn hCp).sub
      (((PiLp.continuous_apply 2 _ (od p)).comp hw).continuousOn)
  · simp only [residual_apply_inr]
    exact (((PiLp.continuous_apply 2 _ w).comp (hAgg.comp hp)).continuousOn).sub
      ((PiLp.continuous_apply 2 _ w).comp_continuousOn hdp)

/-- Suppose that each origin–destination pair admits a path, that path costs are continuous
and nonnegative for nonnegative flows, and that demands are continuous and bounded above on
the nonnegative cost orthant. Then the path complementarity problem has a solution. -/
theorem exists_isNonlinearSolution {od : P → W} {C : Vec P → Vec P} {d : Vec W → Vec W}
    (hreach : Function.Surjective od)
    (hC : ContinuousOn C (nonnegOrthant P)) (hC₀ : MapsTo C (nonnegOrthant P) (nonnegOrthant P))
    (hd : ContinuousOn d (nonnegOrthant W))
    (hdb : ∀ w, ∃ b : ℝ, ∀ u ∈ nonnegOrthant W, d u w ≤ b) :
    ∃ x, IsNonlinearSolution (residual od C d) x := by
  obtain ⟨r, hr, hdR⟩ := exists_pos_uniform_upper hdb
  let H := nonnegativeBox (fun _ : P => r)
  have hH : H ⊆ nonnegOrthant P := fun _ hx p => (mem_nonnegativeBox.mp hx p).1
  have hCb (p : P) : ∃ b : ℝ, ∀ y ∈ H, C y p ≤ b := by
    have hCp : ContinuousOn (fun y => C y p) H :=
      (PiLp.continuous_apply 2 _ p).comp_continuousOn (hC.mono hH)
    obtain ⟨y, -, hy⟩ := (isCompact_nonnegativeBox (fun _ : P => r)).exists_isMaxOn
      (nonempty_nonnegativeBox fun _ => hr.le) hCp
    exact ⟨C y p, fun x hx => hy hx⟩
  obtain ⟨s, hs, hCS⟩ := exists_pos_uniform_upper hCb
  let U : P ⊕ W → ℝ := Sum.elim (fun _ => r) (fun _ => s)
  let F := residual od C d
  have hUpos (j : P ⊕ W) : 0 < U j := by cases j <;> assumption
  have hF : ContinuousOn F (nonnegativeBox U) := (continuousOn_residual hC hd).mono
    (fun _ hx i => (mem_nonnegativeBox.mp hx i).1)
  obtain ⟨x, hx⟩ := (compact_nonempty_setOf_isVariationalInequalitySolution
    (nonempty_nonnegativeBox fun j => (hUpos j).le) (isCompact_nonnegativeBox U)
    (convex_nonnegativeBox U) hF).1
  obtain ⟨hxx, hsign⟩ := realBox_signs hUpos hx
  let h := flowBlock x
  let u := costBlock x
  have hh : h ∈ H := mem_nonnegativeBox.mpr fun p => hxx (Sum.inl p)
  have hu : u ∈ nonnegOrthant W := mem_nonnegOrthant_iff.mpr fun w => (hxx (Sum.inr w)).1
  have gap_pos {p : P} (hp : h p = r) :
      0 < F x (Sum.inr (od p)) := by
    rw [show F x (Sum.inr (od p)) = aggregateFlow od h (od p) - d u (od p) from rfl]
    have hle := le_aggregateFlow (od := od) (hH hh) p
    rw [hp] at hle
    exact sub_pos.mpr ((hdR u hu (od p)).trans_le hle)
  have field_nonpos (j : P ⊕ W) (hpos : 0 < x j) : F x j ≤ 0 := by
    rcases ((hxx j).2).lt_or_eq with hlt | heq
    · exact ((hsign j).2.1 hpos hlt).le
    · exact (hsign j).2.2 heq
  have field_nonneg (j : P ⊕ W) (hlt : x j < U j) : 0 ≤ F x j := by
    rcases ((hxx j).1).lt_or_eq with hpos | hzero
    · exact ((hsign j).2.1 hpos hlt).ge
    · exact (hsign j).1 hzero.symm
  have hult (w : W) : u w < s := by
    refine lt_of_le_of_ne (hxx (Sum.inr w)).2 ?_
    intro huw
    obtain ⟨p, hpw⟩ := hreach w
    have hfneg : F x (Sum.inl p) < 0 := by
      change C h p - u (od p) < 0
      rw [hpw, huw]
      exact sub_neg.mpr (hCS h hh p)
    have hpr : h p = r := (le_antisymm (hxx (Sum.inl p)).2) (le_of_not_gt fun hlt =>
      hfneg.not_ge (field_nonneg (Sum.inl p) hlt))
    have hgap := gap_pos hpr
    rw [hpw] at hgap
    exact hgap.not_ge (field_nonpos (Sum.inr w) (show 0 < u w from huw.symm ▸ hs))
  refine ⟨x, isNonlinearSolution_iff.mpr fun j => ⟨(hxx j).1, ?_⟩⟩
  have hFnonneg : 0 ≤ F x j := by
    rcases j with p | w
    · rcases ((hxx (Sum.inl p)).2).lt_or_eq with hlt | hrp
      · exact field_nonneg (Sum.inl p) hlt
      · have hg := gap_pos (show h p = r from hrp)
        have hu₀ : u (od p) = 0 := by
          by_contra hne
          have hpos := lt_of_le_of_ne (mem_nonnegOrthant_iff.mp hu (od p)) (Ne.symm hne)
          exact hg.not_ge (field_nonpos (Sum.inr (od p)) hpos)
        change 0 ≤ C h p - u (od p)
        rw [hu₀, sub_zero]
        exact mem_nonnegOrthant_iff.mp (hC₀ (hH hh)) p
    · exact field_nonneg (Sum.inr w) (hult w)
  refine ⟨hFnonneg, ?_⟩
  rcases ((hxx j).1).lt_or_eq with hpos | hzero
  · rw [le_antisymm (field_nonpos j hpos) hFnonneg, mul_zero]
  · rw [← hzero, zero_mul]

end Traffic
