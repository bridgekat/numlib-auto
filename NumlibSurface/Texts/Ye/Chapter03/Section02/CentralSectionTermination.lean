/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter03.Section02.CentralSectionProgress
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Ye, Section 3.2.3: Termination of approximate central sections

A nonempty bounded strict target section makes every relaxed section compact
and forces the constraint rows to be independent. Thus every feasible section
visited by Algorithm 3.2 has an analytic center.
This is §3.2.3 of [ye1997interior].

## Main results

* `Ye.isCompact_analyticPolytope_of_bounded_strict` transfers boundedness from
  a strictly feasible section to all closed sections of the same constraint matrix.
* `Ye.theorem_3_7` bounds the number of outer steps by the initial maximal
  potential excess divided by the guaranteed decrease, plus the allowance for
  target-reaching cuts.
-/

open Matrix Set Bornology Metric
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m]

/-- If one strictly feasible section for the constraint matrix is bounded, every
closed section is compact. A contraction about a strict feasible point maps the
new section into the original strict section. -/
theorem isCompact_analyticPolytope_of_bounded_strict [Finite n] (A : Matrix m n ℝ)
    {target : n → ℝ} (hne : (strictAnalyticPolytope A target).Nonempty)
    (hb : IsBounded (strictAnalyticPolytope A target)) (rhs : n → ℝ) :
    IsCompact (analyticPolytope A rhs) := by
  classical
  let := Fintype.ofFinite n
  obtain ⟨y, hy⟩ := hne
  let s := polytopeSlack A target y
  let d : n → ℝ := fun i => rhs i - (Aᵀ *ᵥ y) i
  let C : ℝ := 1 + ∑ j, |d j / s j|
  let t : ℝ := C⁻¹
  let shrink : (m → ℝ) → (m → ℝ) := fun z => y + t • (z - y)
  let expand : (m → ℝ) → (m → ℝ) := fun w => y + C • (w - y)
  have hs (i : n) : 0 < s i := hy i
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ =>
    abs_nonneg _)
  have ht : 0 < t := inv_pos.mpr hC
  have hclosed : IsClosed (analyticPolytope A rhs) := by
    unfold analyticPolytope
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (by
        change Continuous (fun z : m → ℝ => rhs i - ∑ j, A j i * z j)
        fun_prop)
  have hdisp (i : n) : t * d i < s i := by
    have hsum : |d i / s i| ≤ ∑ j, |d j / s j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (d j / s j)) (Finset.mem_univ i)
    have hfrac : d i / s i < C :=
      ((le_abs_self _).trans hsum).trans_lt (by dsimp [C]; linarith)
    have hd := (div_lt_iff₀ (hs i)).mp hfrac
    calc
      t * d i < t * (C * s i) := mul_lt_mul_of_pos_left hd ht
      _ = s i := by change C⁻¹ * (C * s i) = _; rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  have hshrink (z : m → ℝ) (hz : z ∈ analyticPolytope A rhs) :
      shrink z ∈ strictAnalyticPolytope A target := by
    intro i
    have hAz : (Aᵀ *ᵥ z) i ≤ rhs i := sub_nonneg.mp (hz i)
    have hbound := mul_le_mul_of_nonneg_left (sub_le_sub_right hAz ((Aᵀ *ᵥ y) i)) ht.le
    change 0 < target i - (Aᵀ *ᵥ (y + t • (z - y))) i
    rw [mulVec_add, mulVec_smul, mulVec_sub]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    have hi := hdisp i
    change t * (rhs i - (Aᵀ *ᵥ y) i) < target i - (Aᵀ *ᵥ y) i at hi
    linarith only [hbound, hi]
  have hleft (z : m → ℝ) : expand (shrink z) = z := by
    dsimp only [expand, shrink, t]
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hC.ne', one_smul, add_sub_cancel]
  have htarget : IsCompact (closure (strictAnalyticPolytope A target)) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hb.closure⟩
  have hE : Continuous expand := by
    unfold expand
    fun_prop
  exact (htarget.image hE).of_isClosed_subset hclosed fun z hz =>
    ⟨shrink z, subset_closure (hshrink z hz), hleft z⟩

/-- A nonempty bounded strict section excludes any nonzero direction in the
kernel of the transpose. Thus the rows are independent whenever the
central-section termination hypotheses hold. -/
theorem linearIndependent_rows_of_bounded_strictAnalyticPolytope (A : Matrix m n ℝ)
    {target : n → ℝ} (hstrict : (strictAnalyticPolytope A target).Nonempty)
    (hb : IsBounded (strictAnalyticPolytope A target)) : LinearIndependent ℝ A := by
  obtain ⟨y, hy⟩ := hstrict
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
  change LinearIndependent ℝ Aᵀ.col
  apply Matrix.mulVec_injective_iff.mp
  intro u v huv
  let d := u - v
  have hker : Aᵀ *ᵥ d = 0 := by
    change Aᵀ *ᵥ (u - v) = 0
    rw [mulVec_sub, huv, sub_self]
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (sub_ne_zero_of_ne hne : d ≠ 0)
  change d i ≠ 0 at hi
  let t := (M + 1 - y i) / d i
  let z := y + t • d
  have hAz : Aᵀ *ᵥ z = Aᵀ *ᵥ y := by
    change Aᵀ *ᵥ (y + t • d) = _
    rw [mulVec_add, mulVec_smul, hker, smul_zero, add_zero]
  have hz : z ∈ strictAnalyticPolytope A target := by
    simpa only [mem_strictAnalyticPolytope, polytopeSlack, hAz] using hy
  have hcoord : z i = M + 1 := by
    change (y + t • d) i = _
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi]
    ring
  have hbound : |z i| ≤ M := (norm_le_pi_norm z i).trans (hM z hz)
  linarith only [hcoord, (le_abs_self _).trans hbound]

variable [Fintype n]

/-- The maximal analytic potential of a strict polytope, as used in the
central-section complexity bound. -/
noncomputable def dualAnalyticMaxPotential (A : Matrix m n ℝ) (c : n → ℝ) : ℝ :=
  sSup ((fun y => dualAnalyticPotential (polytopeSlack A c y)) '' strictAnalyticPolytope A c)

/-- An analytic center attains the maximal potential. -/
theorem IsDualAnalyticCenter.dualAnalyticMaxPotential_eq {A : Matrix m n ℝ}
    {c : n → ℝ} {y : m → ℝ} (hy : IsDualAnalyticCenter A c y) :
    dualAnalyticMaxPotential A c = dualAnalyticPotential (polytopeSlack A c y) := by
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨y, hy.1, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hy.potential_le hz

/-- Maximal potential is nondecreasing under inclusion of right-hand sides
whenever the smaller and larger sections admit analytic centers. -/
theorem dualAnalyticMaxPotential_le_of_le (A : Matrix m n ℝ)
    {c d : n → ℝ} (hcd : c ≤ d) {yc yd : m → ℝ}
    (hc : IsDualAnalyticCenter A c yc) (hd : IsDualAnalyticCenter A d yd) :
    dualAnalyticMaxPotential A c ≤ dualAnalyticMaxPotential A d := by
  rw [hc.dualAnalyticMaxPotential_eq, hd.dualAnalyticMaxPotential_eq]
  have hs (j : n) : polytopeSlack A c yc j ≤ polytopeSlack A d yc j :=
    sub_le_sub_right (hcd j) _
  have hyd (j : n) : 0 < polytopeSlack A d yc j := (hc.positive_slack j).trans_le (hs j)
  have hlog : dualAnalyticPotential (polytopeSlack A c yc) ≤
      dualAnalyticPotential (polytopeSlack A d yc) :=
    Finset.sum_le_sum fun i _ => Real.log_le_log (hc.positive_slack i) (hs i)
  exact hlog.trans (hd.potential_le hyd)

variable [DecidableEq m] [DecidableEq n]

/-- **Theorem 3.7** of [ye1997interior]. The approximate central-section run
reaches the target right-hand side. If $\Delta$ is the initial excess of maximal
analytic potential and $\delta=(1-\beta)(1-\eta)$, at most
$1+n+\lceil\Delta/\delta\rceil_+$ outer steps suffice. -/
theorem theorem_3_7 (A : Matrix m n ℝ)
    {target : n → ℝ} (hstrict : (strictAnalyticPolytope A target).Nonempty)
    (hb : IsBounded (strictAnalyticPolytope A target))
    {η β : ℝ} (hη : 0 < η) (hβ : β ∈ Set.Ioo 0 1)
    (hγ : η + (1 - β) * (1 + η) < 1) (q₀ : CentralSectionState A target η) :
    let hA := linearIndependent_rows_of_bounded_strictAnalyticPolytope A hstrict hb
    let δ := (1 - β) * (1 - η)
    let Δ := dualAnalyticMaxPotential A q₀.rhs - dualAnalyticMaxPotential A target
    ∃ k ≤ ⌈Δ / δ⌉₊ + Fintype.card n + 1,
      let q := algorithm_3_2 A hA hη hβ hγ q₀ k
      q.rhs = target ∧ q.center ∈ strictAnalyticPolytope A target ∧
        dualCenterProximity A (polytopeSlack A target q.center) ≤ η := by
  classical
  let hA := linearIndependent_rows_of_bounded_strictAnalyticPolytope A hstrict hb
  let δ := (1 - β) * (1 - η)
  let q := algorithm_3_2 A hA hη hβ hγ q₀
  let V : ℕ → ℝ := fun k => dualAnalyticMaxPotential A (q k).rhs
  let Vt := dualAnalyticMaxPotential A target
  let Δ := V 0 - Vt
  let K := ⌈Δ / δ⌉₊ + Fintype.card n + 1
  let E : ℕ → Prop := fun j =>
    ∃ i, target i < (q j).rhs i ∧ (q (j + 1)).rhs i = target i
  let T (k : ℕ) := (Finset.range k).filter E
  have hη₁ : η < 1 := by
    have hp : 0 ≤ (1 - β) * (1 + η) :=
      mul_nonneg (sub_nonneg.mpr hβ.2.le) (by linarith only [hη])
    linarith only [hγ, hp]
  have hδ : 0 < δ := mul_pos (sub_pos.mpr hβ.2) (sub_pos.mpr hη₁)
  have hinj : Function.Injective Aᵀ.mulVec := Matrix.mulVec_injective_iff.mpr hA
  have hcent (c : n → ℝ) (hc : (strictAnalyticPolytope A c).Nonempty) :
      ∃ y, IsDualAnalyticCenter A c y :=
    (existsUnique_dualAnalyticCenter
      (isCompact_analyticPolytope_of_bounded_strict A hstrict hb c) hc hinj).exists
  obtain ⟨yt, hyt⟩ := hcent target hstrict
  have hex (k : ℕ) : ∃ y, IsDualAnalyticCenter A (q k).rhs y :=
    hcent (q k).rhs ⟨(q k).center, (q k).strict⟩
  let ya : ℕ → m → ℝ := fun k => Classical.choose (hex k)
  have hya (k : ℕ) : IsDualAnalyticCenter A (q k).rhs (ya k) :=
    Classical.choose_spec (hex k)
  have hpot (k : ℕ) : V k = dualAnalyticPotential (polytopeSlack A (q k).rhs (ya k)) :=
    (hya k).dualAnalyticMaxPotential_eq
  have hcard (k : ℕ) : (T (k + 1)).card = (T k).card + if E k then 1 else 0 := by
    have hn : k ∉ T k := by simp [T]
    by_cases h : E k
    · simp only [T, Finset.range_add_one, Finset.filter_insert, ite_eq_left h]
      exact Finset.card_insert_of_notMem hn
    · simp only [T, Finset.range_add_one, Finset.filter_insert, ite_eq_right h, add_zero]
  have hhit : ∃ k ≤ K, (q k).rhs = target := by
    by_contra! hnone
    have hstep (k : ℕ) (hk : k < K) :
        V (k + 1) ≤ V k - if E k then 0 else δ := by
      rcases algorithm_3_2_succ A hA hη hβ hγ q₀ k with
        ⟨he, _⟩ | ⟨i, hi, hcut, _⟩
      · exact (hnone k hk.le he).elim
      have hi' : target i < (q k).rhs i := hi
      have hcut' : (q (k + 1)).rhs =
          centralSectionRightHandSide A target (q k).rhs (q k).center β i := hcut
      have hz : ya (k + 1) ∈ strictAnalyticPolytope A
          (centralSectionRightHandSide A target (q k).rhs (q k).center β i) := by
        rw [← hcut']
        exact (hya (k + 1)).1
      have h := lemma_3_6 A hA (q k).strict (hya k) (q k).target_le hβ (q k).approximate
        hη₁ hi' hz
      rw [hpot (k + 1), hpot k]
      by_cases he : E k
      · rw [ite_eq_left he, sub_zero, hcut']
        exact h.1
      · rw [ite_eq_right he, hcut']
        apply h.2
        rw [← hcut']
        exact lt_of_le_of_ne ((q (k + 1)).target_le i)
          (fun heq => he ⟨i, hi', heq.symm⟩)
    have hdesc (k : ℕ) (hk : k ≤ K) :
        V k ≤ V 0 - δ * ((k : ℝ) - ((T k).card : ℝ)) := by
      induction k with
      | zero => simp [T]
      | succ k ih =>
        have hprev := ih ((Nat.le_succ k).trans hk)
        have hs := hstep k (lt_of_lt_of_le (Nat.lt_succ_self k) hk)
        rw [hcard k]
        by_cases he : E k
        · rw [ite_eq_left he] at hs ⊢
          push_cast
          linarith only [hs, hprev]
        · rw [ite_eq_right he] at hs ⊢
          push_cast
          linarith only [hs, hprev]
    have hcount : ((T K).card : ℝ) ≤ Fintype.card n := by
      exact_mod_cast algorithm_3_2_targetCuts_card_le A hA hη hβ hγ q₀ K
    have hlower : Vt ≤ V K :=
      dualAnalyticMaxPotential_le_of_le A (q K).target_le hyt (hya K)
    have hceil := (div_le_iff₀ hδ).mp (Nat.le_ceil (Δ / δ))
    have hK : (K : ℝ) - Fintype.card n = (⌈Δ / δ⌉₊ : ℝ) + 1 := by
      dsimp only [K]
      push_cast
      ring
    have hlin : Δ < δ * ((K : ℝ) - Fintype.card n) := by
      rw [hK]
      linarith only [hδ, hceil]
    have hprod := mul_le_mul_of_nonneg_left (sub_le_sub_left hcount (K : ℝ)) hδ.le
    have hcontr := hlin.trans_le hprod
    dsimp only [Δ] at hcontr
    linarith only [hdesc K le_rfl, hlower, hcontr]
  obtain ⟨k, hk, htarget⟩ := hhit
  refine ⟨k, hk, htarget, ?_, ?_⟩
  · have hfeas := (q k).strict
    rw [htarget] at hfeas
    exact hfeas
  · have hprox := (q k).approximate
    rw [htarget] at hprox
    exact hprox

end Ye
