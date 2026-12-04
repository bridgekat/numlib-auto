/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Polynomial.SturmLocalJump
import Numlib.Algebra.Polynomial.RootSignQueries
import Numlib.Algebra.Polynomial.SturmEndpointSigns
import Mathlib.Analysis.Polynomial.Basic

/-!
# Global Sturm–Tarski variation via local jumps
-/

open Set Filter SignType Topology

namespace Polynomial

private theorem signRight_eq_signLeft_of_eval_ne_zero_on_Ioo {p : ℝ[X]} {a b : ℝ}
    (hab : a < b) (hn : ∀ x ∈ Ioo a b, p.eval x ≠ 0) :
    signRight a p = signLeft b p := by
  obtain ⟨c, hc, hc'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_sign_eq_signRight a p)
  obtain ⟨d, hd, hd'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_sign_eq_signRight (-b) (p.comp (-X)))
  change a < c at hc
  change -b < d at hd
  obtain ⟨u, hau, huc⟩ := exists_between (lt_min hab hc)
  obtain ⟨v, hdv, hvb⟩ := exists_between (max_lt hab (by linarith : -d < b))
  have hu : sign (p.eval u) = signRight a p := hc' ⟨hau, huc.trans_le (min_le_right _ _)⟩
  have hv' : -v ∈ Ioo (-b) d :=
    ⟨by linarith, by linarith [lt_of_le_of_lt (le_max_right a (-d)) hdv]⟩
  have hv : sign (p.eval v) = signLeft b p := by
    simpa [signLeft, eval_comp] using hd' hv'
  rw [← hu, ← hv]
  exact isPreconnected_Ioo.sign_eq_of_continuousOn p.continuousOn hn
    ⟨hau, huc.trans_le (min_le_left _ _)⟩
    ⟨(le_max_left a (-d)).trans_lt hdv, hvb⟩

private noncomputable def leftVariation (l : List ℝ[X]) (a : ℝ) : ℤ :=
  (l.map (signLeft a)).signVariations

private noncomputable def rightVariation (l : List ℝ[X]) (a : ℝ) : ℤ :=
  (l.map (signRight a)).signVariations

private theorem variation_eq_on_gap {l : List ℝ[X]} {a b : ℝ} (hab : a < b)
    (h : ∀ p ∈ l, ∀ x ∈ Ioo a b, p.eval x ≠ 0) :
    rightVariation l a = leftVariation l b := by
  unfold rightVariation leftVariation
  rw [List.map_congr_left fun p hp => signRight_eq_signLeft_of_eval_ne_zero_on_Ioo hab (h p hp)]

private theorem sum_variation_jumps (l : List ℝ[X]) (R : Finset ℝ) (a b : ℝ) (hab : a < b)
    (hR : ∀ x ∈ R, x ∈ Ioo a b)
    (hroot : ∀ p ∈ l, ∀ x ∈ Ioo a b, p.eval x = 0 → x ∈ R) :
    rightVariation l a - leftVariation l b =
      ∑ x ∈ R, (leftVariation l x - rightVariation l x) := by
  classical
  induction R using Finset.induction_on_max generalizing a b with
  | empty =>
    have he := variation_eq_on_gap (l := l) hab fun p hp x hx he =>
      Finset.notMem_empty x (hroot p hp x hx he)
    rw [he, sub_self, Finset.sum_empty]
  | insert c R hRc ih =>
    have hc := hR c (Finset.mem_insert_self _ _)
    have hL : rightVariation l a - leftVariation l c =
        ∑ x ∈ R, (leftVariation l x - rightVariation l x) :=
      ih a c hc.1 (fun x hx => ⟨(hR x (Finset.mem_insert_of_mem hx)).1, hRc x hx⟩)
        fun p hp x hx he =>
          (Finset.mem_insert.mp (hroot p hp x ⟨hx.1, hx.2.trans hc.2⟩ he)).resolve_left hx.2.ne
    have hR' : rightVariation l c = leftVariation l b :=
      variation_eq_on_gap hc.2 fun p hp x hx he => by
        rcases Finset.mem_insert.mp (hroot p hp x ⟨hc.1.trans hx.1, hx.2⟩ he) with rfl | hr
        · exact lt_irrefl _ hx.1
        · exact (hRc x hr).not_gt hx.1
    rw [Finset.sum_insert (fun hcR => (hRc c hcR).false), ← hL, hR']
    ring

/-- The signed count of the values of a test polynomial at the distinct
real roots of a nonzero polynomial is the difference between the
eventual sign variations of its Sturm–Tarski sequence at the two ends. -/
theorem realRootSignQuery_eq_variation_sub_of_eventually {p : ℝ[X]} (hp : p ≠ 0) (g : ℝ[X])
    (L R : List SignType)
    (hL : ∀ᶠ x in atBot, ((sturmSeq p (p.derivative * g)).map fun r => sign (r.eval x)) = L)
    (hR : ∀ᶠ x in atTop, ((sturmSeq p (p.derivative * g)).map fun r => sign (r.eval x)) = R) :
    realRootSignQuery p g = (L.signVariations : ℤ) - R.signVariations := by
  classical
  let l := sturmSeq p (p.derivative * g)
  let T := l.toFinset.biUnion fun r => r.roots.toFinset
  have hmem (r : ℝ[X]) (hr : r ∈ l) (x : ℝ) (hx : r.eval x = 0) : x ∈ T :=
    Finset.mem_biUnion.mpr ⟨r, List.mem_toFinset.mpr hr, Multiset.mem_toFinset.mpr
      ((mem_roots (ne_zero_of_mem_sturmSeq hr)).mpr hx)⟩
  obtain ⟨a, ha, ha'⟩ := (hL.and ((eventually_all_finset T).mpr
    fun x _ => eventually_lt_atBot x)).exists
  obtain ⟨b, hb, hb', hab⟩ := (hR.and (((eventually_all_finset T).mpr
    fun x _ => eventually_gt_atTop x).and (eventually_gt_atTop a))).exists
  have hroots (r : ℝ[X]) (hr : r ∈ l) : r.eval a ≠ 0 ∧ r.eval b ≠ 0 :=
    ⟨fun he => (ha' a (hmem r hr a he)).false, fun he => (hb' b (hmem r hr b he)).false⟩
  have hleft : rightVariation l a = L.signVariations := by
    unfold rightVariation
    rw [← ha]
    exact congrArg (fun s : List SignType => (s.signVariations : ℤ))
      (List.map_congr_left fun r hr => signRight_of_eval_ne_zero (hroots r hr).1)
  have hright : leftVariation l b = R.signVariations := by
    unfold leftVariation
    rw [← hb]
    exact congrArg (fun s : List SignType => (s.signVariations : ℤ))
      (List.map_congr_left fun r hr => signLeft_of_eval_ne_zero (hroots r hr).2)
  rw [← hleft, ← hright, sum_variation_jumps l T a b hab (fun x hx => ⟨ha' x hx, hb' x hx⟩)
    (fun r hr x _ hz => hmem r hr x hz)]
  change realRootSignQuery p g = ∑ x ∈ T, sturmVariationJump x p (p.derivative * g)
  simp only [sturmVariationJump_derivative_mul _ hp]
  rw [← Finset.sum_filter]
  have he : T.filter (fun x => p.eval x = 0) = p.roots.toFinset := by
    ext x
    simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
    exact ⟨And.right, fun hx => ⟨hmem p (mem_sturmSeq_self hp) x hx, hx⟩⟩
  rw [he]
  rfl

/-- At positive infinity the sign of a polynomial eventually agrees with
the sign of its leading coefficient. -/
theorem eventually_sign_eval_eq_signAtPosInfinity (p : ℝ[X]) :
    ∀ᶠ x in atTop, sign (p.eval x) = signAtPosInfinity p := by
  obtain ⟨f, hf, he⟩ := p.isEquivalent_atTop_lead.exists_pos_eq_mul
  filter_upwards [hf, he, eventually_gt_atTop (0 : ℝ)] with x hfx hex hx
  change p.eval x = f x * (p.leadingCoeff * x ^ p.natDegree) at hex
  rw [hex, signAtPosInfinity, sign_mul, sign_mul, sign_pos hfx,
    sign_pos (pow_pos hx _), one_mul, mul_one]

/-- At negative infinity a polynomial's eventual sign is the sign of its
leading coefficient adjusted by its degree parity. -/
theorem eventually_sign_eval_eq_signAtNegInfinity (p : ℝ[X]) :
    ∀ᶠ x in atBot, sign (p.eval x) = signAtNegInfinity p := by
  obtain ⟨f, hf, he⟩ := p.isEquivalent_atBot_lead.exists_pos_eq_mul
  filter_upwards [hf, he, eventually_lt_atBot (0 : ℝ)] with x hfx hex hx
  change p.eval x = f x * (p.leadingCoeff * x ^ p.natDegree) at hex
  have hpow : p.leadingCoeff * x ^ p.natDegree =
      ((-1 : ℝ) ^ p.natDegree * p.leadingCoeff) * (-x) ^ p.natDegree := by
    calc
      _ = p.leadingCoeff * ((-1 : ℝ) * (-x)) ^ p.natDegree := by simp
      _ = _ := by rw [mul_pow]; ring
  rw [hex, hpow, signAtNegInfinity, sign_mul, sign_mul, sign_pos hfx,
    sign_pos (pow_pos (neg_pos.mpr hx) _), one_mul, mul_one]

/-- The global Sturm–Tarski theorem for a nonzero real polynomial,
counting distinct real roots and signed values of the test polynomial. -/
theorem realRootSignQuery_eq_sturmVariationDifference {p : ℝ[X]} (hp : p ≠ 0) (g : ℝ[X]) :
    realRootSignQuery p g = sturmVariationDifference p (p.derivative * g) := by
  classical
  apply realRootSignQuery_eq_variation_sub_of_eventually hp g
  · filter_upwards [(eventually_all_finset (sturmSeq p (p.derivative * g)).toFinset).mpr
      fun r _ => eventually_sign_eval_eq_signAtNegInfinity r] with x hx
    exact List.map_congr_left fun r hr => hx r (List.mem_toFinset.mpr hr)
  · filter_upwards [(eventually_all_finset (sturmSeq p (p.derivative * g)).toFinset).mpr
      fun r _ => eventually_sign_eval_eq_signAtPosInfinity r] with x hx
    exact List.map_congr_left fun r hr => hx r (List.mem_toFinset.mpr hr)

end Polynomial
