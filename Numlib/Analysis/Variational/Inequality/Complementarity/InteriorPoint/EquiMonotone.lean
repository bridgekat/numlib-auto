/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Differentiable

/-!
# Monotonicity of implicit complementarity fields
-/

open Set Filter Bornology
open scoped Topology RealInnerProductSpace

namespace Complementarity.InteriorPoint

section Definitions

variable {V Z W : Type*}

/-- The domain in the full space associated with a set of complementary pairs. -/
def pairDomain (U : Set (V × V)) : Set (V × V × Z) :=
  {p | (p.1, p.2.1) ∈ U}

/-- Each fiber of an equi-monotone field defines a monotone relation in the
two complementary blocks. -/
def IsEquiMonotoneOn [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (H : V × V × Z → W) (U : Set (V × V)) : Prop :=
  ∀ ⦃p⦄, p ∈ pairDomain U → ∀ ⦃q⦄, q ∈ pairDomain U → H p = H q →
    0 ≤ ⟪p.1 - q.1, p.2.1 - q.2.1⟫

/-- Co-monotonicity controls the pairing on different field fibers by a
continuous witness and a continuous correction vanishing on the diagonal. -/
def IsCoMonotoneOn [NormedAddCommGroup V] [InnerProductSpace ℝ V] [TopologicalSpace Z]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (H : V × V × Z → W) (U : Set (V × V)) : Prop :=
  ∃ h : V × V × Z → W, ∃ c : W × W → ℝ,
    ContinuousOn h (pairDomain U) ∧ Continuous c ∧ (∀ v, c (v, v) = 0) ∧
    ∀ ⦃p⦄, p ∈ pairDomain U → ∀ ⦃q⦄, q ∈ pairDomain U →
      ⟪H p - H q, h p - h q⟫ + c (H p, H q) ≤ ⟪p.1 - q.1, p.2.1 - q.2.1⟫

/-- Injectivity in the free block with each complementary pair fixed. -/
def IsFreeBlockInjectiveOn (H : V × V × Z → W) (U : Set (V × V)) : Prop :=
  ∀ p ∈ U, Function.Injective (fun z => H (p.1, p.2, z))

/-- Joint boundedness in the field and the complementary pair controls
the free block. -/
def IsFreeBlockCoerciveOn [NormedAddCommGroup V] [NormedAddCommGroup Z] [NormedAddCommGroup W]
    (H : V × V × Z → W) (U : Set (V × V)) : Prop :=
  ∀ R : ℝ, IsBounded {p ∈ pairDomain U | ‖(p.1, p.2.1)‖ ≤ R ∧ ‖H p‖ ≤ R}

/-- Co-monotonicity implies equi-monotonicity. -/
theorem IsCoMonotoneOn.isEquiMonotoneOn
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [TopologicalSpace Z]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {H : V × V × Z → W} {U : Set (V × V)} (h : IsCoMonotoneOn H U) :
    IsEquiMonotoneOn H U := by
  obtain ⟨f, c, _, _, hc, hpair⟩ := h
  intro p hp q hq he
  simpa only [he, sub_self, inner_zero_left, hc, zero_add] using hpair hp hq

/-- Free-block coercivity is equivalent to divergence of the field norm
when the complementary pair is bounded and the free block escapes. -/
theorem isFreeBlockCoerciveOn_iff_sequences
    [NormedAddCommGroup V] [NormedAddCommGroup Z] [NormedAddCommGroup W]
    (H : V × V × Z → W) (U : Set (V × V)) :
    IsFreeBlockCoerciveOn H U ↔ ∀ p : ℕ → V × V × Z, (∀ k, p k ∈ pairDomain U) →
      IsBounded (range (fun k => ((p k).1, (p k).2.1))) →
      Tendsto (fun k => ‖(p k).2.2‖) atTop atTop →
      Tendsto (fun k => ‖H (p k)‖) atTop atTop := by
  constructor
  · intro h p hp hxy ht
    obtain ⟨R, hR⟩ := hxy.exists_norm_le
    apply tendsto_atTop.mpr
    intro b
    obtain ⟨M, hM⟩ := (h (max R b)).exists_norm_le
    filter_upwards [ht.eventually_ge_atTop (M + 1)] with k hk
    by_contra! hb
    have hpB := hM (p k) ⟨hp k, (hR _ (mem_range_self k)).trans (le_max_left _ _),
      hb.le.trans (le_max_right _ _)⟩
    have hz : ‖(p k).2.2‖ ≤ ‖p k‖ := (le_max_right _ _).trans (le_max_right _ _)
    linarith only [hk, hpB, hz]
  · intro h R
    rw [isBounded_iff_forall_norm_le]
    by_contra! hn
    choose p hp hpn using fun k : ℕ => hn ((k : ℝ) + |R|)
    have hxy : IsBounded (range (fun k => ((p k).1, (p k).2.1))) :=
      isBounded_iff_forall_norm_le.mpr ⟨R, by rintro _ ⟨k, rfl⟩; exact (hp k).2.1⟩
    have ht : Tendsto (fun k => ‖(p k).2.2‖) atTop atTop := by
      refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
      by_contra! hk
      have hx := (le_max_left ‖(p k).1‖ ‖(p k).2.1‖).trans (hp k).2.1
      have hy := (le_max_right ‖(p k).1‖ ‖(p k).2.1‖).trans (hp k).2.1
      have hpB : ‖p k‖ ≤ (k : ℝ) + |R| := max_le
        (hx.trans (by linarith only [Nat.cast_nonneg (α := ℝ) k, le_abs_self R]))
        (max_le (hy.trans (by linarith only [Nat.cast_nonneg (α := ℝ) k, le_abs_self R]))
          (by linarith only [hk, abs_nonneg R]))
      exact (not_lt_of_ge hpB) (hpn k)
    obtain ⟨k, hk⟩ := ((h p (fun k => (hp k).1) hxy ht).eventually_ge_atTop (R + 1)).exists
    linarith only [hk, (hp k).2.2]

end Definitions

section PositiveProduct

variable {ι Z W : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

/-- Nonnegative complementary pairs. -/
def nonnegPairs (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  nonnegOrthant ι ×ˢ nonnegOrthant ι

/-- Strictly positive complementary pairs. -/
def positivePairs (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  interior (nonnegOrthant ι) ×ˢ interior (nonnegOrthant ι)

private theorem lt_y_of_lt_x_of_mul_eq {x x' y y' : ℝ} (hx : 0 < x) (hy' : 0 < y')
    (hlt : x < x') (hp : x * y = x' * y') : y' < y := by
  exact (mul_lt_mul_iff_of_pos_left hx).mp ((mul_lt_mul_of_pos_right hlt hy').trans_eq hp.symm)

private theorem mul_sub_nonpos_of_mul_eq {x x' y y' : ℝ}
    (hx : 0 < x) (hx' : 0 < x') (hy : 0 < y) (hy' : 0 < y') (hp : x * y = x' * y') :
    (x - x') * (y - y') ≤ 0 := by
  rcases lt_trichotomy x x' with h | rfl | h
  · exact (mul_neg_of_neg_of_pos (sub_neg.mpr h)
      (sub_pos.mpr (lt_y_of_lt_x_of_mul_eq hx hy' h hp))).le
  · simp
  · exact (mul_neg_of_pos_of_neg (sub_pos.mpr h)
      (sub_neg.mpr (lt_y_of_lt_x_of_mul_eq hx' hy h hp.symm))).le

/-- Equal coordinate products and a nonnegative comparison pairing force
two strictly positive complementary pairs to be equal. -/
theorem eq_of_coordProduct_eq_of_nonneg_inner_sub {x x' y y' : V}
    (hp : (x, y) ∈ positivePairs ι) (hp' : (x', y') ∈ positivePairs ι)
    (hprod : coordProduct x y = coordProduct x' y') (hm : 0 ≤ ⟪x - x', y - y'⟫) :
    x = x' ∧ y = y' := by
  have hx := mem_interior_nonnegOrthant_iff.mp hp.1
  have hy := mem_interior_nonnegOrthant_iff.mp hp.2
  have hx' := mem_interior_nonnegOrthant_iff.mp hp'.1
  have hy' := mem_interior_nonnegOrthant_iff.mp hp'.2
  have hrow (i : ι) : x i * y i = x' i * y' i := congrArg (fun q : V => q i) hprod
  let f (i : ι) := (x i - x' i) * (y i - y' i)
  have hf (i : ι) : f i ≤ 0 := mul_sub_nonpos_of_mul_eq (hx i) (hx' i) (hy i) (hy' i) (hrow i)
  have hs : 0 ≤ ∑ i, f i := by
    simpa only [PiLp.inner_apply, Real.inner_apply, PiLp.sub_apply, f] using hm
  have hz : ∑ i, -f i = 0 := by
    rw [Finset.sum_neg_distrib, neg_eq_zero]
    exact le_antisymm (Finset.sum_nonpos fun i _ => hf i) hs
  have hfn : (fun i => -f i) = 0 :=
    (Fintype.sum_eq_zero_iff_of_nonneg (fun i => neg_nonneg.mpr (hf i))).mp hz
  have hzi (i : ι) : f i = 0 := neg_eq_zero.mp (congrFun hfn i)
  have he (i : ι) : x i = x' i := by
    rcases mul_eq_zero.mp (hzi i) with hh | hh
    · exact sub_eq_zero.mp hh
    · have hyi := sub_eq_zero.mp hh
      exact (mul_left_inj' (hy' i).ne').mp (by simpa only [hyi] using hrow i)
  have he' (i : ι) : y i = y' i :=
    (mul_right_inj' (hx' i).ne').mp (by simpa only [he i] using hrow i)
  exact ⟨PiLp.ext he, PiLp.ext he'⟩

/-- Equi-monotonicity and free-block injectivity imply injectivity of the
interior-point map on strictly positive complementary pairs. -/
theorem IsEquiMonotoneOn.injOn_interiorMap [TopologicalSpace Z]
    {H : V × V × Z → W} (h : IsEquiMonotoneOn H (nonnegPairs ι))
    (hz : IsFreeBlockInjectiveOn H (positivePairs ι)) :
    InjOn (interiorMap H) (interior (domain ι Z)) := by
  intro p hp q hq he
  have hp' : (p.1, p.2.1) ∈ positivePairs ι :=
    ⟨mem_interior_nonnegOrthant_iff.mpr (mem_interior_domain_iff.mp hp).1,
      mem_interior_nonnegOrthant_iff.mpr (mem_interior_domain_iff.mp hp).2⟩
  have hq' : (q.1, q.2.1) ∈ positivePairs ι :=
    ⟨mem_interior_nonnegOrthant_iff.mpr (mem_interior_domain_iff.mp hq).1,
      mem_interior_nonnegOrthant_iff.mpr (mem_interior_domain_iff.mp hq).2⟩
  have hHp : H p = H q := congrArg Prod.snd he
  have hm := h (p := p) (q := q)
    ⟨interior_subset hp'.1, interior_subset hp'.2⟩
    ⟨interior_subset hq'.1, interior_subset hq'.2⟩ hHp
  obtain ⟨hx, hy⟩ := eq_of_coordProduct_eq_of_nonneg_inner_sub hp' hq' (congrArg Prod.fst he) hm
  have hh : p.2.2 = q.2.2 := hz (p.1, p.2.1) hp' (by
    change H p = H (p.1, p.2.1, q.2.2)
    rw [hx, hy]
    exact hHp)
  exact Prod.ext hx (Prod.ext hy hh)

end PositiveProduct

end Complementarity.InteriorPoint
