/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Data.Multiset.Sort
import Numlib.Analysis.Analytic.CenteredPolynomials

/-!
# Continuity of ordered roots of monic real polynomials
-/

open Filter Metric Set
open scoped BigOperators NNReal Topology

namespace Polynomial

/-- Lower coefficient convergence gives a common bound on all roots of the monic
polynomials near the limiting coefficients. -/
theorem eventually_norm_le_of_isRoot_monicWithLowerCoefficients {K A : Type*} [NormedField K]
    {l : Filter A} (d : ℕ) {a : ℕ → A → K} {a₀ : ℕ → K}
    (ha : ∀ j < d, Tendsto (a j) l (𝓝 (a₀ j))) :
    ∃ R > (0 : ℝ), ∀ᶠ x in l, ∀ z : K,
      (monicWithLowerCoefficients d (a · x)).IsRoot z → ‖z‖ ≤ R := by
  let B : ℝ≥0 := (Finset.range d).sup (fun j ↦ ‖a₀ j‖₊) + 1
  have he : ∀ᶠ x in l, ∀ j ∈ Finset.range d, ‖a j x‖₊ ≤ B := by
    apply (eventually_all_finset (Finset.range d)).mpr
    intro j hj
    have hB : ‖a₀ j‖ < (B : ℝ) := by
      exact_mod_cast (Finset.le_sup (f := fun j ↦ ‖a₀ j‖₊) hj).trans_lt
        (lt_add_of_pos_right _ (by norm_num : (0 : ℝ≥0) < 1))
    exact ((ha j (Finset.mem_range.mp hj)).norm.eventually (Iio_mem_nhds hB)).mono
      fun x hx ↦ by exact_mod_cast hx.le
  refine ⟨(B : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [he] with x hx z hz
  let p := monicWithLowerCoefficients d (a · x)
  have hp : p.Monic := monic_monicWithLowerCoefficients _ _
  have hpc : p.cauchyBound ≤ B + 1 := by
    rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one,
      natDegree_monicWithLowerCoefficients]
    apply add_le_add_left
    apply Finset.sup_le
    intro j hj
    rw [coeff_monicWithLowerCoefficients, ite_eq_left (Finset.mem_range.mp hj)]
    exact hx j hj
  exact_mod_cast (hz.norm_lt_cauchyBound hp.ne_zero).le.trans hpc

private theorem prod_X_sub_C_tuple {K : Type*} [CommRing K] {n : ℕ} (r : Fin n → K) :
    (∏ i, (X - C (r i))) = ((List.ofFn r : Multiset K).map fun z ↦ X - C z).prod := by
  rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  rfl

private theorem ofFn_cast_get {K : Type*} {l : List K} {n : ℕ} (h : l.length = n) :
    List.ofFn (fun i : Fin n ↦ l.get (Fin.cast h.symm i)) = l := by
  subst n
  exact List.ofFn_get l

private theorem exists_tuple_of_multiset {K : Type*} {s : Multiset K} {n : ℕ} (h : s.card = n) :
    ∃ r : Fin n → K, (List.ofFn r : Multiset K) = s := by
  let h' : s.toList.length = n := (Multiset.length_toList s).trans h
  refine ⟨fun i ↦ s.toList.get (Fin.cast h'.symm i), ?_⟩
  rw [ofFn_cast_get h', Multiset.coe_toList]

private theorem eq_of_monotone_ofFn {k : ℕ} {u v : Fin k → ℝ}
    (hu : Monotone u) (hv : Monotone v) (he : (List.ofFn u : Multiset ℝ) = List.ofFn v) :
    u = v :=
  List.ofFn_injective (List.Perm.eq_of_sortedLE hu.sortedLE_ofFn hv.sortedLE_ofFn
    (Multiset.coe_eq_coe.mp he))

private theorem map_monicWithLowerCoefficients (d : ℕ) (a : ℕ → ℝ) :
    (monicWithLowerCoefficients d a).map Complex.ofRealHom =
      monicWithLowerCoefficients d (fun j ↦ (a j : ℂ)) := by
  ext j
  rw [coeff_map, coeff_monicWithLowerCoefficients, coeff_monicWithLowerCoefficients]
  split_ifs <;> simp

private theorem map_prod_X_sub_C_tuple {k : ℕ} (r : Fin k → ℝ) :
    (∏ i, (X - C (r i)) : ℝ[X]).map Complex.ofRealHom = ∏ i, (X - C (r i : ℂ)) := by
  simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  rfl

private theorem exists_complex_factors_of_roots_tuple {p : ℝ[X]} (hp : p.Monic)
    {d k : ℕ} (hd : p.natDegree = d) {r : Fin k → ℝ}
    (hr : (List.ofFn r : Multiset ℝ) = p.roots) :
    ∃ c : Fin (d - k) → ℂ, (∏ i, (X - C (r i : ℂ))) * (∏ j, (X - C (c j))) =
      p.map Complex.ofRealHom := by
  obtain ⟨q, he, hdeg, _⟩ := p.exists_prod_multiset_X_sub_C_mul
  have hq : q.Monic := by
    have hcoeff := congrArg leadingCoeff he
    rw [leadingCoeff_mul, (monic_multisetProd_X_sub_C p.roots).leadingCoeff,
      hp.leadingCoeff, one_mul] at hcoeff
    exact hcoeff
  have hdq : q.natDegree = d - k := by
    have hk := congrArg Multiset.card hr
    simp only [Multiset.coe_card, List.length_ofFn] at hk
    omega
  let Q := q.map Complex.ofRealHom
  have hQ : Q.Monic := hq.map _
  have hQdeg : Q.natDegree = d - k := (hq.natDegree_map Complex.ofRealHom).trans hdq
  have hcard : Q.roots.card = d - k := IsAlgClosed.card_roots_eq_natDegree.trans hQdeg
  obtain ⟨c, hc⟩ := exists_tuple_of_multiset hcard
  have hcprod : (∏ j, (X - C (c j))) = Q := by
    rw [prod_X_sub_C_tuple, hc, prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQ
      IsAlgClosed.card_roots_eq_natDegree]
  have hreal : (∏ i, (X - C (r i))) * q = p := by rwa [prod_X_sub_C_tuple, hr]
  refine ⟨c, ?_⟩
  rw [hcprod, ← map_prod_X_sub_C_tuple r, ← Polynomial.map_mul, hreal]

private theorem norm_tuple_le_of_factorization {d k : ℕ} {r : Fin k → ℝ}
    {c : Fin (d - k) → ℂ} {p : ℂ[X]}
    (he : (∏ i, (X - C (r i : ℂ))) * (∏ j, (X - C (c j))) = p)
    {R : ℝ} (hbound : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ R) :
    (∀ i, ‖r i‖ ≤ R) ∧ ∀ j, ‖c j‖ ≤ R := by
  constructor
  · intro i
    rw [← Complex.norm_real]
    apply hbound
    change p.eval (r i : ℂ) = 0
    rw [← he, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
    simp
  · intro j
    apply hbound
    change p.eval (c j) = 0
    rw [← he, eval_mul, eval_prod, eval_prod, Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    simp

private theorem continuous_eval_factorTuples {k m : ℕ} (z : ℂ) :
    Continuous (fun v : (Fin k → ℝ) × (Fin m → ℂ) ↦
      (∏ i, (z - (v.1 i : ℂ))) * ∏ j, (z - v.2 j)) := by
  exact (continuous_finsetProd _ fun i _ ↦ continuous_const.sub
    (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst))).mul
    (continuous_finsetProd _ fun j _ ↦ continuous_const.sub
      ((continuous_apply j).comp continuous_snd))

/-- The nondecreasing tuple of real roots, counted with multiplicity, converges when
the lower coefficients converge and the real root count stays fixed. The family
and the limiting polynomial are monic of the same degree. -/
theorem tendsto_of_ordered_real_roots {A : Type*} {l : Filter A} (d : ℕ)
    {a : ℕ → A → ℝ} {a₀ : ℕ → ℝ} (ha : ∀ j < d, Tendsto (a j) l (𝓝 (a₀ j)))
    {k : ℕ} {r : A → Fin k → ℝ} {r₀ : Fin k → ℝ}
    (hr : ∀ᶠ x in l, Monotone (r x) ∧
      (List.ofFn (r x) : Multiset ℝ) = (monicWithLowerCoefficients d (a · x)).roots)
    (hr₀ : Monotone r₀ ∧
      (List.ofFn r₀ : Multiset ℝ) = (monicWithLowerCoefficients d a₀).roots) :
    Tendsto r l (𝓝 r₀) := by
  classical
  let p (x : A) := monicWithLowerCoefficients d (a · x)
  let p₀ := monicWithLowerCoefficients d a₀
  let P (x : A) := (p x).map Complex.ofRealHom
  let P₀ := p₀.map Complex.ofRealHom
  have he (x : A) : ∃ c : Fin (d - k) → ℂ,
      (List.ofFn (r x) : Multiset ℝ) = (p x).roots →
        (∏ i, (X - C (r x i : ℂ))) * (∏ j, (X - C (c j))) = P x := by
    by_cases hx : (List.ofFn (r x) : Multiset ℝ) = (p x).roots
    · obtain ⟨c, hC⟩ := exists_complex_factors_of_roots_tuple
        (monic_monicWithLowerCoefficients d _) (natDegree_monicWithLowerCoefficients d _) hx
      exact ⟨c, fun _ ↦ hC⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ (hx h).elim⟩
  choose c hc using he
  have hfactor : ∀ᶠ x in l, (∏ i, (X - C (r x i : ℂ))) * (∏ j, (X - C (c x j))) = P x :=
    hr.mono fun x hx ↦ hc x hx.2
  have haC (j : ℕ) (hj : j < d) : Tendsto (fun x ↦ (a j x : ℂ)) l (𝓝 (a₀ j : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (ha j hj)
  obtain ⟨R, hR, hbound⟩ := eventually_norm_le_of_isRoot_monicWithLowerCoefficients d haC
  have hboundP : ∀ᶠ x in l, ∀ z : ℂ, (P x).IsRoot z → ‖z‖ ≤ R := by
    simpa only [P, p, map_monicWithLowerCoefficients] using hbound
  let B : Set ((Fin k → ℝ) × (Fin (d - k) → ℂ)) :=
    (univ.pi fun _ ↦ closedBall 0 R) ×ˢ (univ.pi fun _ ↦ closedBall 0 R)
  have hB : IsCompact B := (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).prod
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)
  let v (x : A) := (r x, c x)
  have hv : ∀ᶠ x in l, v x ∈ B := by
    filter_upwards [hfactor, hboundP] with x hx hx'
    have hb := norm_tuple_le_of_factorization hx hx'
    exact ⟨fun i _ ↦ mem_closedBall_zero_iff.mpr (hb.1 i),
      fun j _ ↦ mem_closedBall_zero_iff.mpr (hb.2 j)⟩
  have hlim : Tendsto v l (𝓝ˢ {w | w.1 = r₀}) := by
    apply hB.tendsto_nhdsSet_of_mapClusterPt hv
    intro w _ hw
    obtain ⟨U, hUl, hU⟩ := mapClusterPt_iff_ultrafilter.mp hw
    have hwr : Tendsto r (↑U : Filter A) (𝓝 w.1) := continuous_fst.continuousAt.tendsto.comp hU
    have hmono : Monotone w.1 := by
      intro i j hij
      exact le_of_tendsto_of_tendsto
        ((continuous_apply i).continuousAt.tendsto.comp hwr)
        ((continuous_apply j).continuousAt.tendsto.comp hwr)
        ((hr.filter_mono hUl).mono fun x hx ↦ hx.1 hij)
    have hlimitFactor : (∏ i, (X - C (w.1 i : ℂ))) * (∏ j, (X - C (w.2 j))) = P₀ := by
      apply Polynomial.funext
      intro z
      have heval : Tendsto (fun x ↦ (P x).eval z) l (𝓝 (P₀.eval z)) := by
        simp only [P, P₀, p, p₀, map_monicWithLowerCoefficients, eval_monicWithLowerCoefficients]
        exact tendsto_const_nhds.add (tendsto_finsetSum _ fun j hj ↦
          (haC j (Finset.mem_range.mp hj)).mul tendsto_const_nhds)
      have ht := (continuous_eval_factorTuples (k := k) (m := d - k) z).continuousAt.tendsto.comp hU
      have hEq : (fun x ↦ (∏ i, (z - (r x i : ℂ))) * ∏ j, (z - c x j)) =ᶠ[↑U]
          fun x ↦ (P x).eval z := (hfactor.filter_mono hUl).mono fun x hx ↦ by
            change (∏ i, (z - (r x i : ℂ))) * ∏ j, (z - c x j) = (P x).eval z
            rw [← hx]
            simp only [eval_mul, eval_prod, eval_sub, eval_X, eval_C]
      simpa only [eval_mul, eval_prod, eval_sub, eval_X, eval_C] using
        tendsto_nhds_unique (ht.congr' hEq) (heval.mono_left hUl)
    have hdivC : (∏ i, (X - C (w.1 i : ℂ))) ∣ P₀ :=
      ⟨_, hlimitFactor.symm⟩
    have hdiv : (∏ i, (X - C (w.1 i))) ∣ p₀ := by
      apply (Polynomial.map_dvd_map Complex.ofRealHom Complex.ofReal_injective
        (monic_prod_X_sub_C w.1 Finset.univ)).mp
      rw [map_prod_X_sub_C_tuple]
      exact hdivC
    have hle : (List.ofFn w.1 : Multiset ℝ) ≤ p₀.roots := by
      apply (Multiset.prod_X_sub_C_dvd_iff_le_roots
        (monic_monicWithLowerCoefficients d a₀).ne_zero _).mp
      rwa [← prod_X_sub_C_tuple]
    have heq := Multiset.eq_of_le_of_card_le hle (by rw [← hr₀.2]; simp)
    exact eq_of_monotone_ofFn hmono hr₀.1 (heq.trans hr₀.2.symm)
  exact (continuous_fst.tendsto_nhdsSet_nhds (fun _ hw ↦ hw)).comp hlim

private theorem range_subset_of_tendsto_of_eventually_range_subset
    {A Y I J : Type*} [TopologicalSpace Y] [T2Space Y] [Finite J] {U : Ultrafilter A}
    {f : A → I → Y} {g : A → J → Y} {f₀ : I → Y} {g₀ : J → Y}
    (hf : Tendsto f (↑U : Filter A) (𝓝 f₀)) (hg : Tendsto g (↑U : Filter A) (𝓝 g₀))
    (h : ∀ᶠ x in (↑U : Filter A), range (f x) ⊆ range (g x)) :
    range f₀ ⊆ range g₀ := by
  rintro _ ⟨i, rfl⟩
  have hre : ∀ᶠ x in (↑U : Filter A), ∃ j, g x j = f x i := h.mono fun x hx ↦
    hx (mem_range_self i)
  have hchoose : ∃ j, ∀ᶠ x in (↑U : Filter A), g x j = f x i := by
    by_contra hn
    push Not at hn
    have hn' : ∀ᶠ x in (↑U : Filter A), ∀ j, g x j ≠ f x i :=
      eventually_all.mpr hn
    obtain ⟨x, ⟨j, hj⟩, hx⟩ := (hre.and hn').exists
    exact hx j hj
  obtain ⟨j, hj⟩ := hchoose
  refine ⟨j, tendsto_nhds_unique ?_ ((continuous_apply i).continuousAt.tendsto.comp hf)⟩
  exact ((continuous_apply j).continuousAt.tendsto.comp hg).congr' hj

/-- The strictly increasing tuple of distinct real roots converges if the monic
degree, the distinct real root count and the real root count with multiplicity
stay fixed while the coefficients converge. -/
theorem tendsto_of_ordered_distinct_real_roots {A : Type*} {l : Filter A} (d : ℕ)
    {a : ℕ → A → ℝ} {a₀ : ℕ → ℝ} (ha : ∀ j < d, Tendsto (a j) l (𝓝 (a₀ j)))
    {k m : ℕ} {r : A → Fin k → ℝ} {r₀ : Fin k → ℝ}
    (hr : ∀ᶠ x in l, Monotone (r x) ∧
      (List.ofFn (r x) : Multiset ℝ) = (monicWithLowerCoefficients d (a · x)).roots)
    (hr₀ : Monotone r₀ ∧
      (List.ofFn r₀ : Multiset ℝ) = (monicWithLowerCoefficients d a₀).roots)
    {b : A → Fin m → ℝ} {b₀ : Fin m → ℝ}
    (hb : ∀ᶠ x in l, StrictMono (b x) ∧ range (b x) = range (r x))
    (hb₀ : StrictMono b₀ ∧ range b₀ = range r₀) :
    Tendsto b l (𝓝 b₀) := by
  classical
  have hTr := tendsto_of_ordered_real_roots d ha hr hr₀
  obtain ⟨R, _, hR⟩ := eventually_norm_le_of_isRoot_monicWithLowerCoefficients d ha
  let B : Set (Fin m → ℝ) := univ.pi fun _ ↦ closedBall 0 R
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  have hbB : ∀ᶠ x in l, b x ∈ B := by
    filter_upwards [hR, hr, hb] with x hbound hx hxB
    intro i _
    obtain ⟨j, hj⟩ := (show b x i ∈ range (r x) from hxB.2 ▸ mem_range_self i)
    rw [← hj, mem_closedBall_zero_iff]
    apply hbound
    apply (mem_roots (monic_monicWithLowerCoefficients d _).ne_zero).mp
    rw [← hx.2, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨j, rfl⟩
  apply hB.tendsto_nhds_of_unique_mapClusterPt hbB
  intro w _ hw
  obtain ⟨U, hUl, hU⟩ := mapClusterPt_iff_ultrafilter.mp hw
  have hmono : Monotone w := by
    intro i j hij
    exact le_of_tendsto_of_tendsto
      ((continuous_apply i).continuousAt.tendsto.comp hU)
      ((continuous_apply j).continuousAt.tendsto.comp hU)
      ((hb.filter_mono hUl).mono fun x hx ↦ hx.1.monotone hij)
  have hsame : range w = range r₀ := Subset.antisymm
    (range_subset_of_tendsto_of_eventually_range_subset hU (hTr.mono_left hUl)
      ((hb.filter_mono hUl).mono fun x hx ↦ hx.2.subset))
    (range_subset_of_tendsto_of_eventually_range_subset (hTr.mono_left hUl) hU
      ((hb.filter_mono hUl).mono fun x hx ↦ hx.2.symm.subset))
  have hsame' : range w = range b₀ := hsame.trans hb₀.2.symm
  have hFin : Finset.univ.image w = Finset.univ.image b₀ := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image, Finset.coe_univ, image_univ] using hsame'
  have hInj : InjOn w (↑(Finset.univ : Finset (Fin m))) :=
    Finset.card_image_iff.mp (by rw [hFin, Finset.card_image_of_injective _ hb₀.1.injective])
  exact (hmono.strictMono_of_injective (by simpa using hInj)).eq_of_range_eq hb₀.1 hsame'

private theorem exists_ordered_real_roots {p : ℝ[X]} {k : ℕ} (hk : p.roots.card = k) :
    ∃ r : Fin k → ℝ, Monotone r ∧ (List.ofFn r : Multiset ℝ) = p.roots := by
  let L := p.roots.sort (· ≤ ·)
  let hL : L.length = k := by simpa [L] using hk
  let r : Fin k → ℝ := fun i ↦ L.get (Fin.cast hL.symm i)
  have hr : List.ofFn r = L := ofFn_cast_get hL
  refine ⟨r, ?_, ?_⟩
  · apply List.sortedLE_ofFn_iff.mp
    rw [hr]
    exact (Multiset.pairwise_sort _ _).sortedLE
  · rw [hr, Multiset.sort_eq]

private theorem range_eq_ofFn_toFinset {k : ℕ} (r : Fin k → ℝ) :
    range r = (Multiset.toFinset (List.ofFn r : Multiset ℝ) : Set ℝ) := by
  ext x
  simp only [mem_range, Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_coe, List.mem_ofFn]

/-- On any region where a continuously parametrized monic polynomial has constant
real root counts with and without multiplicity, there is a continuous strictly
increasing enumeration of the distinct real roots. -/
theorem exists_continuousOn_ordered_distinct_real_roots {A : Type*} [TopologicalSpace A]
    (d : ℕ) {S : Set A} {a : ℕ → A → ℝ} (ha : ∀ j < d, ContinuousOn (a j) S)
    {k m : ℕ} (hk : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.card = k)
    (hm : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.toFinset.card = m) :
    ∃ b : A → Fin m → ℝ, ContinuousOn b S ∧ ∀ x ∈ S, StrictMono (b x) ∧
      range (b x) = ((monicWithLowerCoefficients d (a · x)).roots.toFinset : Set ℝ) := by
  classical
  let p (x : A) := monicWithLowerCoefficients d (a · x)
  have hrex (x : A) : ∃ r : Fin k → ℝ, x ∈ S → Monotone r ∧
      (List.ofFn r : Multiset ℝ) = (p x).roots := by
    by_cases hx : x ∈ S
    · obtain ⟨r, hr⟩ := exists_ordered_real_roots (hk x hx)
      exact ⟨r, fun _ ↦ hr⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ (hx h).elim⟩
  choose r hr using hrex
  let b (x : A) : Fin m → ℝ := if hx : x ∈ S then
    (p x).roots.toFinset.orderEmbOfFin (hm x hx) else fun _ ↦ 0
  have hb (x : A) (hx : x ∈ S) : StrictMono (b x) ∧
      range (b x) = ((p x).roots.toFinset : Set ℝ) := by
    simp only [b, dite_eq_left hx]
    exact ⟨(Finset.orderEmbOfFin _ _).strictMono, Finset.range_orderEmbOfFin _ _⟩
  have hEq (x : A) (hx : x ∈ S) : range (b x) = range (r x) := by
    rw [(hb x hx).2, range_eq_ofFn_toFinset, (hr x hx).2]
  refine ⟨b, fun x hx ↦ ?_, hb⟩
  have hnear : ∀ᶠ y in 𝓝[S] x, y ∈ S := self_mem_nhdsWithin
  exact tendsto_of_ordered_distinct_real_roots d
    (fun j hj ↦ ha j hj x hx)
    (hnear.mono fun y hy ↦ hr y hy)
    (hr x hx)
    (hnear.mono fun y hy ↦ ⟨(hb y hy).1, hEq y hy⟩)
    ⟨(hb x hx).1, hEq x hx⟩

end Polynomial
