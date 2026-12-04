/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.OrderedRoots

/-!
# Continuity of the ordered real parts of complex roots
-/

open Filter Metric Set
open scoped BigOperators Topology

namespace Polynomial

private theorem ofFn_cast_get {K : Type*} {l : List K} {d : ℕ} (h : l.length = d) :
    List.ofFn (fun i : Fin d => l.get (Fin.cast h.symm i)) = l := by
  subst d
  exact List.ofFn_get l

private theorem exists_ordered_root_tuple {p : ℂ[X]} {d : ℕ}
    (hd : p.natDegree = d) :
    ∃ c : Fin d → ℂ, Monotone (fun i => (c i).re) ∧
      (List.ofFn c : Multiset ℂ) = p.roots := by
  let r (z w : ℂ) : Prop := z.re ≤ w.re
  let : DecidableRel r := fun z w => inferInstanceAs (Decidable (z.re ≤ w.re))
  let : IsTrans ℂ r := ⟨fun _ _ _ => le_trans⟩
  let : Std.Total r := ⟨fun z w => le_total z.re w.re⟩
  let : Std.Refl r := ⟨fun _ => le_rfl⟩
  let L := List.mergeSort p.roots.toList (r · ·)
  have hL : (L : Multiset ℂ) = p.roots :=
    (Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)).trans p.roots.coe_toList
  have hlen : L.length = d := by
    simpa only [Multiset.coe_card] using
      (congrArg Multiset.card hL).trans (IsAlgClosed.card_roots_eq_natDegree.trans hd)
  let c (i : Fin d) := L.get (Fin.cast hlen.symm i)
  refine ⟨c, ?_, ?_⟩
  · intro i j hij
    exact (List.pairwise_mergeSort' r p.roots.toList).rel_get_of_le hij
  · rw [show List.ofFn c = L from ofFn_cast_get hlen, hL]

private theorem product_factors_of_tuple {d : ℕ} (c : Fin d → ℂ) :
    (∏ i, (X - C (c i))) =
      ((List.ofFn c : Multiset ℂ).map fun z => X - C z).prod := by
  rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  rfl

private theorem real_parts_of_tuple {d : ℕ} (c : Fin d → ℂ) :
    (List.ofFn (fun i => (c i).re) : Multiset ℝ) = (List.ofFn c : Multiset ℂ).map Complex.re := by
  rw [Multiset.map_coe, List.map_ofFn]
  rfl

private theorem eq_of_ordered_tuple_multiset_eq {d : ℕ} {r s : Fin d → ℝ}
    (hr : Monotone r) (hs : Monotone s)
    (he : (List.ofFn r : Multiset ℝ) = List.ofFn s) : r = s :=
  List.ofFn_injective ((Multiset.coe_eq_coe.mp he).eq_of_sortedLE
    hr.sortedLE_ofFn hs.sortedLE_ofFn)

/-- As the coefficients of a monic complex polynomial converge, the ordered
real parts of all its roots converge. Roots are counted with multiplicity. -/
theorem tendsto_of_ordered_real_parts_roots {A : Type*} {l : Filter A} (d : ℕ)
    {a : ℕ → A → ℂ} {a₀ : ℕ → ℂ} (ha : ∀ j < d, Tendsto (a j) l (𝓝 (a₀ j)))
    {r : A → Fin d → ℝ} {r₀ : Fin d → ℝ}
    (hr : ∀ᶠ x in l, Monotone (r x) ∧ (List.ofFn (r x) : Multiset ℝ) =
      (monicWithLowerCoefficients d (a · x)).roots.map Complex.re)
    (hr₀ : Monotone r₀ ∧ (List.ofFn r₀ : Multiset ℝ) =
      (monicWithLowerCoefficients d a₀).roots.map Complex.re) :
    Tendsto r l (𝓝 r₀) := by
  classical
  let p (x : A) := monicWithLowerCoefficients d (a · x)
  let p₀ := monicWithLowerCoefficients d a₀
  have hc₀ (x : A) : ∃ c : Fin d → ℂ, Monotone (fun i => (c i).re) ∧
      (List.ofFn c : Multiset ℂ) = (p x).roots :=
    exists_ordered_root_tuple (natDegree_monicWithLowerCoefficients _ _)
  choose c hc using hc₀
  have hfactor (x : A) : (∏ i, (X - C (c x i))) = p x := by
    rw [product_factors_of_tuple, (hc x).2]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      (monic_monicWithLowerCoefficients _ _) IsAlgClosed.card_roots_eq_natDegree
  have hs : ∀ᶠ x in l, (fun i => (c x i).re) = r x := hr.mono fun x hx =>
    eq_of_ordered_tuple_multiset_eq (hc x).1 hx.1 (by
      rw [real_parts_of_tuple, (hc x).2, hx.2])
  obtain ⟨R, _, hbound⟩ := eventually_norm_le_of_isRoot_monicWithLowerCoefficients d ha
  let B : Set (Fin d → ℂ) := univ.pi fun _ => closedBall 0 R
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hcB : ∀ᶠ x in l, c x ∈ B := by
    filter_upwards [hbound] with x hx
    intro i _
    apply mem_closedBall_zero_iff.mpr
    apply hx
    apply (mem_roots (monic_monicWithLowerCoefficients d _).ne_zero).mp
    rw [← (hc x).2, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨i, rfl⟩
  let q (w : Fin d → ℂ) (i : Fin d) := (w i).re
  have hq : Continuous q := continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)
  have hlim : Tendsto c l (𝓝ˢ {w | q w = r₀}) := by
    apply hB.tendsto_nhdsSet_of_mapClusterPt hcB
    intro w _ hw
    obtain ⟨U, hUl, hU⟩ := mapClusterPt_iff_ultrafilter.mp hw
    have hwr : Tendsto (fun x => q (c x)) (↑U : Filter A) (𝓝 (q w)) :=
      hq.continuousAt.tendsto.comp hU
    have hmono : Monotone (q w) := by
      intro i j hij
      exact le_of_tendsto_of_tendsto
        ((continuous_apply i).continuousAt.tendsto.comp hwr)
        ((continuous_apply j).continuousAt.tendsto.comp hwr)
        (Eventually.of_forall fun x => (hc x).1 hij)
    have hproduct : (∏ i, (X - C (w i))) = p₀ := by
      apply Polynomial.funext
      intro z
      have heval : Tendsto (fun x => (p x).eval z) l (𝓝 (p₀.eval z)) := by
        simp only [p, p₀, eval_monicWithLowerCoefficients]
        exact tendsto_const_nhds.add (tendsto_finsetSum _ fun j hj =>
          (ha j (Finset.mem_range.mp hj)).mul tendsto_const_nhds)
      have hf : Continuous (fun v : Fin d → ℂ => ∏ i, (z - v i)) :=
        continuous_finsetProd _ fun i _ => continuous_const.sub (continuous_apply i)
      have he (x : A) : (∏ i, (z - c x i)) = (p x).eval z := by
        rw [← hfactor]
        simp only [eval_prod, eval_sub, eval_X, eval_C]
      have ht := (hf.continuousAt.tendsto.comp hU).congr' (Eventually.of_forall he)
      simpa only [eval_prod, eval_sub, eval_X, eval_C] using
        tendsto_nhds_unique ht (heval.mono_left hUl)
    have hroots : (List.ofFn w : Multiset ℂ) = p₀.roots := by
      rw [← hproduct, product_factors_of_tuple, roots_multiset_prod_X_sub_C]
    change q w = r₀
    exact eq_of_ordered_tuple_multiset_eq hmono hr₀.1 (by
      change (List.ofFn (fun i => (w i).re) : Multiset ℝ) = List.ofFn r₀
      rw [real_parts_of_tuple, hroots, hr₀.2])
  exact ((hq.tendsto_nhdsSet_nhds (fun _ hw => hw)).comp hlim).congr' hs

/-- On a topological region where the lower coefficients are continuous,
the ordered real parts of all complex roots form a continuous tuple. -/
theorem exists_continuousOn_ordered_real_parts_roots {A : Type*} [TopologicalSpace A]
    (d : ℕ) {S : Set A} {a : ℕ → A → ℂ} (ha : ∀ j < d, ContinuousOn (a j) S) :
    ∃ r : A → Fin d → ℝ, ContinuousOn r S ∧ ∀ x ∈ S, Monotone (r x) ∧
      (List.ofFn (r x) : Multiset ℝ) =
        (monicWithLowerCoefficients d (a · x)).roots.map Complex.re := by
  classical
  have hc₀ (x : A) : ∃ c : Fin d → ℂ, Monotone (fun i => (c i).re) ∧
      (List.ofFn c : Multiset ℂ) = (monicWithLowerCoefficients d (a · x)).roots :=
    exists_ordered_root_tuple (natDegree_monicWithLowerCoefficients _ _)
  choose c hc using hc₀
  let r (x : A) (i : Fin d) := (c x i).re
  have hr (x : A) : Monotone (r x) ∧ (List.ofFn (r x) : Multiset ℝ) =
      (monicWithLowerCoefficients d (a · x)).roots.map Complex.re :=
    ⟨(hc x).1, (real_parts_of_tuple (c x)).trans (congrArg (Multiset.map Complex.re) (hc x).2)⟩
  refine ⟨r, fun x hx => ?_, fun x _ => hr x⟩
  exact tendsto_of_ordered_real_parts_roots d (fun j hj => ha j hj x hx)
    (Eventually.of_forall hr) (hr x)

/-- A monic family with continuous real lower coefficients admits a continuous
enumeration of the real parts of its complex roots in nondecreasing order.
The enumeration includes every root with its complex multiplicity. -/
theorem exists_continuousOn_ordered_real_parts_complex_roots {A : Type*} [TopologicalSpace A]
    (d : ℕ) {S : Set A} {a : ℕ → A → ℝ} (ha : ∀ j < d, ContinuousOn (a j) S) :
    ∃ r : A → Fin d → ℝ, ContinuousOn r S ∧ ∀ x ∈ S, Monotone (r x) ∧
      (List.ofFn (r x) : Multiset ℝ) =
        ((monicWithLowerCoefficients d (a · x)).map Complex.ofRealHom).roots.map Complex.re := by
  have hmap (x : A) : (monicWithLowerCoefficients d (a · x)).map Complex.ofRealHom =
      monicWithLowerCoefficients d (fun j => (a j x : ℂ)) := by
    simp only [monicWithLowerCoefficients, Polynomial.map_add, Polynomial.map_pow, map_X,
      Polynomial.map_sum, map_monomial]
    rfl
  simp only [hmap]
  exact exists_continuousOn_ordered_real_parts_roots d
    (fun j hj => Complex.continuous_ofReal.comp_continuousOn (ha j hj))

end Polynomial
