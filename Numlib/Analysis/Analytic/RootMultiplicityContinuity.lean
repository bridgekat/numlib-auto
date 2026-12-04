/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.AnalyticRootGerms
import Numlib.Analysis.Analytic.OrderedRoots

/-!
# Constancy of ordered real root multiplicities
-/

open Filter Set
open scoped BigOperators Topology

namespace Polynomial

/-- At a limit of bounded-degree real polynomials and evaluation points,
multiplicity of the limiting nonzero polynomial bounds the nearby multiplicities. -/
theorem eventually_rootMultiplicity_le_of_tendsto_coeff {A : Type*} {l : Filter A}
    {p : A → ℝ[X]} {p₀ : ℝ[X]} {d : ℕ} (hd : ∀ᶠ t in l, (p t).natDegree ≤ d)
    (hd₀ : p₀.natDegree ≤ d) (hp₀ : p₀ ≠ 0)
    (hc : ∀ j, Tendsto (fun t ↦ (p t).coeff j) l (𝓝 (p₀.coeff j)))
    {r : A → ℝ} {r₀ : ℝ} (hr : Tendsto r l (𝓝 r₀)) :
    ∀ᶠ t in l, (p t).rootMultiplicity (r t) ≤ p₀.rootMultiplicity r₀ := by
  let n := p₀.rootMultiplicity r₀
  have hlimit : Tendsto (fun t ↦ ∑ j ∈ Finset.range (d + 1),
      ((j + n).descFactorial n : ℝ) * (p t).coeff (j + n) * r t ^ j)
      l (𝓝 (∑ j ∈ Finset.range (d + 1),
        ((j + n).descFactorial n : ℝ) * p₀.coeff (j + n) * r₀ ^ j)) :=
    tendsto_finsetSum _ fun j _ ↦ (tendsto_const_nhds.mul (hc (j + n))).mul (hr.pow j)
  rw [← eval_iterate_derivative_eq_sum_of_natDegree_le hd₀] at hlimit
  have hEval : (fun t ↦ ∑ j ∈ Finset.range (d + 1),
      ((j + n).descFactorial n : ℝ) * (p t).coeff (j + n) * r t ^ j) =ᶠ[l]
        fun t ↦ (derivative^[n] (p t)).eval (r t) :=
    hd.mono fun _ ht ↦ (eval_iterate_derivative_eq_sum_of_natDegree_le ht n _).symm
  have hnear := (hlimit.congr' hEval).eventually_ne
    (eval_iterate_derivative_rootMultiplicity_ne_zero hp₀ r₀)
  filter_upwards [hnear] with t ht
  by_contra! h
  exact ht (isRoot_iterate_derivative_of_lt_rootMultiplicity h)

/-- An injective enumeration of the distinct roots counts the full multiset
when each enumerated value is weighted by its multiplicity. -/
theorem sum_rootMultiplicity_eq_card_roots_of_range {ι : Type*} [Fintype ι] {p : ℝ[X]}
    {r : ι → ℝ} (hr : Function.Injective r) (he : range r = (p.roots.toFinset : Set ℝ)) :
    ∑ i, p.rootMultiplicity (r i) = p.roots.card := by
  classical
  have hfin : Finset.univ.image r = p.roots.toFinset := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image, Finset.coe_univ, image_univ] using he
  calc
    _ = ∑ j ∈ Finset.univ.image r, p.rootMultiplicity j :=
      (Finset.sum_image (f := fun j ↦ p.rootMultiplicity j) hr.injOn).symm
    _ = p.roots.card := by
      rw [hfin, ← Multiset.toFinset_sum_count_eq p.roots]
      simp only [count_roots]

/-- If the ordered distinct real root tuples converge and the total real root
multiplicity is constant, every coordinate's multiplicity is eventually constant. -/
theorem eventually_eq_rootMultiplicity_profile_of_tendsto {A : Type*} {l : Filter A}
    (d : ℕ) {a : ℕ → A → ℝ} {a₀ : ℕ → ℝ} (ha : ∀ j < d, Tendsto (a j) l (𝓝 (a₀ j)))
    {k m : ℕ} {b : A → Fin m → ℝ} {b₀ : Fin m → ℝ} (hb : Tendsto b l (𝓝 b₀))
    (hroots : ∀ᶠ t in l, StrictMono (b t) ∧
      range (b t) = ((monicWithLowerCoefficients d (a · t)).roots.toFinset : Set ℝ) ∧
      (monicWithLowerCoefficients d (a · t)).roots.card = k)
    (hroots₀ : StrictMono b₀ ∧
      range b₀ = ((monicWithLowerCoefficients d a₀).roots.toFinset : Set ℝ) ∧
      (monicWithLowerCoefficients d a₀).roots.card = k) :
    ∀ᶠ t in l, ∀ i, (monicWithLowerCoefficients d (a · t)).rootMultiplicity (b t i) =
      (monicWithLowerCoefficients d a₀).rootMultiplicity (b₀ i) := by
  let p (x : A) := monicWithLowerCoefficients d (a · x)
  let p₀ := monicWithLowerCoefficients d a₀
  have hc (j : ℕ) : Tendsto (fun x ↦ (p x).coeff j) l (𝓝 (p₀.coeff j)) := by
    simp only [p, p₀, coeff_monicWithLowerCoefficients]
    by_cases hj : j < d
    · simpa only [ite_eq_left hj] using ha j hj
    · simp only [ite_eq_right hj]
      exact tendsto_const_nhds
  have hle : ∀ᶠ x in l, ∀ i : Fin m, (p x).rootMultiplicity (b x i) ≤
      p₀.rootMultiplicity (b₀ i) := by
    apply eventually_all.mpr
    intro i
    exact eventually_rootMultiplicity_le_of_tendsto_coeff
      (Eventually.of_forall fun _ ↦ (natDegree_monicWithLowerCoefficients d _).le)
      (natDegree_monicWithLowerCoefficients d a₀).le
      (monic_monicWithLowerCoefficients d a₀).ne_zero hc
      ((continuous_apply i).continuousAt.tendsto.comp hb)
  filter_upwards [hle, hroots] with t ht htRoots i
  have hs : ∑ j, (p t).rootMultiplicity (b t j) = ∑ j, p₀.rootMultiplicity (b₀ j) := by
    exact (sum_rootMultiplicity_eq_card_roots_of_range htRoots.1.injective htRoots.2.1).trans
      (htRoots.2.2.trans (hroots₀.2.2.symm.trans
        (sum_rootMultiplicity_eq_card_roots_of_range hroots₀.1.injective hroots₀.2.1).symm))
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ ht j)).mp hs i (Finset.mem_univ i)

/-- On a region with constant distinct and total real root counts, a monic
polynomial family with analytic coefficients has continuous ordered distinct
roots, each admitting an analytic germ at every point of the region. -/
theorem exists_ordered_real_roots_with_analytic_germs {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (d : ℕ) {S : Set E} {a : ℕ → E → ℝ} (ha : ∀ j < d, AnalyticOnNhd ℝ (a j) S)
    {k m : ℕ} (hk : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.card = k)
    (hm : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.toFinset.card = m) :
    ∃ b : E → Fin m → ℝ, ContinuousOn b S ∧ ∀ x ∈ S,
      StrictMono (b x) ∧
      range (b x) = ((monicWithLowerCoefficients d (a · x)).roots.toFinset : Set ℝ) ∧
      ∀ i, ∃ g : E → ℝ, AnalyticAt ℝ g x ∧ g x = b x i ∧
        (fun t ↦ b t i) =ᶠ[𝓝[S] x] g := by
  obtain ⟨b, hb, hroots⟩ := exists_continuousOn_ordered_distinct_real_roots d
    (fun j hj ↦ (ha j hj).continuousOn) hk hm
  refine ⟨b, hb, fun x hx ↦ ⟨(hroots x hx).1, (hroots x hx).2, ?_⟩⟩
  have hnear : ∀ᶠ t in 𝓝[S] x, t ∈ S := self_mem_nhdsWithin
  have hprofile := eventually_eq_rootMultiplicity_profile_of_tendsto d
    (fun j hj ↦ (ha j hj x hx).continuousAt.continuousWithinAt.tendsto)
    (hb x hx).tendsto
    (hnear.mono fun t ht ↦ ⟨(hroots t ht).1, (hroots t ht).2, hk t ht⟩)
    ⟨(hroots x hx).1, (hroots x hx).2, hk x hx⟩
  intro i
  have hmem : b x i ∈ (monicWithLowerCoefficients d (a · x)).roots := by
    rw [← Multiset.mem_toFinset, ← Finset.mem_coe, ← (hroots x hx).2]
    exact mem_range_self i
  have hpos : 0 < (monicWithLowerCoefficients d (a · x)).rootMultiplicity (b x i) := by
    rw [← count_roots]
    exact Multiset.count_pos.mpr hmem
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  exact exists_analytic_monic_root_germ_of_eventually_rootMultiplicity_eq d
    (fun j hj ↦ ha j hj x hx) ((continuous_apply i).comp_continuousOn hb x hx) hn
    (hprofile.mono fun t ht ↦ (ht i).trans hn)

end Polynomial
