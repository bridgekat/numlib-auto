/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.LocalSemianalyticGraphs
import Numlib.Analysis.Analytic.PolynomialRootCounts

/-!
# Simultaneous semianalytic root-count strata
-/

open Polynomial Set
open scoped BigOperators Polynomial

namespace RealAnalyticGeometry

/-- Mapping the coefficient ring maps each prescribed lower coefficient. -/
theorem _root_.Polynomial.map_monicWithLowerCoefficients {R S : Type*}
    [CommSemiring R] [CommSemiring S] (f : R →+* S) (d : ℕ) (a : ℕ → R) :
    (monicWithLowerCoefficients d a).map f = monicWithLowerCoefficients d (f ∘ a) := by
  simp only [monicWithLowerCoefficients, Polynomial.map_add, Polynomial.map_pow, map_X,
    Polynomial.map_sum, map_monomial, Function.comp_apply]

/-- A monic polynomial is determined by its degree and its lower coefficients. -/
theorem _root_.Polynomial.monicWithLowerCoefficients_natDegree_coeff {R : Type*}
    [CommSemiring R] [Nontrivial R] {p : R[X]} (hp : p.Monic) :
    monicWithLowerCoefficients p.natDegree p.coeff = p := by
  ext j
  rcases lt_trichotomy j p.natDegree with hl | he | hg
  · simp only [coeff_monicWithLowerCoefficients, ite_eq_left hl]
  · subst j
    rw [coeff_monicWithLowerCoefficients, ite_eq_right (lt_irrefl _), ite_eq_left rfl,
      coeff_natDegree, hp.leadingCoeff]
  · rw [coeff_monicWithLowerCoefficients, ite_eq_right hg.not_gt, ite_eq_right hg.ne',
      coeff_eq_zero_of_natDegree_lt hg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite product of monic polynomial families with analytic coefficients
is a monic family of the sum of their degrees. -/
theorem exists_monic_analytic_polynomial_product {T : Set E} {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (a : ι → ℕ → analyticOnNhdSubring T) :
    ∃ b : ℕ → analyticOnNhdSubring T, ∀ x : E,
      monicWithLowerCoefficients (∑ i, d i) (fun j => (b j).val x) =
        ∏ i, monicWithLowerCoefficients (d i) (fun j => (a i j).val x) := by
  let q : Polynomial (analyticOnNhdSubring T) := ∏ i, monicWithLowerCoefficients (d i) (a i)
  have hq : q.Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_monicWithLowerCoefficients (d i) (a i)
  have hd : q.natDegree = ∑ i, d i := by
    rw [show q = ∏ i, monicWithLowerCoefficients (d i) (a i) from rfl,
      natDegree_prod_of_monic _ _ (fun i _ => monic_monicWithLowerCoefficients (d i) (a i))]
    simp only [natDegree_monicWithLowerCoefficients]
  refine ⟨q.coeff, fun x => ?_⟩
  have he := congrArg (Polynomial.map (evalAnalyticOnNhdSubring T x))
    (monicWithLowerCoefficients_natDegree_coeff hq)
  rw [hd, map_monicWithLowerCoefficients] at he
  simp only [q, Polynomial.map_prod, map_monicWithLowerCoefficients] at he
  exact he

/-- A finite monic family admits finitely many semianalytic strata on which
both its distinct real root counts and its total real root multiplicities
are constant. These strata cover the closed semianalytic base. -/
theorem exists_finite_semianalytic_root_strata {T : Set E} {ι : Type*} [Finite ι]
    (hT : IsClosed T) (hTs : IsSemianalytic T)
    (d : ι → ℕ) (a : ι → ℕ → analyticOnNhdSubring T) :
    ∃ C : Finset (Set E), (∀ V ∈ C, IsSemianalytic V) ∧ T = ⋃ V ∈ C, V ∧
      ∀ V ∈ C, ∀ i, ∃ n k : ℕ, ∀ x ∈ V,
        let p := monicWithLowerCoefficients (d i) (fun j => (a i j).val x)
        p.roots.toFinset.card = n ∧ p.roots.card = k := by
  classical
  let _ := Fintype.ofFinite ι
  let K := ∀ i : ι, Fin (d i + 1) × Fin (d i + 1)
  let p (i : ι) (x : E) := monicWithLowerCoefficients (d i) (fun j => (a i j).val x)
  let V (k : K) := T ∩ {x | ∀ i, (p i x).roots.toFinset.card = (k i).1 ∧
    (p i x).roots.card = (k i).2}
  let C := Finset.univ.image V
  have hV (k : K) : IsSemianalytic (V k) := by
    let M (i : ι) := (T ∩ {x | (p i x).roots.toFinset.card = (k i).1}) ∩
      (T ∩ {x | (p i x).roots.card = (k i).2})
    have hM (i : ι) : IsSemianalytic (M i) :=
      (isSemianalytic_eq_distinct_real_root_count hT hTs (d i) (k i).1 (a i)).inter
      (isSemianalytic_eq_real_root_multiplicity hT hTs (d i) (k i).2 (a i))
    have he : V k = T ∩ ⋂ i, M i := by
      ext x
      simp only [V, M, mem_inter_iff, mem_ofPred_eq, mem_iInter]
      exact and_congr_right fun hx => forall_congr' fun i =>
        ⟨fun h => ⟨⟨hx, h.1⟩, hx, h.2⟩, fun h => ⟨h.1.2, h.2.2⟩⟩
    rw [he]
    exact hTs.inter (IsSemianalytic.iInter_finite hM)
  refine ⟨C, ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hU
    exact hV k
  · ext x
    constructor
    · intro hx
      have hbound (i : ι) : (p i x).roots.card ≤ d i := by
        simpa [p] using (p i x).card_roots'
      let k (i : ι) : Fin (d i + 1) × Fin (d i + 1) :=
        (⟨(p i x).roots.toFinset.card,
          Nat.lt_succ_of_le (le_trans (Multiset.toFinset_card_le (p i x).roots) (hbound i))⟩,
          ⟨(p i x).roots.card, Nat.lt_succ_of_le (hbound i)⟩)
      exact mem_iUnion₂.mpr ⟨V k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩,
        hx, fun _ => ⟨rfl, rfl⟩⟩
    · intro hx
      obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hU
      exact hxU.1
  · intro U hU i
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨(k i).1, (k i).2, fun _ hx => hx.2 i⟩

end RealAnalyticGeometry
