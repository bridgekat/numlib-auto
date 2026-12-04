/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.EquivFin
import Numlib.Analysis.Analytic.CenteredPolynomials
import Numlib.Analysis.Analytic.MultivariateProjection

/-!
# Semianalytic root-count loci of analytic-coefficient polynomials
-/

open Polynomial Set SignType
open scoped BigOperators Polynomial

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The locus where a monic polynomial family has at least a prescribed
number of distinct real roots is semianalytic. -/
theorem isSemianalytic_atLeast_distinct_real_roots {T : Set E}
    (hT : IsClosed T) (hTs : IsSemianalytic T)
    (d n : ℕ) (a : ℕ → analyticOnNhdSubring T) :
    IsSemianalytic (T ∩ {x | ∃ y : Fin n → ℝ, Function.Injective y ∧
      ∀ i, (monicWithLowerCoefficients d (fun j => (a j).val x)).eval (y i) = 0}) := by
  let q : Fin n ⊕ (Fin n × Fin n) → MvPolynomial (Fin n) (analyticOnNhdSubring T) :=
    Sum.elim (fun i => MvPolynomial.X i ^ d +
      ∑ j ∈ Finset.range d, MvPolynomial.C (a j) * MvPolynomial.X i ^ j)
      (fun ij => MvPolynomial.X ij.1 - MvPolynomial.X ij.2)
  let P (s : Fin n ⊕ (Fin n × Fin n) → SignType) : Prop :=
    (∀ i, s (Sum.inl i) = 0) ∧ ∀ i j, i ≠ j → s (Sum.inr (i, j)) ≠ 0
  have hsign := isSemianalytic_multivariate_polynomial_projection hT hTs q P
  have hL (x : E) (y : Fin n → ℝ) (i : Fin n) :
      (q (Sum.inl i)).eval₂ (evalAnalyticOnNhdSubring T x) y =
        (monicWithLowerCoefficients d (fun j => (a j).val x)).eval (y i) := by
    simp only [q, Sum.elim_inl, eval_monicWithLowerCoefficients, MvPolynomial.eval₂_add,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
    rfl
  have hR (x : E) (y : Fin n → ℝ) (i j : Fin n) :
      (q (Sum.inr (i, j))).eval₂ (evalAnalyticOnNhdSubring T x) y = y i - y j := by
    simp only [q, Sum.elim_inr, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X]
  have hEq : (T ∩ {x | ∃ y : Fin n → ℝ, Function.Injective y ∧
      ∀ i, (monicWithLowerCoefficients d (fun j => (a j).val x)).eval (y i) = 0}) =
      T ∩ {x | ∃ y : Fin n → ℝ, P
        (fun i => sign ((q i).eval₂ (evalAnalyticOnNhdSubring T x) y))} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, P, hL, hR, sign_eq_zero_iff]
    exact and_congr_right fun _ => exists_congr fun y => by
      constructor
      · rintro ⟨hI, h0⟩
        exact ⟨h0, fun i j hij hzero => hij (hI (sub_eq_zero.mp (sign_eq_zero_iff.mp hzero)))⟩
      · rintro ⟨h0, hNe⟩
        exact ⟨fun i j he => Classical.byContradiction fun hij =>
          hNe i j hij (sign_eq_zero_iff.mpr (sub_eq_zero.mpr he)), h0⟩
  exact hEq.symm ▸ hsign

/-- The locus where there are exactly a prescribed number of distinct
real roots is semianalytic. The two tests ask respectively for that
many roots and for one more. -/
theorem isSemianalytic_exact_distinct_real_roots {T : Set E}
    (hT : IsClosed T) (hTs : IsSemianalytic T)
    (d n : ℕ) (a : ℕ → analyticOnNhdSubring T) :
    let A (k : ℕ) := {x | ∃ y : Fin k → ℝ, Function.Injective y ∧
      ∀ i, (monicWithLowerCoefficients d (fun j => (a j).val x)).eval (y i) = 0}
    IsSemianalytic (T ∩ (A n \ A (n + 1))) := by
  dsimp only
  have h₁ := isSemianalytic_atLeast_distinct_real_roots hT hTs d n a
  have h₂ := isSemianalytic_atLeast_distinct_real_roots hT hTs d (n + 1) a
  convert h₁.sdiff h₂ using 1
  ext x
  simp only [mem_inter_iff, mem_sdiff]
  tauto


private theorem ofFn_cast_get {l : List ℝ} {n : ℕ} (h : l.length = n) :
    List.ofFn (fun i : Fin n => l.get (Fin.cast h.symm i)) = l := by
  subst n
  exact List.ofFn_get l

private theorem le_card_roots_iff_exists_prod_dvd {p : ℝ[X]} (hp : p ≠ 0) (n : ℕ) :
    n ≤ p.roots.card ↔ ∃ y : Fin n → ℝ, (∏ i, (X - C (y i))) ∣ p := by
  classical
  have hprod (y : Fin n → ℝ) :
      (∏ i, (X - C (y i))) = ((List.ofFn y : Multiset ℝ).map fun u => X - C u).prod := by
    rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl
  constructor
  · intro hn
    let l := p.roots.toList.take n
    have hl : l.length = n := by
      rw [List.length_take, Multiset.length_toList, min_eq_left hn]
    let y (i : Fin n) := l.get (Fin.cast hl.symm i)
    have hy : List.ofFn y = l := ofFn_cast_get hl
    refine ⟨y, ?_⟩
    rw [hprod, Multiset.prod_X_sub_C_dvd_iff_le_roots hp, hy, ← p.roots.coe_toList]
    exact Multiset.coe_le.mpr (List.take_sublist _ _).subperm
  · rintro ⟨y, hy⟩
    rw [hprod, Multiset.prod_X_sub_C_dvd_iff_le_roots hp] at hy
    simpa only [Multiset.coe_card, List.length_ofFn] using Multiset.card_le_card hy

/-- For a monic polynomial family with analytic coefficients, the locus with
at least a given total multiplicity of real roots is semianalytic. -/
theorem isSemianalytic_atLeast_real_root_multiplicity {T : Set E}
    (hT : IsClosed T) (hTs : IsSemianalytic T)
    (d n : ℕ) (a : ℕ → analyticOnNhdSubring T) :
    IsSemianalytic (T ∩ {x |
      n ≤ (monicWithLowerCoefficients d (fun j => (a j).val x)).roots.card}) := by
  classical
  let R := MvPolynomial (Fin n) (analyticOnNhdSubring T)
  let p : R[X] := monicWithLowerCoefficients d (fun j => MvPolynomial.C (a j))
  let q : R[X] := ∏ i : Fin n, (X - C (MvPolynomial.X i))
  have hq : q.Monic := monic_prod_X_sub_C _ _
  let r : Fin (d + 1) → R := fun i => (p %ₘ q).coeff i
  let P (s : Fin (d + 1) → SignType) : Prop := ∀ i, s i = 0
  have hsign := isSemianalytic_multivariate_polynomial_projection hT hTs r P
  let φ (x : E) (y : Fin n → ℝ) : R →+* ℝ :=
    MvPolynomial.eval₂Hom (evalAnalyticOnNhdSubring T x) y
  have hpmap (x : E) (y : Fin n → ℝ) :
      p.map (φ x y) = monicWithLowerCoefficients d (fun j => (a j).val x) := by
    simp only [p, monicWithLowerCoefficients, Polynomial.map_add, Polynomial.map_pow, map_X,
      Polynomial.map_sum, map_monomial]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change monomial j ((MvPolynomial.C (a j)).eval₂ (evalAnalyticOnNhdSubring T x) y) = _
    rw [MvPolynomial.eval₂_C]
    rfl
  have hqmap (x : E) (y : Fin n → ℝ) :
      q.map (φ x y) = ∏ i : Fin n, (X - C (y i)) := by
    simp only [q, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    refine Finset.prod_congr rfl fun i _ => ?_
    change X - C ((MvPolynomial.X i).eval₂ (evalAnalyticOnNhdSubring T x) y) = _
    rw [MvPolynomial.eval₂_X]
  have hrel (x : E) (y : Fin n → ℝ) :
      P (fun i => sign ((r i).eval₂ (evalAnalyticOnNhdSubring T x) y)) ↔
        q.map (φ x y) ∣ p.map (φ x y) := by
    have hdeg : ((p %ₘ q).map (φ x y)).natDegree ≤ d :=
      natDegree_map_le.trans
        (natDegree_modByMonic_le_left.trans (natDegree_monicWithLowerCoefficients _ _).le)
    rw [← modByMonic_eq_zero_iff_dvd (hq.map (φ x y)), ← map_modByMonic _ hq,
      ext_iff_natDegree_le hdeg (by simp)]
    simp only [P, sign_eq_zero_iff, coeff_map, coeff_zero]
    exact ⟨fun h i hi => h ⟨i, Nat.lt_succ_of_le hi⟩, fun h i => h i (Nat.le_of_lt_succ i.isLt)⟩
  convert hsign using 1
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, hrel, hpmap, hqmap]
  exact and_congr_right fun _ =>
    le_card_roots_iff_exists_prod_dvd (monic_monicWithLowerCoefficients _ _).ne_zero n

/-- The locus with prescribed total multiplicity of real roots is
semianalytic. -/
theorem isSemianalytic_eq_real_root_multiplicity {T : Set E}
    (hT : IsClosed T) (hTs : IsSemianalytic T)
    (d n : ℕ) (a : ℕ → analyticOnNhdSubring T) :
    IsSemianalytic (T ∩ {x |
      (monicWithLowerCoefficients d (fun j => (a j).val x)).roots.card = n}) := by
  have h₁ := isSemianalytic_atLeast_real_root_multiplicity hT hTs d n a
  have h₂ := isSemianalytic_atLeast_real_root_multiplicity hT hTs d (n + 1) a
  convert h₁.sdiff h₂ using 1
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_sdiff]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, h.ge⟩, fun h' => (Nat.not_succ_le_self n) (h ▸ h'.2)⟩
  · rintro ⟨⟨hx, h₁⟩, h₂⟩
    refine ⟨hx, le_antisymm ?_ h₁⟩
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge fun h => h₂ ⟨hx, h⟩)


private theorem le_card_distinct_roots_iff_exists_injective {p : ℝ[X]}
    (hp : p ≠ 0) (n : ℕ) :
    n ≤ p.roots.toFinset.card ↔ ∃ y : Fin n → ℝ, Function.Injective y ∧
      ∀ i, p.eval (y i) = 0 := by
  classical
  constructor
  · intro hn
    let e := Fintype.equivFin p.roots.toFinset
    have hk : n ≤ Fintype.card p.roots.toFinset := by simpa using hn
    let y (i : Fin n) : ℝ := (e.symm (Fin.castLE hk i)).val
    refine ⟨y, ?_, fun i => ?_⟩
    · intro i j he
      exact Fin.castLE_injective hk (e.symm.injective (Subtype.ext he))
    · exact (mem_roots hp).mp (Multiset.mem_toFinset.mp (e.symm (Fin.castLE hk i)).property)
  · rintro ⟨y, hI, hy⟩
    let f (i : Fin n) : p.roots.toFinset :=
      ⟨y i, Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hy i))⟩
    have hI' : Function.Injective f := fun _ _ he => hI (congrArg Subtype.val he)
    simpa using Fintype.card_le_of_injective f hI'

/-- The locus with a given number of distinct real roots is semianalytic. -/
theorem isSemianalytic_eq_distinct_real_root_count {T : Set E}
    (hT : IsClosed T) (hTs : IsSemianalytic T)
    (d n : ℕ) (a : ℕ → analyticOnNhdSubring T) :
    IsSemianalytic (T ∩ {x |
      (monicWithLowerCoefficients d (fun j => (a j).val x)).roots.toFinset.card = n}) := by
  classical
  have h := isSemianalytic_exact_distinct_real_roots hT hTs d n a
  dsimp only at h
  convert h using 1
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_sdiff,
    ← le_card_distinct_roots_iff_exists_injective (monic_monicWithLowerCoefficients _ _).ne_zero]
  exact and_congr_right fun _ => ⟨fun he => ⟨he.ge, he ▸ Nat.not_succ_le_self n⟩,
    fun h' => le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge h'.2)) h'.1⟩

end RealAnalyticGeometry
