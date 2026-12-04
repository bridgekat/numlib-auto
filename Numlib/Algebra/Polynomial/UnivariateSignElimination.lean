/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Algebra.Polynomial.BoundedSignElimination
import Numlib.Algebra.Polynomial.SturmSignGuards
import Numlib.Analysis.Polynomial.SturmTarski

/-!
# Univariate polynomial sign elimination
-/

open Set SignType

namespace Polynomial

variable {A : Type*} [CommRing A]

/-- Signed real-root queries over a coefficient ring are determined by
finitely many coefficient signs under arbitrary real specializations. -/
theorem hasFinsetRootSignTests : HasFinsetRootSignTests A := by
  intro p q
  obtain ⟨T, hT⟩ := exists_finset_eq_sturmVariationDifference_of_sign_eq p (p.derivative * q)
  refine ⟨T, fun φ ψ hpφ hpψ hs => ?_⟩
  rw [realRootSignQuery_eq_sturmVariationDifference hpφ,
    realRootSignQuery_eq_sturmVariationDifference hpψ]
  simpa only [Polynomial.map_mul, derivative_map] using hT φ ψ hs

/-- Existence for finitely many polynomial sign conditions on a bounded
interval is determined by signs of finitely many coefficient expressions.
The tests determine all realizable sign patterns simultaneously. -/
theorem exists_finset_sign_tests_Ioo {ι : Type*} [Finite ι]
    (a b : A) (q : ι → A[X]) :
    ∃ T : Finset A, ∀ φ ψ : A →+* ℝ,
      (∀ c ∈ T, sign (φ c) = sign (ψ c)) → ∀ P : (ι → SignType) → Prop,
      (∃ x ∈ Ioo (φ a) (φ b), P (fun i => sign ((q i).eval₂ φ x))) ↔
        ∃ y ∈ Ioo (ψ a) (ψ b), P (fun i => sign ((q i).eval₂ ψ y)) :=
  exists_finset_sign_tests_Ioo_of_hasFinsetRootSignTests hasFinsetRootSignTests a b q

private noncomputable def intervalTransform (s : A) (p : A[X]) : A[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1),
    C (p.coeff i) * (C s * X) ^ i * (1 - X) ^ (p.natDegree - i)

private theorem sign_eval₂_intervalTransform (φ : A →+* ℝ) (s : A) (p : A[X])
    {y : ℝ} (hy : y < 1) :
    sign ((intervalTransform s p).eval₂ φ y) = sign (p.eval₂ φ (φ s * y / (1 - y))) := by
  have hD : 0 < 1 - y := sub_pos.mpr hy
  have he : (intervalTransform s p).eval₂ φ y =
      p.eval₂ φ (φ s * y / (1 - y)) * (1 - y) ^ p.natDegree := by
    rw [eval₂_eq_sum_range (p := p), Finset.sum_mul, intervalTransform]
    simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_sub, eval₂_one]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hn := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hpow : (φ s * y / (1 - y)) ^ i * (1 - y) ^ p.natDegree =
        (φ s * y) ^ i * (1 - y) ^ (p.natDegree - i) := by
      have hd : (1 - y) ^ p.natDegree = (1 - y) ^ i * (1 - y) ^ (p.natDegree - i) := by
        rw [← pow_add, Nat.add_sub_of_le hn]
      rw [div_pow, hd]
      field_simp
    rw [mul_assoc, mul_assoc, hpow]
  rw [he, sign_mul, sign_pos (pow_pos hD _), mul_one]

private theorem exists_unitInterval_preimage {x : ℝ} (hx : 0 < x) :
    ∃ y ∈ Ioo (0 : ℝ) 1, y / (1 - y) = x := by
  have hxp : 0 < 1 + x := by linarith
  let y := x / (1 + x)
  have hy₀ : 0 < y := div_pos hx hxp
  have hy₁ : y < 1 := (div_lt_one hxp).mpr (by linarith)
  refine ⟨y, ⟨hy₀, hy₁⟩, ?_⟩
  have hD : 0 < 1 - y := sub_pos.mpr hy₁
  apply (div_eq_iff hD.ne').2
  dsimp [y]
  field_simp
  ring

private theorem exists_signPattern_iff_unitInterval {ι : Type*}
    (φ : A →+* ℝ) (q : ι → A[X]) (P : (ι → SignType) → Prop) :
    (∃ x : ℝ, P (fun i => sign ((q i).eval₂ φ x))) ↔
      P (fun i => sign (φ ((q i).coeff 0))) ∨
        (∃ y ∈ Ioo (0 : ℝ) 1, P (fun i => sign ((intervalTransform 1 (q i)).eval₂ φ y))) ∨
        (∃ y ∈ Ioo (0 : ℝ) 1, P (fun i => sign ((intervalTransform (-1) (q i)).eval₂ φ y))) := by
  have hpos (y : ℝ) (hy : y < 1) :
      (fun i => sign ((intervalTransform 1 (q i)).eval₂ φ y)) =
        (fun i => sign ((q i).eval₂ φ (y / (1 - y)))) := by
    funext i
    simpa using sign_eval₂_intervalTransform φ 1 (q i) hy
  have hneg (y : ℝ) (hy : y < 1) :
      (fun i => sign ((intervalTransform (-1) (q i)).eval₂ φ y)) =
        (fun i => sign ((q i).eval₂ φ (-(y / (1 - y))))) := by
    funext i
    simpa [neg_div] using sign_eval₂_intervalTransform φ (-1) (q i) hy
  constructor
  · rintro ⟨x, hx⟩
    rcases lt_trichotomy x 0 with hn | rfl | hp
    · obtain ⟨y, hy, hy'⟩ := exists_unitInterval_preimage (neg_pos.mpr hn)
      refine Or.inr (Or.inr ⟨y, hy, ?_⟩)
      rwa [hneg _ hy.2, hy', neg_neg]
    · exact Or.inl (by simpa [eval₂_at_zero] using hx)
    · obtain ⟨y, hy, hy'⟩ := exists_unitInterval_preimage hp
      refine Or.inr (Or.inl ⟨y, hy, ?_⟩)
      rwa [hpos _ hy.2, hy']
  · rintro (h0 | ⟨y, hy, hP⟩ | ⟨y, hy, hP⟩)
    · exact ⟨0, by simpa [eval₂_at_zero] using h0⟩
    · exact ⟨_, hpos _ hy.2 ▸ hP⟩
    · exact ⟨_, hneg _ hy.2 ▸ hP⟩

/-- Finitely many coefficient sign tests determine whether an unrestricted
real variable realizes any accepted sign pattern of the given univariate
polynomials. The coefficient tests work simultaneously for all acceptance
predicates and all real specializations of the coefficient ring. -/
theorem exists_finset_sign_tests {ι : Type*} [Finite ι] (q : ι → A[X]) :
    ∃ T : Finset A, ∀ φ ψ : A →+* ℝ,
      (∀ c ∈ T, sign (φ c) = sign (ψ c)) → ∀ P : (ι → SignType) → Prop,
      (∃ x : ℝ, P (fun i => sign ((q i).eval₂ φ x))) ↔
        ∃ y : ℝ, P (fun i => sign ((q i).eval₂ ψ y)) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨Tpos, hpos⟩ := exists_finset_sign_tests_Ioo (0 : A) 1 (fun i => intervalTransform 1 (q i))
  obtain ⟨Tneg, hneg⟩ := exists_finset_sign_tests_Ioo (0 : A) 1
    (fun i => intervalTransform (-1) (q i))
  let T₀ := Finset.univ.image fun i => (q i).coeff 0
  refine ⟨T₀ ∪ Tpos ∪ Tneg, fun φ ψ hs P => ?_⟩
  have h0 : (fun i => sign (φ ((q i).coeff 0))) = (fun i => sign (ψ ((q i).coeff 0))) := by
    funext i
    apply hs
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hp := hpos φ ψ (fun c hc => hs c (Finset.mem_union_left _ (Finset.mem_union_right _ hc))) P
  have hn := hneg φ ψ (fun c hc => hs c (Finset.mem_union_right _ hc)) P
  simp only [map_zero, map_one] at hp hn
  rw [exists_signPattern_iff_unitInterval φ, exists_signPattern_iff_unitInterval ψ, h0, hp, hn]

end Polynomial
