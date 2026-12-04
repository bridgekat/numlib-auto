/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Algebra.Polynomial.SignSampling

/-!
# Bounded-interval sign elimination from signed root queries
-/

open Set SignType

namespace Polynomial

variable {A : Type*} [CommRing A]

/-- Each signed real-root query on a pair of polynomials can be determined
under arbitrary real specializations by the signs of finitely many ring
elements. Only specializations with a nonzero root polynomial are compared. -/
def HasFinsetRootSignTests (A : Type*) [CommRing A] : Prop :=
  ∀ p q : A[X], ∃ T : Finset A, ∀ φ ψ : A →+* ℝ,
    p.map φ ≠ 0 → p.map ψ ≠ 0 →
    (∀ a ∈ T, sign (φ a) = sign (ψ a)) →
    realRootSignQuery (p.map φ) (q.map φ) = realRootSignQuery (p.map ψ) (q.map ψ)

private noncomputable def sampleFor {ι : Type*}
    (a b : A) (q : ι → A[X]) (I : Finset ι) : A[X] :=
  let p := (X - C a) * (X - C b) * ∏ i ∈ I, q i
  p * p.derivative

private noncomputable def guarded {ι : Type*} (a b : A) (q : ι → A[X]) :
    Sum (Fin 2) ι → A[X] :=
  Sum.elim ![X - C a, C b - X] q

private theorem map_guarded {ι : Type*} (a b : A) (q : ι → A[X])
    (φ : A →+* ℝ) (i : Sum (Fin 2) ι) :
    (guarded a b q i).map φ =
      withOpenIntervalGuards (φ a) (φ b) (fun j => (q j).map φ) i := by
  rcases i with i | i
  · fin_cases i <;> simp [guarded, withOpenIntervalGuards]
  · rfl

private theorem map_sampleFor {ι : Type*} [Fintype ι]
    (a b : A) (q : ι → A[X]) (φ : A →+* ℝ) (I : Finset ι)
    (hI : ∀ i, i ∈ I ↔ (q i).map φ ≠ 0) :
    (sampleFor a b q I).map φ =
      boundedSignSamplePolynomial (φ a) (φ b) (fun i => (q i).map φ) := by
  classical
  have he : I = Finset.univ.filter (fun i => (q i).map φ ≠ 0) := by
    ext i
    simp [hI i]
  let p := (X - C (φ a)) * (X - C (φ b)) * ∏ i ∈ I, (q i).map φ
  have hp : ((X - C a) * (X - C b) * ∏ i ∈ I, q i).map φ = p := by
    simp [p, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_prod]
  rw [sampleFor, Polynomial.map_mul, ← derivative_map, hp]
  dsimp [p]
  rw [he]
  rfl

/-- Finite coefficient sign tests for signed root queries suffice for
arbitrary finite sign conditions on a bounded open interval. The same
coefficient tests work for every acceptance predicate on the sign vector. -/
theorem exists_finset_sign_tests_Ioo_of_hasFinsetRootSignTests {ι : Type*} [Finite ι]
    (hquery : HasFinsetRootSignTests A) (a b : A) (q : ι → A[X]) :
    ∃ T : Finset A, ∀ φ ψ : A →+* ℝ,
      (∀ c ∈ T, sign (φ c) = sign (ψ c)) → ∀ P : (ι → SignType) → Prop,
      (∃ x ∈ Ioo (φ a) (φ b), P (fun i => sign ((q i).eval₂ φ x))) ↔
        ∃ y ∈ Ioo (ψ a) (ψ b), P (fun i => sign ((q i).eval₂ ψ y)) := by
  classical
  let := Fintype.ofFinite ι
  let Q (e : Sum (Fin 2) ι → Fin 3) := ∏ i, (guarded a b q i) ^ (e i).val
  choose F hF using fun (I : Finset ι) (e : Sum (Fin 2) ι → Fin 3) =>
    hquery (sampleFor a b q I) (Q e)
  let C₀ := Finset.univ.biUnion fun i => (q i).support.image (q i).coeff
  let C₁ := Finset.univ.biUnion fun I => Finset.univ.biUnion (F I)
  refine ⟨C₀ ∪ C₁, fun φ ψ hsign P => ?_⟩
  have hcoeff (i : ι) (n : ℕ) : sign (φ ((q i).coeff n)) = sign (ψ ((q i).coeff n)) := by
    by_cases hn : n ∈ (q i).support
    · apply hsign _ (Finset.mem_union_left _ ?_)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hn⟩
    · simp [notMem_support_iff.mp hn]
  have hzero (i : ι) : (q i).map φ = 0 ↔ (q i).map ψ = 0 := by
    rw [Polynomial.ext_iff, Polynomial.ext_iff]
    simp only [coeff_map, coeff_zero]
    exact forall_congr' fun n => by
      rw [← sign_eq_zero_iff (a := φ ((q i).coeff n)), hcoeff, sign_eq_zero_iff]
  let I := Finset.univ.filter fun i => (q i).map φ ≠ 0
  have hIφ : ∀ i, i ∈ I ↔ (q i).map φ ≠ 0 := by simp [I]
  have hIψ : ∀ i, i ∈ I ↔ (q i).map ψ ≠ 0 := by simp [I, hzero]
  have hpφ := map_sampleFor a b q φ I hIφ
  have hpψ := map_sampleFor a b q ψ I hIψ
  have hQ (χ : A →+* ℝ) (e : Sum (Fin 2) ι → Fin 3) :
      (Q e).map χ =
        ∏ i, (withOpenIntervalGuards (χ a) (χ b) (fun j => (q j).map χ) i) ^ (e i).val := by
    simp [Q, Polynomial.map_prod, Polynomial.map_pow, map_guarded]
  have h (e : Sum (Fin 2) ι → Fin 3) :=
    hF I e φ ψ (by rw [hpφ]; exact boundedSignSamplePolynomial_ne_zero _ _ _)
      (by rw [hpψ]; exact boundedSignSamplePolynomial_ne_zero _ _ _)
      (fun c hc => hsign c (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨I, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hc⟩⟩)))
  simp only [hpφ, hpψ, hQ] at h
  simpa only [eval_map] using exists_mem_Ioo_signPattern_iff_of_realRootSignQueries_eq
    (φ a) (φ b) (ψ a) (ψ b) (fun i => (q i).map φ) (fun i => (q i).map ψ) h P

end Polynomial
