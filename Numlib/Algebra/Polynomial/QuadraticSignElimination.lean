/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial sign determination on quadratic fibers
-/

open SignType

namespace Polynomial

private def radicalSign (u v w : SignType) : SignType :=
  if u = 0 then v else if v = 0 ∨ u = v then u else u * w

private theorem sign_add_mul_sqrt (d u v : ℝ) (hd : 0 < d) :
    sign (u + v * √d) = radicalSign (sign u) (sign v) (sign (u ^ 2 - d * v ^ 2)) := by
  have hs : 0 < √d := Real.sqrt_pos.2 hd
  have hs₂ : (√d) ^ 2 = d := Real.sq_sqrt hd.le
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hsu := sign_eq_neg_one_iff.2 hu
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · have hsv := sign_eq_neg_one_iff.2 hv
      have he := sign_eq_neg_one_iff.2 (add_neg hu (mul_neg_of_neg_of_pos hv hs))
      simp [radicalSign, hsu, hsv, he]
    · simp [radicalSign, hsu]
    · have hsv := sign_eq_one_iff.2 hv
      have hp : 0 < -u + v * √d := add_pos (neg_pos.mpr hu) (mul_pos hv hs)
      have he : (u + v * √d) * (-u + v * √d) = -(u ^ 2 - d * v ^ 2) := by
        calc
          _ = -u ^ 2 + v ^ 2 * (√d) ^ 2 := by ring
          _ = _ := by rw [hs₂]; ring
      have hsign := congrArg sign he
      rw [sign_mul, sign_eq_one_iff.2 hp, mul_one, Left.sign_neg] at hsign
      simpa [radicalSign, hsu, hsv, neg_one_mul] using hsign
  · simp [radicalSign, sign_mul, sign_eq_one_iff.2 hs]
  · have hsu := sign_eq_one_iff.2 hu
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · have hsv := sign_eq_neg_one_iff.2 hv
      have hp : 0 < u - v * √d := sub_pos.mpr ((mul_neg_of_neg_of_pos hv hs).trans hu)
      have he : (u + v * √d) * (u - v * √d) = u ^ 2 - d * v ^ 2 := by
        calc
          _ = u ^ 2 - v ^ 2 * (√d) ^ 2 := by ring
          _ = _ := by rw [hs₂]; ring
      have hsign := congrArg sign he
      rw [sign_mul, sign_eq_one_iff.2 hp, mul_one] at hsign
      simpa [radicalSign, hsu, hsv] using hsign
    · simp [radicalSign, hsu]
    · have hsv := sign_eq_one_iff.2 hv
      have he := sign_eq_one_iff.2 (add_pos hu (mul_pos hv hs))
      simp [radicalSign, hsu, hsv, he]

variable {A : Type*} [CommRing A]

private noncomputable def quadratic (b c : A) : A[X] := X ^ 2 + (C b * X + C c)

variable [Nontrivial A]

private theorem natDegree_testQuadratic (b c : A) : (quadratic b c).natDegree = 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    have h2 : i ≠ 2 := by omega
    simp [quadratic, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, h0, h2, Ne.symm h1]
  · simp [quadratic, coeff_X_pow]

private theorem monic_quadratic (b c : A) : (quadratic b c).Monic := by
  rw [Monic, leadingCoeff, natDegree_testQuadratic]
  simp [quadratic, coeff_X_pow]

private theorem modByMonic_quadratic_eq_linear (b c : A) (q : A[X]) :
    q %ₘ quadratic b c =
      C ((q %ₘ quadratic b c).coeff 0) + C ((q %ₘ quadratic b c).coeff 1) * X := by
  have hneq : quadratic b c ≠ 1 := by
    intro h
    have hdeg := congrArg natDegree h
    rw [natDegree_testQuadratic, natDegree_one] at hdeg
    omega
  have hd := natDegree_modByMonic_lt q (monic_quadratic b c) hneq
  rw [natDegree_testQuadratic] at hd
  have hz := natDegree_le_iff_coeff_eq_zero.mp (show (q %ₘ quadratic b c).natDegree ≤ 1 by omega)
  ext n
  rcases n with _ | n
  · simp
  rcases n with _ | n
  · simp
  · simp [coeff_add, hz _ (by omega : 1 < n + 1 + 1)]

omit [Nontrivial A] in
private theorem eval₂_quadratic (φ : A →+* ℝ) (b c : A) (x : ℝ) :
    (quadratic b c).eval₂ φ x = x ^ 2 + φ b * x + φ c := by
  simp [quadratic, eval₂_add, eval₂_mul, eval₂_pow]
  ring

private theorem eval₂_at_quadratic_root (φ : A →+* ℝ) (b c : A) (q : A[X]) (x : ℝ)
    (hx : x ^ 2 + φ b * x + φ c = 0) :
    q.eval₂ φ x =
      φ ((q %ₘ quadratic b c).coeff 0) + φ ((q %ₘ quadratic b c).coeff 1) * x := by
  have he := congrArg (eval₂ φ x) (modByMonic_add_div q (quadratic b c))
  rw [eval₂_add, eval₂_mul, eval₂_quadratic, hx, zero_mul, add_zero] at he
  rw [← he, modByMonic_quadratic_eq_linear]
  simp [eval₂_add, eval₂_mul]

private theorem quadratic_roots (b c x : ℝ) :
    x ^ 2 + b * x + c = 0 ↔ 0 ≤ b ^ 2 - 4 * c ∧
      (x = (-b + √(b ^ 2 - 4 * c)) / 2 ∨ x = (-b - √(b ^ 2 - 4 * c)) / 2) := by
  constructor
  · intro h
    have he : (2 * x + b) ^ 2 = b ^ 2 - 4 * c := by linarith only [congrArg (fun z => 4 * z) h]
    have hd : 0 ≤ b ^ 2 - 4 * c := he ▸ sq_nonneg _
    have hs := Real.sq_sqrt hd
    refine ⟨hd, ?_⟩
    have hf : (2 * x + b - √(b ^ 2 - 4 * c)) * (2 * x + b + √(b ^ 2 - 4 * c)) = 0 := by
      nlinarith only [he, hs]
    rcases mul_eq_zero.mp hf with hn | hp
    · exact Or.inl (by linarith only [hn])
    · exact Or.inr (by linarith only [hp])
  · rintro ⟨hd, rfl | rfl⟩ <;> nlinarith only [Real.sq_sqrt hd]

private theorem sign_eval₂_quadratic_root (φ : A →+* ℝ) (b c : A) (q : A[X])
    (e : ℝ) (he : e = 1 ∨ e = -1) (hd : 0 ≤ φ b ^ 2 - 4 * φ c) :
    let D := b ^ 2 - 4 * c
    let A₁ := (q %ₘ quadratic b c).coeff 1
    let B₀ := (q %ₘ quadratic b c).coeff 0
    let U := 2 * B₀ - b * A₁
    let W := U ^ 2 - D * A₁ ^ 2
    let x := (-φ b + e * √(φ D)) / 2
    sign (q.eval₂ φ x) =
      if sign (φ D) = 0 then sign (φ U)
      else radicalSign (sign (φ U)) (sign e * sign (φ A₁)) (sign (φ W)) := by
  intro D A₁ B₀ U W x
  have hD : φ D = φ b ^ 2 - 4 * φ c := by simp [D, map_ofNat]
  have hU : φ U = 2 * φ B₀ - φ b * φ A₁ := by simp [U, map_ofNat]
  have hW : φ W = (φ U) ^ 2 - φ D * (φ A₁) ^ 2 := by simp [W]
  have hx : x ^ 2 + φ b * x + φ c = 0 := by
    rw [quadratic_roots]
    refine ⟨hd, ?_⟩
    rcases he with h | h
    · exact Or.inl (by simp [x, hD, h])
    · exact Or.inr (by simp [x, hD, h, sub_eq_add_neg])
  have hval : 2 * q.eval₂ φ x = φ U + (e * φ A₁) * √(φ D) := by
    rw [eval₂_at_quadratic_root φ b c q x hx, hU]
    dsimp [x]
    ring
  have hsgn := congrArg sign hval
  rw [sign_mul, sign_eq_one_iff.2 (by norm_num : (0 : ℝ) < 2), one_mul] at hsgn
  have hd' : 0 ≤ φ D := hD.symm ▸ hd
  rcases hd'.eq_or_lt with hz | hp
  · rw [← hz, Real.sqrt_zero, mul_zero, add_zero] at hsgn
    simpa [← hz] using hsgn
  · rw [ite_eq_right (sign_eq_zero_iff.not.2 hp.ne')]
    have he₂ : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
    rw [hsgn, sign_add_mul_sqrt _ _ _ hp, sign_mul, hW, mul_pow, he₂, one_mul]

/-- For arbitrary coefficient specializations into the reals, finitely many
coefficient sign tests determine every sign pattern realized by the given
polynomials at real roots of the monic quadratic (X^2+bX+c). -/
theorem exists_finset_sign_tests_monicQuadratic {ι : Type*} [Finite ι]
    (b c : A) (q : ι → A[X]) :
    ∃ T : Finset A, ∀ (φ ψ : A →+* ℝ),
      (∀ a ∈ T, sign (φ a) = sign (ψ a)) → ∀ P : (ι → SignType) → Prop,
      (∃ x : ℝ, x ^ 2 + φ b * x + φ c = 0 ∧ P (fun i => sign ((q i).eval₂ φ x))) ↔
        ∃ y : ℝ, y ^ 2 + ψ b * y + ψ c = 0 ∧ P (fun i => sign ((q i).eval₂ ψ y)) := by
  classical
  let := Fintype.ofFinite ι
  let D := b ^ 2 - 4 * c
  let L (i : ι) := ((q i) %ₘ quadratic b c).coeff 1
  let U (i : ι) := 2 * ((q i) %ₘ quadratic b c).coeff 0 - b * L i
  let W (i : ι) := (U i) ^ 2 - D * (L i) ^ 2
  let T := insert D (Finset.univ.image L ∪ Finset.univ.image U ∪ Finset.univ.image W)
  refine ⟨T, fun φ ψ hsign P => ?_⟩
  have hD : sign (φ D) = sign (ψ D) := hsign D (Finset.mem_insert_self _ _)
  have hL (i : ι) : sign (φ (L i)) = sign (ψ (L i)) :=
    hsign _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
  have hU (i : ι) : sign (φ (U i)) = sign (ψ (U i)) :=
    hsign _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
  have hW (i : ι) : sign (φ (W i)) = sign (ψ (W i)) :=
    hsign _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have hp (χ : A →+* ℝ) : χ D = χ b ^ 2 - 4 * χ c := by simp [D, map_ofNat]
  have hroot (χ : A →+* ℝ) :
      (∃ x : ℝ, x ^ 2 + χ b * x + χ c = 0 ∧ P (fun i => sign ((q i).eval₂ χ x))) ↔
        0 ≤ χ D ∧ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
          P (fun i => sign ((q i).eval₂ χ ((-χ b + e * √(χ D)) / 2))) := by
    constructor
    · rintro ⟨x, hx, hPx⟩
      rw [quadratic_roots, ← hp χ] at hx
      refine ⟨hx.1, ?_⟩
      rcases hx.2 with rfl | rfl
      · exact ⟨1, Or.inl rfl, by simpa using hPx⟩
      · exact ⟨-1, Or.inr rfl, by simpa [sub_eq_add_neg] using hPx⟩
    · rintro ⟨hd, e, he, hPe⟩
      refine ⟨_, ?_, hPe⟩
      rw [quadratic_roots, ← hp χ]
      refine ⟨hd, ?_⟩
      rcases he with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (by simp [sub_eq_add_neg])
  rw [hroot φ, hroot ψ]
  have hd : 0 ≤ φ D ↔ 0 ≤ ψ D := by
    rw [← not_lt, ← not_lt, ← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff, hD]
  rw [← hd]
  refine and_congr_right fun hnon => ?_
  have hnon' := hd.mp hnon
  have hpattern (e : ℝ) (he : e = 1 ∨ e = -1) :
      (fun i => sign ((q i).eval₂ φ ((-φ b + e * √(φ D)) / 2))) =
        (fun i => sign ((q i).eval₂ ψ ((-ψ b + e * √(ψ D)) / 2))) := by
    funext i
    have hφ := sign_eval₂_quadratic_root φ b c (q i) e he (hp φ ▸ hnon)
    have hψ := sign_eval₂_quadratic_root ψ b c (q i) e he (hp ψ ▸ hnon')
    change _ = (if sign (φ D) = 0 then sign (φ (U i))
      else radicalSign (sign (φ (U i))) (sign e * sign (φ (L i))) (sign (φ (W i)))) at hφ
    change _ = (if sign (ψ D) = 0 then sign (ψ (U i))
      else radicalSign (sign (ψ (U i))) (sign e * sign (ψ (L i))) (sign (ψ (W i)))) at hψ
    rw [hφ, hψ, hD, hU, hL, hW]
  exact ⟨fun ⟨e, he, hPe⟩ => ⟨e, he, hpattern e he ▸ hPe⟩,
    fun ⟨e, he, hPe⟩ => ⟨e, he, (hpattern e he).symm ▸ hPe⟩⟩

end Polynomial
