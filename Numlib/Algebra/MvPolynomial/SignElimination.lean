/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Numlib.Algebra.Polynomial.UnivariateSignElimination

/-!
# Multivariate polynomial sign elimination
-/

open SignType

namespace MvPolynomial

variable {A : Type*} [CommRing A]

/-- Evaluation of the first variable after evaluating all coefficients
agrees with joint evaluation at the corresponding vector. -/
theorem eval₂_finSuccEquiv {n : ℕ} (φ : A →+* ℝ) (x : Fin n → ℝ) (t : ℝ)
    (p : MvPolynomial (Fin (n + 1)) A) :
    (finSuccEquiv A n p).eval₂ (eval₂Hom φ x) t = eval₂ φ (Fin.cons t x) p := by
  let F := (Polynomial.eval₂RingHom (eval₂Hom φ x) t).comp
    (finSuccEquiv A n).toRingHom
  let G := eval₂Hom φ (Fin.cons t x)
  change F p = G p
  have h : F = G := by
    apply ringHom_ext
    · intro c
      simp [F, G, RingHom.comp_apply, finSuccEquiv_apply, Polynomial.coe_eval₂RingHom]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [F, G, RingHom.comp_apply, finSuccEquiv_X_zero, Polynomial.coe_eval₂RingHom]
      · simp [F, G, RingHom.comp_apply, finSuccEquiv_X_succ, Polynomial.coe_eval₂RingHom]
  rw [h]

private theorem eval₂_fin_zero (φ : A →+* ℝ) (x : Fin 0 → ℝ) (p : MvPolynomial (Fin 0) A) :
    p.eval₂ φ x = φ p.constantCoeff := by
  have hx : x = fun _ => 0 := funext fun i => i.elim0
  rw [hx]
  change eval₂Hom φ (fun _ => 0) p = _
  rw [eval₂Hom_zero', RingHom.comp_apply]

private theorem exists_finset_sign_tests_fin (n : ℕ) :
    ∀ (m : ℕ) (q : Fin m → MvPolynomial (Fin n) A),
      ∃ T : Finset A, ∀ φ ψ : A →+* ℝ,
        (∀ c ∈ T, sign (φ c) = sign (ψ c)) → ∀ P : (Fin m → SignType) → Prop,
        (∃ x : Fin n → ℝ, P (fun i => sign ((q i).eval₂ φ x))) ↔
          ∃ y : Fin n → ℝ, P (fun i => sign ((q i).eval₂ ψ y)) := by
  classical
  induction n with
  | zero =>
    intro m q
    let T := Finset.univ.image fun i => (q i).constantCoeff
    refine ⟨T, fun φ ψ hT P => ?_⟩
    have hsign : (fun i => sign (φ ((q i).constantCoeff))) =
        (fun i => sign (ψ ((q i).constantCoeff))) :=
      funext fun i => hT _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simp only [eval₂_fin_zero, hsign]
  | succ n ih =>
    intro m q
    let r (i : Fin m) := finSuccEquiv A n (q i)
    obtain ⟨F, hF⟩ := Polynomial.exists_finset_sign_tests r
    let e := Fintype.equivFin F
    let s (j : Fin (Fintype.card F)) : MvPolynomial (Fin n) A := (e.symm j).val
    obtain ⟨T, hT⟩ := ih _ s
    refine ⟨T, fun φ ψ hs P => ?_⟩
    let P' (u : Fin (Fintype.card F) → SignType) :=
      ∃ ρ : MvPolynomial (Fin n) A →+* ℝ, (∀ j, sign (ρ (s j)) = u j) ∧
        ∃ t : ℝ, P (fun i => sign ((r i).eval₂ ρ t))
    have hreduce (χ : A →+* ℝ) :
        (∃ x : Fin (n + 1) → ℝ, P (fun i => sign ((q i).eval₂ χ x))) ↔
          ∃ y : Fin n → ℝ, P' (fun j => sign ((s j).eval₂ χ y)) := by
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨Fin.tail x, eval₂Hom χ (Fin.tail x), fun _ => rfl, x 0, ?_⟩
        simp only [r, eval₂_finSuccEquiv, Fin.cons_self_tail]
        exact hx
      · rintro ⟨y, ρ, hρ, hPy⟩
        have hsρ (c : MvPolynomial (Fin n) A) (hc : c ∈ F) :
            sign (ρ c) = sign (eval₂Hom χ y c) := by
          simpa only [s, Equiv.symm_apply_apply, coe_eval₂Hom] using hρ (e ⟨c, hc⟩)
        obtain ⟨t, ht⟩ := (hF ρ (eval₂Hom χ y) hsρ P).mp hPy
        refine ⟨Fin.cons t y, ?_⟩
        simpa only [r, eval₂_finSuccEquiv] using ht
    rw [hreduce φ, hreduce ψ]
    exact hT φ ψ hs P'

/-- Finitely many signs in the coefficient ring determine every sign vector
attainable by finitely many multivariate polynomials after specialization
into the reals. A single family of tests suffices for all acceptance
predicates on the sign vector. -/
theorem exists_finset_sign_tests {κ ι : Type*} [Finite κ] [Finite ι]
    (q : ι → MvPolynomial κ A) :
    ∃ T : Finset A, ∀ φ ψ : A →+* ℝ,
      (∀ c ∈ T, sign (φ c) = sign (ψ c)) → ∀ P : (ι → SignType) → Prop,
      (∃ x : κ → ℝ, P (fun i => sign ((q i).eval₂ φ x))) ↔
        ∃ y : κ → ℝ, P (fun i => sign ((q i).eval₂ ψ y)) := by
  classical
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin κ
  let f := Fintype.equivFin ι
  let r (j : Fin (Fintype.card ι)) := rename e (q (f.symm j))
  obtain ⟨T, hT⟩ := exists_finset_sign_tests_fin _ _ r
  refine ⟨T, fun φ ψ hs P => ?_⟩
  let P' (s : Fin (Fintype.card ι) → SignType) := P (s ∘ f)
  have he (χ : A →+* ℝ) :
      (∃ x : κ → ℝ, P (fun i => sign ((q i).eval₂ χ x))) ↔
        ∃ y : Fin (Fintype.card κ) → ℝ, P' (fun j => sign ((r j).eval₂ χ y)) := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x ∘ e.symm, ?_⟩
      simpa [P', r, eval₂_rename, Function.comp_def] using hx
    · rintro ⟨y, hy⟩
      exact ⟨y ∘ e, by simpa [P', r, eval₂_rename, Function.comp_def] using hy⟩
  rw [he φ, he ψ]
  exact hT φ ψ hs P'

/-- An existential sign formula in finitely many real variables reduces
to an acceptance predicate on signs of finitely many coefficients. The
reduction holds simultaneously for all real ring specializations. -/
theorem exists_finset_sign_formula {κ ι : Type*} [Finite κ] [Finite ι]
    (q : ι → MvPolynomial κ A) (P : (ι → SignType) → Prop) :
    ∃ (T : Finset A) (Q : (T → SignType) → Prop), ∀ φ : A →+* ℝ,
      Q (fun c => sign (φ c.val)) ↔ ∃ x : κ → ℝ, P (fun i => sign ((q i).eval₂ φ x)) := by
  obtain ⟨T, hT⟩ := exists_finset_sign_tests q
  refine ⟨T, fun s => ∃ ψ : A →+* ℝ, (∀ c : T, sign (ψ c.val) = s c) ∧
    ∃ x : κ → ℝ, P (fun i => sign ((q i).eval₂ ψ x)), fun φ => ?_⟩
  exact ⟨fun ⟨ψ, hs, hx⟩ => (hT ψ φ (fun c hc => hs ⟨c, hc⟩) P).mp hx,
    fun hx => ⟨φ, fun _ => rfl, hx⟩⟩

/-- Joint evaluation agrees with first specializing the free-variable
polynomials and then evaluating the auxiliary variables. -/
theorem eval₂_sumAlgEquiv {κ σ : Type*} (φ : A →+* ℝ) (x : σ → ℝ) (y : κ → ℝ)
    (p : MvPolynomial (κ ⊕ σ) A) :
    (sumAlgEquiv A κ σ p).eval₂ (eval₂Hom φ x) y = eval₂ φ (Sum.elim y x) p := by
  let F := (eval₂Hom (eval₂Hom φ x) y).comp (sumAlgEquiv A κ σ).toRingHom
  let G := eval₂Hom φ (Sum.elim y x)
  change F p = G p
  have h : F = G := by
    apply ringHom_ext
    · intro c
      simp [F, G, RingHom.comp_apply, sumAlgEquiv_C_inl]
    · rintro (i | j)
      · simp [F, G, RingHom.comp_apply, sumAlgEquiv_X_inl]
      · simp [F, G, RingHom.comp_apply, sumAlgEquiv_X_inr]
  rw [h]

/-- Eliminating a finite block of polynomial auxiliary variables gives
a sign formula in finitely many polynomials in the free variables.
The coefficients and number of free variables are unrestricted. -/
theorem exists_finset_polynomial_sign_formula {κ σ ι : Type*} [Finite κ] [Finite ι]
    (q : ι → MvPolynomial (κ ⊕ σ) A) (P : (ι → SignType) → Prop) :
    ∃ (T : Finset (MvPolynomial σ A)) (Q : (T → SignType) → Prop),
      ∀ (φ : A →+* ℝ) (x : σ → ℝ),
        Q (fun c => sign (c.val.eval₂ φ x)) ↔
          ∃ y : κ → ℝ, P (fun i => sign ((q i).eval₂ φ (Sum.elim y x))) := by
  obtain ⟨T, Q, hQ⟩ := exists_finset_sign_formula (fun i => sumAlgEquiv A κ σ (q i)) P
  exact ⟨T, Q, fun φ x => by simpa only [coe_eval₂Hom, eval₂_sumAlgEquiv] using hQ (eval₂Hom φ x)⟩

end MvPolynomial
