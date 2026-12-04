/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Monad
import Numlib.Analysis.Analytic.PolynomialLowerEnvelope
import Numlib.Analysis.Analytic.SemialgebraicProjection

/-!
# Polynomial distance graphs and compact residual bounds
-/

open Metric MvPolynomial Set SignType

namespace RealAnalyticGeometry

variable {E W σ τ ι : Type*} {coord : E → σ → ℝ} {S : Set E}

/-- A polynomial family indexed by a finite type gives a finite sign description. -/
theorem HasFinitePolynomialSignDescription.of_family [Finite ι]
    (q : ι → MvPolynomial σ ℝ) (P : (ι → SignType) → Prop)
    (h : ∀ x, x ∈ S ↔ P (fun i => sign ((q i).eval (coord x)))) :
    HasFinitePolynomialSignDescription coord S := by
  classical
  let := Fintype.ofFinite ι
  exact ⟨Finset.univ.image q,
    fun s => P (fun i => s ⟨q i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩), h⟩

/-- Pull back a sign description along a map whose coordinates are polynomial. -/
theorem HasFinitePolynomialSignDescription.preimage {a : W → τ → ℝ} {f : W → E}
    (hS : HasFinitePolynomialSignDescription coord S) (q : σ → MvPolynomial τ ℝ)
    (hf : ∀ x i, (q i).eval (a x) = coord (f x) i) :
    HasFinitePolynomialSignDescription a (f ⁻¹' S) := by
  obtain ⟨F, P, hP⟩ := hS
  apply HasFinitePolynomialSignDescription.of_family (fun c : F => bind₁ q c.val) P
  intro x
  have he (c : F) : (bind₁ q c.val).eval (a x) = c.val.eval (coord (f x)) := by
    change eval₂Hom (.id ℝ) (a x) (bind₁ q c.val) = eval₂Hom (.id ℝ) (coord (f x)) c.val
    rw [eval₂Hom_bind₁]
    exact congrArg (fun b => eval₂Hom (.id ℝ) b c.val) (funext (hf x))
  simpa only [mem_preimage, he] using hP (f x)

/-- Finite intersections of finite polynomial sign descriptions. -/
theorem HasFinitePolynomialSignDescription.iInter [Finite ι] {A : ι → Set E}
    (hA : ∀ i, HasFinitePolynomialSignDescription coord (A i)) :
    HasFinitePolynomialSignDescription coord (⋂ i, A i) := by
  classical
  choose F P H using hA
  apply HasFinitePolynomialSignDescription.of_family (fun i : Σ j, F j => i.2.val)
    (fun s => ∀ i, P i (fun c => s ⟨i, c⟩))
  intro x
  simp only [mem_iInter, H]

/-- Existentially quantifying a finite tuple of real coordinates preserves finite
polynomial sign descriptions in the remaining coordinates. -/
theorem HasFinitePolynomialSignDescription.exists_witness [Finite τ] {A : Set ((τ → ℝ) × E)}
    (hA : HasFinitePolynomialSignDescription (fun z => Sum.elim z.1 (coord z.2)) A) :
    HasFinitePolynomialSignDescription coord {x | ∃ y : τ → ℝ, (y, x) ∈ A} := by
  obtain ⟨F, P, hP⟩ := hA
  obtain ⟨G, Q, hQ⟩ := exists_finset_polynomial_sign_formula (fun q : F => q.val) P
  refine ⟨G, Q, fun x => ?_⟩
  change (∃ y : τ → ℝ, (y, x) ∈ A) ↔
    Q (fun q : G => sign (q.val.eval₂ (.id ℝ) (coord x)))
  rw [hQ]
  exact exists_congr fun y => hP (y, x)

variable {μ : Type*} [Fintype μ]
local notation "V" => EuclideanSpace ℝ μ

/-- A nonempty closed set with a finite polynomial sign description has a distance
function whose graph over any sign-described test set also has such a description. -/
theorem HasFinitePolynomialSignDescription.graphOn_infDist {A T : Set V}
    (hA : HasFinitePolynomialSignDescription (fun x : V => (x : μ → ℝ)) A)
    (hT : HasFinitePolynomialSignDescription (fun x : V => (x : μ → ℝ)) T)
    (hc : IsClosed A) (hne : A.Nonempty) :
    HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates
      (T.graphOn (fun x => infDist x A)) := by
  obtain ⟨F, P, hF⟩ := hA
  obtain ⟨G, Q, hQ⟩ := exists_finset_polynomial_sign_formula_isBestApprox
    (fun q : F => q.val) P hF
  let A' : Set ((μ → ℝ) × (V × ℝ)) := {z |
    z.2.1 ∈ T ∧ IsBestApprox A z.2.1 (WithLp.toLp 2 z.1) ∧
      0 ≤ z.2.2 ∧ ‖z.2.1 - WithLp.toLp 2 z.1‖ ^ 2 = z.2.2 ^ 2}
  let coord' (z : (μ → ℝ) × (V × ℝ)) := Sum.elim z.1 (euclideanScalarGraphCoordinates z.2)
  have h₁ : HasFinitePolynomialSignDescription coord' {z | z.2.1 ∈ T} :=
    hT.preimage (a := coord') (f := fun z => z.2.1) (fun i => X (.inr (.inl i))) fun z i => by
      rw [eval_X]; rfl
  have h₂ : HasFinitePolynomialSignDescription coord' {z |
      IsBestApprox A z.2.1 (WithLp.toLp 2 z.1)} := by
    let e : μ ⊕ μ → μ ⊕ (μ ⊕ Unit) := Sum.elim (fun i => .inr (.inl i)) Sum.inl
    apply HasFinitePolynomialSignDescription.of_family (fun q : G => rename e q.val) Q
    intro z
    rw [show (fun q : G => sign ((rename e q.val).eval (coord' z))) =
        (fun q : G => sign (q.val.eval (Sum.elim z.2.1 z.1))) by
      funext q
      rw [eval_rename]
      have he : coord' z ∘ e = Sum.elim (z.2.1 : μ → ℝ) z.1 := by
        funext i
        cases i <;> rfl
      rw [he]]
    exact hQ _ _
  let t : MvPolynomial (μ ⊕ (μ ⊕ Unit)) ℝ := X (.inr (.inr ()))
  let d : MvPolynomial (μ ⊕ (μ ⊕ Unit)) ℝ :=
    (∑ i : μ, (X (.inr (.inl i)) - X (.inl i)) ^ 2) - t ^ 2
  have h₃ : HasFinitePolynomialSignDescription coord' {z |
      0 ≤ z.2.2 ∧ ‖z.2.1 - WithLp.toLp 2 z.1‖ ^ 2 = z.2.2 ^ 2} := by
    apply HasFinitePolynomialSignDescription.of_family
      (fun b : Bool => if b then t else d) (fun s => s true ≠ -1 ∧ s false = 0)
    intro z
    have ht : t.eval (coord' z) = z.2.2 := eval_X _
    have hd : d.eval (coord' z) = ‖z.2.1 - WithLp.toLp 2 z.1‖ ^ 2 - z.2.2 ^ 2 := by
      simp [d, t, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, coord',
        euclideanScalarGraphCoordinates]
    simp only [mem_ofPred_eq, ite_true, Bool.false_eq_true, ite_false, ht, hd, ne_eq,
      sign_eq_neg_one_iff, not_lt, sign_eq_zero_iff, sub_eq_zero]
  have hA' : HasFinitePolynomialSignDescription coord' A' := h₁.inter (h₂.inter h₃)
  convert hA'.exists_witness using 1
  ext z
  rw [mem_graphOn]
  change (z.1 ∈ T ∧ infDist z.1 A = z.2) ↔ ∃ y, (y, z) ∈ A'
  constructor
  · rintro ⟨hz, he⟩
    obtain ⟨p, hp, hdp⟩ := hc.exists_infDist_eq_dist hne z.1
    refine ⟨p, hz, ⟨hp, fun w hw => ?_⟩, he ▸ infDist_nonneg, ?_⟩
    · rw [← dist_eq_norm, ← dist_eq_norm, ← hdp]
      exact infDist_le_dist_of_mem hw
    · rw [← dist_eq_norm, ← hdp, he]
  · rintro ⟨y, hz, ⟨hy, hmin⟩, ht, he⟩
    have hd : infDist z.1 A = dist z.1 (WithLp.toLp 2 y) :=
      le_antisymm (infDist_le_dist_of_mem hy) ((le_infDist hne).mpr fun w hw => by
        simpa only [dist_eq_norm] using hmin w hw)
    exact ⟨hz, hd.trans ((sq_eq_sq₀ dist_nonneg ht).mp (by simpa only [dist_eq_norm] using he))⟩

/-- A nonnegative residual with a polynomial graph and a sign-described closed
zero set has a compact distance power bound. -/
theorem exists_compact_distance_power_comparison_of_polynomial_graphOn {A T : Set V}
    {r : V → ℝ} (hc : IsClosed A) (hne : A.Nonempty)
    (hA : HasFinitePolynomialSignDescription (fun x : V => (x : μ → ℝ)) A)
    (hT : IsCompact T) (hTs : HasFinitePolynomialSignDescription (fun x : V => (x : μ → ℝ)) T)
    (hr : ContinuousOn r T)
    (hrP : HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates (T.graphOn r))
    (hr₀ : ∀ x ∈ T, 0 ≤ r x) (hz : ∀ x ∈ T, r x = 0 → x ∈ A) :
    ∃ ρ > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ x ∈ T, ρ * infDist x A ^ N ≤ r x := by
  obtain ⟨ρ, hρ, N, hN, h⟩ := exists_compact_power_comparison_of_polynomial_graphOn hT hr
    (continuous_infDist_pt A).continuousOn hrP (hA.graphOn_infDist hTs hc hne)
    (fun x hx hrx => infDist_zero_of_mem (hz x hx hrx))
  exact ⟨ρ, hρ, N, hN, fun x hx => by
    simpa only [abs_of_nonneg infDist_nonneg, abs_of_nonneg (hr₀ x hx)] using h x hx⟩

/-- The entire coordinate space is described by an empty family of sign tests. -/
theorem HasFinitePolynomialSignDescription.univ (coord : E → σ → ℝ) :
    HasFinitePolynomialSignDescription coord (univ : Set E) :=
  ⟨∅, fun _ => True, fun _ => iff_of_true (mem_univ _) trivial⟩

/-- A closed Euclidean ball with nonnegative radius has a polynomial sign description. -/
theorem HasFinitePolynomialSignDescription.closedBall (c : V) {R : ℝ} (hR : 0 ≤ R) :
    HasFinitePolynomialSignDescription (fun x : V => (x : μ → ℝ)) (closedBall c R) := by
  apply HasFinitePolynomialSignDescription.of_family (fun _ : Unit =>
    C (R ^ 2) - ∑ k : μ, (X k - C (c k)) ^ 2) (fun s => s () ≠ -1)
  intro x
  rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hR, EuclideanSpace.real_norm_sq_eq]
  simp only [map_sub, eval_C, map_sum, map_pow, eval_X, ne_eq, sign_eq_neg_one_iff,
    not_lt, sub_nonneg, PiLp.sub_apply]

omit [Fintype μ] in
/-- The graph of a polynomial evaluation restricted to a sign-described set. -/
theorem HasFinitePolynomialSignDescription.graphOn_eval {T : Set V}
    (hT : HasFinitePolynomialSignDescription (fun x : V => (x : μ → ℝ)) T)
    (q : MvPolynomial μ ℝ) :
    HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates
      (T.graphOn fun x => q.eval x) := by
  have hA := hT.preimage (a := euclideanScalarGraphCoordinates) (f := Prod.fst)
    (fun i => X (.inl i)) (fun _ _ => eval_X _)
  have hB : HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates
      {z : V × ℝ | q.eval z.1 = z.2} := by
    apply HasFinitePolynomialSignDescription.of_family
      (fun _ : Unit => rename Sum.inl q - X (.inr ())) (fun s => s () = 0)
    intro z
    have he : euclideanScalarGraphCoordinates z ∘ Sum.inl = (z.1 : μ → ℝ) := rfl
    simp only [mem_ofPred_eq, map_sub, eval_rename, he, eval_X, sign_eq_zero_iff, sub_eq_zero]
    rfl
  convert hA.inter hB using 1
  ext z
  simp only [mem_graphOn, mem_inter_iff, mem_preimage, mem_ofPred_eq]

end RealAnalyticGeometry
