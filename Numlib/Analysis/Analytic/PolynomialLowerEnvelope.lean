/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.Polynomial
import Numlib.Algebra.MvPolynomial.SignElimination
import Numlib.Analysis.Analytic.QuadraticProjection
import Numlib.Analysis.Analytic.ThinLowerEnvelope

/-!
# Polynomial descriptions of compact comparison lower envelopes
-/

open MvPolynomial Set SignType

namespace RealAnalyticGeometry

/-- Membership is determined by a finite family of real polynomial signs in the
specified coordinates. The accepting sign patterns may be arbitrary. -/
def HasFinitePolynomialSignDescription {E ι : Type*} (coord : E → ι → ℝ) (S : Set E) : Prop :=
  ∃ (F : Finset (MvPolynomial ι ℝ)) (P : (F → SignType) → Prop),
    ∀ x, x ∈ S ↔ P (fun q => sign (eval (coord x) q.val))

variable {E ι : Type*} {coord : E → ι → ℝ} {S T : Set E}

/-- The intersection uses the union of the two families of tests. -/
theorem HasFinitePolynomialSignDescription.inter (hS : HasFinitePolynomialSignDescription coord S)
    (hT : HasFinitePolynomialSignDescription coord T) :
    HasFinitePolynomialSignDescription coord (S ∩ T) := by
  classical
  obtain ⟨F, P, hP⟩ := hS
  obtain ⟨G, Q, hQ⟩ := hT
  refine ⟨F ∪ G, fun s => P (fun q => s ⟨q.val, Finset.mem_union_left G q.property⟩) ∧
    Q (fun q => s ⟨q.val, Finset.mem_union_right F q.property⟩), fun x => ?_⟩
  exact and_congr (hP x) (hQ x)

/-- The complement uses the opposite accepting sign patterns. -/
theorem HasFinitePolynomialSignDescription.compl (hS : HasFinitePolynomialSignDescription coord S) :
    HasFinitePolynomialSignDescription coord Sᶜ := by
  obtain ⟨F, P, hP⟩ := hS
  exact ⟨F, fun s => ¬P s, fun x => not_congr (hP x)⟩

/-- Finite polynomial sign conditions in analytic coordinates give semianalytic sets. -/
theorem HasFinitePolynomialSignDescription.isSemianalytic [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hS : HasFinitePolynomialSignDescription coord S)
    (hcoord : ∀ i, AnalyticOnNhd ℝ (fun x => coord x i) univ) : IsSemianalytic S := by
  obtain ⟨F, P, hP⟩ := hS
  have hU : IsSemianalytic (univ : Set E) := by
    simpa only [le_refl, ofPred_true] using
      (isSemianalytic_setOf_le (analyticOnNhd_const (v := (0 : ℝ)))
        (analyticOnNhd_const (v := (0 : ℝ))) : IsSemianalytic {x : E | (0 : ℝ) ≤ 0})
  have htest (q : F) : AnalyticOnNhd ℝ (fun x => eval (coord x) q.val) univ := by
    simpa only [aeval_def, Algebra.algebraMap_self, eval, coe_eval₂Hom] using
      AnalyticOnNhd.aeval_mvPolynomial hcoord q.val
  simpa only [univ_inter, ofPred_mem_eq] using
    isSemianalytic_closed_set_of_sign_tests (T := univ) (P := fun x => x ∈ S)
      isClosed_univ hU htest (fun x _ y _ hxy =>
        (hP x).trans ((congrArg P (funext hxy)).to_iff.trans (hP y).symm))

variable {μ : Type*}

local notation "V" => EuclideanSpace ℝ μ
/-- Coordinates on a Euclidean scalar graph, indexed by the original coordinates and
one additional scalar coordinate. -/
def euclideanScalarGraphCoordinates (z : V × ℝ) : μ ⊕ Unit → ℝ :=
  Sum.elim (fun j => z.1 j) (fun _ => z.2)

/-- Coordinates on a comparison plane, indexed by `true` for the first coordinate
and `false` for the second. -/
def comparisonPlaneCoordinates (p : ℝ × ℝ) (b : Bool) : ℝ := if b then p.1 else p.2

private theorem hasFinitePolynomialSignDescription_absoluteGraph_comparison
    [Finite μ] {S : Set V} {f g : V → ℝ}
    (hf : HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates (S.graphOn f))
    (hg : HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates (S.graphOn g))
    (s : SignType) :
    HasFinitePolynomialSignDescription comparisonPlaneCoordinates
      {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ∃ x ∈ S, |g x| = p.1 ∧ sign (f x ^ 2 - p.2 ^ 2) = s} := by
  obtain ⟨F, P, hP⟩ := hf
  obtain ⟨G, Q, hQ⟩ := hg
  let κ := μ ⊕ Bool
  let graphVar (b : Bool) : μ ⊕ Unit → κ ⊕ Bool :=
    Sum.elim (fun j => .inl (.inl j)) (fun _ => .inl (.inr b))
  let qTest (i : (F ⊕ G) ⊕ (Bool ⊕ Bool)) : MvPolynomial (κ ⊕ Bool) ℝ :=
    i.elim (Sum.elim (fun q => rename (graphVar false) q.val)
      (fun q => rename (graphVar true) q.val))
      (Sum.elim (fun b => X (.inr b)) (fun b => X (.inl (.inr b)) ^ 2 - X (.inr b) ^ 2))
  let accept (a : (F ⊕ G) ⊕ (Bool ⊕ Bool) → SignType) : Prop :=
    P (fun q => a (.inl (.inl q))) ∧ Q (fun q => a (.inl (.inr q))) ∧
      (a (.inr (.inl true)) ≠ -1 ∧ a (.inr (.inl false)) ≠ -1) ∧
      a (.inr (.inr true)) = 0 ∧ a (.inr (.inr false)) = s
  obtain ⟨H, R, hR⟩ := exists_finset_polynomial_sign_formula qTest accept
  refine ⟨H, R, fun p => ?_⟩
  rw [show (fun q : H => sign (eval (comparisonPlaneCoordinates p) q.val)) =
      (fun q : H => sign (q.val.eval₂ (RingHom.id ℝ) (comparisonPlaneCoordinates p))) from rfl,
    hR]
  have hgraph (y : κ → ℝ) (b : Bool) (q : MvPolynomial (μ ⊕ Unit) ℝ) :
      (rename (graphVar b) q).eval₂ (RingHom.id ℝ) (Sum.elim y (comparisonPlaneCoordinates p)) =
        eval (euclideanScalarGraphCoordinates (WithLp.toLp 2 (y ∘ Sum.inl), y (.inr b))) q := by
    rw [eval₂_rename]
    congr 1
    funext j
    cases j <;> rfl
  have htests (y : κ → ℝ) :
      accept (fun i =>
        sign ((qTest i).eval₂ (RingHom.id ℝ) (Sum.elim y (comparisonPlaneCoordinates p)))) ↔
        (WithLp.toLp 2 (y ∘ Sum.inl), y (.inr false)) ∈ S.graphOn f ∧
        (WithLp.toLp 2 (y ∘ Sum.inl), y (.inr true)) ∈ S.graphOn g ∧
        (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ y (.inr true) ^ 2 = p.1 ^ 2 ∧
        sign (y (.inr false) ^ 2 - p.2 ^ 2) = s := by
    rw [hP, hQ]
    have hsub (a b : MvPolynomial (κ ⊕ Bool) ℝ) :
        (a - b).eval₂ (RingHom.id ℝ) (Sum.elim y (comparisonPlaneCoordinates p)) =
          a.eval₂ (RingHom.id ℝ) (Sum.elim y (comparisonPlaneCoordinates p)) -
          b.eval₂ (RingHom.id ℝ) (Sum.elim y (comparisonPlaneCoordinates p)) :=
      map_sub (eval₂Hom _ _) a b
    simp only [accept, qTest, Sum.elim_inl, Sum.elim_inr, hgraph, eval₂_X, hsub, eval₂_pow,
      comparisonPlaneCoordinates, Bool.false_eq_true, ite_false, ite_true, ne_eq,
      sign_eq_neg_one_iff, not_lt, sign_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro ⟨hp₁, hp₂, x, hx, hgx, hfx⟩
    let y : κ → ℝ := Sum.elim (fun j => x j) (fun b => if b then g x else f x)
    refine ⟨y, (htests y).mpr ⟨?_, ?_, ⟨hp₁, hp₂⟩, ?_, hfx⟩⟩
    · exact mem_graphOn.mpr ⟨hx, rfl⟩
    · exact mem_graphOn.mpr ⟨hx, rfl⟩
    · change g x ^ 2 = p.1 ^ 2
      rw [← sq_abs, hgx]
  · rintro ⟨y, hy⟩
    obtain ⟨⟨hx, hfy⟩, ⟨-, hgy⟩, ⟨hp₁, hp₂⟩, hsq, hsign⟩ := by
      simpa only [mem_graphOn] using (htests y).mp hy
    refine ⟨hp₁, hp₂, WithLp.toLp 2 (y ∘ Sum.inl), hx, ?_, ?_⟩
    · apply (sq_eq_sq₀ (abs_nonneg _) hp₁).mp
      rw [sq_abs, hgy]
      exact hsq
    · rwa [hfy]

/-- The planar lower envelope of two scalar graphs given by finite polynomial sign
conditions also has a finite polynomial sign description. -/
theorem hasFinitePolynomialSignDescription_powerComparisonLowerEnvelope
    [Finite μ] {S : Set V} {f g : V → ℝ}
    (hf : HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates (S.graphOn f))
    (hg : HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates (S.graphOn g)) :
    HasFinitePolynomialSignDescription comparisonPlaneCoordinates
      (powerComparisonLowerEnvelope S f g) := by
  let attained := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    ∃ x ∈ S, |g x| = p.1 ∧ sign (f x ^ 2 - p.2 ^ 2) = 0}
  let lower := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    ∃ x ∈ S, |g x| = p.1 ∧ sign (f x ^ 2 - p.2 ^ 2) = -1}
  have he : powerComparisonLowerEnvelope S f g = attained ∩ lowerᶜ := by
    ext p
    constructor
    · rintro ⟨x, hx, hgx, hfx, hmin⟩
      have h₁ : 0 ≤ p.1 := hgx ▸ abs_nonneg _
      have h₂ : 0 ≤ p.2 := hfx ▸ abs_nonneg _
      refine ⟨⟨h₁, h₂, x, hx, hgx, ?_⟩, ?_⟩
      · rw [sign_eq_zero_iff, sub_eq_zero, ← sq_abs, hfx]
      · rintro ⟨-, -, y, hy, hgy, hsign⟩
        apply (hmin y hy hgy).not_gt
        apply (sq_lt_sq₀ (abs_nonneg _) h₂).mp
        simpa only [sq_abs, sign_eq_neg_one_iff, sub_neg] using hsign
    · rintro ⟨⟨h₁, h₂, x, hx, hgx, hsign⟩, hmin⟩
      refine ⟨x, hx, hgx, ?_, fun y hy hgy => ?_⟩
      · apply (sq_eq_sq₀ (abs_nonneg _) h₂).mp
        simpa only [sq_abs, sign_eq_zero_iff, sub_eq_zero] using hsign
      · apply le_of_not_gt
        intro hlt
        apply hmin
        refine ⟨h₁, h₂, y, hy, hgy, ?_⟩
        rw [sign_eq_neg_one_iff, sub_neg, ← sq_abs]
        exact (sq_lt_sq₀ (abs_nonneg _) h₂).mpr hlt
  rw [he]
  exact (hasFinitePolynomialSignDescription_absoluteGraph_comparison hf hg 0).inter
    (hasFinitePolynomialSignDescription_absoluteGraph_comparison hf hg (-1)).compl

/-- Compact continuous scalar functions whose graphs have finite polynomial sign descriptions
satisfy a power comparison if the zero set of the first function is contained in the second. -/
theorem exists_compact_power_comparison_of_polynomial_graphOn
    [Finite μ] {S : Set V} {f g : V → ℝ} (hS : IsCompact S)
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hfP : HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates (S.graphOn f))
    (hgP : HasFinitePolynomialSignDescription euclideanScalarGraphCoordinates (S.graphOn g))
    (hz : ∀ x ∈ S, f x = 0 → g x = 0) :
    ∃ ρ > (0 : ℝ), ∃ n : ℕ, 0 < n ∧ ∀ x ∈ S, ρ * |g x| ^ n ≤ |f x| := by
  apply exists_compact_power_comparison_of_semianalytic_lowerEnvelope hS hf hg hz
  refine (hasFinitePolynomialSignDescription_powerComparisonLowerEnvelope hfP hgP).isSemianalytic ?_
  intro b
  cases b
  · exact analyticOnNhd_snd
  · exact analyticOnNhd_fst

end RealAnalyticGeometry
