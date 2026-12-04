/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Algebra.MvPolynomial.SignElimination
import Numlib.Analysis.Analytic.QuadraticProjection
import Numlib.Analysis.InnerProductSpace.Projection.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Nearest points to semialgebraic feasible sets
-/

open Set SignType

namespace RealAnalyticGeometry

variable {κ ι : Type*} [Fintype κ] [Finite ι]

/-- A finite polynomial sign formula in globally analytic coordinates
defines a semianalytic set. -/
theorem isSemianalytic_polynomial_sign_formula
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : Type*} (v : σ → E → ℝ) (hv : ∀ i, AnalyticOnNhd ℝ (v i) univ)
    (p : ι → MvPolynomial σ ℝ) (Q : (ι → SignType) → Prop) :
    IsSemianalytic {z | Q (fun i => sign ((p i).eval (fun j => v j z)))} := by
  have hU : IsSemianalytic (univ : Set E) := by
    simpa using isSemianalytic_setOf_eq
      (analyticOnNhd_const (v := (0 : ℝ)) (s := (univ : Set E)))
      (analyticOnNhd_const (v := (0 : ℝ)))
  have h (r : MvPolynomial σ ℝ) :
      AnalyticOnNhd ℝ (fun z => r.eval (fun j => v j z)) (univ : Set E) := by
    induction r using MvPolynomial.induction_on with
    | C r => simpa using (analyticOnNhd_const (v := r) (s := (univ : Set E)))
    | add r s hr hs => simpa only [map_add, Pi.add_def] using hr.add hs
    | mul_X r j hr => simpa only [map_mul, MvPolynomial.eval_X, Pi.mul_def] using hr.mul (hv j)
  simpa only [univ_inter] using isSemianalytic_closed_set_of_sign_tests
    (q := fun i z => (p i).eval (fun j => v j z)) isClosed_univ hU (fun i => h (p i))
    (P := fun z => Q (fun i => sign ((p i).eval (fun j => v j z))))
    (fun x _ y _ hxy => by rw [funext hxy])

/-- The nearest-point relation of a set with a finite polynomial sign
description also has a finite polynomial sign description. -/
theorem exists_finset_polynomial_sign_formula_isBestApprox
    {S : Set (EuclideanSpace ℝ κ)} (q : ι → MvPolynomial κ ℝ)
    (P : (ι → SignType) → Prop)
    (hS : ∀ w : EuclideanSpace ℝ κ, w ∈ S ↔ P (fun i => sign ((q i).eval w))) :
    ∃ (T : Finset (MvPolynomial (κ ⊕ κ) ℝ)) (Q : (T → SignType) → Prop),
      ∀ z p : EuclideanSpace ℝ κ, IsBestApprox S z p ↔
        Q (fun c : T => sign (c.val.eval (Sum.elim z p))) := by
  classical
  let := Fintype.ofFinite ι
  let D : MvPolynomial (κ ⊕ (κ ⊕ κ)) ℝ :=
    ∑ k : κ, (MvPolynomial.X (.inr (.inl k)) - MvPolynomial.X (.inr (.inr k))) ^ 2 -
      ∑ k : κ, (MvPolynomial.X (.inr (.inl k)) - MvPolynomial.X (.inl k)) ^ 2
  let r (i : Option ι) : MvPolynomial (κ ⊕ (κ ⊕ κ)) ℝ :=
    i.elim D (fun j => MvPolynomial.rename Sum.inl (q j))
  let P' (s : Option ι → SignType) := s none = 1 ∧ P (fun i => s (some i))
  obtain ⟨F, R, hF⟩ := MvPolynomial.exists_finset_polynomial_sign_formula r P'
  have heval (z p w : EuclideanSpace ℝ κ) :
      P' (fun i => sign ((r i).eval (Sum.elim w (Sum.elim z p)))) ↔
        w ∈ S ∧ ‖z - w‖ < ‖z - p‖ := by
    simp only [P', r, Option.elim_none, Option.elim_some, MvPolynomial.eval_rename]
    have hD : D.eval (Sum.elim w (Sum.elim z p)) = ‖z - p‖ ^ 2 - ‖z - w‖ ^ 2 := by
      simp [D, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
    rw [hD, sign_eq_one_iff, sub_pos, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hcomp : Sum.elim w (Sum.elim z p) ∘ Sum.inl = (w : κ → ℝ) := rfl
    rw [hcomp, ← hS w, and_comm]
  have hclose (z p : EuclideanSpace ℝ κ) :
      R (fun c : F => sign (c.val.eval (Sum.elim z p))) ↔
        ∃ w : EuclideanSpace ℝ κ, w ∈ S ∧ ‖z - w‖ < ‖z - p‖ := by
    rw [show R (fun c : F => sign (c.val.eval (Sum.elim z p))) ↔
        ∃ y : κ → ℝ, P' (fun i => sign ((r i).eval (Sum.elim y (Sum.elim z p))))
      from hF (RingHom.id ℝ) (Sum.elim z p)]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨WithLp.toLp 2 y, (heval z p (WithLp.toLp 2 y)).mp hy⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, (heval z p w).mpr hw⟩
  let q' (i : ι) : MvPolynomial (κ ⊕ κ) ℝ := MvPolynomial.rename Sum.inr (q i)
  let G := Finset.univ.image q'
  have hG (i : ι) : q' i ∈ F ∪ G :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hinc (c : F) : c.val ∈ F ∪ G := Finset.mem_union_left _ c.property
  let Q (s : (F ∪ G : Finset (MvPolynomial (κ ⊕ κ) ℝ)) → SignType) :=
    P (fun i => s ⟨q' i, hG i⟩) ∧ ¬ R (fun c : F => s ⟨c.val, hinc c⟩)
  refine ⟨F ∪ G, Q, fun z p => ?_⟩
  change IsBestApprox S z p ↔ P (fun i => sign ((q' i).eval (Sum.elim z p))) ∧
    ¬ R (fun c : F => sign (c.val.eval (Sum.elim z p)))
  have hcomp : Sum.elim z p ∘ Sum.inr = (p : κ → ℝ) := rfl
  simp only [q', MvPolynomial.eval_rename, hcomp]
  rw [← hS p, hclose, IsBestApprox, not_exists]
  simp only [not_and, not_lt]

/-- The nearest-point relation of an arbitrary set with a finite
polynomial sign description is semianalytic. This includes closed
nonconvex sets and all their nearest-point pairs. -/
theorem isSemianalytic_setOf_isBestApprox_of_polynomial_signs
    {S : Set (EuclideanSpace ℝ κ)} (q : ι → MvPolynomial κ ℝ)
    (P : (ι → SignType) → Prop)
    (hS : ∀ w : EuclideanSpace ℝ κ, w ∈ S ↔ P (fun i => sign ((q i).eval w))) :
    IsSemianalytic {v : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ | IsBestApprox S v.1 v.2} := by
  classical
  obtain ⟨T, Q, hQ⟩ := exists_finset_polynomial_sign_formula_isBestApprox q P hS
  let v (j : κ ⊕ κ) (z : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ) : ℝ :=
    Sum.elim z.1 z.2 j
  have hv : ∀ j, AnalyticOnNhd ℝ (v j) univ := by
    rintro (j | j)
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).analyticOnNhd univ).comp
        analyticOnNhd_fst (mapsTo_univ _ _)
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).analyticOnNhd univ).comp
        analyticOnNhd_snd (mapsTo_univ _ _)
  convert isSemianalytic_polynomial_sign_formula v hv (fun c : T => c.val) Q using 1
  exact Set.ext fun z => hQ z.1 z.2

/-- The Euclidean projector onto a nonempty closed convex set with a
finite polynomial sign description has a semianalytic graph. -/
theorem isSemianalytic_graph_bestApprox_of_polynomial_signs
    {S : Set (EuclideanSpace ℝ κ)} (hne : S.Nonempty) (hcl : IsClosed S) (hcv : Convex ℝ S)
    (q : ι → MvPolynomial κ ℝ) (P : (ι → SignType) → Prop)
    (hS : ∀ w : EuclideanSpace ℝ κ, w ∈ S ↔ P (fun i => sign ((q i).eval w))) :
    IsSemianalytic (range (fun z ↦ (z, bestApprox S z))) := by
  have he : range (fun z ↦ (z, bestApprox S z)) = {v | IsBestApprox S v.1 v.2} := by
    ext v
    constructor
    · rintro ⟨z, rfl⟩
      exact isBestApprox_bestApprox_of_isClosed hne hcl hcv z
    · intro hv
      exact ⟨v.1, Prod.ext rfl (hv.bestApprox_eq hcv)⟩
  rw [he]
  exact isSemianalytic_setOf_isBestApprox_of_polynomial_signs q P hS

end RealAnalyticGeometry
