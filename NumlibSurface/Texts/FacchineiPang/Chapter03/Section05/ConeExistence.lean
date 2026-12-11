/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.ConeExistence
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section05.Semicopositive

/-!
# Semicopositive product complementarity problems

Strict semicopositivity controls the shifted affine problem and the nonlinear
transaction-cost problem on the nonnegative orthant.
-/

open Bornology Complementarity ConvexAnalysis Set

namespace FacchineiPang.Chapter03

variable {n : ℕ}

local notation "Profile" => EuclideanSpace ℝ (Fin n)

private def orthantBlock (_ : Fin n) : PointedCone ℝ ℝ where
  carrier := Ici 0
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact mem_Ici.mpr (add_nonneg (mem_Ici.mp hx) (mem_Ici.mp hy))
  smul_mem' c x hx := by
    change 0 ≤ (c : ℝ) * x
    exact mul_nonneg c.2 (mem_Ici.mp hx)

/-- **Equation (3.5.4)** of [facchinei2003finite]. Shift the primal variable by
the obstacle vector so the nonlinear complementarity conditions apply to a
nonnegative displacement. -/
def equation_3_5_4 (M : Profile →ₗ[ℝ] Profile) (F : Profile → Profile)
    (Λ q u : Profile) : Prop :=
  IsNonlinearSolution (fun x => q + M (x + Λ) + F (x + Λ)) (u - Λ)

/-- **Proposition 3.5.6** of [facchinei2003finite]. A strictly semicopositive
linear part and a continuous nonnegative nonlinear part give a nonempty
bounded solution set for the shifted nonlinear complementarity problem.
Continuity on the shifted orthant is required for the existence claim. -/
theorem proposition_3_5_6 {M : Profile →ₗ[ℝ] Profile} {F : Profile → Profile}
    (Λ q : Profile) (hM : ProductVI.IsStrictlySemicopositiveOn M (nonnegOrthant (Fin n)))
    (hF : ∀ u, u - Λ ∈ nonnegOrthant (Fin n) → F u ∈ nonnegOrthant (Fin n))
    (hFc : ContinuousOn F {u | u - Λ ∈ nonnegOrthant (Fin n)}) :
    {u | equation_3_5_4 M F Λ q u}.Nonempty ∧
      IsBounded {u | equation_3_5_4 M F Λ q u} := by
  let K := ProductVI.feasibleCone (orthantBlock (n := n))
  let H (x : Profile) := F (x + Λ)
  have hK : (K : Set Profile) = nonnegOrthant (Fin n) := by
    ext x
    simp [K, ProductVI.feasibleCone, ProductVI.feasible, orthantBlock, nonnegOrthant]
  have hHc : ContinuousOn H (K : Set Profile) :=
    hFc.comp (continuous_id.add continuous_const).continuousOn fun x hx => by
      simpa only [mem_ofPred_eq, add_sub_cancel_right, hK] using hx
  have hH (x : Profile) (hx : x ∈ (K : Set Profile)) (i : Fin n) :
      0 ≤ inner ℝ (H x i) (x i) := by
    have hn := hF (x + Λ) (by simpa only [add_sub_cancel_right, hK] using hx)
    exact mul_nonneg ((hK ▸ hx) i) (hn i)
  have hM' : ProductVI.IsStrictlySemicopositiveOn M (K : Set Profile) := by
    rwa [hK]
  have hcl (i : Fin n) : IsClosed (orthantBlock i : Set ℝ) := by
    change IsClosed (Ici (0 : ℝ))
    exact isClosed_Ici
  obtain ⟨hne, hc⟩ := hM'.compact_nonempty_solutions hcl (q + M Λ) hHc hH
  let S := {x | IsVariationalInequalitySolution (fun y => (q + M Λ) + M y + H y)
    0 0 (K : Set Profile) x}
  have hvi (x : Profile) :
      x ∈ S ↔ IsNonlinearSolution (fun y => q + M (y + Λ) + F (y + Λ)) x := by
    have he : (fun y => (q + M Λ) + M y + H y) =
        fun y => q + M (y + Λ) + F (y + Λ) := by
      funext y
      simp only [H, M.map_add]
      abel
    simpa only [S, mem_ofPred_eq, he, IsNonlinearSolution, ← hK] using
      (isVariationalInequalitySolution_iff (F := fun y => q + M (y + Λ) + F (y + Λ))
        (isCone_coe_pointedCone K) K.zero_mem (x := x))
  have hsol : {u | equation_3_5_4 M F Λ q u} = (fun x => x + Λ) '' S := by
    ext u
    constructor
    · intro hu
      exact ⟨u - Λ, (hvi _).mpr hu, sub_add_cancel _ _⟩
    · rintro ⟨x, hx, rfl⟩
      simpa only [mem_ofPred_eq, equation_3_5_4, add_sub_cancel_right] using (hvi x).mp hx
  rw [hsol]
  exact ⟨hne.image _, (hc.image (continuous_id.add continuous_const)).isBounded⟩

/-- A nonnegative discontinuous transaction term can eliminate all solutions,
even in one dimension with identity linear part and zero obstacle. -/
theorem proposition_3_5_6_counterexample :
    ∃ (M : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (q : EuclideanSpace ℝ (Fin 1)),
      ProductVI.IsStrictlySemicopositiveOn M (nonnegOrthant (Fin 1)) ∧
      (∀ u, F u ∈ nonnegOrthant (Fin 1)) ∧
      ¬ ∃ u, equation_3_5_4 M F 0 q u := by
  let F (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 fun _ => if x 0 = 0 then 0 else 2
  let q : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => -1
  refine ⟨LinearMap.id, F, q, ?_, ?_, ?_⟩
  · intro x hx hx0
    have hn : x 0 ≠ 0 := by
      intro he
      apply hx0
      ext i
      fin_cases i
      exact he
    exact ⟨0, real_inner_self_pos.mpr hn⟩
  · intro u i
    change 0 ≤ if u 0 = 0 then (0 : ℝ) else 2
    split <;> norm_num
  · rintro ⟨u, hu⟩
    have h := (isNonlinearSolution_iff.mp hu) (0 : Fin 1)
    simp only [add_zero, sub_zero, LinearMap.id_apply, PiLp.add_apply] at h
    change 0 ≤ u 0 ∧ 0 ≤ -1 + u 0 + (if u 0 = 0 then 0 else 2) ∧
      u 0 * (-1 + u 0 + (if u 0 = 0 then 0 else 2)) = 0 at h
    by_cases h0 : u 0 = 0
    · norm_num [h0] at h
    · simp only [h0, ite_false] at h
      rcases mul_eq_zero.mp h.2.2 with h' | h'
      · exact h0 h'
      · linarith only [h.1, h']

/-- **Corollary 3.5.3(a–c)** of [facchinei2003finite]. Strict semicopositivity
implies semicopositivity with a trivial kernel and closed affine range.
These three properties imply a nonempty bounded solution set for every
vector shift. -/
theorem corollary_3_5_3 {N : ℕ} {d : Fin N → ℕ}
    {K : ∀ i : Fin N, PointedCone ℝ (EuclideanSpace ℝ (Fin (d i)))}
    (hcl : ∀ i, IsClosed (K i : Set (EuclideanSpace ℝ (Fin (d i)))))
    (M : PiLp 2 (fun i => EuclideanSpace ℝ (Fin (d i))) →ₗ[ℝ]
      PiLp 2 (fun i => EuclideanSpace ℝ (Fin (d i)))) :
    let D := (ProductVI.feasibleCone K : Set (PiLp 2 (fun i => EuclideanSpace ℝ (Fin (d i)))))
    let a := ProductVI.IsStrictlySemicopositiveOn M D
    let b := ProductVI.IsSemicopositiveOn M D ∧ AffineVI.IsRZero D M ∧
      IsClosed (AffineVI.range D M)
    let c := ∀ q, let S := {x | IsSolution D (fun y => q + M y) x}
      S.Nonempty ∧ IsBounded S
    (a → b) ∧ (b → c) := by
  dsimp only
  have hVI (F : _ → _) (x : _) :=
    isVariationalInequalitySolution_iff (F := F) (x := x)
      (isCone_coe_pointedCone (ProductVI.feasibleCone K)) (ProductVI.feasibleCone K).zero_mem
  constructor
  · intro h
    refine ⟨h.isSemicopositiveOn, h.isRZero hcl, ?_⟩
    have hr : AffineVI.range (ProductVI.feasibleCone K : Set _) M = univ := by
      apply eq_univ_of_forall
      intro q
      obtain ⟨x, hx⟩ := (h.compact_nonempty_solutions hcl q (H := fun _ => 0)
        continuousOn_const (fun _ _ _ => by simp)).1
      refine ⟨x, ?_⟩
      change IsVariationalInequalitySolution (fun y => q + M y) 0 0
        (ProductVI.feasible fun i => (K i : Set (EuclideanSpace ℝ (Fin (d i))))) x
      simpa only [mem_ofPred_eq, add_zero] using hx
    rw [hr]
    exact isClosed_univ
  · rintro ⟨h, hR, hRc⟩ q
    have hS : {x | IsSolution (ProductVI.feasibleCone K : Set _) (fun y => q + M y) x} =
        {x | IsVariationalInequalitySolution (fun y => q + M y) 0 0
          (ProductVI.feasibleCone K : Set _) x} :=
      Set.ext fun x => (hVI _ x).symm
    rw [hS]
    exact h.nonempty_bounded_solutions_of_isRZero_of_isClosed_range hcl hR hRc q

end FacchineiPang.Chapter03
