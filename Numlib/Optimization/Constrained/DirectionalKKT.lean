/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Polyhedral

/-!
# KKT pairs for the affine VI on a directional critical set
-/

open Set
open scoped RealInnerProductSpace

namespace Constrained

variable {E α β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Fintype β]

/-- Derivative multipliers at positive base multipliers are free. Those
at weakly active inequalities are nonnegative and complementary to the
linearized slack. Inactive constraints have been omitted. -/
def IsDirectionalVIKKTPoint (F : E → E) (a : α → E) (b : β → E)
    (r : α → ℝ) (s : β → ℝ) (v : E) (μ : α → ℝ) (ell : β → ℝ) : Prop :=
  (∀ i, ⟪v, a i⟫ + r i = 0) ∧
  (∀ j, 0 ≤ ell j ∧ ⟪v, b j⟫ + s j ≤ 0 ∧ ell j * (⟪v, b j⟫ + s j) = 0) ∧
    F v + ∑ i, μ i • a i + ∑ j, ell j • b j = 0

omit [FiniteDimensional ℝ E] in
private theorem directionalVIKKT_mem_eq {F : E → E} {a : α → E} {b : β → E}
    {r : α → ℝ} {s : β → ℝ} {v : E} {μ : α → ℝ} {ell : β → ℝ} :
    IsDirectionalVIKKTPoint F a b r s v μ ell ↔
      (∀ j, ⟪v, b j⟫ ≤ -s j) ∧ (∀ i, ⟪v, a i⟫ = -r i) ∧
        (∀ j, 0 ≤ ell j) ∧ (0 = F v + ∑ i, μ i • a i + ∑ j, ell j • b j) ∧
        ∀ j, ell j * (-s j - ⟪v, b j⟫) = 0 := by
  have h (j : β) : ell j * (⟪v, b j⟫ + s j) = 0 ↔
      ell j * (-s j - ⟪v, b j⟫) = 0 := by
    rw [show -s j - ⟪v, b j⟫ = -(⟪v, b j⟫ + s j) by ring, mul_neg, neg_eq_zero]
  constructor
  · rintro ⟨he, hi, hstat⟩
    refine ⟨fun j => ?_, fun i => ?_, fun j => (hi j).1, hstat.symm,
      fun j => (h j).mp (hi j).2.2⟩
    · linarith [(hi j).2.1]
    · linarith [he i]
  · rintro ⟨hi, he, hnon, hstat, hc⟩
    refine ⟨fun i => ?_, fun j => ⟨hnon j, ?_, (h j).mpr (hc j)⟩, hstat.symm⟩
    · linarith [he i]
    · linarith [hi j]

/-- The KKT equations characterize a solution on a directional critical
set, with equality rows for the positive multipliers. -/
theorem isVariationalInequalitySolution_iff_exists_directionalKKT
    (F : E → E) (a : α → E) (b : β → E) (r : α → ℝ) (s : β → ℝ) (v : E) :
    IsVariationalInequalitySolution F 0 0
      {z | (∀ i, ⟪z, a i⟫ + r i = 0) ∧ ∀ j, ⟪z, b j⟫ + s j ≤ 0} v ↔
      ∃ (μ : α → ℝ) (ell : β → ℝ), IsDirectionalVIKKTPoint F a b r s v μ ell := by
  have he : {z : E | (∀ i, ⟪z, a i⟫ + r i = 0) ∧ ∀ j, ⟪z, b j⟫ + s j ≤ 0} =
      {z | (∀ j, ⟪z, b j⟫ ≤ -s j) ∧ ∀ i, ⟪z, a i⟫ = -r i} := by
    ext z
    simp only [mem_ofPred_eq, add_eq_zero_iff_eq_neg, and_comm]
    refine and_congr_right fun _ => forall_congr' fun j => ?_
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  rw [he, isVariationalInequalitySolution_zero_zero_iff_exists_polyhedral_multipliers]
  constructor
  · rintro ⟨hb, ha, ell, μ, hnon, hstat, hc⟩
    exact ⟨μ, ell, directionalVIKKT_mem_eq.mpr ⟨hb, ha, hnon, hstat, hc⟩⟩
  · rintro ⟨μ, ell, h⟩
    obtain ⟨hb, ha, hnon, hstat, hc⟩ := directionalVIKKT_mem_eq.mp h
    exact ⟨hb, ha, ell, μ, hnon, hstat, hc⟩

/-- Under independence of all active gradients, a unique solution of the
directional affine VI determines a unique primal-dual KKT pair. -/
theorem existsUnique_directionalKKT_of_existsUnique_vi
    (F : E → E) (a : α → E) (b : β → E) (r : α → ℝ) (s : β → ℝ)
    (hind : LinearIndependent ℝ (Sum.elim a b))
    (hVI : ∃! v, IsVariationalInequalitySolution F 0 0
      {z | (∀ i, ⟪z, a i⟫ + r i = 0) ∧ ∀ j, ⟪z, b j⟫ + s j ≤ 0} v) :
    ∃! z : E × (α → ℝ) × (β → ℝ), IsDirectionalVIKKTPoint F a b r s z.1 z.2.1 z.2.2 := by
  obtain ⟨v, hv, huniq⟩ := hVI
  obtain ⟨μ, ell, hvK⟩ := (isVariationalInequalitySolution_iff_exists_directionalKKT
    F a b r s v).mp hv
  refine ⟨(v, μ, ell), hvK, ?_⟩
  rintro ⟨w, ν, l⟩ hw
  have hwK : IsDirectionalVIKKTPoint F a b r s w ν l := hw
  have he := huniq w ((isVariationalInequalitySolution_iff_exists_directionalKKT
    F a b r s w).mpr ⟨ν, l, hwK⟩)
  subst w
  let δ := Sum.elim (fun i => ν i - μ i) (fun j => l j - ell j)
  have h₀ : (∑ i, ν i • a i) + (∑ j, l j • b j) =
      (∑ i, μ i • a i) + (∑ j, ell j • b j) := by
    have hn := hwK.2.2
    have hm := hvK.2.2
    rw [add_assoc] at hn hm
    exact add_left_cancel (hn.trans hm.symm)
  have hδ : ∑ i, δ i • Sum.elim a b i = 0 := by
    simp only [δ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_smul,
      Finset.sum_sub_distrib, sub_add_sub_comm, h₀, sub_self]
  have h := Fintype.linearIndependent_iff.mp hind δ hδ
  exact Prod.ext rfl (Prod.ext (funext fun i => sub_eq_zero.mp (h (Sum.inl i)))
    (funext fun j => sub_eq_zero.mp (h (Sum.inr j))))

end Constrained
