/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Polynomial.SignCells
import Mathlib.Data.Finset.Max

/-!
# Sections and sectors defined by finitely many polynomial root barriers
-/

open Polynomial Set SignType

namespace RealAnalyticGeometry

private theorem exists_adjacent_barriers {n : ℕ} (b : Fin n → ℝ) {l u y : ℝ}
    (hl : l ∈ range b) (hu : u ∈ range b) (hly : l < y) (hyu : y < u)
    (hy : y ∉ range b) :
    ∃ i j : Fin n, b i < y ∧ y < b j ∧
      ∀ k : Fin n, b k ≤ b i ∨ b j ≤ b k := by
  classical
  let L := (Finset.univ.filter fun i => b i < y).image b
  let U := (Finset.univ.filter fun i => y < b i).image b
  have hL : L.Nonempty := by
    obtain ⟨i, rfl⟩ := hl
    exact ⟨b i, Finset.mem_image.mpr ⟨i, by simp [hly], rfl⟩⟩
  have hU : U.Nonempty := by
    obtain ⟨j, rfl⟩ := hu
    exact ⟨b j, Finset.mem_image.mpr ⟨j, by simp [hyu], rfl⟩⟩
  obtain ⟨i, hi, hei⟩ := Finset.mem_image.mp (L.max'_mem hL)
  obtain ⟨j, hj, hej⟩ := Finset.mem_image.mp (U.min'_mem hU)
  refine ⟨i, j, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2, fun k => ?_⟩
  rcases lt_or_gt_of_ne (fun he => hy ⟨k, he⟩) with h | h
  · exact Or.inl (hei ▸ Finset.le_max' L _ (Finset.mem_image.mpr ⟨k, by simp [h], rfl⟩))
  · exact Or.inr (hej ▸ Finset.min'_le U _ (Finset.mem_image.mpr ⟨k, by simp [h], rfl⟩))

/-- A bounded set defined by polynomial signs is a finite union of sections
at the barriers and open sectors between adjacent distinct barrier values.
It suffices that the barriers contain all the real roots and both endpoints. -/
theorem eq_sections_union_sectors_of_bounded_polynomial_signs
    {X ι : Type*} {T : Set X} {n : ℕ} (p : ι → X → ℝ[X]) (b : X → Fin n → ℝ)
    (l u : ℝ) (P : (ι → SignType) → Prop)
    (hroot : ∀ i x, x ∈ T → ∀ y, (p i x).eval y = 0 → y ∈ range (b x))
    (hend : ∀ x ∈ T, l ∈ range (b x) ∧ u ∈ range (b x))
    (hbounded : ∀ x ∈ T, ∀ y, P (fun i => sign ((p i x).eval y)) → y ∈ Ioo l u) :
    let accept (x : X) (y : ℝ) := P (fun i => sign ((p i x).eval y))
    let G (i : Fin n) := {x ∈ T | accept x (b x i)}
    let B (i j : Fin n) := {x ∈ T | b x i < b x j ∧
      (∀ k : Fin n, b x k ≤ b x i ∨ b x j ≤ b x k) ∧ accept x ((b x i + b x j) / 2)}
    {z : X × ℝ | z.1 ∈ T ∧ accept z.1 z.2} =
      (⋃ i, (G i).graphOn (b · i)) ∪
        ⋃ ij : Fin n × Fin n, {z : X × ℝ | z.1 ∈ B ij.1 ij.2 ∧
          z.2 ∈ Ioo (b z.1 ij.1) (b z.1 ij.2)} := by
  dsimp only
  have hsign (x : X) (hx : x ∈ T) (j k : Fin n)
      (hgap : ∀ m : Fin n, b x m ≤ b x j ∨ b x k ≤ b x m)
      {y y' : ℝ} (hy : y ∈ Ioo (b x j) (b x k)) (hy' : y' ∈ Ioo (b x j) (b x k)) :
      (fun i => sign ((p i x).eval y)) = fun i => sign ((p i x).eval y') := by
    funext i
    apply ordConnected_Ioo.isPreconnected.sign_eq_of_continuousOn (p i x).continuousOn
      (fun t ht he => ?_) hy hy'
    obtain ⟨m, rfl⟩ := hroot i x hx t he
    exact (hgap m).elim ht.1.not_ge ht.2.not_ge
  ext z
  simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_graphOn]
  constructor
  · rintro ⟨hz, hp⟩
    by_cases hmem : z.2 ∈ range (b z.1)
    · obtain ⟨i, hi⟩ := hmem
      exact Or.inl ⟨i, ⟨hz, hi.symm ▸ hp⟩, hi⟩
    · have hb := hbounded z.1 hz z.2 hp
      obtain ⟨i, j, hi, hj, hgap⟩ :=
        exists_adjacent_barriers (b z.1) (hend _ hz).1 (hend _ hz).2 hb.1 hb.2 hmem
      have hlt := hi.trans hj
      have hmid : (b z.1 i + b z.1 j) / 2 ∈ Ioo (b z.1 i) (b z.1 j) :=
        ⟨by linarith, by linarith⟩
      exact Or.inr ⟨(i, j), ⟨hz, hlt, hgap, (hsign _ hz i j hgap ⟨hi, hj⟩ hmid) ▸ hp⟩, hi, hj⟩
  · rintro (⟨i, ⟨hx, hp⟩, he⟩ | ⟨⟨i, j⟩, ⟨hx, hlt, hgap, hp⟩, hz⟩)
    · exact ⟨hx, he.symm ▸ hp⟩
    · have hmid : (b z.1 i + b z.1 j) / 2 ∈ Ioo (b z.1 i) (b z.1 j) :=
        ⟨by linarith, by linarith⟩
      exact ⟨hx, (hsign _ hx i j hgap hmid hz) ▸ hp⟩

end RealAnalyticGeometry
