/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleVertexPaths

/-!
# Elman, Silvester and Wathen, Chapter 3: Side length ratios on four-cell macroelements

This module accompanies Chapter 3 of [elman2014finite]. The side length equals the Euclidean
distance of its physical endpoints.
-/

open EuclideanSpace TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2

private theorem sideLength_le_size (T : PoissonRectangle) (a : Fin 4) :
    poissonRectangleSideLength T a ≤ T.size := by
  fin_cases a <;> first | exact le_max_left _ _ | exact le_max_right _ _

private theorem size_le_aspect_mul_sideLength (T : PoissonRectangle) (a : Fin 4) :
    T.size ≤ T.aspect * poissonRectangleSideLength T a := by
  have hw : T.size ≤ T.aspect * T.width :=
    max_le (le_mul_of_one_le_left T.width_pos.le T.one_le_aspect)
      ((div_le_iff₀ T.width_pos).mp (le_max_right _ _))
  have hh : T.size ≤ T.aspect * T.height :=
    max_le ((div_le_iff₀ T.height_pos).mp (le_max_left _ _))
      (le_mul_of_one_le_left T.height_pos.le T.one_le_aspect)
  fin_cases a <;> first | exact hw | exact hh

/-- The side length equals the Euclidean distance of its physical endpoints. -/
theorem poissonRectangleSideLength_eq_endpoint_dist
    {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I) (e : I × Fin 4) :
    poissonRectangleSideLength (M.cells e.1) e.2 =
      ‖(poissonRectangleSideEndpoints M e).2 - (poissonRectangleSideEndpoints M e).1‖ := by
  change _ = ‖(M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2) -
    (M.cells e.1).vertex (PoissonRectangle.edgeStart e.2)‖
  rw [poissonRectangle_side_chord_eq_tangent, norm_smul, EuclideanSpace.single, PiLp.norm_single,
    norm_one, mul_one, Real.norm_of_nonneg (poissonRectangleSideLength_pos _ _).le]

private theorem adjacent_cell_size_le
    {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hshape : ∀ i, (M.cells i).aspect ≤ ρ)
    (e : I × Fin 4) (he : ¬ poissonRectangleIsBoundarySide M R e) :
    let f := poissonRectanglePartner M R e he
    (M.cells e.1).size ≤ ρ * (M.cells f.1).size ∧
      (M.cells f.1).size ≤ ρ * (M.cells e.1).size := by
  let f := poissonRectanglePartner M R e he
  have hlen : poissonRectangleSideLength (M.cells f.1) f.2 =
      poissonRectangleSideLength (M.cells e.1) e.2 := by
    rw [poissonRectangleSideLength_eq_endpoint_dist M f,
      poissonRectangleSideLength_eq_endpoint_dist M e,
      (poissonRectanglePartner_endpoints M R e he).1]
  have h (g : I × Fin 4) : (M.cells g.1).size ≤ ρ * poissonRectangleSideLength (M.cells g.1) g.2 :=
    (size_le_aspect_mul_sideLength _ _).trans <|
      mul_le_mul_of_nonneg_right (hshape _) (poissonRectangleSideLength_pos _ _).le
  exact ⟨(h e).trans (mul_le_mul_of_nonneg_left (hlen ▸ sideLength_le_size (M.cells f.1) f.2) hρ),
    (h f).trans (mul_le_mul_of_nonneg_left (hlen.symm ▸ sideLength_le_size (M.cells e.1) e.2) hρ)⟩

set_option maxHeartbeats 1500000 in
-- The stepped estimates use the finite cyclic reference graph and the physical partners.
/-- All fine side lengths in a four-cell macroelement are comparable
using only its reference incidence graph and the aspect cap. -/
theorem stokesRectangleMacroelement_sideLength_le
    {Ω : Opens V} {I J : Type*} [Fintype I]
    {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
    {A : StokesRectangleMacroelementPartition (J := J) M R} {j : J}
    (ref : StokesRectangleMacroelementReference (id : Fin 4 → Fin 4) (fun a => a + 1) A j)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hshape : ∀ i, (M.cells i).aspect ≤ ρ)
    (e f : I × Fin 4) (he : A.owner e.1 = j) (hf : A.owner f.1 = j) :
    poissonRectangleSideLength (M.cells e.1) e.2 ≤
      ρ ^ 4 * poissonRectangleSideLength (M.cells f.1) f.2 := by
  classical
  let H (a : Fin 4) := (M.cells (ref.cells a).val).size
  have hn : 0 ≤ ρ := zero_le_one.trans hρ
  have hstep (a : Fin 4) : H (a + 1) ≤ ρ * H a := by
    let z := ref.sides a
    let t := poissonRectanglePartner M R z.val (A.isInterior j z.val z.property)
    have h := adjacent_cell_size_le M R hn hshape z.val (A.isInterior j z.val z.property)
    change (M.cells z.val.1).size ≤ ρ * (M.cells t.1).size ∧
      (M.cells t.1).size ≤ ρ * (M.cells z.val.1).size at h
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := ref.endpoints a
    · change (ref.cells a).val = z.val.1 at h₁
      change (ref.cells (a + 1)).val = t.1 at h₂
      simpa only [H, h₁, h₂] using h.2
    · change (ref.cells a).val = t.1 at h₁
      change (ref.cells (a + 1)).val = z.val.1 at h₂
      simpa only [H, h₁, h₂] using h.1
  have hiter (a : Fin 4) (n : ℕ) : H (a + Fin.ofNat 4 n) ≤ ρ ^ n * H a := by
    induction n with
    | zero => simp
    | succ n ih =>
      have heq : (a + Fin.ofNat 4 n) + 1 = a + Fin.ofNat 4 (n + 1) := by
        rw [add_assoc]
        congr 1
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_ofNat]
        omega
      rw [← heq, pow_succ']
      exact (hstep _).trans ((mul_le_mul_of_nonneg_left ih hn).trans_eq (by ring))
  have hE : e.1 ∈ stokesRectangleMacroelementCells A j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  have hF : f.1 ∈ stokesRectangleMacroelementCells A j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
  obtain ⟨a, ha⟩ := ref.cells.surjective ⟨e.1, hE⟩
  obtain ⟨b, hb⟩ := ref.cells.surjective ⟨f.1, hF⟩
  have hab' : ∀ a b : Fin 4, ∃ n : Fin 4, b + n = a := by decide
  obtain ⟨n, hnab⟩ := hab' a b
  have hcast : Fin.ofNat 4 n.val = n := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt n.isLt
  have hab := hiter b n.val
  rw [hcast, hnab] at hab
  have hp : ρ ^ n.val ≤ ρ ^ 3 := pow_le_pow_right₀ hρ (by omega)
  have hsz : (M.cells e.1).size ≤ ρ ^ 3 * (M.cells f.1).size := by
    have hg := hab.trans (mul_le_mul_of_nonneg_right hp
      (show 0 ≤ H b from (M.cells (ref.cells b).val).width_pos.le.trans (le_max_left _ _)))
    simpa only [H, ha, hb] using hg
  calc
    _ ≤ (M.cells e.1).size := sideLength_le_size _ _
    _ ≤ ρ ^ 3 * (M.cells f.1).size := hsz
    _ ≤ ρ ^ 3 * (ρ * poissonRectangleSideLength (M.cells f.1) f.2) :=
      mul_le_mul_of_nonneg_left
        ((size_le_aspect_mul_sideLength _ _).trans (mul_le_mul_of_nonneg_right
          (hshape f.1) (poissonRectangleSideLength_pos _ _).le)) (pow_nonneg hn _)
    _ = _ := by ring

end
end ElmanSilvesterWathen.Chapter03
