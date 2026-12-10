/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.AffineRecession
import Numlib.Analysis.Variational.Inequality.Complementarity.Coercivity
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section06.Connectedness

/-!
# A disconnected unbounded complementarity solution set
-/

open Bornology Complementarity Matrix Set

namespace FacchineiPang.Chapter03

local notation "Profile" => EuclideanSpace ℝ (Fin 3)

/-- The upper-triangular matrix in **Example 3.6.8** of [facchinei2003finite]. -/
def example_3_6_8_matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 1; 0, 0, 1; 0, 0, 0]

/-- The constant shift in **Example 3.6.8** of [facchinei2003finite]. -/
def example_3_6_8_shift : Profile := WithLp.toLp 2 ![-1, 0, 0]

private noncomputable abbrev A := example_3_6_8_matrix.toEuclideanLin
private noncomputable abbrev g (x : Profile) := example_3_6_8_shift + A x

private theorem A_apply (x : Profile) :
    (A x 0 = x 1 + x 2) ∧ (A x 1 = x 2) ∧ (A x 2 = 0) := by
  change ((example_3_6_8_matrix *ᵥ x.ofLp) 0 = x 1 + x 2) ∧
    ((example_3_6_8_matrix *ᵥ x.ofLp) 1 = x 2) ∧ ((example_3_6_8_matrix *ᵥ x.ofLp) 2 = 0)
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, example_3_6_8_matrix]

private theorem g_apply (x : Profile) :
    g x 0 = x 1 + x 2 - 1 ∧ g x 1 = x 2 ∧ g x 2 = 0 := by
  obtain ⟨h0, h1, h2⟩ := A_apply x
  simp only [g, PiLp.add_apply, h0, h1, h2, example_3_6_8_shift]
  norm_num
  linarith

private theorem example_3_6_8_isPZero : ProductVI.IsPZeroOn A univ := by
  intro x _ y _ hxy
  obtain ⟨hx0, hx1, hx2⟩ := A_apply x
  obtain ⟨hy0, hy1, hy2⟩ := A_apply y
  by_cases h2 : x 2 = y 2
  · by_cases h1 : x 1 = y 1
    · refine ⟨0, ?_, ?_⟩
      · intro h0
        exact hxy (PiLp.ext fun i => by fin_cases i <;> assumption)
      · simp [ProductVI.blockPairing, hx0, hy0, h1, h2]
    · exact ⟨1, h1, by simp [ProductVI.blockPairing, hx1, hy1, h2]⟩
  · exact ⟨2, h2, by simp [ProductVI.blockPairing, hx2, hy2]⟩

private theorem example_3_6_8_solution_iff (x : Profile) :
    IsNonlinearSolution g x ↔
      (x 0 = 0 ∧ x 1 = 0 ∧ 1 ≤ x 2) ∨
      (0 ≤ x 0 ∧ x 1 = 0 ∧ x 2 = 1) ∨
      (x 0 = 0 ∧ 1 ≤ x 1 ∧ x 2 = 0) ∨
      (0 ≤ x 0 ∧ x 1 = 1 ∧ x 2 = 0) := by
  obtain ⟨hg0, hg1, hg2⟩ := g_apply x
  rw [isNonlinearSolution_iff]
  constructor
  · intro h
    obtain ⟨hx0, hg0n, hp0⟩ := h 0
    obtain ⟨hx1, hg1n, hp1⟩ := h 1
    rw [hg0] at hg0n hp0
    rw [hg1] at hp1
    rcases mul_eq_zero.mp hp1 with h1 | h2
    · rw [h1, zero_add] at hg0n hp0
      rcases mul_eq_zero.mp hp0 with h0 | hp
      · exact Or.inl ⟨h0, h1, by linarith only [hg0n]⟩
      · exact Or.inr (Or.inl ⟨hx0, h1, by linarith only [hp]⟩)
    · rw [h2, add_zero] at hg0n hp0
      rcases mul_eq_zero.mp hp0 with h0 | hp
      · exact Or.inr (Or.inr (Or.inl ⟨h0, by linarith only [hg0n], h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hx0, by linarith only [hp], h2⟩))
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩) i
    all_goals fin_cases i <;> simp_all <;> linarith

/-- **Example 3.6.8** of [facchinei2003finite]. The given P₀ LCP has a
solution set consisting of four rays. It is unbounded and disconnected. -/
theorem example_3_6_8 :
    let S := {x : Profile | IsNonlinearSolution
      (fun y => example_3_6_8_shift + example_3_6_8_matrix.toEuclideanLin y) x}
    ProductVI.IsPZeroOn example_3_6_8_matrix.toEuclideanLin univ ∧
      S = {x | (x 0 = 0 ∧ x 1 = 0 ∧ 1 ≤ x 2) ∨
        (0 ≤ x 0 ∧ x 1 = 0 ∧ x 2 = 1) ∨
        (x 0 = 0 ∧ 1 ≤ x 1 ∧ x 2 = 0) ∨
        (0 ≤ x 0 ∧ x 1 = 1 ∧ x 2 = 0)} ∧
      ¬ IsPreconnected S ∧ ¬ IsBounded S := by
  dsimp only
  refine ⟨example_3_6_8_isPZero, Set.ext example_3_6_8_solution_iff, ?_, ?_⟩
  · intro hc
    let p (x : Profile) := x 1
    have hp : ContinuousOn p {x | IsNonlinearSolution g x} :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).continuousOn
    have hsep (x : Profile) (hx : IsNonlinearSolution g x) : p x ≠ (1 / 2 : ℝ) := by
      rcases (example_3_6_8_solution_iff x).mp hx with
        ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
        dsimp [p] <;> linarith only [h]
    have hu : IsNonlinearSolution g (WithLp.toLp 2 ![0, 1, 0]) :=
      (example_3_6_8_solution_iff _).mpr (Or.inr (Or.inr (Or.inr ⟨le_rfl, rfl, rfl⟩)))
    have hv : IsNonlinearSolution g (WithLp.toLp 2 ![0, 0, 1]) :=
      (example_3_6_8_solution_iff _).mpr (Or.inr (Or.inl ⟨le_rfl, rfl, rfl⟩))
    rcases hc.mapsTo_Ioi_or_Iio hp hsep with h | h
    · have hh := h hv
      change (1 / 2 : ℝ) < 0 at hh
      norm_num at hh
    · have hh := h hu
      change (1 : ℝ) < 1 / 2 at hh
      norm_num at hh
  · intro hb
    obtain ⟨R, hR, hRall⟩ := hb.exists_pos_norm_le
    let u : Profile := WithLp.toLp 2 ![R + 1, 0, 1]
    have hu₀ : 0 ≤ u 0 := by
      change 0 ≤ R + 1
      positivity
    have hu : IsNonlinearSolution g u :=
      (example_3_6_8_solution_iff _).mpr (Or.inr (Or.inl ⟨hu₀, rfl, rfl⟩))
    have hb' := (PiLp.norm_apply_le u 0).trans (hRall u hu)
    change ‖R + 1‖ ≤ R at hb'
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at hb'
    linarith only [hb']

/-- **Proposition 3.6.9**, (a) implies (b), of [facchinei2003finite].
For an R₀ matrix with the P₀ sign property, the LCP for every shift has a
connected solution set. Small-shift solvability at the homogeneous problem
extends to all shifts by conic scaling. -/
theorem proposition_3_6_9_a_to_b {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hR : AffineVI.IsRZero (nonnegOrthant (Fin n)) M.toEuclideanLin)
    (hP : ProductVI.IsPZeroOn M.toEuclideanLin univ)
    (q : EuclideanSpace ℝ (Fin n)) :
    IsConnected {x | IsNonlinearSolution (fun y => q + M.toEuclideanLin y) x} := by
  let W := EuclideanSpace ℝ (Fin n)
  let L := M.toEuclideanLin
  let K (_ : Fin n) : Set ℝ := Ici 0
  let S (p : W) := {x | IsVariationalInequalitySolution (fun y => p + L y) 0 0
    (ProductVI.feasible K) x}
  have hK : ProductVI.feasible K = nonnegOrthant (Fin n) := by
    ext x
    simp [ProductVI.feasible, K]
  have hcl (i : Fin n) : IsClosed (K i) := isClosed_Ici
  have hc (i : Fin n) : Convex ℝ (K i) := convex_Ici _
  have hR' : AffineVI.IsRZero (ProductVI.feasible K) L := hK.symm ▸ hR
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hzero : (0 : W) ∈ ProductVI.feasible K := fun i => by simp [K]
  have hcp {p x : W} :
      x ∈ S p ↔ IsNonlinearSolution (fun y => p + L y) x := by
    unfold S
    rw [mem_ofPred_eq, hK, isVariationalInequalitySolution_iff_isNonlinearSolution]
  have hcompact (p : W) : IsCompact (S p) := by
    have hb := AffineVI.isBounded_solutions_of_isRZero (q := p)
      (ProductVI.convex_feasible hc) (ProductVI.isClosed_feasible hcl) hR'
    have hcont : Continuous (fun y : W => p + L y) := continuous_const.add hLc
    have hclosed : IsClosed (S p) := isClosed_setOf_isVariationalInequalitySolution_zero_zero
      (ProductVI.isClosed_feasible hcl) hcont.continuousOn
    exact Metric.isCompact_of_isClosed_isBounded hclosed hb
  have hneBase : {x | IsVariationalInequalitySolution L 0 0 (ProductVI.feasible K) x}.Nonempty :=
    ⟨0, isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hzero, fun _ _ => by simp⟩⟩
  have hcompBase : IsCompact {x | IsVariationalInequalitySolution L 0 0
      (ProductVI.feasible K) x} := by simpa only [S, zero_add] using hcompact 0
  obtain ⟨ε, hε, hstable⟩ := ProductVI.IsPZeroOn.exists_compact_nonempty_solutions_add_const
    (K := K) (F := L) hP hLc hcl hc hneBase hcompBase
  have hne : (S q).Nonempty := by
    let t := ε / (2 * (‖q‖ + 1))
    have ht : 0 < t := by unfold t; positivity
    have hT : 0 < 2 * (‖q‖ + 1) := by positivity
    have htq : ‖t • q‖ < ε := calc
      _ = t * ‖q‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      _ < t * (2 * (‖q‖ + 1)) :=
        mul_lt_mul_of_pos_left (by linarith only [norm_nonneg q]) ht
      _ = ε := div_mul_cancel₀ _ hT.ne'
    obtain ⟨x, hx⟩ := (hstable (t • q) htq).1
    have hxS : x ∈ S (t • q) := hx
    refine ⟨t⁻¹ • x, (hcp (p := q) (x := t⁻¹ • x)).mpr ?_⟩
    apply isNonlinearSolution_iff.mpr
    intro i
    obtain ⟨hx0, hw0, hp0⟩ := isNonlinearSolution_iff.mp (hcp.mp hxS) i
    have he : q + L (t⁻¹ • x) = t⁻¹ • (t • q + L x) := by
      rw [smul_add, inv_smul_smul₀ ht.ne', L.map_smul]
    change 0 ≤ (t⁻¹ • x) i ∧ 0 ≤ (q + L (t⁻¹ • x)) i ∧
      (t⁻¹ • x) i * (q + L (t⁻¹ • x)) i = 0
    rw [he, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    have hti := inv_nonneg.mpr ht.le
    refine ⟨mul_nonneg hti hx0, mul_nonneg hti hw0, ?_⟩
    rw [mul_mul_mul_comm, hp0, mul_zero]
  have hConn : IsConnected (S q) :=
    ProductVI.IsPZeroOn.isConnected_solutions_of_isCompact (K := K) (F := fun y => q + L y)
      (hP.add_const q) (continuous_const.add hLc) hcl hc hne (hcompact q)
  have hset : S q = {x | IsNonlinearSolution (fun y => q + L y) x} :=
    Set.ext fun x => hcp (p := q) (x := x)
  exact hset ▸ hConn

end FacchineiPang.Chapter03
