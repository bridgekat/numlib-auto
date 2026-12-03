/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.PFunctions

/-!
# Regularization of P₀ variational inequalities

A positive identity regularization of a continuous P₀ field has a bounded
weak blockwise radial sublevel about any feasible reference point. To show
this, control additional blocks one at a time by comparing with a feasible
profile in a compact box that retains the blocks already under control.
-/

open Set Metric Bornology

namespace ProductVI

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

local notation "V" => PiLp 2 E

omit [Fintype ι] in
/-- A positive identity regularization of a continuous P₀ field has a bounded weak
blockwise radial sublevel about every feasible reference point. -/
theorem IsPZeroOn.isBounded_weakRadialSublevel_regularization [Finite ι]
    {K : ∀ i, Set (E i)}
    {F : V → V} {ε : ℝ} (h : IsPZeroOn F (feasible K)) (hε : 0 < ε)
    (hcl : ∀ i, IsClosed (K i)) (hF : ContinuousOn F (feasible K)) {u : V}
    (hu : u ∈ feasible K) :
    Bornology.IsBounded (weakRadialSublevel K (fun x => F x + ε • x) u) := by
  classical
  let := Fintype.ofFinite ι
  let G : V → V := fun x => F x + ε • x
  let L := weakRadialSublevel K G u
  let B (r : ℝ) := feasible fun i => K i ∩ closedBall (u i) r
  have hBc (r : ℝ) : IsCompact (B r) := by
    have he : B r = (PiLp.homeomorph 2 E) ⁻¹'
        {x | ∀ i, x i ∈ K i ∩ closedBall (u i) r} := by
      ext x
      simp only [B, feasible, mem_ofPred_eq, mem_preimage]
      rfl
    rw [he]
    exact (PiLp.homeomorph 2 E).isCompact_preimage.mpr (isCompact_pi_infinite fun i =>
      (isCompact_closedBall (u i) r).inter_left (hcl i))
  have hsmooth : Continuous (fun x : V => ε • x) := by fun_prop
  have hG : ContinuousOn G (feasible K) := hF.add hsmooth.continuousOn
  have hstep (r : ℝ) (hr : 0 ≤ r) : ∃ R ≥ r, ∀ x ∈ L, ∀ s : Finset ι,
      (∀ i ∈ s, ‖x i - u i‖ ≤ r) → s ≠ Finset.univ →
        ∃ i ∉ s, ‖x i - u i‖ ≤ R := by
    have hGc : IsCompact (G '' B r) := (hBc r).image_of_continuousOn
      (hG.mono fun _ hy i => (hy i).1)
    obtain ⟨C, hC, hCB⟩ := hGc.isBounded.exists_pos_norm_le
    refine ⟨max r (C / ε), le_max_left _ _, fun x hx s hs hsne => ?_⟩
    let y : V := WithLp.toLp 2 fun i => if i ∈ s then x i else u i
    have hys (i : ι) (hi : i ∈ s) : y i = x i := by simp [y, hi]
    have hyu (i : ι) (hi : i ∉ s) : y i = u i := by simp [y, hi]
    have hyK : y ∈ feasible K := by
      intro i
      by_cases hi : i ∈ s
      · rw [hys i hi]
        exact hx.1 i
      · rw [hyu i hi]
        exact hu i
    by_cases hxy : x = y
    · obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
        by_contra! hall
        exact hsne (Finset.eq_univ_iff_forall.mpr hall)
      refine ⟨i, hi, ?_⟩
      rw [hxy, hyu i hi, sub_self, norm_zero]
      exact hr.trans (le_max_left _ _)
    have hyB : y ∈ B r := by
      intro i
      refine ⟨hyK i, ?_⟩
      rw [mem_closedBall, dist_eq_norm]
      by_cases hi : i ∈ s
      · exact hys i hi ▸ hs i hi
      · simpa only [hyu i hi, sub_self, norm_zero] using hr
    have hGy := hCB (G y) ⟨y, hyB, rfl⟩
    obtain ⟨i, hi, hp⟩ := h hx.1 hyK hxy
    have his : i ∉ s := fun hmem => hi (hys i hmem).symm
    have hiy := hyu i his
    have hrad : inner ℝ (G x i) (x i - u i) ≤ 0 := hx.2 i
    have hpair := blockPairing_regularization F ε x y i
    change blockPairing G x y i =
      blockPairing F x y i + ε * ‖x i - y i‖ ^ 2 at hpair
    rw [blockPairing, inner_sub_left, hiy] at hpair
    have hnorm : ‖G y i‖ ≤ C := (PiLp.norm_apply_le (G y) i).trans hGy
    have hinner : -inner ℝ (G y i) (x i - u i) ≤ C * ‖x i - u i‖ :=
      ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    have hineq : ε * ‖x i - u i‖ ^ 2 ≤ C * ‖x i - u i‖ := by
      linarith only [hpair, hp, hrad, hinner]
    refine ⟨i, his, ?_⟩
    refine le_trans ((le_div_iff₀ hε).mpr ?_) (le_max_right _ _)
    have hpos : 0 < ‖x i - u i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hiy ▸ hi))
    apply (mul_le_mul_iff_left₀ hpos).mp
    nlinarith only [hineq]
  have hpartial (k : ℕ) (hk : k ≤ Fintype.card ι) : ∃ r ≥ (0 : ℝ), ∀ x ∈ L,
      ∃ s : Finset ι, s.card = k ∧ ∀ i ∈ s, ‖x i - u i‖ ≤ r := by
    induction k with
    | zero =>
        exact ⟨0, le_rfl, fun _ _ => ⟨∅, rfl, by simp⟩⟩
    | succ k ih =>
        obtain ⟨r, hr, hpartial⟩ := ih (Nat.le_of_succ_le hk)
        obtain ⟨R, hR, hnext⟩ := hstep r hr
        refine ⟨R, hr.trans hR, fun x hx => ?_⟩
        obtain ⟨s, hsc, hs⟩ := hpartial x hx
        have hsne : s ≠ Finset.univ := by
          intro he
          rw [he, Finset.card_univ] at hsc
          omega
        obtain ⟨i, hi, hiR⟩ := hnext x hx s hs hsne
        refine ⟨insert i s, by rw [Finset.card_insert_of_notMem hi, hsc], fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hiR
        · exact (hs j hj).trans hR
  obtain ⟨R, _, hR⟩ := hpartial (Fintype.card ι) le_rfl
  refine (hBc R).isBounded.subset fun x hx i => ⟨hx.1 i, ?_⟩
  obtain ⟨s, hsc, hs⟩ := hR x hx
  rw [Finset.eq_univ_of_card s hsc] at hs
  rw [mem_closedBall, dist_eq_norm]
  exact hs i (Finset.mem_univ i)

/-- On a nonempty closed convex product, every positive identity regularization of
a continuous P₀ field gives a unique VI solution. -/
theorem IsPZeroOn.existsUnique_solution_regularization {K : ∀ i, Set (E i)}
    {F : V → V} {ε : ℝ} (h : IsPZeroOn F (feasible K)) (hε : 0 < ε)
    (hne : (feasible K).Nonempty) (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (feasible K)) :
    ∃! x, IsVariationalInequalitySolution (fun y => F y + ε • y) 0 0 (feasible K) x := by
  obtain ⟨u, hu⟩ := hne
  let G : V → V := fun y => F y + ε • y
  have hsmooth : Continuous (fun y : V => ε • y) := by fun_prop
  have hG : ContinuousOn G (feasible K) := hF.add hsmooth.continuousOn
  have hB : Bornology.IsBounded (weakRadialSublevel K G u) :=
    h.isBounded_weakRadialSublevel_regularization hε hcl hF hu
  obtain ⟨x, hx⟩ := (compact_nonempty_solutions_of_isBounded_weakRadialSublevel hcl hc hG hu hB).1
  exact ⟨x, hx, fun y hy => (h.isPOn_regularization hε).subsingleton_solutions hy hx⟩

end ProductVI
