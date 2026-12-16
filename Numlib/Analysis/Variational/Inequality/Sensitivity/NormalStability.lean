/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.StrongStability

/-!
# Strong stability of a VI and its normal map
-/

open Metric Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F : E → E} {a : E}

/-- Strong stability implies strong regularity by restricting the
perturbations to constant field shifts. -/
theorem IsVIStronglyStableSolution.isVIStronglyRegularSolution
    (h : IsVIStronglyStableSolution K F a) (hF : Continuous F) :
    IsVIStronglyRegularSolution K F a := by
  obtain ⟨ha, c, hc, R, hR, ε, hε, hex, hpair⟩ := h
  have hsmall (q : E) (hq : ‖q‖ < ε) :
      VIFieldPerturbationWithin K F a R ε (fun y => q + F y) :=
    ⟨continuous_const.add hF, fun _ _ => by simpa only [add_sub_cancel_right] using hq⟩
  refine ⟨ha, c, hc, R, hR, ε, hε, fun q hq => hex _ (hsmall q hq), ?_⟩
  intro q hq q' hq' x hx y hy hxsol hysol
  simpa only [add_sub_cancel_right] using
    hpair _ (hsmall q hq) _ (hsmall q' hq') x hx y hy hxsol hysol

/-- The normal equation is strongly regular at the canonical preimage
precisely when the VI is strongly regular at the solution. Local
Lipschitz continuity of the field controls the map from VI solutions
to normal zeros. -/
theorem isVIStronglyRegularSolution_iff_normalMap [CompleteSpace E]
    (hcl : IsClosed K) (hK : Convex ℝ K) (ha : IsVariationalInequalitySolution F 0 0 K a)
    {δ : ℝ} (hδ : 0 < δ) {L : ℝ≥0} (hL : LipschitzOnWith L F (ball a δ)) :
    IsVIStronglyRegularSolution K F a ↔
      IsVIStronglyRegularSolution univ (variationalInequalityNormalMap K F) (a - F a) := by
  have hne : K.Nonempty := ⟨a, (isVariationalInequalitySolution_zero_zero_iff.mp ha).1⟩
  let P := bestApprox K
  let Z (x q : E) := x - (q + F x)
  let N := variationalInequalityNormalMap K F
  let z₀ := a - F a
  have hZ₀ : Z a 0 = z₀ := by simp [Z, z₀]
  have hProjOf (q : E) {x : E} (hx : IsVariationalInequalitySolution (fun y => q + F y) 0 0 K x) :
      P (Z x q) = x := by
    have hx0 := (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mp hx
    exact (sub_eq_zero.mp hx0).symm
  have hP₀ : P z₀ = a := hZ₀ ▸ hProjOf 0 (by simpa only [zero_add] using ha)
  have hP (z w : E) : ‖P z - P w‖ ≤ ‖z - w‖ :=
    norm_bestApprox_sub_bestApprox_le hne hcl hK z w
  let C := (1 : ℝ) + (L : ℝ)
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one L.2
  have hZ (x y q q' : E) (hx : x ∈ ball a δ) (hy : y ∈ ball a δ) :
      ‖Z x q - Z y q'‖ ≤ C * ‖x - y‖ + ‖q - q'‖ := by
    have hlip : ‖F x - F y‖ ≤ (L : ℝ) * ‖x - y‖ := by
      simpa only [dist_eq_norm] using hL.dist_le_mul x hx y hy
    have he : Z x q - Z y q' = ((x - y) - (F x - F y)) - (q - q') := by
      dsimp only [Z]
      abel
    rw [he]
    calc
      ‖((x - y) - (F x - F y)) - (q - q')‖
          ≤ ‖(x - y) - (F x - F y)‖ + ‖q - q'‖ := norm_sub_le _ _
      _ ≤ (‖x - y‖ + ‖F x - F y‖) + ‖q - q'‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (‖x - y‖ + (L : ℝ) * ‖x - y‖) + ‖q - q'‖ :=
        add_le_add (add_le_add le_rfl hlip) le_rfl
      _ = C * ‖x - y‖ + ‖q - q'‖ := by dsimp only [C]; ring
  have hto (q : E) {x : E} (hx : IsVariationalInequalitySolution (fun y => q + F y) 0 0 K x) :
      IsVariationalInequalitySolution (fun z => q + N z) 0 0 univ (Z x q) := by
    have hp := hProjOf q hx
    apply isVariationalInequalitySolution_zero_zero_univ_iff.mpr
    rw [← variationalInequalityNormalMap_add_const (K := K) (F := F) q]
    exact (variationalInequalityNormalMap_eq_zero_iff hne hcl hK).mpr
      ⟨by rwa [show bestApprox K (Z x q) = x from hp], by
        rw [show bestApprox K (Z x q) = x from hp]⟩
  have hfrom (q : E) {z : E} (hz : IsVariationalInequalitySolution (fun w => q + N w) 0 0 univ z) :
      IsVariationalInequalitySolution (fun x => q + F x) 0 0 K (P z) ∧ z = Z (P z) q := by
    have hzero := isVariationalInequalitySolution_zero_zero_univ_iff.mp hz
    exact (variationalInequalityNormalMap_eq_zero_iff hne hcl hK).mp
      ((variationalInequalityNormalMap_add_const (K := K) (F := F) q z).trans hzero)
  have hz₀ : IsVariationalInequalitySolution N 0 0 univ z₀ := by
    have hz := hto 0 (x := a) (by simpa only [zero_add] using ha)
    rw [hZ₀] at hz
    simpa only [zero_add] using hz
  constructor
  · rintro ⟨_, c, hc, R, hR, ε, hε, hex, hpair⟩
    let r := min R δ
    have hr : 0 < r := lt_min hR hδ
    let b := C * c + 1
    have hb : 0 < b := by positivity
    have hC1 : 1 ≤ C := le_add_of_nonneg_right L.2
    have hcb : c ≤ b := by
      have he : c ≤ C * c := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1 hc.le
      exact he.trans (le_add_of_nonneg_right zero_le_one)
    let η := min ε (r / b)
    have hη : 0 < η := lt_min hε (div_pos hr hb)
    have hproj (z : E) (hz : z ∈ ball z₀ r) : P z ∈ ball a R ∧ P z ∈ ball a δ := by
      have hh : ‖P z - a‖ < r := by
        have hp := hP z z₀
        rw [hP₀] at hp
        exact hp.trans_lt (by simpa only [mem_ball, dist_eq_norm] using hz)
      exact ⟨by simpa only [mem_ball, dist_eq_norm] using hh.trans_le (min_le_left R δ),
        by simpa only [mem_ball, dist_eq_norm] using hh.trans_le (min_le_right R δ)⟩
    refine ⟨hz₀, b, hb, r, hr, η, hη, ?_, ?_⟩
    · intro q hq
      have hqε := hq.trans_le (min_le_left _ _)
      obtain ⟨x, hx, hxs⟩ := hex q hqε
      have h0 : ‖(0 : E)‖ < ε := by simpa only [norm_zero] using hε
      have hxa : ‖x - a‖ ≤ c * ‖q‖ := by
        simpa only [sub_zero] using
          hpair q hqε 0 h0 x hx a (mem_ball_self hR) hxs (by simpa only [zero_add] using ha)
      have hqsmall : b * ‖q‖ < r := by
        rw [mul_comm]
        exact (lt_div_iff₀ hb).mp (hq.trans_le (min_le_right _ _))
      have hxδ : x ∈ ball a δ := by
        rw [mem_ball, dist_eq_norm]
        have hh := hxa.trans (mul_le_mul_of_nonneg_right hcb (norm_nonneg _))
        exact (hh.trans_lt hqsmall).trans_le (min_le_right _ _)
      have hdist : ‖Z x q - z₀‖ ≤ b * ‖q‖ := by
        have hh := hZ x a q 0 hxδ (mem_ball_self hδ)
        rw [hZ₀, sub_zero] at hh
        exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hxa hC.le) le_rfl).trans_eq
          (by dsimp only [b]; ring))
      refine ⟨Z x q, ?_, hto q hxs⟩
      simpa only [mem_ball, dist_eq_norm] using hdist.trans_lt hqsmall
    · intro q hq q' hq' z hz w hw hzs hws
      obtain ⟨hx, he⟩ := hfrom q hzs
      obtain ⟨hy, he'⟩ := hfrom q' hws
      have hbnd := hpair q (hq.trans_le (min_le_left _ _)) q' (hq'.trans_le (min_le_left _ _))
        _ (hproj z hz).1 _ (hproj w hw).1 hx hy
      rw [he, he']
      exact (hZ (P z) (P w) q q' (hproj z hz).2 (hproj w hw).2).trans
        ((add_le_add (mul_le_mul_of_nonneg_left hbnd hC.le) le_rfl).trans_eq
          (by dsimp only [b]; ring))
  · rintro ⟨_, c, hc, R, hR, ε, hε, hex, hpair⟩
    let r := min δ (R / (2 * C))
    have hr : 0 < r := lt_min hδ (div_pos hR (by positivity))
    let η := min ε (min (R / 2) (r / c))
    have hη : 0 < η := lt_min hε (lt_min (half_pos hR) (div_pos hr hc))
    have hZball (x q : E) (hx : x ∈ ball a r) (hq : ‖q‖ < η) : Z x q ∈ ball z₀ R := by
      have hxδ := ball_subset_ball (min_le_left _ _) hx
      have hnorm : ‖x - a‖ < R / (2 * C) := by
        have hxr : ‖x - a‖ < r := by simpa only [mem_ball, dist_eq_norm] using hx
        exact hxr.trans_le (min_le_right _ _)
      have hcR : C * ‖x - a‖ < R / 2 := by
        have hh := (lt_div_iff₀ (mul_pos zero_lt_two hC)).mp hnorm
        linarith only [hh]
      have hqR : ‖q‖ < R / 2 := hq.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hh := hZ x a q 0 hxδ (mem_ball_self hδ)
      rw [hZ₀, sub_zero] at hh
      rw [mem_ball, dist_eq_norm]
      linarith only [hh, hcR, hqR]
    refine ⟨ha, c, hc, r, hr, η, hη, ?_, ?_⟩
    · intro q hq
      have hqε := hq.trans_le (min_le_left _ _)
      obtain ⟨z, hz, hzs⟩ := hex q hqε
      have h0 : ‖(0 : E)‖ < ε := by simpa only [norm_zero] using hε
      have hza : ‖z - z₀‖ ≤ c * ‖q‖ := by
        simpa only [sub_zero] using
          hpair q hqε 0 h0 z hz z₀ (mem_ball_self hR) hzs (by simpa only [zero_add] using hz₀)
      have hqsmall : c * ‖q‖ < r := by
        rw [mul_comm]
        exact (lt_div_iff₀ hc).mp (hq.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hh := hP z z₀
      rw [hP₀] at hh
      refine ⟨P z, ?_, (hfrom q hzs).1⟩
      simpa only [mem_ball, dist_eq_norm] using hh.trans_lt (hza.trans_lt hqsmall)
    · intro q hq q' hq' x hx y hy hxs hys
      have hn := hP (Z x q) (Z y q')
      rw [hProjOf q hxs, hProjOf q' hys] at hn
      exact hn.trans (hpair q (hq.trans_le (min_le_left _ _)) q' (hq'.trans_le (min_le_left _ _))
        _ (hZball x q hx hq) _ (hZball y q' hy hq') (hto q hxs) (hto q' hys))

/-- Strong stability of a VI solution is equivalent to strong stability
of the corresponding zero of its normal map. -/
theorem isVIStronglyStableSolution_iff_normalMap [FiniteDimensional ℝ E]
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : Continuous F)
    (ha : IsVariationalInequalitySolution F 0 0 K a)
    {δ : ℝ} (hδ : 0 < δ) {L : ℝ≥0} (hL : LipschitzOnWith L F (ball a δ)) :
    IsVIStronglyStableSolution K F a ↔
      IsVIStronglyStableSolution univ (variationalInequalityNormalMap K F) (a - F a) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hne : K.Nonempty := ⟨a, (isVariationalInequalitySolution_zero_zero_iff.mp ha).1⟩
  have hP := (lipschitzWith_bestApprox hne hcl hK).continuous
  have hN : Continuous (variationalInequalityNormalMap K F) :=
    ((hF.comp hP).add continuous_id).sub hP
  have he := isVIStronglyRegularSolution_iff_normalMap hcl hK ha hδ hL
  exact ⟨fun hs => (he.mp (hs.isVIStronglyRegularSolution hF)).isVIStronglyStableSolution hN,
    fun hs => (he.mpr (hs.isVIStronglyRegularSolution hN)).isVIStronglyStableSolution hF⟩
