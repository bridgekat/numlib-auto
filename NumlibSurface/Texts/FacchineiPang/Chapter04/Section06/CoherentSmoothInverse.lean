/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Numlib.Analysis.Calculus.PiecewiseAffine.AffineInjectiveDegree
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section06.Homeomorphism

/-!
# A local inverse for coherently oriented smooth charts
-/

open Filter Metric Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter04

variable {n k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem nearby_target_degree {f : E → E} {U : Set E} {y : E}
    (d : BrouwerDegree E) (h : BrouwerDegree.Admissible f U y) :
    ∃ r > (0 : ℝ), ∀ p ∈ ball y r, BrouwerDegree.Admissible f U p ∧
      d.value f U p = d.value f U y := by
  have hc : IsCompact (frontier U) :=
    h.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hF := (hc.image_of_continuousOn (h.2.2.1.mono frontier_subset_closure)).isClosed
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hF.isOpen_compl y h.2.2.2
  refine ⟨ε, hε, fun p hp => ⟨⟨h.1, h.2.1, h.2.2.1, hsub hp⟩, ?_⟩⟩
  refine (d.value_eq_at_nearby_target h fun x hx => ?_).symm
  rw [dist_comm y p]
  exact (mem_ball.mp hp).trans_le
    (not_lt.mp fun he => hsub (mem_ball.mpr he) (mem_image_of_mem f hx))

private theorem unit_of_det_ne_zero {A : E →L[ℝ] E}
    (h : A.toLinearMap.det ≠ 0) : IsUnit A := by
  have hi : Function.Injective A :=
    LinearMap.ker_eq_bot.mp (not_not.mp fun he => h (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr he))
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

private theorem index_sign_of_piecewiseC1_charts
    (d : BrouwerDegree E) {f : E → E} {P : Fin k → E → E} {U : Set E} {a : E}
    (hf : IsPiecewiseC1WithOn f P U) (hU : IsOpen U) (ha : a ∈ U)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hs : ∀ i, 0 < (σ : ℝ) * (fderiv ℝ (P i) a).toLinearMap.det) :
    0 < σ * d.index f a := by
  classical
  have hJ (i : Fin k) : HasFDerivAt (P i) (fderiv ℝ (P i) a) a :=
    ((hf.2 i a ha).contDiffAt (hU.mem_nhds ha)).differentiableAt one_ne_zero |>.hasFDerivAt
  obtain ⟨hB, hsel⟩ := hf.hasBouligandDerivativeAt hU ha hJ
  have hLim (A : E →L[ℝ] E) (hA : A ∈ definition_4_6_2 U f a) : IsUnit A := by
    change A ∈ limitingJacobianWithin f U a at hA
    rw [hf.limitingJacobianWithin_eq hU ha] at hA
    obtain ⟨i, -, rfl⟩ := hA
    have hn : (fderiv ℝ (P i) a).toLinearMap.det ≠ 0 :=
      fun hz => lt_irrefl (0 : ℝ) (by simpa [hz] using hs i)
    exact unit_of_det_ne_zero hn
  rw [theorem_4_6_5_index_eq d hf hU ha hLim]
  let S := Finset.univ.image fun i : Fin k => (fderiv ℝ (P i) a).toContinuousAffineMap
  have hS : ∀ x, ∃ p ∈ S, bouligandDerivative f a x = p x := by
    intro x
    obtain ⟨i, -, hi⟩ := hsel x
    exact ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩
  obtain ⟨K, W, hW, hL⟩ := hB.1
  have hc := (hB.lipschitzWith hW hL).continuous
  have hIndex := IsCoherentlyOriented.index_sign_of_affine_pieces hc hS d 0
  rcases hσ with rfl | rfl
  · simp only [one_mul]
    apply hIndex.1
    rintro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    change 0 < (fderiv ℝ (P i) a).toLinearMap.det
    simpa using hs i
  · simp only [neg_mul, one_mul, Left.neg_pos_iff]
    apply hIndex.2
    rintro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    change (fderiv ℝ (P i) a).toLinearMap.det < 0
    simpa using hs i

private theorem nearby_fibers_unique (d : BrouwerDegree E) {f : E → E} {B : Set E}
    {p : E} {σ : ℤ} (hAdm : BrouwerDegree.Admissible f B p)
    (hBsign : ∀ x ∈ B, 0 < σ * d.index f x) (hvalσ : σ * d.value f B p = 1)
    (hfinite : ∀ y : E, {x ∈ B | f x = y}.Finite) :
    ∃ ρ > (0 : ℝ), ∀ y ∈ ball p ρ, ∃! x, x ∈ closure B ∧ f x = y := by
  obtain ⟨ρ, hρ, htarget⟩ := nearby_target_degree d hAdm
  refine ⟨ρ, hρ, fun y hy => ?_⟩
  obtain ⟨hAdmy, hey⟩ := htarget y hy
  obtain ⟨x, hx, he⟩ := d.exists_preimage_of_value_ne_zero hAdmy
    (fun hz => by
      have he := hvalσ
      rw [← hey, hz, mul_zero] at he
      omega)
  have hEq : ∑ x ∈ (hfinite y).toFinset, σ * d.index f x = 1 := by
    rw [← Finset.mul_sum, ← d.value_eq_sum_index hAdmy (hfinite y), hey, hvalσ]
  have hcard : (hfinite y).toFinset.card ≤ 1 := by
    have hle := Finset.sum_le_sum (show ∀ z ∈ (hfinite y).toFinset,
      (1 : ℤ) ≤ σ * d.index f z from fun z hz => by
        have := hBsign z ((hfinite y).mem_toFinset.mp hz).1
        omega)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hEq] at hle
    exact_mod_cast hle
  refine ⟨x, ⟨subset_closure hx, he⟩, fun z hz => ?_⟩
  have hzB : z ∈ B := by
    by_contra hn
    exact hAdmy.2.2.2 ⟨z, ⟨hz.1, fun hz => hn (interior_subset hz)⟩, hz.2⟩
  exact Finset.card_le_one.mp hcard z ((hfinite y).mem_toFinset.mpr ⟨hzB, hz.2⟩)
    x ((hfinite y).mem_toFinset.mpr ⟨hx, he⟩)

private theorem lipschitz_selection_inverse
    {f : E → E} {B V : Set E} (hB : IsCompact B) (hf : ContinuousOn f B)
    (hV : Convex ℝ V) {P : Fin k → E → E} {L : ℝ≥0}
    (hP : ∀ i, LipschitzOnWith L (P i) V)
    (hselect : ∀ x ∈ B, ∃ i, P i (f x) = x)
    (hunique : ∀ y ∈ V, ∃! x, x ∈ B ∧ f x = y) :
    ∃ Q : E → E, LipschitzOnWith L Q V ∧ ∀ x ∈ B, f x ∈ V → Q (f x) = x := by
  classical
  let Q (y : E) := if hy : y ∈ V then (hunique y hy).choose else 0
  have hQ (y : E) (hy : y ∈ V) : Q y ∈ B ∧ f (Q y) = y := by
    rw [show Q y = (hunique y hy).choose from dite_eq_left hy]
    exact (hunique y hy).choose_spec.1
  have hQc : ContinuousOn Q V := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
    intro C hC
    have he : V.domRestrict Q ⁻¹' C = Subtype.val ⁻¹' (f '' (B ∩ C)) := by
      ext y
      change Q y.1 ∈ C ↔ y.1 ∈ f '' (B ∩ C)
      constructor
      · intro hy
        exact ⟨Q y, ⟨(hQ y y.2).1, hy⟩, (hQ y y.2).2⟩
      · rintro ⟨x, hx, he⟩
        have hEq := (hunique y.1 y.2).unique ⟨hx.1, he⟩ (hQ y y.2)
        exact hEq ▸ hx.2
    rw [he]
    exact ((hB.inter_right hC).image_of_continuousOn (hf.mono inter_subset_left)).isClosed.preimage
      continuous_subtype_val
  have hSel : IsFiniteSelectionOn Q P V := by
    refine ⟨hQc, fun y hy => ?_⟩
    obtain ⟨i, hi⟩ := hselect (Q y) (hQ y hy).1
    rw [(hQ y hy).2] at hi
    exact ⟨i, hi.symm⟩
  exact ⟨Q, hSel.lipschitzOnWith hV hP, fun x hx hy =>
    (hunique _ hy).unique (hQ _ hy) ⟨hx, rfl⟩⟩

private theorem local_lipschitz_homeomorph_of_lipschitz_inverse
    {f Q : E → E} {a : E} {U B V : Set E} {K L : ℝ≥0}
    (hBU : B ⊆ U) (hB : IsOpen B) (hV : IsOpen V) (ha : a ∈ B) (hfa : f a ∈ V)
    (hf : LipschitzOnWith K f B) (hQ : LipschitzOnWith L Q V)
    (hinv : ∀ x ∈ B, f x ∈ V → Q (f x) = x) :
    IsLocallyLipschitzHomeomorphAtOn U f a := by
  let W : Set E := B ∩ f ⁻¹' V
  have hWo : IsOpen W := hf.continuousOn.isOpen_inter_preimage hB hV
  refine ⟨W, inter_subset_left.trans hBU, hWo, ⟨ha, hfa⟩, K, L,
    hf.mono inter_subset_left, AntilipschitzWith.of_le_mul_dist ?_⟩
  intro x y
  have hx : f (x : E) ∈ V := x.2.2
  have hy : f (y : E) ∈ V := y.2.2
  have h := hQ.dist_le_mul (f x) hx (f y) hy
  rw [hinv x x.2.1 hx, hinv y y.2.1 hy] at h
  exact h

/-- The local inverse conclusion of **Theorem 4.6.5** of
[facchinei2003finite] follows from a unit local index and a finite
selection whose chart determinants have a common nonzero sign.
Every chart is based at the common selected value. -/
theorem theorem_4_6_5_local_inverse_of_unit_index_and_coherent_charts
    (d : BrouwerDegree E) {f : E → E} {P : Fin k → E → E} {U : Set E} {a : E}
    (hf : IsPiecewiseC1WithOn f P U) (hU : IsOpen U) (ha : a ∈ U)
    (hbase : ∀ i, P i a = f a) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hs : ∀ i, 0 < (σ : ℝ) * (fderiv ℝ (P i) a).toLinearMap.det)
    (hidx : d.index f a = 1 ∨ d.index f a = -1) :
    IsLocallyLipschitzHomeomorphAtOn U f a := by
  classical
  let L (i : Fin k) := fderiv ℝ (P i) a
  have hPa (i : Fin k) := (hf.2 i a ha).contDiffAt (hU.mem_nhds ha)
  have hUnit (i : Fin k) : IsUnit (L i) := by
    exact unit_of_det_ne_zero (fun hz => lt_irrefl (0 : ℝ) (by simpa [L, hz] using hs i))
  let D (i : Fin k) : E ≃L[ℝ] E := (LinearEquiv.ofBijective (L i).toLinearMap
    ((ContinuousLinearMap.isUnit_iff_bijective.mp (hUnit i)))).toContinuousLinearEquiv
  have hJ (i : Fin k) : HasFDerivAt (P i) (D i : E →L[ℝ] E) a :=
    ((hPa i).differentiableAt one_ne_zero).hasFDerivAt
  let e (i : Fin k) := (hPa i).toOpenPartialHomeomorph (P i) (hJ i) one_ne_zero
  have he_apply (i : Fin k) (x : E) : e i x = P i x := rfl
  have hea (i : Fin k) : a ∈ (e i).source :=
    (hPa i).mem_toOpenPartialHomeomorph_source (hJ i) one_ne_zero
  have heInv (i : Fin k) : ContDiffAt ℝ 1 (e i).symm (f a) := by
    rw [← hbase i]
    exact (hPa i).to_localInverse (hJ i) one_ne_zero
  have hNear (i : Fin k) : ∀ᶠ x in 𝓝 a,
      0 < (σ : ℝ) * (fderiv ℝ (P i) x).toLinearMap.det := by
    have hcont : ContinuousAt (fun x => (σ : ℝ) * (fderiv ℝ (P i) x).toLinearMap.det) a :=
      continuousAt_const.mul (ContinuousLinearMap.continuous_det.continuousAt.comp
        ((hPa i).continuousAt_fderiv one_ne_zero))
    exact hcont.tendsto.eventually_const_lt (hs i)
  have hsource : ∀ᶠ x in 𝓝 a, ∀ i, x ∈ (e i).source :=
    eventually_all.mpr (fun i => (e i).open_source.mem_nhds (hea i))
  obtain ⟨r₀, hr₀, hrLip, K, hK⟩ := hf.exists_lipschitzOnWith hU ha
  have hn : ∀ᶠ x in 𝓝 a, x ∈ ball a r₀ := ball_mem_nhds a hr₀
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hsource.and (eventually_all.mpr hNear)).and hn)
  let B := ball a (r / 2)
  have hclose : closure B ⊆ ball a r :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr))
  have hBU : closure B ⊆ U := fun x hx => hrLip (hball (hclose hx)).2
  have hBsource (x : E) (hx : x ∈ closure B) (i : Fin k) : x ∈ (e i).source :=
    (hball (hclose hx)).1.1 i
  have hBsign (x : E) (hx : x ∈ B) : 0 < σ * d.index f x :=
    index_sign_of_piecewiseC1_charts d hf hU (hBU (subset_closure hx)) hσ
      (hball (hclose (subset_closure hx))).1.2
  have haq : a ∈ B := mem_ball_self (half_pos hr)
  have hroot {x : E} (hx : x ∈ closure B) (he : f x = f a) : x = a := by
    obtain ⟨i, hi⟩ := hf.1.2 x (hBU hx)
    apply (e i).injOn (hBsource x hx i) (hea i)
    rw [he_apply, he_apply, ← hi, he, hbase i]
  have hAdm : BrouwerDegree.Admissible f B (f a) := by
    refine ⟨isOpen_ball, isBounded_ball, hf.1.1.mono hBU, ?_⟩
    rintro ⟨x, hx, he⟩
    have hxB : x ∈ B := (hroot hx.1 he).symm ▸ haq
    have hBo : IsOpen B := isOpen_ball
    exact hx.2 (hBo.interior_eq.symm ▸ hxB)
  have hIso : BrouwerDegree.IsIsolatingNeighborhood f a B :=
    ⟨hAdm, haq, fun x hx => hroot (subset_closure hx)⟩
  have hvalσ : σ * d.index f a = 1 := by
    have hp := hBsign a haq
    rcases hσ with rfl | rfl <;> rcases hidx with h | h <;> omega
  have hfinite (y : E) : {x ∈ B | f x = y}.Finite := by
    have hsingle (i : Fin k) : ({x ∈ (e i).source | e i x = y} : Set E).Subsingleton := by
      rintro x ⟨hx, hxe⟩ z ⟨hz, hze⟩
      exact (e i).injOn hx hz (hxe.trans hze.symm)
    refine (finite_iUnion fun i => (hsingle i).finite).subset ?_
    rintro x ⟨hx, he⟩
    obtain ⟨i, hi⟩ := hf.1.2 x (hBU (subset_closure hx))
    exact mem_iUnion.mpr
      ⟨i, hBsource x (subset_closure hx) i, (he_apply i x).trans (hi.symm.trans he)⟩
  have hval : σ * d.value f B (f a) = 1 := by rw [← d.index_eq_value hIso, hvalσ]
  obtain ⟨ρ, hρ, hunique⟩ := nearby_fibers_unique d hAdm hBsign hval hfinite
  choose C U' hU' hC using fun i => (heInv i).exists_lipschitzOnWith
  have hnear : ∀ᶠ y in 𝓝 (f a), y ∈ ball (f a) ρ ∧ ∀ i, y ∈ U' i :=
    (show ∀ᶠ y in 𝓝 (f a), y ∈ ball (f a) ρ from ball_mem_nhds _ hρ).and
      (eventually_all.mpr hU')
  obtain ⟨s, hs₀, hs⟩ := Metric.mem_nhds_iff.mp hnear
  let V := ball (f a) s
  let LQ := Finset.univ.sup C
  have hselect (x : E) (hx : x ∈ closure B) : ∃ i, (e i).symm (f x) = x := by
    obtain ⟨i, hi⟩ := hf.1.2 x (hBU hx)
    refine ⟨i, ?_⟩
    rw [hi, ← he_apply]
    exact (e i).left_inv (hBsource x hx i)
  have hVlip (i : Fin k) : LipschitzOnWith LQ (e i).symm V :=
    ((hC i).weaken (Finset.le_sup (Finset.mem_univ i))).mono (fun _ hy => (hs hy).2 i)
  obtain ⟨Q, hLipQ, hQ⟩ := lipschitz_selection_inverse isBounded_ball.isCompact_closure
    (hf.1.1.mono hBU) (convex_ball _ _) hVlip hselect (fun y hy => hunique y (hs hy).1)
  have hBK : LipschitzOnWith K f B :=
    hK.mono (subset_closure.trans fun x hx => (hball (hclose hx)).2)
  exact local_lipschitz_homeomorph_of_lipschitz_inverse
    (subset_closure.trans hBU) isOpen_ball isOpen_ball haq (mem_ball_self hs₀)
    hBK hLipQ (fun x hx => hQ x (subset_closure hx))

/-- The local inverse conclusion of **Theorem 4.6.5** of
[facchinei2003finite] follows from a bijective Bouligand model and a
finite selection whose chart determinants have a common nonzero sign.
Every chart is based at the common selected value. -/
theorem theorem_4_6_5_local_inverse_of_coherent_charts
    (d : BrouwerDegree E) {f : E → E} {P : Fin k → E → E} {U : Set E} {a : E}
    (hf : IsPiecewiseC1WithOn f P U) (hU : IsOpen U) (ha : a ∈ U)
    (hbase : ∀ i, P i a = f a) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hs : ∀ i, 0 < (σ : ℝ) * (fderiv ℝ (P i) a).toLinearMap.det)
    (hD : Function.Bijective (bouligandDerivative f a)) :
    IsLocallyLipschitzHomeomorphAtOn U f a := by
  classical
  have hLim (M : E →L[ℝ] E) (hM : M ∈ definition_4_6_2 U f a) : IsUnit M := by
    change M ∈ limitingJacobianWithin f U a at hM
    rw [hf.limitingJacobianWithin_eq hU ha] at hM
    obtain ⟨i, _, rfl⟩ := hM
    exact unit_of_det_ne_zero (fun hz => lt_irrefl (0 : ℝ) (by simpa [hz] using hs i))
  have heq := theorem_4_6_5_index_eq d hf hU ha hLim
  have hPA : IsPiecewiseAffine (bouligandDerivative f a) := by
    obtain ⟨hc, S, hS⟩ := (lemma_4_6_1 hf hU ha).2.1
    refine ⟨hc, S.image ContinuousLinearMap.toContinuousAffineMap, fun x => ?_⟩
    obtain ⟨P, hP, he⟩ := hS x
    exact ⟨P.toContinuousAffineMap, Finset.mem_image.mpr ⟨P, hP, rfl⟩, he⟩
  obtain ⟨u, hu, hidx⟩ := hPA.exists_index_eq_unit_of_injective_of_degree hD.1 d
  exact theorem_4_6_5_local_inverse_of_unit_index_and_coherent_charts d hf hU ha hbase hσ hs
    ((heq.trans (hidx 0)).symm ▸ hu)

end FacchineiPang.Chapter04
