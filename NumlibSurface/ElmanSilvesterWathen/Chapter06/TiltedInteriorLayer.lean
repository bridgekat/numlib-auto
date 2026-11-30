/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter06.TiltedLayerBarriers

/-!
# Elman, Silvester and Wathen, Chapter 6: Localization for the discontinuous Dirichlet benchmark of Example 6.1.3

The barriers are compared on the two open sides of the jump streamline. Their values control the
exceptional points using only the interior bound. Thus neither the bottom jump nor the incompatible
upper right corner is assigned a continuous trace in this result. This material accompanies Chapter
6 of [elman2014finite].
-/

open Filter Set TopologicalSpace
open scoped InnerProductSpace Laplacian Topology

namespace ElmanSilvesterWathen.Chapter06

noncomputable section

local notation "V" => FlowSpace 2
local notation "L[" ε "]" => convectionDiffusionOperator ε example_6_1_3.wind
local notation "r" => tiltedLayerCoordinate

/-- The physical open square of Example 6.1.3. -/
def tiltedLayerSquare : Set V :=
  {x | x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1}

/-- The closed physical reference square. -/
def tiltedLayerClosedSquare : Set V :=
  {x | x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1}

/-- The bottom jump and the corner with incompatible top and right data. -/
def tiltedLayerExceptionalPoints : Set V :=
  {referenceSquareFacePoint .bottom 0, referenceSquareFacePoint .top 1}

/-- The pointwise trace is the actual Example 6.1.3 datum on each open
face away from the inflow jump. -/
def HasExample613DirichletData (u : V → ℝ) : Prop :=
  ∀ face (t : ℝ), t ∈ Ioo (-1 : ℝ) 1 →
    referenceSquareFacePoint face t ∉ tiltedLayerExceptionalPoints →
    ∀ g : ℝ → ℝ, example_6_1_3.boundary face = .dirichlet g →
      u (referenceSquareFacePoint face t) = g t

private theorem coord_continuous (i : Fin 2) : Continuous (fun x : V => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private theorem r_continuous : Continuous r :=
  ((coord_continuous 1).add (continuous_const.mul (coord_continuous 0))).add continuous_const

private theorem square_open : IsOpen tiltedLayerSquare :=
  (isOpen_Ioo.preimage (coord_continuous 0)).inter (isOpen_Ioo.preimage (coord_continuous 1))

private theorem closedSquare_closed : IsClosed tiltedLayerClosedSquare :=
  (isClosed_Icc.preimage (coord_continuous 0)).inter
    (isClosed_Icc.preimage (coord_continuous 1))

private theorem square_subset_closedSquare : tiltedLayerSquare ⊆ tiltedLayerClosedSquare :=
  fun _ h => ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.le, h.2.2.le⟩⟩

private theorem closedSquare_compact : IsCompact tiltedLayerClosedSquare := by
  apply (isCompact_closedBall (0 : V) 2).of_isClosed_subset closedSquare_closed
  intro x hx
  have h0 : |x 0| ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (abs_le.mpr hx.1)
  have h1 : |x 1| ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (abs_le.mpr hx.2)
  rw [sq_abs] at h0 h1
  rw [Metric.mem_closedBall, dist_zero_right]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  linarith

private theorem face_right_coords (t : ℝ) :
    referenceSquareFacePoint .right t 0 = 1 ∧ referenceSquareFacePoint .right t 1 = t := by
  exact ⟨rfl, rfl⟩

private theorem face_bottom_coords (t : ℝ) :
    referenceSquareFacePoint .bottom t 0 = t ∧ referenceSquareFacePoint .bottom t 1 = -1 := by
  exact ⟨rfl, rfl⟩

private theorem square_avoids_exceptions :
    tiltedLayerSquare ⊆ tiltedLayerClosedSquare \ tiltedLayerExceptionalPoints := by
  intro x hx
  refine ⟨square_subset_closedSquare hx, ?_⟩
  simp only [tiltedLayerExceptionalPoints, mem_insert_iff, mem_singleton_iff]
  intro h
  rcases h with h | h <;> subst x
  · exact (lt_irrefl (-1 : ℝ)) hx.2.1
  · exact (lt_irrefl (1 : ℝ)) hx.2.2

private theorem rightFace_continuous : Continuous (referenceSquareFacePoint .right) := by
  have he : referenceSquareFacePoint .right =
      fun t => EuclideanSpace.single 0 (1 : ℝ) + t • EuclideanSpace.single 1 (1 : ℝ) := by
    funext t
    ext i
    fin_cases i <;> simp [referenceSquareFacePoint, EuclideanSpace.single]
  rw [he]
  exact continuous_const.add (continuous_id.smul continuous_const)

private theorem rightFace_good {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hT : t < 1) :
    referenceSquareFacePoint .right t ∈ tiltedLayerClosedSquare \ tiltedLayerExceptionalPoints := by
  refine ⟨⟨by constructor <;> norm_num [referenceSquareFacePoint],
      by simpa only [(face_right_coords t).2] using ht⟩, ?_⟩
  simp only [tiltedLayerExceptionalPoints, mem_insert_iff, mem_singleton_iff]
  intro h
  rcases h with h | h
  · have hx := congrArg (fun z : V => z 0) h
    change (1 : ℝ) = 0 at hx
    norm_num at hx
  · have hx := congrArg (fun z : V => z 1) h
    exact hT.ne (show t = 1 from hx)

private theorem rightFace_data {u : V → ℝ}
    (hc : ContinuousOn u (tiltedLayerClosedSquare \ tiltedLayerExceptionalPoints))
    (hdata : HasExample613DirichletData u) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hT : t < 1) :
    u (referenceSquareFacePoint .right t) = 1 := by
  have hm : MapsTo (referenceSquareFacePoint .right) (Ioo (-1 : ℝ) 1)
      (tiltedLayerClosedSquare \ tiltedLayerExceptionalPoints) :=
    fun _ h => rightFace_good ⟨h.1.le, h.2.le⟩ h.2
  have htcl : t ∈ closure (Ioo (-1 : ℝ) 1) := by
    rwa [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  have : NeBot (𝓝[Ioo (-1 : ℝ) 1] t) := mem_closure_iff_nhdsWithin_neBot.mp htcl
  have hface : ContinuousWithinAt (referenceSquareFacePoint .right) (Ioo (-1 : ℝ) 1) t :=
    rightFace_continuous.continuousAt.continuousWithinAt
  have hlim := (hc _ (rightFace_good ht hT)).tendsto.comp (hface.tendsto_nhdsWithin hm)
  have he : (fun t => u (referenceSquareFacePoint .right t)) =ᶠ[𝓝[Ioo (-1 : ℝ) 1] t]
      fun _ => (1 : ℝ) := eventually_mem_nhdsWithin.mono fun z hz =>
    hdata .right z hz (hm hz).2 (fun _ => 1) rfl
  exact tendsto_nhds_unique hlim ((tendsto_congr' he).2 tendsto_const_nhds)

private def side (σ : ℝ) : Set V := tiltedLayerSquare ∩ {x | 0 < σ * r x}

private theorem side_open (σ : ℝ) : IsOpen (side σ) :=
  square_open.inter (isOpen_lt continuous_const (continuous_const.mul r_continuous))

private theorem side_closure {σ : ℝ} {x : V} (hx : x ∈ closure (side σ)) :
    x ∈ tiltedLayerClosedSquare ∧ 0 ≤ σ * r x := by
  have hC : IsClosed (tiltedLayerClosedSquare ∩ {x : V | 0 ≤ σ * r x}) :=
    closedSquare_closed.inter (isClosed_le continuous_const (continuous_const.mul r_continuous))
  have hsub : side σ ⊆ tiltedLayerClosedSquare ∩ {x : V | 0 ≤ σ * r x} :=
    fun z hy => ⟨square_subset_closedSquare hy.1,
      show 0 ≤ σ * r z from (show 0 < σ * r z from hy.2).le⟩
  exact hC.closure_subset_iff.2 hsub hx

/-- The comparison envelope includes both physical outflow barriers. -/
def tiltedLayerEnvelope (ε σ : ℝ) : V → ℝ :=
  tiltedLayerSideBarrier ε σ + tiltedLayerTopBarrier ε + tiltedLayerLeftBarrier ε

private theorem envelope_regular (ε σ : ℝ) : ContDiff ℝ 2 (tiltedLayerEnvelope ε σ) := by
  obtain ⟨hS, hT, hL⟩ := tiltedLayerBarriers_regular ε σ
  exact (hS.add hT).add hL

private theorem envelope_nonneg (ε σ : ℝ) (x : V) : 0 ≤ tiltedLayerEnvelope ε σ x :=
  add_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le

private theorem envelope_supersolution {ε σ : ℝ} (hε : 0 < ε) (hes : ε ≤ 1 / 64)
    (hσ : σ = -1 ∨ σ = 1) (x : V) : 0 ≤ L[ε] (tiltedLayerEnvelope ε σ) x := by
  obtain ⟨hS, hT, hL⟩ := tiltedLayerBarriers_regular ε σ
  obtain ⟨hTop, hLeft⟩ := tiltedLayerOutflowBarriers_operator hε x
  have hST : ContDiff ℝ 2 (tiltedLayerSideBarrier ε σ + tiltedLayerTopBarrier ε) := hS.add hT
  rw [tiltedLayerEnvelope, tiltedLayerOperator_add hST.contDiffAt hL.contDiffAt,
    tiltedLayerOperator_add hS.contDiffAt hT.contDiffAt, hTop, hLeft, add_zero, add_zero]
  exact tiltedLayerSideBarrier_supersolution hε hes hσ x

private theorem envelope_large (ε σ : ℝ) {x : V} (hx : x ∈ tiltedLayerClosedSquare)
    (h : x 0 = -1 ∨ x 1 = 1 ∨ r x = 0) : 1 ≤ tiltedLayerEnvelope ε σ x := by
  change 1 ≤ tiltedLayerSideBarrier ε σ x + tiltedLayerTopBarrier ε x + tiltedLayerLeftBarrier ε x
  rcases h with hL | hT | hS
  · have he : tiltedLayerLeftBarrier ε x = 1 := by simp [tiltedLayerLeftBarrier, hL]
    rw [he]
    linarith [show 0 ≤ tiltedLayerSideBarrier ε σ x from (Real.exp_pos _).le,
      show 0 ≤ tiltedLayerTopBarrier ε x from (Real.exp_pos _).le]
  · have he : tiltedLayerTopBarrier ε x = 1 := by simp [tiltedLayerTopBarrier, hT]
    rw [he]
    linarith [show 0 ≤ tiltedLayerSideBarrier ε σ x from (Real.exp_pos _).le,
      show 0 ≤ tiltedLayerLeftBarrier ε x from (Real.exp_pos _).le]
  · have he : 1 ≤ tiltedLayerSideBarrier ε σ x := by
      unfold tiltedLayerSideBarrier
      conv_lhs => rw [← Real.exp_zero]
      apply Real.exp_le_exp.2
      simp only [hS, mul_zero, zero_div, sub_zero]
      linarith [hx.2.1]
    linarith [show 0 ≤ tiltedLayerTopBarrier ε x from (Real.exp_pos _).le,
      show 0 ≤ tiltedLayerLeftBarrier ε x from (Real.exp_pos _).le]

private def sideValue (σ : ℝ) : ℝ := if σ = 1 then 1 else 0

private theorem sideValue_abs_le (σ : ℝ) : |sideValue σ| ≤ 1 := by
  unfold sideValue
  split_ifs <;> norm_num

private theorem exceptional_boundary {x : V} (hx : x ∈ tiltedLayerExceptionalPoints) :
    x 1 = 1 ∨ r x = 0 := by
  simp only [tiltedLayerExceptionalPoints, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with h | h <;> subst x
  · right
    change (-1 : ℝ) + Real.sqrt 3 * 0 + 1 = 0
    ring
  · exact Or.inl rfl

private theorem matching_inflow {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) {u : V → ℝ}
    (hc : ContinuousOn u (tiltedLayerClosedSquare \ tiltedLayerExceptionalPoints))
    (hdata : HasExample613DirichletData u) {x : V} (hx : x ∈ tiltedLayerClosedSquare)
    (hside : 0 < σ * r x) (hX : x ∉ tiltedLayerSquare)
    (hnL : x 0 ≠ -1) (hnT : x 1 ≠ 1) (hnR : r x ≠ 0) : u x = sideValue σ := by
  have hgood : x ∉ tiltedLayerExceptionalPoints := fun h =>
    (exceptional_boundary h).elim hnT hnR
  by_cases hR : x 0 = 1
  · have hxpt : referenceSquareFacePoint .right (x 1) = x := by
      ext i
      fin_cases i
      · exact (face_right_coords _).1.trans hR.symm
      · exact (face_right_coords _).2
    have hvalue := rightFace_data hc hdata hx.2 (lt_of_le_of_ne hx.2.2 hnT)
    rw [hxpt] at hvalue
    have hr : 0 < r x := by
      change 0 < x 1 + Real.sqrt 3 * x 0 + 1
      rw [hR, mul_one]
      linarith [hx.2.1, Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
    have hs : σ = 1 := hσ.resolve_left (fun h => by rw [h, neg_one_mul] at hside; linarith)
    simp [sideValue, hs, hvalue]
  · have hxI : x 0 ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hx.1.1 (Ne.symm hnL), lt_of_le_of_ne hx.1.2 hR⟩
    have hB : x 1 = -1 := by
      by_contra hh
      apply hX
      exact ⟨hxI, lt_of_le_of_ne hx.2.1 (Ne.symm hh), lt_of_le_of_ne hx.2.2 hnT⟩
    have hxpt : referenceSquareFacePoint .bottom (x 0) = x := by
      ext i
      fin_cases i
      · exact (face_bottom_coords _).1
      · exact (face_bottom_coords _).2.trans hB.symm
    have hu := hdata .bottom (x 0) hxI (hxpt.symm ▸ hgood)
      (fun t => if 0 < t then 1 else 0) rfl
    rw [hxpt] at hu
    have hr : r x = Real.sqrt 3 * x 0 := by
      change x 1 + Real.sqrt 3 * x 0 + 1 = _
      rw [hB]
      ring
    rw [hr] at hside
    have hroot : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    rcases hσ with h | h
    · have hn : ¬ 0 < x 0 := by
        intro hp
        rw [h, neg_one_mul] at hside
        linarith [mul_pos hroot hp]
      norm_num [sideValue, h, hu, hn]
    · rw [h, one_mul] at hside
      have hp : 0 < x 0 := pos_of_mul_pos_right hside hroot.le
      simp [sideValue, h, hu, hp]

private def signedDefect (a σ : ℝ) (u : V → ℝ) : V → ℝ :=
  a • (u - fun _ => sideValue σ)

private theorem signedDefect_bound {u : V → ℝ} {x : V} {a σ M : ℝ}
    (ha : |a| = 1) (hb : |u x| ≤ M) : signedDefect a σ u x ≤ M + 1 := by
  change a * (u x - sideValue σ) ≤ _
  apply (le_abs_self _).trans
  rw [abs_mul, ha, one_mul, sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add hb (sideValue_abs_le σ))

set_option maxHeartbeats 1300000 in
-- At an exceptional point use the continuous barrier majorant of the bounded defect.
private theorem strictBoundary {ε σ a M δ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    (ha : |a| = 1) (hM : 0 ≤ M) (hδ : 0 < δ) {u : V → ℝ}
    (hbound : ∀ x ∈ tiltedLayerSquare, |u x| ≤ M)
    (hc : ContinuousOn u (tiltedLayerClosedSquare \ tiltedLayerExceptionalPoints))
    (hdata : HasExample613DirichletData u) {y : V} (hy : y ∈ closure (side σ))
    (hn : y ∉ side σ) :
    ∀ᶠ x in 𝓝[side σ] y,
      (signedDefect a σ u - (M + 1) • tiltedLayerEnvelope ε σ -
        δ • tiltedLayerStrictTest) x ≤ 0 := by
  have ⟨hbox, hside⟩ := side_closure hy
  have htest : 0 < tiltedLayerStrictTest y := by
    change 0 < y 1 + 2
    linarith [hbox.2.1]
  have hbar := (envelope_regular ε σ).continuous
  have hstrict := tiltedLayerStrictTest_regular.continuous
  have hM' : 0 ≤ M + 1 := by linarith
  by_cases hh : y 0 = -1 ∨ y 1 = 1 ∨ r y = 0
  · let G (x : V) := (M + 1) - (M + 1) * tiltedLayerEnvelope ε σ x - δ * tiltedLayerStrictTest x
    have hG : Continuous G :=
      (continuous_const.sub (continuous_const.mul hbar)).sub (continuous_const.mul hstrict)
    have hneg : G y < 0 := by
      have hb := mul_le_mul_of_nonneg_left (envelope_large ε σ hbox hh) hM'
      dsimp only [G]
      linarith only [hb, mul_pos hδ htest]
    have he := (hG.continuousAt.continuousWithinAt (s := side σ)).tendsto.eventually_lt_const hneg
    filter_upwards [he, eventually_mem_nhdsWithin] with x hx hxS
    change signedDefect a σ u x - (M + 1) * tiltedLayerEnvelope ε σ x -
      δ * tiltedLayerStrictTest x ≤ 0
    dsimp only [G] at hx
    linarith only [hx, signedDefect_bound (σ := σ) ha (hbound x hxS.1)]
  · push Not at hh
    obtain ⟨hnL, hnT, hnR⟩ := hh
    have hs : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have hs' : 0 < σ * r y :=
      lt_of_le_of_ne hside (Ne.symm (mul_ne_zero hs hnR))
    have hys : y ∉ tiltedLayerSquare := fun h => hn ⟨h, hs'⟩
    have hgood : y ∉ tiltedLayerExceptionalPoints :=
      fun h => (exceptional_boundary h).elim hnT hnR
    have hu := (hc y ⟨hbox, hgood⟩).mono
      (show side σ ⊆ tiltedLayerClosedSquare \ tiltedLayerExceptionalPoints from
        fun _ hx => square_avoids_exceptions hx.1)
    have hg : ContinuousWithinAt
        (signedDefect a σ u - (M + 1) • tiltedLayerEnvelope ε σ - δ • tiltedLayerStrictTest)
        (side σ) y :=
      (((hu.sub continuousWithinAt_const).const_smul a).sub
        (hbar.continuousAt.continuousWithinAt.const_smul (M + 1))).sub
        (hstrict.continuousAt.continuousWithinAt.const_smul δ)
    have hneg :
        (signedDefect a σ u - (M + 1) • tiltedLayerEnvelope ε σ -
          δ • tiltedLayerStrictTest) y < 0 := by
      have he := matching_inflow hσ hc hdata hbox hs' hys hnL hnT hnR
      change a * (u y - sideValue σ) - (M + 1) * tiltedLayerEnvelope ε σ y -
        δ * tiltedLayerStrictTest y < 0
      rw [he, sub_self, mul_zero]
      linarith only [mul_nonneg hM' (envelope_nonneg ε σ y), mul_pos hδ htest]
    exact (hg.tendsto.eventually_lt_const hneg).mono fun _ h => h.le

set_option maxHeartbeats 1600000 in
-- The perturbing affine test excludes a positive local maximum after comparison.
private theorem signedDefect_le_envelope {ε σ a M : ℝ} (hε : 0 < ε) (hes : ε ≤ 1 / 64)
    (hσ : σ = -1 ∨ σ = 1) (ha : |a| = 1) (hM : 0 ≤ M) {u : V → ℝ}
    (hbound : ∀ x ∈ tiltedLayerSquare, |u x| ≤ M)
    (hu : ContDiffOn ℝ 2 u tiltedLayerSquare)
    (hc : ContinuousOn u (tiltedLayerClosedSquare \ tiltedLayerExceptionalPoints))
    (hdata : HasExample613DirichletData u)
    (heq : ∀ x ∈ tiltedLayerSquare, L[ε] u x = 0) {x : V} (hx : x ∈ side σ) :
    signedDefect a σ u x ≤ (M + 1) * tiltedLayerEnvelope ε σ x := by
  let Df := signedDefect a σ u
  let B := tiltedLayerEnvelope ε σ
  have htest : 0 < tiltedLayerStrictTest x := by
    change 0 < x 1 + 2
    linarith [hx.1.2.1]
  by_contra! h
  let δ := (Df x - (M + 1) * B x) / (2 * tiltedLayerStrictTest x)
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) (mul_pos (by norm_num) htest)
  let f := Df - (M + 1) • B - δ • tiltedLayerStrictTest
  have hdf : ContDiffOn ℝ 2 Df (side σ) :=
    ((hu.mono (show side σ ⊆ tiltedLayerSquare from fun _ h => h.1)).sub
      contDiffOn_const).const_smul a
  have hB : ContDiffOn ℝ 2 ((M + 1) • B) (side σ) :=
    (envelope_regular ε σ).contDiffOn.const_smul (M + 1)
  have hAff : ContDiffOn ℝ 2 (δ • tiltedLayerStrictTest) (side σ) :=
    tiltedLayerStrictTest_regular.contDiffOn.const_smul δ
  have hf : ContDiffOn ℝ 2 f (side σ) := (hdf.sub hB).sub hAff
  have hw : Bornology.IsBounded (side σ) :=
    closedSquare_compact.isBounded.subset (fun _ hy => square_subset_closedSquare hy.1)
  have hs (y : V) (hy : y ∈ side σ) : L[ε] f y < 0 := by
    have hn := (side_open σ).mem_nhds hy
    have hu' := hu.contDiffAt (square_open.mem_nhds hy.1)
    have hcu : ContDiffAt ℝ 2 (fun _ : V => sideValue σ) y := contDiffAt_const
    have huSub : ContDiffAt ℝ 2 (u - (fun _ : V => sideValue σ)) y := hu'.sub hcu
    have hD : L[ε] Df y = 0 := by
      change L[ε] (a • (u - fun _ => sideValue σ)) y = 0
      rw [tiltedLayerOperator_smul a ε huSub,
        tiltedLayerOperator_sub hu' hcu, heq _ hy.1, tiltedLayerOperator_const, sub_zero, mul_zero]
    have hDb : ContDiffAt ℝ 2 (Df - (M + 1) • B) y := (hdf.sub hB).contDiffAt hn
    have hBR : ContDiffAt ℝ 2 B y := (envelope_regular ε σ).contDiffAt
    change L[ε] (Df - (M + 1) • B - δ • tiltedLayerStrictTest) y < 0
    rw [tiltedLayerOperator_sub hDb (hAff.contDiffAt hn),
      tiltedLayerOperator_sub (hdf.contDiffAt hn) (hB.contDiffAt hn),
      tiltedLayerOperator_smul (M + 1) ε hBR,
      tiltedLayerOperator_smul δ ε tiltedLayerStrictTest_regular.contDiffAt, hD,
      tiltedLayerStrictTest_operator]
    have he := mul_nonneg (show 0 ≤ M + 1 by linarith) (envelope_supersolution hε hes hσ y)
    have hpos : 0 < δ * (Real.sqrt 3 / 2) :=
      mul_pos hδ (div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num))
    linarith only [he, hpos]
  have hcomp := tiltedLayer_strictComparison hε (side_open σ) hw hf hs
    (fun y hy hn => strictBoundary hσ ha hM hδ hbound hc hdata hy hn) x hx
  change Df x - (M + 1) * B x - δ * tiltedLayerStrictTest x ≤ 0 at hcomp
  have hcancel : δ * tiltedLayerStrictTest x = (Df x - (M + 1) * B x) / 2 := by
    dsimp only [δ]
    field_simp [htest.ne']
  rw [hcancel] at hcomp
  linarith only [h, hcomp]

private theorem signedCoordinate_eq_abs {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) {x : V}
    (hx : x ∈ side σ) : σ * r x = |r x| := by
  have hs : 0 < σ * r x := hx.2
  rcases hσ with h | h
  · rw [h, neg_one_mul] at hs ⊢
    exact (abs_of_neg (neg_pos.mp hs)).symm
  · rw [h, one_mul] at hs ⊢
    exact (abs_of_pos hs).symm

private theorem sideValue_eq_reduced {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) {x : V}
    (hx : x ∈ side σ) : sideValue σ = example_6_1_3_reduced x := by
  have hs : 0 < σ * r x := hx.2
  have hr : (-1 : ℝ) < tiltedStreamlineCoordinate x ↔ 0 < r x := by
    unfold tiltedLayerCoordinate
    constructor <;> intro h <;> linarith only [h]
  rcases hσ with h | h
  · rw [h, neg_one_mul] at hs
    have hn : ¬ 0 < r x := not_lt_of_ge (neg_pos.mp hs).le
    norm_num [sideValue, example_6_1_3_reduced, h, hr, hn]
  · rw [h, one_mul] at hs
    simp [sideValue, example_6_1_3_reduced, h, hr, hs]

/-- **Example 6.1.3** of [elman2014finite]. The full elliptic solution is
localized about the transported inflow jump and the two physical outflows.
The solution is supplied with an interior bound and the actual open-face
data. Continuity is used away from the two exceptional points. -/
theorem tiltedInteriorLayer_example_6_1_3 {ε M : ℝ} (hε : 0 < ε) (hes : ε ≤ 1 / 64)
    (hM : 0 ≤ M) (u : V → ℝ)
    (hbound : ∀ x ∈ tiltedLayerSquare, |u x| ≤ M)
    (hu : ContDiffOn ℝ 2 u tiltedLayerSquare)
    (hc : ContinuousOn u (tiltedLayerClosedSquare \ tiltedLayerExceptionalPoints))
    (hdata : HasExample613DirichletData u)
    (heq : ∀ x ∈ tiltedLayerSquare, L[ε] u x = 0) :
    ∀ x ∈ tiltedLayerSquare, |u x - example_6_1_3_reduced x| ≤ (M + 1) *
      (Real.exp (16 * (x 1 + 1) - |r x| / Real.sqrt ε) +
        tiltedLayerTopBarrier ε x + tiltedLayerLeftBarrier ε x) := by
  intro x hx
  have hs (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) (hside : x ∈ side σ) :
      |u x - example_6_1_3_reduced x| ≤ (M + 1) *
        (Real.exp (16 * (x 1 + 1) - |r x| / Real.sqrt ε) +
          tiltedLayerTopBarrier ε x + tiltedLayerLeftBarrier ε x) := by
    have ha := signedDefect_le_envelope hε hes hσ (by norm_num : |(1 : ℝ)| = 1)
      hM hbound hu hc hdata heq hside
    have hb := signedDefect_le_envelope hε hes hσ (by norm_num : |(-1 : ℝ)| = 1)
      hM hbound hu hc hdata heq hside
    have habs : |u x - sideValue σ| ≤ (M + 1) * tiltedLayerEnvelope ε σ x := by
      change (1 : ℝ) * (u x - sideValue σ) ≤ _ at ha
      change (-1 : ℝ) * (u x - sideValue σ) ≤ _ at hb
      exact abs_le.2 ⟨by linarith only [hb], by linarith only [ha]⟩
    change |u x - sideValue σ| ≤
      (M + 1) * (tiltedLayerSideBarrier ε σ x + tiltedLayerTopBarrier ε x +
        tiltedLayerLeftBarrier ε x) at habs
    rw [sideValue_eq_reduced hσ hside, tiltedLayerSideBarrier,
      signedCoordinate_eq_abs hσ hside] at habs
    exact habs
  rcases lt_trichotomy (r x) 0 with hl | hz | hr
  · exact hs (-1) (Or.inl rfl) ⟨hx, by change 0 < -1 * r x; linarith only [hl]⟩
  · have ht : tiltedStreamlineCoordinate x = -1 := by
      unfold tiltedLayerCoordinate at hz
      linarith
    have habs : |u x - example_6_1_3_reduced x| ≤ M + 1 := by
      rw [example_6_1_3_reduced, ht, ite_eq_right (lt_irrefl _), sub_zero]
      exact (hbound x hx).trans (by linarith)
    have hEnv := envelope_large ε 1 (square_subset_closedSquare hx) (Or.inr (Or.inr hz))
    refine habs.trans ?_
    calc
      M + 1 = (M + 1) * 1 := by ring
      _ ≤ (M + 1) * tiltedLayerEnvelope ε 1 x :=
        mul_le_mul_of_nonneg_left hEnv (by linarith)
      _ = _ := by simp [tiltedLayerEnvelope, tiltedLayerSideBarrier, hz]
  · exact hs 1 (Or.inr rfl) ⟨hx, by change 0 < 1 * r x; linarith only [hr]⟩

set_option maxHeartbeats 1400000 in
-- Control each exponential by one quarter of the fixed level.
/-- Away from the physical left and top outflows, a fixed nonzero defect
level lies in an explicit strip of width proportional to the square root
of diffusivity around the physical jump streamline. -/
theorem tiltedInteriorLayer_level_strip {ε M η d : ℝ} (hε : 0 < ε) (hes : ε ≤ 1 / 64)
    (hM : 0 ≤ M) (hη : 0 < η) (hη₁ : η ≤ 1) (hd : 0 < d)
    (hscale : ε ≤ d / (2 * Real.log (4 * (M + 1) / η)))
    (u : V → ℝ)
    (hbound : ∀ x ∈ tiltedLayerSquare, |u x| ≤ M)
    (hu : ContDiffOn ℝ 2 u tiltedLayerSquare)
    (hc : ContinuousOn u (tiltedLayerClosedSquare \ tiltedLayerExceptionalPoints))
    (hdata : HasExample613DirichletData u)
    (heq : ∀ x ∈ tiltedLayerSquare, L[ε] u x = 0) {x : V} (hx : x ∈ tiltedLayerSquare)
    (hleft : d ≤ x 0 + 1) (htop : d ≤ 1 - x 1)
    (hlevel : η ≤ |u x - example_6_1_3_reduced x|) :
    |r x| < (32 + Real.log (4 * (M + 1) / η)) * Real.sqrt ε := by
  let q := Real.log (4 * (M + 1) / η)
  have hq : 0 < q := Real.log_pos ((lt_div_iff₀ hη).2 (by linarith only [hM, hη₁]))
  have hm : 0 < M + 1 := by linarith
  have hqε : q * ε ≤ d / 2 := by
    have he := (le_div_iff₀ (show 0 < 2 * q by positivity)).1 hscale
    linarith only [he]
  have hroot : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hsmall : Real.exp (-q) = η / (4 * (M + 1)) := by
    dsimp only [q]
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  by_contra! hfar
  have hfar' : 32 + q ≤ |r x| / Real.sqrt ε :=
    (le_div_iff₀ hroot).2 hfar
  have hS : Real.exp (16 * (x 1 + 1) - |r x| / Real.sqrt ε) ≤ Real.exp (-q) :=
    Real.exp_le_exp.2 (by linarith only [hx.2.2, hfar'])
  have hL : tiltedLayerLeftBarrier ε x ≤ Real.exp (-q) := by
    unfold tiltedLayerLeftBarrier
    apply Real.exp_le_exp.2
    apply (div_le_iff₀ hε).2
    linarith only [hleft, hqε]
  have hroot3 : 1 ≤ Real.sqrt 3 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hT : tiltedLayerTopBarrier ε x ≤ Real.exp (-q) := by
    unfold tiltedLayerTopBarrier
    apply Real.exp_le_exp.2
    apply (div_le_iff₀ hε).2
    have hstep := mul_le_mul_of_nonneg_right
      (show x 1 - 1 ≤ -d by linarith only [htop])
      (show 0 ≤ Real.sqrt 3 / 2 by positivity)
    have hstep' := mul_le_mul_of_nonpos_left
      (show (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 by linarith only [hroot3]) (neg_nonpos.mpr hd.le)
    linarith only [hstep, hstep', hqε]
  have hE := tiltedInteriorLayer_example_6_1_3 hε hes hM u hbound hu hc hdata heq x hx
  have habs := (hlevel.trans hE).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hS hT) hL) hm.le)
  rw [hsmall] at habs
  have he : (M + 1) * (η / (4 * (M + 1)) + η / (4 * (M + 1)) + η / (4 * (M + 1))) =
      3 * η / 4 := by
    field_simp
    ring
  rw [he] at habs
  linarith only [hη, habs]

private def tiltedNormal : V := WithLp.toLp 2 ![Real.sqrt 3, 1]

private theorem tiltedNormal_norm : ‖tiltedNormal‖ = 2 := by
  have h₃ : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (Real.sqrt 3) ^ 2 + (1 : ℝ) ^ 2 = 2 ^ 2
  rw [h₃]
  norm_num

/-- The affine coordinate is twice the perpendicular distance, witnessed
by the orthogonal projection onto the physical jump line. -/
theorem tiltedLayer_perpendicular_projection (x : V) :
    ∃ y : V, r y = 0 ∧ dist x y = |r x| / 2 := by
  let n := tiltedNormal
  let y := x - (r x / 4) • n
  have hn0 : n 0 = Real.sqrt 3 := rfl
  have hn1 : n 1 = 1 := rfl
  have h₃ : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm : ‖n‖ = 2 := tiltedNormal_norm
  refine ⟨y, ?_, ?_⟩
  · have he : r y = r x - (r x / 4) * ((Real.sqrt 3) ^ 2 + 1) := by
      unfold tiltedLayerCoordinate tiltedStreamlineCoordinate
      dsimp only [y]
      rw [PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, hn0, hn1]
      simp only [smul_eq_mul, tiltedLayerCoordinate, tiltedStreamlineCoordinate]
      ring
    rw [he, h₃]
    ring
  · rw [dist_eq_norm, show x - y = (r x / 4) • n by dsimp only [y]; abel,
      norm_smul, Real.norm_eq_abs, hnorm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring


/-- The physical distance to the jump line is half the absolute value
of its affine defining function. -/
theorem tiltedLayer_dist_jump (x : V) :
    Metric.infDist x {y | r y = 0} = |r x| / 2 := by
  obtain ⟨z, hz, hdist⟩ := tiltedLayer_perpendicular_projection x
  have hz' : z ∈ {y | r y = 0} := hz
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hz').trans_eq hdist)
    ((Metric.le_infDist ⟨z, hz'⟩).2 ?_)
  intro y hy
  have he : r x = ⟪tiltedNormal, x - y⟫_ℝ := by
    calc
      r x = r x - r y := by rw [show r y = 0 from hy, sub_zero]
      _ = _ := by
        rw [EuclideanSpace.real_inner_eq_sum, Fin.sum_univ_two]
        change x 1 + Real.sqrt 3 * x 0 + 1 - (y 1 + Real.sqrt 3 * y 0 + 1) =
          Real.sqrt 3 * (x 0 - y 0) + 1 * (x 1 - y 1)
        ring
  have hb := abs_real_inner_le_norm tiltedNormal (x - y)
  rw [← he, tiltedNormal_norm, ← dist_eq_norm] at hb
  linarith

end

end ElmanSilvesterWathen.Chapter06
