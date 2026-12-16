/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PreparedClosure
import Numlib.Analysis.Analytic.PreparedSignFamilies
import Numlib.Analysis.Analytic.SubanalyticClosure

/-!
# Topological closures of semianalytic and subanalytic sets
-/

open Bornology Filter Metric Polynomial Set SignType Topology

namespace RealAnalyticGeometry

private theorem IsSemianalytic.closure_of_induction {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {S : Set E} (hS : IsSemianalytic S)
    (hbase : ∀ {B : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)))},
      IsSemianalytic B → IsSemianalytic (_root_.closure B)) :
    IsSemianalytic (_root_.closure S) := by
  classical
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
  apply IsSemianalytic.of_locally_eq
  intro x
  obtain ⟨A, P, hA, hRep⟩ := exists_analytic_sign_germs (fun _ : Unit => S) (fun _ => hS) x
  obtain ⟨e, d, a, σ, ha, hs⟩ := exists_prepared_sign_family (fun i : A => i.val) x hA
  let φ : H × ℝ ≃ₜ E := e.toHomeomorph.trans (Homeomorph.addRight x)
  have hφ (z : H × ℝ) : φ z = x + e z := add_comm _ _
  have hφ₀ : φ (0, 0) = x := by change φ 0 = x; simp [hφ]
  have hφt : Tendsto φ (𝓝 ((0, 0) : H × ℝ)) (𝓝 x) :=
    hφ₀ ▸ φ.continuous.continuousAt.tendsto
  let Q (s : A → SignType) := P () (fun i => σ i * s i)
  have hEq : ∀ᶠ z : H × ℝ in 𝓝 (0, 0), φ z ∈ S ↔
      Q (fun i => sign ((monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2)) := by
    filter_upwards [hφt.eventually hRep, hs] with z hz hsign
    rw [hz ()]
    exact iff_of_eq (congrArg (P ()) (funext fun i => by rw [hφ]; exact hsign i))
  have hcoeff : ∀ᶠ y in 𝓝 (0 : H), ∀ i : A, ∀ j ∈ Finset.range (d i),
      AnalyticAt ℝ (a i j) y :=
    eventually_all.mpr fun i => (eventually_all_finset (Finset.range (d i))).mpr
      fun j _ => (ha i j).eventually_analyticAt
  obtain ⟨s₁, hs₁, hB₁⟩ := Metric.mem_nhds_iff.mp hEq
  obtain ⟨s₂, hs₂, hB₂⟩ := Metric.mem_nhds_iff.mp hcoeff
  let r := min (s₁ / 2) (s₂ / 2)
  have hr : 0 < r := lt_min (half_pos hs₁) (half_pos hs₂)
  have hr₁ : r < s₁ := (min_le_left _ _).trans_lt (half_lt_self hs₁)
  have hr₂ : r < s₂ := (min_le_right _ _).trans_lt (half_lt_self hs₂)
  let T := closedBall (0 : H) r
  have hTc : IsCompact T := isCompact_closedBall _ _
  have hTs : IsSemianalytic T := isSemianalytic_closedBall _ _
  have hTa (i : A) (j : ℕ) (hj : j < d i) : AnalyticOnNhd ℝ (a i j) T :=
    fun y hy => hB₂ (closedBall_subset_ball hr₂ hy) i j (Finset.mem_range.mpr hj)
  let b (i : A) (j : ℕ) : analyticOnNhdSubring T :=
    if h : j < d i then ⟨a i j, hTa i j h⟩ else 0
  have hpoly (z : H × ℝ) (i : A) :
      (monicWithLowerCoefficients (d i) (fun j => (b i j).val z.1)).eval z.2 =
        (monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2 := by
    simp only [eval_monicWithLowerCoefficients]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by simp only [b, dite_eq_left (Finset.mem_range.mp hj)]
  let B := {z : H × ℝ | z.1 ∈ T ∧ z.2 ∈ Ioo (-r) r ∧
    Q (fun i => sign ((monicWithLowerCoefficients (d i) (fun j => (b i j).val z.1)).eval z.2))}
  have hB : IsSemianalytic (_root_.closure B) :=
    isSemianalytic_closure_of_bounded_prepared_signs hTc hTs (-r) r d b Q (fun _ hs => hbase hs)
  let W := ball (0 : H) r ×ˢ Ioo (-r) r
  have hW : IsOpen W := isOpen_ball.prod isOpen_Ioo
  have hW₀ : (0, 0) ∈ W := ⟨mem_ball_self hr, neg_lt_zero.mpr hr, hr⟩
  have hWsub : W ⊆ ball ((0, 0) : H × ℝ) s₁ := by
    intro z hz
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hz.1.trans hr₁,
      by simpa only [Real.dist_0_eq_abs] using (abs_lt.mpr hz.2).trans hr₁⟩
  have hBW {z : H × ℝ} (hz : z ∈ W) : φ z ∈ S ↔ z ∈ B := by
    have hzT : z.1 ∈ T := ball_subset_closedBall hz.1
    have he := hB₁ (hWsub hz)
    exact he.trans ⟨fun hp => ⟨hzT, hz.2, by simpa only [hpoly] using hp⟩,
      fun hz' => by simpa only [hpoly] using hz'.2.2⟩
  have hBcl {z : H × ℝ} (hz : z ∈ W) : z ∈ _root_.closure (φ ⁻¹' S) ↔ z ∈ _root_.closure B := by
    rw [mem_closure_iff_frequently, mem_closure_iff_frequently]
    have hneigh : ∀ᶠ w in 𝓝 z, w ∈ W := hW.mem_nhds hz
    exact ⟨fun h => h.mp (hneigh.mono fun _ hw => (hBW hw).mp),
      fun h => h.mp (hneigh.mono fun _ hw => (hBW hw).mpr)⟩
  have hφinv : AnalyticOnNhd ℝ φ.symm univ := by
    intro y _
    have he : (φ.symm : E → H × ℝ) = fun y => e.symm (y - x) := by
      funext z
      apply φ.injective
      rw [φ.apply_symm_apply, hφ, e.apply_symm_apply]
      abel
    rw [he]
    exact (e.symm.toContinuousLinearMap.analyticAt _).fun_comp
      (analyticAt_id.sub analyticAt_const)
  refine ⟨φ '' W, φ.isOpenMap _ hW, ⟨(0, 0), hW₀, hφ₀⟩,
    φ.symm ⁻¹' _root_.closure B, hB.preimage hφinv, ?_⟩
  ext y
  have hy : y ∈ φ '' W ↔ φ.symm y ∈ W := by
    rw [φ.image_eq_preimage_symm]
    rfl
  simp only [mem_inter_iff, hy, mem_preimage]
  refine and_congr_left fun hw => ?_
  have he : y ∈ _root_.closure S ↔ φ.symm y ∈ _root_.closure (φ ⁻¹' S) := by
    rw [← φ.preimage_closure, mem_preimage, φ.apply_symm_apply]
  exact he.trans (hBcl hw)

/-- The topological closure of a semianalytic set in a finite-dimensional
real normed space is semianalytic. -/
theorem IsSemianalytic.closure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsSemianalytic S) : IsSemianalytic (_root_.closure S) := by
  have hInd : ∀ n : ℕ, ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [FiniteDimensional ℝ X], Module.finrank ℝ X = n →
      ∀ {B : Set X}, IsSemianalytic B → IsSemianalytic (_root_.closure B) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X _ _ _ hdim B hB
      by_cases hX : Nontrivial X
      · let _ : Nontrivial X := hX
        have hn : 0 < n := hdim ▸ Module.finrank_pos
        refine hB.closure_of_induction ?_
        let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ X - 1))
        have hdimH : Module.finrank ℝ H = n - 1 := by simp [H, hdim]
        exact fun {_} h => ih (n - 1) (by omega) H hdimH h
      · let _ : Subsingleton X := not_nontrivial_iff_subsingleton.mp hX
        have hclosed : IsClosed B := (show B.Subsingleton from fun a _ b _ =>
          Subsingleton.elim a b).isClosed
        rwa [hclosed.closure_eq]
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : H ≃L[ℝ] E := (LinearEquiv.ofFinrankEq H E (by simp [H])).toContinuousLinearEquiv
  have h := hInd _ H rfl (hS.preimage (e.toContinuousLinearMap.analyticOnNhd univ))
  have h' := h.preimage (e.symm.toContinuousLinearMap.analyticOnNhd univ)
  change IsSemianalytic (e.toHomeomorph.symm ⁻¹' _root_.closure (e.toHomeomorph ⁻¹' S)) at h'
  rw [← e.toHomeomorph.preimage_closure, ← preimage_comp] at h'
  simpa using h'

/-- The topological closure of a subanalytic set in finite dimensions
is subanalytic. -/
theorem IsSubanalytic.closure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsSubanalytic S) : IsSubanalytic (_root_.closure S) := by
  intro x
  obtain ⟨U, hU, hxU, hproj⟩ := (hS x).exists_local_boundedProjection
  obtain ⟨m, hm, A, hb, hA, he⟩ := hproj
  have hAc := hb.isCompact_closure
  have hclosed : _root_.closure (Prod.fst '' A) = Prod.fst '' _root_.closure A :=
    (closure_minimal (image_mono subset_closure) (hAc.image continuous_fst).isClosed).antisymm
      continuous_fst.continuousOn.image_closure
  have hW : IsSubanalytic (_root_.closure (S ∩ U)) := by
    rw [he, hclosed]
    exact (HasBoundedSemianalyticProjection.of_witness (F := EuclideanSpace ℝ (Fin m))
      (by simpa using hm) hb.closure hA.closure rfl).isSubanalytic
  have heq : _root_.closure S ∩ U = _root_.closure (S ∩ U) ∩ U := by
    ext y
    refine and_congr_left fun hy => ?_
    rw [mem_closure_iff_frequently, mem_closure_iff_frequently]
    have hneigh : ∀ᶠ w in 𝓝 y, w ∈ U := hU.mem_nhds hy
    exact ⟨fun h => h.mp (hneigh.mono fun _ hyU hyS => ⟨hyS, hyU⟩),
      fun h => h.mono fun _ hyS => hyS.1⟩
  exact (hW x).congr_on_open hU hxU heq

end RealAnalyticGeometry
