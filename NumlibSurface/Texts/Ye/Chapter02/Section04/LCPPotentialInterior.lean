/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Set.RelativeInterior
import NumlibSurface.Texts.Ye.Chapter02.Section04.PotentialLevelSetClosure

/-!
# Ye, Section 2.4: Relative interiors of linear complementarity potential levels

Corollary 2.14(ii) of [ye1997interior] characterizes the relative interior of
a potential level by a strict potential inequality on its natural domain.
The positive residual map provides an arbitrarily small increase of all
coordinate products at any strictly feasible point.
-/

open Matrix Set Filter Topology
open scoped Matrix

namespace Ye

variable {n : Type*} [Fintype n]

/-- The vector primal-dual potential is continuous at positive coordinate pairs. -/
theorem continuousAt_lpPrimalDualPotential [Nonempty n] (ρ : ℝ)
    {p : (n → ℝ) × (n → ℝ)} (hp₁ : ∀ i, 0 < p.1 i) (hp₂ : ∀ i, 0 < p.2 i) :
    ContinuousAt (fun z : (n → ℝ) × (n → ℝ) ↦ lpPrimalDualPotential ρ z.1 z.2) p := by
  unfold lpPrimalDualPotential dualAnalyticPotential
  have hg : Continuous (fun z : (n → ℝ) × (n → ℝ) ↦ z.1 ⬝ᵥ z.2) := by
    unfold dotProduct
    fun_prop
  have hgap : 0 < p.1 ⬝ᵥ p.2 :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hp₁ i) (hp₂ i)) Finset.univ_nonempty
  have hlog : ContinuousAt (fun z : (n → ℝ) × (n → ℝ) ↦ Real.log (z.1 ⬝ᵥ z.2)) p :=
    ContinuousAt.comp' (f := fun z : (n → ℝ) × (n → ℝ) ↦ z.1 ⬝ᵥ z.2)
      (Real.continuousAt_log hgap.ne') hg.continuousAt
  have hterm (i : n) : ContinuousAt
      (fun z : (n → ℝ) × (n → ℝ) ↦ Real.log (z.1 i * z.2 i)) p := by
    have hi : Continuous (fun z : (n → ℝ) × (n → ℝ) ↦ z.1 i * z.2 i) := by fun_prop
    exact ContinuousAt.comp' (f := fun z : (n → ℝ) × (n → ℝ) ↦ z.1 i * z.2 i)
      (Real.continuousAt_log (mul_pos (hp₁ i) (hp₂ i)).ne') hi.continuousAt
  have hsum (s : Finset n) : ContinuousAt
      (fun z : (n → ℝ) × (n → ℝ) ↦ ∑ i ∈ s, Real.log (z.1 i * z.2 i)) p := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuousAt_const
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hterm i).add ih
  exact (continuousAt_const.mul hlog).sub (hsum Finset.univ)

private def lcpAffineGraph (M : Matrix n n ℝ) (q : n → ℝ) :
    AffineSubspace ℝ ((n → ℝ) × (n → ℝ)) where
  carrier := {p | p.2 = M *ᵥ p.1 + q}
  smul_vsub_vadd_mem' := by
    intro t a b c ha hb hc
    change a.2 = M *ᵥ a.1 + q at ha
    change b.2 = M *ᵥ b.1 + q at hb
    change c.2 = M *ᵥ c.1 + q at hc
    change t • (a.2 - b.2) + c.2 = M *ᵥ (t • (a.1 - b.1) + c.1) + q
    rw [ha, hb, hc, mulVec_add, mulVec_smul, mulVec_sub]
    module

private theorem lcpStrictSublevel_nhds [Nonempty n] {M : Matrix n n ℝ} {q : n → ℝ}
    {ρ δ : ℝ} {p : (n → ℝ) × (n → ℝ)}
    (hp₁ : ∀ i, 0 < p.1 i) (hp₂ : ∀ i, 0 < p.2 i) (hp : lpPrimalDualPotential ρ p.1 p.2 < δ) :
    ∃ ε > 0, ∀ z ∈ lcpAffineGraph M q, dist z p < ε → z ∈ lcpPotentialLevelSet M q ρ δ := by
  let P : Set ((n → ℝ) × (n → ℝ)) := {z | (∀ i, 0 < z.1 i) ∧ (∀ i, 0 < z.2 i)}
  have hP : IsOpen P := by
    change IsOpen {z : (n → ℝ) × (n → ℝ) | (∀ i, 0 < z.1 i) ∧ (∀ i, 0 < z.2 i)}
    rw [Set.ofPred_and]
    simp only [Set.ofPred_forall]
    refine (isOpen_iInter_of_finite fun i ↦ ?_).inter (isOpen_iInter_of_finite fun i ↦ ?_)
    · exact isOpen_lt continuous_const ((continuous_apply i).comp continuous_fst)
    · exact isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd)
  let T : Set ((n → ℝ) × (n → ℝ)) := {z | lpPrimalDualPotential ρ z.1 z.2 < δ}
  have hT : T ∈ 𝓝 p := (continuousAt_lpPrimalDualPotential ρ hp₁ hp₂).eventually_lt
    continuousAt_const hp
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hP.mem_nhds ⟨hp₁, hp₂⟩) hT)
  refine ⟨ε, hε, fun z hz hd ↦ ?_⟩
  obtain ⟨⟨hz₁, hz₂⟩, ht⟩ := hsub (Metric.mem_ball.mpr hd)
  exact ⟨⟨hz, fun i ↦ (hz₁ i).le, fun i ↦ (hz₂ i).le⟩, hz₁, hz₂, ht.le⟩

/-- A subset containing a relative ball in an affine subspace spans that subspace. -/
theorem affineSpan_eq_of_local_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : AffineSubspace ℝ E} {S : Set E}
    (hsub : S ⊆ A) {p : E} (hp : p ∈ S) {r : ℝ} (hr : 0 < r)
    (hball : ∀ z ∈ A, dist z p < r → z ∈ S) :
    affineSpan ℝ S = A := by
  refine le_antisymm (affineSpan_le.mpr hsub) ?_
  intro z hz
  let t := r / (‖z - p‖ + 1)
  have ht : 0 < t := by positivity
  let w := AffineMap.lineMap p z t
  have hwA := AffineMap.lineMap_mem t (hsub hp) hz
  have hdist : dist w p < r := by
    rw [dist_eq_norm, show w = t • (z - p) + p from AffineMap.lineMap_apply_module' _ _ _,
      add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    change r / (‖z - p‖ + 1) * ‖z - p‖ < r
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [hr]
  have hw := hball w hwA hdist
  have he : AffineMap.lineMap p w t⁻¹ = z := by
    rw [show w = AffineMap.lineMap p z t from rfl, AffineMap.lineMap_lineMap_right,
      inv_mul_cancel₀ ht.ne', AffineMap.lineMap_apply_one]
  rw [← he]
  exact AffineMap.lineMap_mem _ (subset_affineSpan ℝ S hp) (subset_affineSpan ℝ S hw)

private theorem lpPotential_eq_add_log_of_product_scale
    {a b x s : n → ℝ} {t : ℝ} (ht : 0 < t)
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) [Nonempty n]
    (hscale : ∀ i, a i * b i = t * (x i * s i)) (ρ : ℝ) :
    lpPrimalDualPotential ρ a b = lpPrimalDualPotential ρ x s + ρ * Real.log t := by
  have hgap : 0 < x ⬝ᵥ s :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hx i) (hs i)) Finset.univ_nonempty
  have hprod : a ⬝ᵥ b = t * (x ⬝ᵥ s) := by
    simp only [dotProduct, hscale, Finset.mul_sum]
  have hlog (i : n) : Real.log (a i * b i) = Real.log t + Real.log (x i * s i) := by
    rw [hscale, Real.log_mul ht.ne' (mul_pos (hx i) (hs i)).ne']
  simp only [lpPrimalDualPotential, dualAnalyticPotential, hprod, hlog,
    Real.log_mul ht.ne' hgap.ne', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

open Complementarity Complementarity.InteriorPoint in
private theorem lcpPotential_nearby_increase [Nonempty n] {M : Matrix n n ℝ} {q : n → ℝ}
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d) {p : (n → ℝ) × (n → ℝ)}
    (hf : p ∈ lcpAffineGraph M q) (hp₁ : ∀ i, 0 < p.1 i) (hp₂ : ∀ i, 0 < p.2 i)
    {ρ : ℝ} (hρ : 0 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ lcpAffineGraph M q, dist z p < ε ∧
      lpPrimalDualPotential ρ p.1 p.2 < lpPrimalDualPotential ρ z.1 z.2 := by
  let V := EuclideanSpace ℝ n
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := n)
  let f : V → V := fun x ↦ e.symm (M *ᵥ e x + q)
  have hcont : Continuous f := by
    have hf' : Continuous (fun x : n → ℝ ↦ M *ᵥ x + q) := by
      apply continuous_pi
      intro i
      change Continuous (fun x : n → ℝ ↦ (∑ j, M i j * x j) + q i)
      fun_prop
    exact e.symm.continuous.comp (hf'.comp e.continuous)
  have hmono (x y : V) : 0 ≤ inner ℝ (x - y) (f x - f y) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact lcpAffine_monotone q hM (e x) (e y)
  let P := positivePairs n
  let H := P.domRestrict (residualMap f)
  have hH : IsOpenEmbedding H :=
    isOpenEmbedding_residualMap hcont.continuousOn (fun x _ y _ ↦ hmono x y)
  let pv : P := ⟨(e.symm p.1, e.symm p.2),
    mem_interior_nonnegOrthant_iff.mpr hp₁, mem_interior_nonnegOrthant_iff.mpr hp₂⟩
  let de : P → (n → ℝ) × (n → ℝ) := fun z ↦ (e z.1.1, e z.1.2)
  have hval : Continuous (Subtype.val : P → V × V) := continuous_subtypeVal
  have hde : Continuous de :=
    (e.continuous.comp hval.fst).prodMk (e.continuous.comp hval.snd)
  let U := de ⁻¹' Metric.ball p ε
  have hU : IsOpen U := Metric.isOpen_ball.preimage hde
  have hpv : pv ∈ U := by
    change (e (e.symm p.1), e (e.symm p.2)) ∈ Metric.ball p ε
    simpa only [e.apply_symm_apply] using Metric.mem_ball_self hε
  let curve : ℝ → V × V := fun t ↦ (t • coordProduct pv.1.1 pv.1.2, 0)
  have hcurve : Continuous curve := by unfold curve; fun_prop
  have hcurve1 : curve 1 = H pv := by
    change (1 • coordProduct pv.1.1 pv.1.2, 0) =
      (coordProduct pv.1.1 pv.1.2, pv.1.2 - f pv.1.1)
    rw [one_smul]
    congr 1
    change 0 = e.symm p.2 - e.symm (M *ᵥ e (e.symm p.1) + q)
    change p.2 = M *ᵥ p.1 + q at hf
    rw [e.apply_symm_apply, ← hf, sub_self]
  have hop : IsOpen (curve ⁻¹' (H '' U)) := (hH.isOpenMap _ hU).preimage hcurve
  have h1 : (1 : ℝ) ∈ curve ⁻¹' (H '' U) := by
    change curve 1 ∈ H '' U
    rw [hcurve1]
    exact mem_image_of_mem _ hpv
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hop.mem_nhds h1)
  let t := 1 + r / 2
  have ht : 1 < t := by dsimp only [t]; linarith only [hr]
  have htd : t ∈ Metric.ball (1 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, show t - 1 = r / 2 by dsimp [t]; ring,
      abs_of_pos (by positivity)]
    linarith only [hr]
  obtain ⟨w, hw, he⟩ := hsub htd
  let z := de w
  have hgraph : z ∈ lcpAffineGraph M q := by
    have hs := congrArg Prod.snd he
    change w.1.2 - f w.1.1 = 0 at hs
    change e w.1.2 = M *ᵥ e w.1.1 + q
    rw [sub_eq_zero.mp hs, show f w.1.1 = _ from rfl, e.apply_symm_apply]
  have hprod (i : n) : z.1 i * z.2 i = t * (p.1 i * p.2 i) :=
    congrArg (fun a : V × V ↦ a.1 i) he
  refine ⟨z, hgraph, Metric.mem_ball.mp hw, ?_⟩
  rw [lpPotential_eq_add_log_of_product_scale (zero_lt_one.trans ht) hp₁ hp₂ hprod]
  exact lt_add_of_pos_right _ (mul_pos hρ (Real.log_pos ht))

/-- **Corollary 2.14(ii)** of [ye1997interior]. Relative to the affine
feasibility space, the interior of a potential level consists of the
strict sublevel points in the positive feasible domain. -/
theorem corollary_2_14_ii [Nonempty n] {M : Matrix n n ℝ} {q : n → ℝ}
    (hM : ∀ d, 0 ≤ d ⬝ᵥ M *ᵥ d)
    (hf : ∃ x₀ s₀, LinearComplementarityFeasible M q x₀ s₀ ∧
      (∀ j, 0 < x₀ j) ∧ ∀ j, 0 < s₀ j) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) :
    intrinsicInterior ℝ (lcpPotentialLevelSet M q ρ δ) =
      {p | LinearComplementarityFeasible M q p.1 p.2 ∧ (∀ j, 0 < p.1 j) ∧
        (∀ j, 0 < p.2 j) ∧ lpPrimalDualPotential ρ p.1 p.2 < δ} := by
  let S := lcpPotentialLevelSet M q ρ δ
  let A := lcpAffineGraph M q
  have hsub : S ⊆ A := fun _ hp ↦ hp.1.1
  have hne : (lcpPotentialLevelSet M q ρ (δ - 1)).Nonempty := by
    obtain ⟨p, hp, _⟩ := (corollary_2_14_iii hM hf hρ (δ - 1)).2
    exact closure_nonempty_iff.mp ⟨p, hp⟩
  obtain ⟨p, hfp, hxp, hsp, hpot⟩ := hne
  have hp : p ∈ S := ⟨hfp, hxp, hsp, hpot.trans (by linarith)⟩
  obtain ⟨r, hr, hball⟩ := lcpStrictSublevel_nhds (M := M) (q := q)
    hxp hsp (hpot.trans_lt (by linarith) : lpPrimalDualPotential ρ p.1 p.2 < δ)
  have hspan : affineSpan ℝ S = A := affineSpan_eq_of_local_ball hsub hp hr hball
  ext z
  constructor
  · intro hz
    have hS := intrinsicInterior_subset hz
    refine ⟨hS.1, hS.2.1, hS.2.2.1, lt_of_le_of_ne hS.2.2.2 ?_⟩
    intro he
    obtain ⟨_, ε, hε, hnear⟩ := ConvexAnalysis.mem_intrinsicInterior_iff.mp hz
    rw [hspan] at hnear
    obtain ⟨w, hw, hd, hpw⟩ := lcpPotential_nearby_increase hM (hsub hS)
      hS.2.1 hS.2.2.1 hρ hε
    exact (not_lt_of_ge (hnear w hw hd).2.2.2) (he ▸ hpw)
  · rintro ⟨hz, hz₁, hz₂, hpot⟩
    apply ConvexAnalysis.mem_intrinsicInterior_iff.mpr
    rw [hspan]
    exact ⟨hz.1, lcpStrictSublevel_nhds hz₁ hz₂ hpot⟩

end Ye
