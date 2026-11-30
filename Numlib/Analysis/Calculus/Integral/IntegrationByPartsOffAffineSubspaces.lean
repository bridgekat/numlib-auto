/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.Integral.IntegrationByPartsOffSegments

/-!
# Integration by parts across affine faces

On almost every line the intersection with each proper affine subspace
contains at most one point. This lets the one-dimensional integration
by parts formula across finitely many exceptional points apply by Fubini.
-/

open MeasureTheory Measure Module Set Filter Topology

variable {F G W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem ae_countable_affineSections
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    [FiniteDimensional ℝ E'] {μ : Measure E} [μ.IsAddHaarMeasure]
    {v : E} (L : E ≃L[ℝ] (E' × ℝ)) (hL : L v = (0, 1))
    {ι : Type*} [Finite ι] (S : ι → AffineSubspace ℝ E) (hS : ∀ i, S i ≠ ⊤) :
    ∀ᵐ x ∂(addHaar : Measure E'), {t | (x, t) ∈ L.symm ⁻¹' ⋃ i, (S i : Set E)}.Countable := by
  let U := ⋃ i, (S i : Set E)
  let T := L.symm ⁻¹' U
  let ν := Measure.map L μ
  let η : Measure E' := addHaar
  have hU : μ U = 0 := measure_iUnion_null fun i => Measure.addHaar_affineSubspace μ _ (hS i)
  have hT : ν T = 0 := by
    have hLemb : MeasurableEmbedding (L : E → E' × ℝ) := L.toHomeomorph.measurableEmbedding
    rw [show ν = Measure.map L μ from rfl, hLemb.map_apply]
    simpa [T, Set.preimage_preimage, Function.comp_def] using hU
  have hprod : (η.prod volume) T = 0 := by
    rw [isAddLeftInvariant_eq_smul (η.prod volume) ν, Measure.smul_apply, hT, smul_zero]
  have hae : ∀ᵐ q ∂(η.prod volume), q ∉ T := by
    rwa [ae_iff, show {x | ¬ x ∉ T} = T by ext x; simp]
  filter_upwards [ae_ae_of_ae_prod hae] with x hx
  have hline (s t : ℝ) : L.symm (x, s) - L.symm (x, t) = (s - t) • v := by
    apply L.injective
    simp [hL, Prod.smul_mk, Prod.sub_def]
  have hex : ∃ r : ℝ, (x, r) ∉ T := hx.exists
  obtain ⟨r, hr⟩ := hex
  have he : {t | (x, t) ∈ T} = ⋃ i, {t | L.symm (x, t) ∈ S i} := by
    ext t
    simp [T, U]
  change {t | (x, t) ∈ T}.Countable
  rw [he]
  refine Set.countable_iUnion fun i => Set.Subsingleton.countable ?_
  intro s hs t ht
  by_contra hne
  have huv := (S i).vsub_mem_direction hs ht
  change L.symm (x, s) - L.symm (x, t) ∈ (S i).direction at huv
  rw [hline] at huv
  have hv := (S i).direction.smul_mem (s - t)⁻¹ huv
  rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at hv
  have hf := (S i).vadd_mem_of_mem_direction ((S i).direction.smul_mem (r - t) hv) ht
  change (r - t) • v + L.symm (x, t) ∈ S i at hf
  rw [← hline, sub_add_cancel] at hf
  exact hr (Set.mem_iUnion.2 ⟨i, hf⟩)


section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Integration by parts off a finite union of proper affine subspaces.
The function may have different derivatives on opposite sides of a face. -/
theorem integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable_off_affineSubspaces
    [CompleteSpace W] (h2 : 2 ≤ finrank ℝ E) {f f' : E → F} {g g' : E → G} {v : E} (hv : v ≠ 0)
    {B : F →L[ℝ] G →L[ℝ] W} {ι : Type*} [Finite ι] {S : ι → AffineSubspace ℝ E} (hS : ∀ i, S i ≠ ⊤)
    (hf'g : Integrable (fun x ↦ B (f' x) (g x)) μ) (hfg' : Integrable (fun x ↦ B (f x) (g' x)) μ)
    (hfc : ∀ x ∈ tsupport g, ContinuousAt f x)
    (hf : ∀ x ∈ tsupport g, x ∉ ⋃ i, (S i : Set E) → HasLineDerivAt ℝ f (f' x) x v)
    (hg : ∀ x ∈ tsupport f, HasLineDerivAt ℝ g (g' x) x v) (hgs : HasCompactSupport g) :
    ∫ x, B (f x) (g' x) ∂μ = - ∫ x, B (f' x) (g x) ∂μ := by
  have : Nontrivial E := nontrivial_iff.2 ⟨v, 0, hv⟩
  let n := finrank ℝ E
  let E' := Fin (n - 1) → ℝ
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨L, hL⟩ : ∃ L : E ≃L[ℝ] (E' × ℝ), L v = (0, 1) := by
    have : finrank ℝ (E' × ℝ) = n := by simpa [this, E'] using Nat.sub_add_cancel finrank_pos
    have L₀ : E ≃L[ℝ] (E' × ℝ) := (ContinuousLinearEquiv.ofFinrankEq this).symm
    obtain ⟨M, hM⟩ : ∃ M : (E' × ℝ) ≃L[ℝ] (E' × ℝ), M (L₀ v) = (0, 1) := by
      apply SeparatingDual.exists_continuousLinearEquiv_apply_eq
      · simpa using hv
      · simp
    exact ⟨L₀.trans M, by simp [hM]⟩
  let ν := Measure.map L μ
  suffices H : ∫ (x : E' × ℝ), (B (f (L.symm x))) (g' (L.symm x)) ∂ν =
      -∫ (x : E' × ℝ), (B (f' (L.symm x))) (g (L.symm x)) ∂ν by
    have : μ = Measure.map L.symm ν := by
      simp [ν, Measure.map_map L.symm.continuous.measurable L.continuous.measurable]
    have hL : IsClosedEmbedding L.symm := L.symm.toHomeomorph.isClosedEmbedding
    simpa [this, hL.integral_map] using H
  have L_emb : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hbad := ae_countable_affineSections (μ := μ) L hL S hS
  apply integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable_off_aux₂ hbad
  · simpa [ν, L_emb.integrable_map_iff, Function.comp_def] using hf'g
  · simpa [ν, L_emb.integrable_map_iff, Function.comp_def] using hfg'
  · intro x hx
    have h2x : L.symm x ∈ tsupport g :=
      (Set.ext_iff.mp (tsupport_comp_eq_preimage g L.symm.toHomeomorph) x).mp hx
    exact (hfc _ h2x).comp L.symm.continuous.continuousAt
  · intro x hx hxS
    have : f = (f ∘ L.symm) ∘ (L : E →ₗ[ℝ] (E' × ℝ)) := by ext y; simp
    have h2x : L.symm x ∈ tsupport g :=
      (Set.ext_iff.mp (tsupport_comp_eq_preimage g L.symm.toHomeomorph) x).mp hx
    specialize hf (L.symm x) h2x hxS
    rw [this] at hf
    convert! hf.of_comp using 1
    · simp
    · simp [← hL]
  · intro x hx
    have : g = (g ∘ L.symm) ∘ (L : E →ₗ[ℝ] (E' × ℝ)) := by ext y; simp
    have h2x : L.symm x ∈ tsupport f :=
      (Set.ext_iff.mp (tsupport_comp_eq_preimage f L.symm.toHomeomorph) x).mp hx
    specialize hg (L.symm x) h2x
    rw [this] at hg
    convert! hg.of_comp using 1
    · simp
    · simp [← hL]
  · exact hgs.comp_homeomorph L.symm.toHomeomorph

/-- Integration by parts against a compactly supported $C^1$ test,
for a continuous function differentiable off finitely many affine faces. -/
theorem integral_fderiv_smul_eq_neg_smul_fderiv_of_integrable_off_affineSubspaces [CompleteSpace F]
    (h2 : 2 ≤ finrank ℝ E) {f : E → F} {f' : E → E →L[ℝ] F} {g : E → ℝ} (v : E)
    {ι : Type*} [Finite ι] {S : ι → AffineSubspace ℝ E} (hS : ∀ i, S i ≠ ⊤)
    (hf'g : Integrable (fun x ↦ g x • f' x v) μ)
    (hfg' : Integrable (fun x ↦ fderiv ℝ g x v • f x) μ)
    (hfc : ∀ x ∈ tsupport g, ContinuousAt f x)
    (hf : ∀ x ∈ tsupport g, x ∉ ⋃ i, (S i : Set E) → HasFDerivAt f (f' x) x)
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) :
    ∫ x, fderiv ℝ g x v • f x ∂μ = -∫ x, g x • f' x v ∂μ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable_off_affineSubspaces
    h2 hv hS (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip) (f := f)
    (f' := fun x ↦ f' x v) (g := g) (g' := fun x ↦ fderiv ℝ g x v)
    (by simpa using hf'g) (by simpa using hfg') hfc
    (fun x hx hxS ↦ (hf x hx hxS).hasLineDerivAt v)
    (fun x _ ↦ ((hg.differentiable one_ne_zero) x).hasFDerivAt.hasLineDerivAt v) hgs
  simpa using key

end
