/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PreparedFiberCovers
import Numlib.Analysis.Analytic.PreparedParameterFamilies

/-!
# Uniform local fiber cover bounds for semianalytic families
-/

open Filter Set SignType Topology Polynomial

namespace RealAnalyticGeometry

private theorem exists_uniform_preconnected_fiber_covers_of_prepared_chart
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι κ : Type*} [Finite ι] (S : κ → Set (E × ℝ))
    (x : E) (t₀ : ℝ) (e : (H × ℝ) ≃L[ℝ] E)
    (d : ι → ℕ) (a : ι → ℕ → H × ℝ → ℝ)
    (ha : ∀ i j, j < d i → AnalyticAt ℝ (a i j) (0, 0))
    (P : κ → ℝ → (ι → SignType) → Prop)
    (hrep : ∀ᶠ z : (H × ℝ) × ℝ in 𝓝 0, ∀ i,
      (x + e (z.1.1, z.2), t₀ + z.1.2) ∈ S i ↔
        P i z.1.2 (fun j => sign ((monicWithLowerCoefficients (d j) (a j · z.1)).eval z.2)))
    {V : Set (E × ℝ)} (hV : V ∈ 𝓝 (x, t₀))
    (hbase : ∀ C : Finset (Set (H × ℝ)), (∀ V₀ ∈ C, IsSemianalytic V₀) →
      ∀ V₁ ∈ 𝓝 0, ∃ W : Set (H × ℝ), IsOpen W ∧ 0 ∈ W ∧ W ⊆ V₁ ∧ ∃ n : ℕ,
        ∀ t V₀, V₀ ∈ C →
          ((fun y : H => (y, t)) ⁻¹' (V₀ ∩ W)).HasPreconnectedCoverOfCardLE n) :
    ∃ W : Set (E × ℝ), IsOpen W ∧ (x, t₀) ∈ W ∧ W ⊆ V ∧ ∃ n : ℕ,
      ∀ t i, ((fun y : E => (y, t)) ⁻¹' (S i ∩ W)).HasPreconnectedCoverOfCardLE n := by
  let τ := (Homeomorph.prodAssoc H ℝ ℝ).trans
    (((Homeomorph.refl H).prodCongr (Homeomorph.prodComm ℝ ℝ)).trans
      (Homeomorph.prodAssoc H ℝ ℝ).symm)
  let ψ : (H × ℝ) × ℝ ≃ₜ E × ℝ := τ.trans
    (((e.toHomeomorph).prodCongr (Homeomorph.refl ℝ)).trans (Homeomorph.addRight (x, t₀)))
  have hψ (z : (H × ℝ) × ℝ) : ψ z = (x + e (z.1.1, z.2), t₀ + z.1.2) :=
    Prod.ext (add_comm _ _) (add_comm _ _)
  have hψ₀ : ψ 0 = (x, t₀) := by
    rw [hψ]
    change (x + e 0, t₀ + 0) = (x, t₀)
    simp
  have hV' : ψ ⁻¹' V ∈ 𝓝 0 :=
    ψ.continuous.continuousAt.tendsto.eventually (hψ₀.symm ▸ hV)
  obtain ⟨U, hU, hU₀, hUV, n, hN⟩ :=
    exists_uniform_preconnected_fiber_covers_of_prepared_signs
      (fun i => ψ ⁻¹' S i) d a ha P (by simpa only [mem_preimage, hψ] using hrep) hV' hbase
  refine ⟨ψ '' U, ψ.isOpenMap _ hU, ⟨0, hU₀, hψ₀⟩, ?_, n, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hUV hz
  · intro t i
    let s := t - t₀
    let g (z : H × ℝ) := x + e z
    have hg : Continuous g := continuous_const.add e.continuous
    have hs (z : H × ℝ) : ψ ((z.1, s), z.2) = (g z, t) := by
      rw [hψ, show t₀ + s = t by dsimp [s]; abel]
    have he : g '' ((fun z : H × ℝ => ((z.1, s), z.2)) ⁻¹' (ψ ⁻¹' S i ∩ U)) =
        (fun y : E => (y, t)) ⁻¹' (S i ∩ ψ '' U) := by
      ext y
      constructor
      · rintro ⟨z, ⟨hzS, hzU⟩, rfl⟩
        refine ⟨?_, ⟨_, hzU, hs z⟩⟩
        change (g z, t) ∈ S i
        rw [← hs]
        exact hzS
      · intro hy
        obtain ⟨hyS, z, hzU, hez⟩ := hy
        have h₂ : z.1.2 = s := by
          have h := congrArg Prod.snd hez
          rw [hψ] at h
          change t₀ + z.1.2 = t at h
          exact eq_sub_of_add_eq' h
        have h₁ : ((z.1.1, s), z.2) = z := Prod.ext (Prod.ext rfl h₂.symm) rfl
        refine ⟨(z.1.1, z.2), ?_, ?_⟩
        · change ψ ((z.1.1, s), z.2) ∈ S i ∧ ((z.1.1, s), z.2) ∈ U
          rw [h₁, hez]
          exact ⟨hyS, hzU⟩
        · exact congrArg Prod.fst ((hs (z.1.1, z.2)).symm.trans (h₁ ▸ hez))
    exact he ▸ (hN s i).image hg.continuousOn


private theorem exists_uniform_preconnected_fiber_covers_of_induction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (F : Finset (Set (E × ℝ))) (hF : ∀ S ∈ F, IsSemianalytic S)
    (x : E) (t₀ : ℝ) {V : Set (E × ℝ)} (hV : V ∈ 𝓝 (x, t₀))
    (hbase : ∀ (C : Finset (Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)) × ℝ))),
      (∀ V₀ ∈ C, IsSemianalytic V₀) →
      ∀ V₁ ∈ 𝓝 0, ∃ W : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)) × ℝ),
        IsOpen W ∧ 0 ∈ W ∧ W ⊆ V₁ ∧ ∃ n : ℕ, ∀ t V₀, V₀ ∈ C →
          ((fun y => (y, t)) ⁻¹' (V₀ ∩ W)).HasPreconnectedCoverOfCardLE n) :
    ∃ W : Set (E × ℝ), IsOpen W ∧ (x, t₀) ∈ W ∧ W ⊆ V ∧ ∃ n : ℕ,
      ∀ t S, S ∈ F → ((fun y : E => (y, t)) ⁻¹' (S ∩ W)).HasPreconnectedCoverOfCardLE n := by
  classical
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
  obtain ⟨A, P, hA, hRep⟩ := exists_analytic_sign_germs (fun S : F => S.val)
    (fun S => hF S.val S.property) (x, t₀)
  obtain ⟨e, d, k, a, σ, ha, hs⟩ :=
    exists_prepared_sign_family_preserving_scalar (fun i : A => i.val) x t₀ hA
  let L (z : (H × ℝ) × ℝ) : E × ℝ := (x + e (z.1.1, z.2), t₀ + z.1.2)
  have hL : Continuous L :=
    (continuous_const.add (e.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).prodMk
        (continuous_const.add (continuous_snd.comp continuous_fst))
  have hL₀ : L 0 = (x, t₀) := by change (x + e 0, t₀ + 0) = _; simp
  have hLt : Tendsto L (𝓝 0) (𝓝 (x, t₀)) := hL₀ ▸ hL.continuousAt.tendsto
  let Q (S : F) (t : ℝ) (s : A → SignType) :=
    P S (fun i => (sign t) ^ k i * σ i * s i)
  have hQ : ∀ᶠ z : (H × ℝ) × ℝ in 𝓝 0, ∀ S : F, L z ∈ S.val ↔
      Q S z.1.2 (fun i => sign ((monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2)) := by
    filter_upwards [hLt.eventually hRep, hs] with z hz he S
    rw [hz S]
    exact iff_of_eq (congrArg (P S) (funext he))
  obtain ⟨W, hW, hxW, hWV, n, hN⟩ := exists_uniform_preconnected_fiber_covers_of_prepared_chart
    (fun S : F => S.val) x t₀ e d a (fun i j _ => ha i j) Q hQ hV hbase
  exact ⟨W, hW, hxW, hWV, n, fun t S hS => hN t ⟨S, hS⟩⟩

/-- Finitely many semianalytic sets admit a uniform bound on the sizes of
preconnected covers of their scalar-parameter fibers on a common open patch. -/
theorem exists_uniform_preconnected_fiber_covers_near
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Finset (Set (E × ℝ))) (hF : ∀ S ∈ F, IsSemianalytic S)
    (z : E × ℝ) {V : Set (E × ℝ)} (hV : V ∈ 𝓝 z) :
    ∃ W : Set (E × ℝ), IsOpen W ∧ z ∈ W ∧ W ⊆ V ∧ ∃ n : ℕ,
      ∀ t S, S ∈ F → ((fun y : E => (y, t)) ⁻¹' (S ∩ W)).HasPreconnectedCoverOfCardLE n := by
  have hInd : ∀ n : ℕ, ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [FiniteDimensional ℝ X], Module.finrank ℝ X = n →
      ∀ (I : Finset (Set (X × ℝ))), (∀ S ∈ I, IsSemianalytic S) →
      ∀ z' : X × ℝ, ∀ V' ∈ 𝓝 z', ∃ W : Set (X × ℝ), IsOpen W ∧ z' ∈ W ∧ W ⊆ V' ∧
        ∃ N : ℕ, ∀ t S, S ∈ I →
          ((fun y : X => (y, t)) ⁻¹' (S ∩ W)).HasPreconnectedCoverOfCardLE N := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X _ _ _ hdim I hI ⟨x, t₀⟩ V' hV'
      by_cases hX : Nontrivial X
      · let _ : Nontrivial X := hX
        have hn : 0 < n := hdim ▸ Module.finrank_pos
        refine exists_uniform_preconnected_fiber_covers_of_induction I hI x t₀ hV' ?_
        let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ X - 1))
        have hdimH : Module.finrank ℝ H = n - 1 := by simp [H, hdim]
        exact fun C hC V₁ hV₁ => ih (n - 1) (by omega) H hdimH C hC 0 V₁ hV₁
      · let _ : Subsingleton X := not_nontrivial_iff_subsingleton.mp hX
        obtain ⟨W, hWV, hW, hzW⟩ := mem_nhds_iff.mp hV'
        exact ⟨W, hW, hzW, hWV, 1, fun _ _ _ =>
          .of_isPreconnected (Set.Subsingleton.isPreconnected fun a _ b _ => Subsingleton.elim a b)⟩
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : H ≃L[ℝ] E := (LinearEquiv.ofFinrankEq H E (by simp [H])).toContinuousLinearEquiv
  let e' := e.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  classical
  let I := F.image (fun S => e' ⁻¹' S)
  have hI (S : Set (H × ℝ)) (hS : S ∈ I) : IsSemianalytic S := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    exact (hF T hT).preimage (e'.toContinuousLinearMap.analyticOnNhd univ)
  have hV' : e' ⁻¹' V ∈ 𝓝 (e'.symm z) :=
    e'.continuous.continuousAt.tendsto.eventually ((e'.apply_symm_apply z).symm ▸ hV)
  obtain ⟨W, hW, hzW, hWV, N, hN⟩ := hInd _ H rfl I hI (e'.symm z) (e' ⁻¹' V) hV'
  refine ⟨e' '' W, e'.toHomeomorph.isOpenMap _ hW, ?_, ?_, N, ?_⟩
  · exact ⟨e'.symm z, hzW, e'.apply_symm_apply z⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hWV hw
  · intro t S hS
    have h := (hN t _ (Finset.mem_image_of_mem _ hS)).image e.continuous.continuousOn
    have he : e '' ((fun y : H => (y, t)) ⁻¹' (e' ⁻¹' S ∩ W)) =
        (fun y : E => (y, t)) ⁻¹' (S ∩ e' '' W) := by
      ext x
      constructor
      · rintro ⟨y, ⟨hyS, hyW⟩, rfl⟩
        exact ⟨hyS, ⟨(y, t), hyW, rfl⟩⟩
      · rintro ⟨hxS, ⟨⟨y, s⟩, hy, hye⟩⟩
        change (e y, s) = (x, t) at hye
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hye
        exact ⟨y, ⟨hxS, hy⟩, rfl⟩
    exact he ▸ h

/-- A bounded semianalytic set has a uniform bound on the sizes of
preconnected covers of its scalar-parameter fibers. -/
theorem IsSemianalytic.exists_uniform_preconnected_fiber_covers_of_isBounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set (E × ℝ)} (hS : IsSemianalytic S) (hb : Bornology.IsBounded S) :
    ∃ n : ℕ, ∀ t : ℝ, ((fun y : E => (y, t)) ⁻¹' S).HasPreconnectedCoverOfCardLE n := by
  classical
  apply exists_uniform_preconnected_fiber_covers_of_isCompact_closure hb.isCompact_closure
  intro z _
  obtain ⟨U, hU, hzU, _, n, hN⟩ :=
    exists_uniform_preconnected_fiber_covers_near {S} (by simpa using hS) z univ_mem
  exact ⟨U, hU.mem_nhds hzU, n, fun t => hN t S (Finset.mem_singleton_self S)⟩

end RealAnalyticGeometry
