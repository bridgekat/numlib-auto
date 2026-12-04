/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.CenteredPolynomials
import Numlib.Analysis.Analytic.Division.NativeVerticalPreparation
import Numlib.Analysis.Analytic.RegularCoordinates
import Numlib.Analysis.Analytic.Subanalytic

/-!
# Common prepared sign descriptions of finitely many semianalytic germs
-/

open Filter Polynomial Set SignType Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finitely many semianalytic sets have a common analytic sign description
in a neighborhood of a given point. -/
theorem exists_analytic_sign_germs {ι : Type*} [Finite ι] (S : ι → Set E)
    (hS : ∀ i, IsSemianalytic (S i)) (x : E) :
    ∃ (A : Finset (E → ℝ)) (P : ι → (A → SignType) → Prop),
      (∀ f : A, AnalyticAt ℝ f.val x) ∧
      ∀ᶠ y in 𝓝 x, ∀ i, y ∈ S i ↔ P i (fun f => sign (f.val y)) := by
  classical
  let _ := Fintype.ofFinite ι
  choose U hU hUx B hB hrep using fun i => hS i x
  choose eqs ineqs heqs hine hbasic using
    fun (i : ι) (b : B i) => hB i b.val b.property
  let A := Finset.univ.biUnion fun i : ι =>
    (B i).attach.biUnion fun b => eqs i b ∪ ineqs i b
  have hA (i : ι) (b : B i) {f : E → ℝ}
      (hf : f ∈ eqs i b ∪ ineqs i b) : f ∈ A :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_biUnion.mpr ⟨b, Finset.mem_attach _ _, hf⟩⟩
  let P (i : ι) (s : A → SignType) : Prop :=
    ∃ b : B i, (∀ f : A, f.val ∈ eqs i b → s f = 0) ∧
      ∀ f : A, f.val ∈ ineqs i b → s f = 1
  refine ⟨A, P, ?_, ?_⟩
  · intro f
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp f.property
    obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_union.mp hb).elim
      (fun he => heqs i b f.val he x (hUx i)) (fun he => hine i b f.val he x (hUx i))
  have hUn : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ U i :=
    eventually_all.mpr fun i => (hU i).mem_nhds (hUx i)
  filter_upwards [hUn] with y hy i
  have hmem : y ∈ S i ↔ ∃ b : B i, y ∈ b.val := by
    have hyU : y ∈ S i ↔ y ∈ S i ∩ U i := ⟨fun h => ⟨h, hy i⟩, And.left⟩
    rw [hyU, hrep i]
    simp only [mem_iUnion, Subtype.exists]
  rw [hmem]
  constructor
  · rintro ⟨b, hb⟩
    rw [hbasic i b] at hb
    exact ⟨b, (fun f hf => sign_eq_zero_iff.mpr (hb.2.1 f.val hf)),
      fun f hf => sign_eq_one_iff.mpr (hb.2.2 f.val hf)⟩
  · rintro ⟨b, he, hp⟩
    refine ⟨b, ?_⟩
    rw [hbasic i b]
    refine ⟨hy i, ?_, ?_⟩
    · intro f hf
      exact sign_eq_zero_iff.mp (he ⟨f, hA i b (Finset.mem_union_left _ hf)⟩ hf)
    · intro f hf
      exact sign_eq_one_iff.mp (hp ⟨f, hA i b (Finset.mem_union_right _ hf)⟩ hf)

variable [FiniteDimensional ℝ E] [Nontrivial E]

local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))

/-- A single affine chart prepares the signs of every member of a finite
family of analytic germs. Zero germs have the constant zero sign. -/
theorem exists_prepared_sign_family {ι : Type*} [Finite ι] (f : ι → E → ℝ)
    (x : E) (hf : ∀ i, AnalyticAt ℝ (f i) x) :
    ∃ (e : (H × ℝ) ≃L[ℝ] E) (d : ι → ℕ) (a : ι → ℕ → H → ℝ) (σ : ι → SignType),
      (∀ i j, AnalyticAt ℝ (a i j) 0) ∧
      ∀ᶠ z : H × ℝ in 𝓝 (0, 0), ∀ i,
        sign (f i (x + e z)) =
          σ i * sign ((monicWithLowerCoefficients (d i) (a i · z.1)).eval z.2) := by
  classical
  let _ := Fintype.ofFinite ι
  let A := Finset.univ.filter fun i => ¬ f i =ᶠ[𝓝 x] 0
  have hA (i : ι) : i ∈ A ↔ ¬ f i =ᶠ[𝓝 x] 0 := by simp [A]
  obtain ⟨e, he⟩ := AnalyticAt.exists_regular_vertical_chart
    (fun i (_ : i ∈ A) => hf i) (fun i hi => (hA i).mp hi)
  let φ (z : H × ℝ) := x + e z
  have hφ₀ : φ (0, 0) = x := by change x + e 0 = x; rw [map_zero, add_zero]
  have hφa : AnalyticAt ℝ φ (0, 0) :=
    analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)
  have hφt : Tendsto φ (𝓝 (0, 0)) (𝓝 x) := hφ₀ ▸ hφa.continuousAt.tendsto
  have hp (i : ι) : ∃ (d : ℕ) (a : ℕ → H → ℝ) (σ : SignType),
      (∀ j, AnalyticAt ℝ (a j) 0) ∧
      ∀ᶠ z : H × ℝ in 𝓝 (0, 0),
        sign (f i (φ z)) = σ * sign ((monicWithLowerCoefficients d (a · z.1)).eval z.2) := by
    by_cases hi : i ∈ A
    · have hfi : AnalyticAt ℝ (f i ∘ φ) (0, 0) := (hf i).comp_of_eq hφa hφ₀
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (he i hi)
      obtain ⟨u, a, hu, hu₀, ha, _, hm⟩ := hfi.exists_weierstrass_preparation_vertical hd.symm
      have hs : ∀ᶠ z in 𝓝 ((0, 0) : H × ℝ), sign (u z) = sign (u (0, 0)) := by
        rcases lt_or_gt_of_ne hu₀ with h | h
        · exact (hu.continuousAt.eventually_mem (Iio_mem_nhds h)).mono fun z hz =>
            (sign_eq_neg_one_iff.mpr hz).trans (sign_eq_neg_one_iff.mpr h).symm
        · exact (hu.continuousAt.eventually_mem (Ioi_mem_nhds h)).mono fun z hz =>
            (sign_eq_one_iff.mpr hz).trans (sign_eq_one_iff.mpr h).symm
      refine ⟨d, a, sign (u (0, 0)), ha, ?_⟩
      filter_upwards [hm, hs] with z hz hsz
      rw [show f i (φ z) = (f i ∘ φ) z from rfl, hz,
        ← eval_monicWithLowerCoefficients, sign_mul, hsz]
    · have hzero : f i =ᶠ[𝓝 x] 0 := Classical.byContradiction fun h => hi ((hA i).mpr h)
      exact ⟨0, fun _ _ => 0, 0, fun _ => analyticAt_const,
        (hφt.eventually hzero).mono fun z hz => by simp [hz]⟩
  choose d a σ ha hσ using hp
  exact ⟨e, d, a, σ, ha, eventually_all.mpr hσ⟩

end RealAnalyticGeometry
