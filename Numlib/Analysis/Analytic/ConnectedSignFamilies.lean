/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.LocallyConstant.Basic
import Numlib.Analysis.Analytic.ConnectedSignCells

/-!
# Connected simultaneous polynomial sign cells
-/

open Filter Set SignType Polynomial
open scoped BigOperators Topology

namespace RealAnalyticGeometry

variable {A : Type*}

/-- The curves on which a vertical function vanishes at a base point. -/
noncomputable def zeroIndicesOnCurves {n : ℕ} (b : A → Fin n → ℝ)
    (f : A × ℝ → ℝ) (x : A) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ f (x, b x j) = 0

/-- A curve index belongs to the zero-index set exactly when its evaluation vanishes. -/
@[simp]
theorem mem_zeroIndicesOnCurves {n : ℕ} (b : A → Fin n → ℝ) (f : A × ℝ → ℝ)
    (x : A) (j : Fin n) : j ∈ zeroIndicesOnCurves b f x ↔ f (x, b x j) = 0 := by
  classical
  simp [zeroIndicesOnCurves]

variable [TopologicalSpace A]

/-- When finitely many continuous evaluations on a preconnected base have a
constant number of zeros, their zero indices are constant. -/
theorem zeroIndicesOnCurves_eq_of_constant_card {S : Set A} (hS : IsPreconnected S)
    {n : ℕ} {b : A → Fin n → ℝ} (hb : ContinuousOn b S) {f : A × ℝ → ℝ}
    (hf : ContinuousOn f (S ×ˢ univ)) {k : ℕ}
    (hk : ∀ x ∈ S, (zeroIndicesOnCurves b f x).card = k)
    {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    zeroIndicesOnCurves b f x = zeroIndicesOnCurves b f y := by
  classical
  let g (x : S) := zeroIndicesOnCurves b f (x : A)
  have hlocal : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq g).mpr
    intro w
    change ∀ᶠ z : S in 𝓝 w, zeroIndicesOnCurves b f (z : A) =
      zeroIndicesOnCurves b f (w : A)
    rw [eventually_nhds_subtype_iff S w (fun z ↦
      zeroIndicesOnCurves b f z = zeroIndicesOnCurves b f (w : A))]
    have hsubset : ∀ᶠ z in 𝓝[S] (w : A),
        zeroIndicesOnCurves b f z ⊆ zeroIndicesOnCurves b f (w : A) := by
      suffices ∀ᶠ z in 𝓝[S] (w : A), ∀ j : Fin n,
          j ∈ zeroIndicesOnCurves b f z → j ∈ zeroIndicesOnCurves b f (w : A) by
        exact this.mono fun _ hz _ ↦ hz _
      apply eventually_all.mpr
      intro j
      simp only [mem_zeroIndicesOnCurves]
      by_cases hj : f ((w : A), b w j) = 0
      · exact Eventually.of_forall fun _ _ ↦ hj
      · have hcont : ContinuousOn (fun z : A ↦ f (z, b z j)) S :=
          hf.comp (continuousOn_id.prodMk ((continuous_apply j).comp_continuousOn hb))
            (fun _ hz ↦ ⟨hz, mem_univ _⟩)
        exact ((hcont w w.2).eventually_ne hj).mono fun _ hz he ↦ (hz he).elim
    have hnear : ∀ᶠ z in 𝓝[S] (w : A), z ∈ S := self_mem_nhdsWithin
    filter_upwards [hsubset, hnear] with z hsub hz
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hk z hz, hk w w.2])
  let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  exact hlocal.apply_eq_of_preconnectedSpace (⟨x, hx⟩ : S) ⟨y, hy⟩

/-- The sign formula of a monic family is a union of comparison cells
defined by any continuous ordered enumeration of the master real roots.
Constant distinct root counts prevent the tested polynomials from changing
which branches are zero on the preconnected base. -/
theorem exists_finset_cover_by_monic_family_comparison_cells {S : Set A}
    (hS : IsPreconnected S) (d : ℕ) {a : ℕ → A → ℝ}
    {m : ℕ} {b : A → Fin m → ℝ} (hb : ContinuousOn b S)
    (hroots : ∀ x ∈ S, StrictMono (b x) ∧
      range (b x) = ((monicWithLowerCoefficients d (a · x)).roots.toFinset : Set ℝ))
    {ι : Type*} (e : ι → ℕ) (c : ι → ℕ → A → ℝ)
    (hc : ∀ i j, j < e i → ContinuousOn (c i j) S)
    (hn : ∀ i, ∃ n, ∀ x ∈ S, (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset.card = n)
    (hmaster : ∀ i x, x ∈ S → (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset ⊆
      (monicWithLowerCoefficients d (a · x)).roots.toFinset)
    (P : (ι → SignType) → Prop) :
    ∃ I : Finset (Fin m → SignType),
      {p | p.1 ∈ S ∧ P (fun i ↦ sign ((monicWithLowerCoefficients (e i) (c i · p.1)).eval p.2))} =
        ⋃ σ ∈ I, {p : A × ℝ | p.1 ∈ S ∧ ∀ j, sign (p.2 - b p.1 j) = σ j} := by
  classical
  let f (i : ι) (p : A × ℝ) := (monicWithLowerCoefficients (e i) (c i · p.1)).eval p.2
  have hproj : MapsTo (Prod.fst : A × ℝ → A) (S ×ˢ univ) S := fun _ h ↦ h.1
  have hf (i : ι) : ContinuousOn (f i) (S ×ˢ univ) := by
    simp only [f, eval_monicWithLowerCoefficients]
    refine (continuous_snd.continuousOn.pow _).fun_add (continuousOn_finsetSum _ fun j hj ↦ ?_)
    exact ((hc i j (Finset.mem_range.mp hj)).comp continuous_fst.continuousOn hproj).mul
      (continuous_snd.continuousOn.pow j)
  have hmem (i : ι) (x : A) (z : ℝ) :
      z ∈ (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset ↔ f i (x, z) = 0 := by
    rw [Multiset.mem_toFinset, mem_roots (monic_monicWithLowerCoefficients _ _).ne_zero]
    rfl
  have hzero (i : ι) (p : A × ℝ) (hp : p.1 ∈ S) (he : f i p = 0) :
      ∃ j, p.2 = b p.1 j := by
    have hm' := hmaster i p.1 hp ((hmem i p.1 p.2).mpr he)
    rw [← Finset.mem_coe, ← (hroots p.1 hp).2] at hm'
    simpa only [mem_range, eq_comm] using hm'
  have hcard (i : ι) (x : A) (hx : x ∈ S) :
      (zeroIndicesOnCurves b (f i) x).card =
        (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset.card := by
    have he : (zeroIndicesOnCurves b (f i) x).image (b x) =
        (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset := by
      ext z
      rw [Finset.mem_image, hmem]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact (mem_zeroIndicesOnCurves _ _ _ _).mp hj
      · intro h
        obtain ⟨j, hj⟩ := hzero i (x, z) hx h
        exact ⟨j, (mem_zeroIndicesOnCurves _ _ _ _).mpr (hj ▸ h), hj.symm⟩
    rw [← he, Finset.card_image_of_injective _ (hroots x hx).1.injective]
  refine exists_finset_cover_by_vertical_comparison_cells hS hb
    (fun x hx ↦ (hroots x hx).1) f hf hzero (fun i j ↦ ?_) P
  obtain ⟨n, hn'⟩ := hn i
  have hc' (x : A) (hx : x ∈ S) : (zeroIndicesOnCurves b (f i) x).card = n :=
    (hcard i x hx).trans (hn' x hx)
  by_cases hex : ∃ x ∈ S, f i (x, b x j) = 0
  · obtain ⟨x, hx, hxzero⟩ := hex
    refine Or.inl fun y hy ↦ ?_
    have hEq := zeroIndicesOnCurves_eq_of_constant_card hS hb (hf i) hc' hx hy
    exact (mem_zeroIndicesOnCurves _ _ _ _).mp
      (hEq ▸ (mem_zeroIndicesOnCurves _ _ _ _).mpr hxzero)
  · exact Or.inr fun y hy h ↦ hex ⟨y, hy, h⟩

/-- A simultaneous monic sign cell has a finite preconnected cover when
the master root counts and the individual distinct root counts are constant.
The master polynomial may be any monic family whose real roots contain those of
all the tested polynomials.
The cover uses at most one piece per sign pattern. -/
theorem exists_finset_preconnected_cover_of_monic_family_sign_cell_with_card_bound {S : Set A}
    (hS : IsPreconnected S) (d : ℕ) {a : ℕ → A → ℝ} (ha : ∀ j < d, ContinuousOn (a j) S)
    {k m : ℕ} (hk : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.card = k)
    (hm : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.toFinset.card = m)
    {ι : Type*} (e : ι → ℕ) (c : ι → ℕ → A → ℝ)
    (hc : ∀ i j, j < e i → ContinuousOn (c i j) S)
    (hn : ∀ i, ∃ n, ∀ x ∈ S, (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset.card = n)
    (hmaster : ∀ i x, x ∈ S → (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset ⊆
      (monicWithLowerCoefficients d (a · x)).roots.toFinset)
    (P : (ι → SignType) → Prop) :
    ∃ D : Finset (Set (A × ℝ)), D.card ≤ 3 ^ m ∧ (∀ T ∈ D, IsPreconnected T) ∧
      {p | p.1 ∈ S ∧ P (fun i ↦ sign ((monicWithLowerCoefficients (e i) (c i · p.1)).eval p.2))} =
        ⋃ T ∈ D, T := by
  classical
  obtain ⟨b, hb, hroots⟩ := exists_continuousOn_ordered_distinct_real_roots d ha hk hm
  obtain ⟨I, hI⟩ := exists_finset_cover_by_monic_family_comparison_cells hS d hb hroots
    e c hc hn hmaster P
  let C (σ : Fin m → SignType) := {p : A × ℝ | p.1 ∈ S ∧
    ∀ j, sign (p.2 - b p.1 j) = σ j}
  refine ⟨I.image C, card_image_finset_sign_patterns_le I C, ?_, ?_⟩
  · intro T hT
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hT
    exact isPreconnected_vertical_comparison_cell hS hb (fun x hx => (hroots x hx).1) σ
  · rw [Finset.set_biUnion_finset_image]
    exact hI

/-- A simultaneous monic sign cell has a finite preconnected cover when
the master root counts and the individual distinct root counts are constant.
The master polynomial may be any monic family whose real roots contain those of
all the tested polynomials. -/
theorem exists_finset_preconnected_cover_of_monic_family_sign_cell {S : Set A}
    (hS : IsPreconnected S) (d : ℕ) {a : ℕ → A → ℝ} (ha : ∀ j < d, ContinuousOn (a j) S)
    {k m : ℕ} (hk : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.card = k)
    (hm : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.toFinset.card = m)
    {ι : Type*} (e : ι → ℕ) (c : ι → ℕ → A → ℝ)
    (hc : ∀ i j, j < e i → ContinuousOn (c i j) S)
    (hn : ∀ i, ∃ n, ∀ x ∈ S, (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset.card = n)
    (hmaster : ∀ i x, x ∈ S → (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset ⊆
      (monicWithLowerCoefficients d (a · x)).roots.toFinset)
    (P : (ι → SignType) → Prop) :
    ∃ D : Finset (Set (A × ℝ)), (∀ T ∈ D, IsPreconnected T) ∧
      {p | p.1 ∈ S ∧ P (fun i ↦ sign ((monicWithLowerCoefficients (e i) (c i · p.1)).eval p.2))} =
        ⋃ T ∈ D, T := by
  obtain ⟨D, _, hD, he⟩ :=
    exists_finset_preconnected_cover_of_monic_family_sign_cell_with_card_bound
      hS d ha hk hm e c hc hn hmaster P
  exact ⟨D, hD, he⟩

/-- The finite preconnected cover also holds on an open vertical interval. The
master includes the two endpoint roots as well as the roots of the tested family.
The cover uses at most one piece per sign pattern. -/
theorem exists_finset_preconnected_cover_of_monic_family_sign_cell_between_with_card_bound
    {S : Set A}
    (hS : IsPreconnected S) (d : ℕ) {a : ℕ → A → ℝ} (ha : ∀ j < d, ContinuousOn (a j) S)
    {k m : ℕ} (hk : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.card = k)
    (hm : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.toFinset.card = m)
    {ι : Type*} (e : ι → ℕ) (c : ι → ℕ → A → ℝ)
    (hc : ∀ i j, j < e i → ContinuousOn (c i j) S)
    (hn : ∀ i, ∃ n, ∀ x ∈ S, (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset.card = n)
    (hmaster : ∀ i x, x ∈ S → (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset ⊆
      (monicWithLowerCoefficients d (a · x)).roots.toFinset)
    {l u : A → ℝ} (hl : ContinuousOn l S) (hu : ContinuousOn u S)
    (hend : ∀ x ∈ S, l x ∈ (monicWithLowerCoefficients d (a · x)).roots.toFinset ∧
      u x ∈ (monicWithLowerCoefficients d (a · x)).roots.toFinset)
    (P : (ι → SignType) → Prop) :
    ∃ D : Finset (Set (A × ℝ)), D.card ≤ 3 ^ m ∧ (∀ T ∈ D, IsPreconnected T) ∧
      {p | p.1 ∈ S ∧ p.2 ∈ Ioo (l p.1) (u p.1) ∧
        P (fun i ↦ sign ((monicWithLowerCoefficients (e i) (c i · p.1)).eval p.2))} =
          ⋃ T ∈ D, T := by
  let endpoint (s : Bool) (x : A) := if s then u x else l x
  let e' : ι ⊕ Bool → ℕ := Sum.elim e fun _ ↦ 1
  let c' : ι ⊕ Bool → ℕ → A → ℝ := Sum.elim c fun s _ x ↦ -endpoint s x
  let P' (s : ι ⊕ Bool → SignType) :=
    s (Sum.inr false) = 1 ∧ s (Sum.inr true) = -1 ∧ P (fun i ↦ s (Sum.inl i))
  have hlinear (s : Bool) (x : A) :
      monicWithLowerCoefficients (e' (Sum.inr s)) (c' (Sum.inr s) · x) =
        X - C (endpoint s x) := by
    simp [e', c', monicWithLowerCoefficients, sub_eq_add_neg]
  have hc' : ∀ i j, j < e' i → ContinuousOn (c' i j) S := by
    intro i j hj
    cases i with
    | inl i => exact hc i j hj
    | inr s => cases s; exacts [hl.neg, hu.neg]
  have hn' : ∀ i, ∃ n, ∀ x ∈ S,
      (monicWithLowerCoefficients (e' i) (c' i · x)).roots.toFinset.card = n := by
    intro i
    cases i with
    | inl i => exact hn i
    | inr s => exact ⟨1, fun x _ ↦ by rw [hlinear, roots_X_sub_C]; simp⟩
  have hmaster' : ∀ i x, x ∈ S →
      (monicWithLowerCoefficients (e' i) (c' i · x)).roots.toFinset ⊆
        (monicWithLowerCoefficients d (a · x)).roots.toFinset := by
    intro i x hx
    cases i with
    | inl i => exact hmaster i x hx
    | inr s =>
      rw [hlinear, roots_X_sub_C, Multiset.toFinset_singleton, Finset.singleton_subset_iff]
      cases s
      · exact (hend x hx).1
      · exact (hend x hx).2
  obtain ⟨D, hcard, hD, hEq⟩ :=
    exists_finset_preconnected_cover_of_monic_family_sign_cell_with_card_bound
      hS d ha hk hm e' c' hc' hn' hmaster' P'
  refine ⟨D, hcard, hD, ?_⟩
  rw [← hEq]
  ext p
  simp only [mem_ofPred_eq, mem_Ioo, P', hlinear, eval_sub, eval_X, eval_C, endpoint,
    Bool.false_eq_true, ite_false, ite_true, sign_eq_one_iff, sign_eq_neg_one_iff, sub_pos, sub_neg,
    e', c', Sum.elim_inl, and_assoc]

/-- The finite preconnected cover also holds on an open vertical interval. The
master includes the two endpoint roots as well as the roots of the tested family. -/
theorem exists_finset_preconnected_cover_of_monic_family_sign_cell_between {S : Set A}
    (hS : IsPreconnected S) (d : ℕ) {a : ℕ → A → ℝ} (ha : ∀ j < d, ContinuousOn (a j) S)
    {k m : ℕ} (hk : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.card = k)
    (hm : ∀ x ∈ S, (monicWithLowerCoefficients d (a · x)).roots.toFinset.card = m)
    {ι : Type*} (e : ι → ℕ) (c : ι → ℕ → A → ℝ)
    (hc : ∀ i j, j < e i → ContinuousOn (c i j) S)
    (hn : ∀ i, ∃ n, ∀ x ∈ S, (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset.card = n)
    (hmaster : ∀ i x, x ∈ S → (monicWithLowerCoefficients (e i) (c i · x)).roots.toFinset ⊆
      (monicWithLowerCoefficients d (a · x)).roots.toFinset)
    {l u : A → ℝ} (hl : ContinuousOn l S) (hu : ContinuousOn u S)
    (hend : ∀ x ∈ S, l x ∈ (monicWithLowerCoefficients d (a · x)).roots.toFinset ∧
      u x ∈ (monicWithLowerCoefficients d (a · x)).roots.toFinset)
    (P : (ι → SignType) → Prop) :
    ∃ D : Finset (Set (A × ℝ)), (∀ T ∈ D, IsPreconnected T) ∧
      {p | p.1 ∈ S ∧ p.2 ∈ Ioo (l p.1) (u p.1) ∧
        P (fun i ↦ sign ((monicWithLowerCoefficients (e i) (c i · p.1)).eval p.2))} =
          ⋃ T ∈ D, T := by
  obtain ⟨D, _, hD, he⟩ :=
    exists_finset_preconnected_cover_of_monic_family_sign_cell_between_with_card_bound
      hS d ha hk hm e c hc hn hmaster hl hu hend P
  exact ⟨D, hD, he⟩

end RealAnalyticGeometry
