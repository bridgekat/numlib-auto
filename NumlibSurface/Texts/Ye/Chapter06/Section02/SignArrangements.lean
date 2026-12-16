/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Ye, Section 6.2.2: Sign patterns of a homogeneous hyperplane arrangement

This module counts the sign patterns realized by $n$ linear forms in general position on
$\mathbb{R}^m$, for Corollaries 6.11 and 6.12 of [ye1997interior]. Deleting one form and restricting
to its hyperplane gives the recursion of the count, and the closed form is
$2\sum_{k=0}^{m-1}\binom{n-1}{k}$.
-/

open Filter Set
open scoped Topology

namespace Ye

/-- A sign pattern is realized when all the specified linear inequalities are strict. -/
def RealizesLinearSigns {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (L : Fin n → E →ₗ[ℝ] ℝ) (s : Fin n → Bool) : Prop :=
  ∃ x, ∀ i, 0 < (if s i then 1 else -1) * L i x

/-- The finite set of realized strict sign patterns. -/
noncomputable def realizedLinearSigns {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (L : Fin n → E →ₗ[ℝ] ℝ) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter (RealizesLinearSigns L)

/-- Membership records the strict inequalities realized by the sign pattern. -/
theorem mem_realizedLinearSigns {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (L : Fin n → E →ₗ[ℝ] ℝ) (s : Fin n → Bool) :
    s ∈ realizedLinearSigns L ↔ RealizesLinearSigns L s := by
  classical
  simp [realizedLinearSigns]

section Recurrence

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
variable (L : Fin n → E →ₗ[ℝ] ℝ) (f : E →ₗ[ℝ] ℝ)

private theorem realizes_cons_iff (b : Bool) (s : Fin n → Bool) :
    RealizesLinearSigns (Fin.cons f L) (Fin.cons b s) ↔
      ∃ x, (0 < (if b then 1 else -1) * f x) ∧
        ∀ i, 0 < (if s i then 1 else -1) * L i x := by
  simp only [RealizesLinearSigns, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]

private theorem perturb_realizesLinearSigns (hf : f ≠ 0) {s : Fin n → Bool} {x : E}
    (hx : ∀ i, 0 < (if s i then 1 else -1) * L i x) (hfx : f x = 0) :
    RealizesLinearSigns (Fin.cons f L) (Fin.cons true s) ∧
      RealizesLinearSigns (Fin.cons f L) (Fin.cons false s) := by
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext (fun w ↦ h w))
  let w := (f v)⁻¹ • v
  have hw : f w = 1 := by simp [w, smul_eq_mul, hv]
  have hmove (a : ℝ) : f (x + a • w) = a := by
    simp [map_add, map_smul, hfx, hw, smul_eq_mul]
  have hnear : ∀ᶠ a : ℝ in 𝓝 0, ∀ i, 0 < (if s i then 1 else -1) * L i (x + a • w) := by
    apply Filter.eventually_all.2
    intro i
    have hcont : Continuous (fun a : ℝ ↦ (if s i then (1 : ℝ) else -1) * L i (x + a • w)) := by
      simp only [map_add, map_smul, smul_eq_mul]
      fun_prop
    apply IsOpen.mem_nhds (isOpen_lt continuous_const hcont)
    simpa using hx i
  have hsym : ∀ᶠ a : ℝ in 𝓝 0, ∀ i, 0 < (if s i then 1 else -1) * L i (x + (-a) • w) := by
    have hcont : ContinuousAt (fun a : ℝ ↦ -a) 0 := continuous_neg.continuousAt
    have hneg : Tendsto (fun a : ℝ ↦ -a) (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt, neg_zero] using hcont
    exact hneg.eventually hnear
  let : NeBot (𝓝[Ioi 0] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hnh : ∀ᶠ a : ℝ in 𝓝[Ioi (0 : ℝ)] (0 : ℝ),
      (∀ i, 0 < (if s i then 1 else -1) * L i (x + a • w)) ∧
        (∀ i, 0 < (if s i then 1 else -1) * L i (x + (-a) • w)) ∧ 0 < a := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, hsym.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with a ha hna ha₀
    exact ⟨ha, hna, ha₀⟩
  obtain ⟨a, ha, hna, ha₀⟩ := hnh.exists
  constructor
  · apply (realizes_cons_iff L f true s).2
    exact ⟨x + a • w, by simpa [hmove] using ha₀, ha⟩
  · apply (realizes_cons_iff L f false s).2
    exact ⟨x + (-a) • w, by rw [hmove]; simpa using ha₀, hna⟩

private theorem tail_realized_iff (hf : f ≠ 0) (s : Fin n → Bool) :
    RealizesLinearSigns L s ↔
      RealizesLinearSigns (Fin.cons f L) (Fin.cons true s) ∨
      RealizesLinearSigns (Fin.cons f L) (Fin.cons false s) := by
  constructor
  · rintro ⟨x, hx⟩
    rcases lt_trichotomy 0 (f x) with h | h | h
    · exact Or.inl ((realizes_cons_iff L f true s).2 ⟨x, by simpa using h, hx⟩)
    · exact Or.inl (perturb_realizesLinearSigns L f hf hx h.symm).1
    · exact Or.inr ((realizes_cons_iff L f false s).2 ⟨x, by simpa using h, hx⟩)
  · rintro (h | h)
    · obtain ⟨x, _, hx⟩ := (realizes_cons_iff L f true s).1 h
      exact ⟨x, hx⟩
    · obtain ⟨x, _, hx⟩ := (realizes_cons_iff L f false s).1 h
      exact ⟨x, hx⟩

private theorem ker_realized_iff (hf : f ≠ 0) (s : Fin n → Bool) :
    RealizesLinearSigns (fun i ↦ (L i).comp f.ker.subtype) s ↔
      RealizesLinearSigns (Fin.cons f L) (Fin.cons true s) ∧
      RealizesLinearSigns (Fin.cons f L) (Fin.cons false s) := by
  constructor
  · rintro ⟨x, hx⟩
    exact perturb_realizesLinearSigns L f hf hx x.property
  · rintro ⟨hpos, hneg⟩
    obtain ⟨x, hp, hx⟩ := (realizes_cons_iff L f true s).1 hpos
    obtain ⟨y, hn, hy⟩ := (realizes_cons_iff L f false s).1 hneg
    have hp' : 0 < f x := by simpa using hp
    have hn' : 0 < -f y := by simpa using hn
    let w := (-f y) • x + (f x) • y
    have hw : f w = 0 := by
      simp only [w, map_add, map_smul, smul_eq_mul]
      ring
    refine ⟨⟨w, hw⟩, fun i ↦ ?_⟩
    let c : ℝ := if s i then 1 else -1
    have hc : 0 < (-f y) * (c * L i x) + (f x) * (c * L i y) :=
      add_pos (mul_pos hn' (hx i)) (mul_pos hp' (hy i))
    change 0 < c * L i w
    simp only [w, map_add, map_smul, smul_eq_mul]
    convert hc using 1
    ring

/-- Adding a nonzero linear form increases the number of sign patterns
by the number realized on its kernel. -/
theorem realizedLinearSigns_card_succ (hf : f ≠ 0) :
    (realizedLinearSigns (Fin.cons f L)).card = (realizedLinearSigns L).card +
      (realizedLinearSigns (fun i ↦ (L i).comp f.ker.subtype)).card := by
  classical
  let S := realizedLinearSigns (Fin.cons f L)
  let A : Finset (Fin n → Bool) := Finset.univ.filter (fun s ↦ Fin.cons true s ∈ S)
  let B : Finset (Fin n → Bool) := Finset.univ.filter (fun s ↦ Fin.cons false s ∈ S)
  have hA (s : Fin n → Bool) : s ∈ A ↔ Fin.cons true s ∈ S := by simp [A]
  have hB (s : Fin n → Bool) : s ∈ B ↔ Fin.cons false s ∈ S := by simp [B]
  have htail : A ∪ B = realizedLinearSigns L := by
    ext s
    simp only [Finset.mem_union, hA, hB, S, mem_realizedLinearSigns]
    exact (tail_realized_iff L f hf s).symm
  have hker : A ∩ B = realizedLinearSigns (fun i ↦ (L i).comp f.ker.subtype) := by
    ext s
    simp only [Finset.mem_inter, hA, hB, S, mem_realizedLinearSigns]
    exact (ker_realized_iff L f hf s).symm
  have hcard : A.card + B.card = S.card := by
    rw [← Finset.card_disjSum]
    let g : (Fin n → Bool) ⊕ (Fin n → Bool) → (Fin (n + 1) → Bool) :=
      Sum.elim (fun s ↦ Fin.cons true s) (fun s ↦ Fin.cons false s)
    apply Finset.card_bij (fun s _ ↦ g s)
    · rintro (s | s) hs
      · exact (hA s).1 (Finset.inl_mem_disjSum.mp hs)
      · exact (hB s).1 (Finset.inr_mem_disjSum.mp hs)
    · rintro (s | s) _ (t | t) _ h
      · congr 1
        exact funext (fun i ↦ congrFun h i.succ)
      · have he := congrFun h 0
        simp [g] at he
      · have he := congrFun h 0
        simp [g] at he
      · congr 1
        exact funext (fun i ↦ congrFun h i.succ)
    · intro s hs
      cases h : s 0
      · refine ⟨Sum.inr (Fin.tail s), Finset.inr_mem_disjSum.mpr ((hB _).2 ?_), ?_⟩
        · rwa [← h, Fin.cons_self_tail]
        · change Fin.cons _ (Fin.tail s) = s
          rw [← h, Fin.cons_self_tail]
      · refine ⟨Sum.inl (Fin.tail s), Finset.inl_mem_disjSum.mpr ((hA _).2 ?_), ?_⟩
        · rwa [← h, Fin.cons_self_tail]
        · change Fin.cons _ (Fin.tail s) = s
          rw [← h, Fin.cons_self_tail]
  change S.card = _
  rw [← hcard, ← htail, ← hker]
  exact (Finset.card_union_add_card_inter A B).symm

end Recurrence

section GeneralPosition

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- Every subfamily of at most the ambient dimension is linearly independent. -/
def IsLinearGeneralPosition (L : Fin n → E →ₗ[ℝ] ℝ) : Prop :=
  ∀ k, k ≤ Module.finrank ℝ E → ∀ e : Fin k ↪ Fin n, LinearIndependent ℝ (L ∘ e)

omit [FiniteDimensional ℝ E] in
private theorem exists_apply_eq_one {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) : ∃ w, f w = 1 := by
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext (fun w ↦ h w))
  exact ⟨(f v)⁻¹ • v, by simp [smul_eq_mul, hv]⟩

private theorem finrank_ker_add_one {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    Module.finrank ℝ f.ker + 1 = Module.finrank ℝ E := by
  obtain ⟨w, hw⟩ := exists_apply_eq_one hf
  have hsurj : Function.Surjective f := fun a ↦ ⟨a • w, by simp [hw, smul_eq_mul]⟩
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, add_comm] at h
  exact h

omit [FiniteDimensional ℝ E] in
private theorem IsLinearGeneralPosition.tail {L : Fin n → E →ₗ[ℝ] ℝ} {f : E →ₗ[ℝ] ℝ}
    (h : IsLinearGeneralPosition (Fin.cons f L)) : IsLinearGeneralPosition L := by
  intro k hk e
  exact h k hk (e.trans ⟨Fin.succ, Fin.succ_injective _⟩)

omit [FiniteDimensional ℝ E] in
private theorem IsLinearGeneralPosition.head_ne_zero {L : Fin n → E →ₗ[ℝ] ℝ} {f : E →ₗ[ℝ] ℝ}
    (h : IsLinearGeneralPosition (Fin.cons f L)) (hd : 0 < Module.finrank ℝ E) : f ≠ 0 := by
  let e : Fin 1 ↪ Fin (n + 1) := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hl := h 1 hd e
  exact hl.ne_zero 0

private def consZeroEmbedding {k : ℕ} (e : Fin k ↪ Fin n) : Fin (k + 1) ↪ Fin (n + 1) where
  toFun := Fin.cons 0 (fun i ↦ (e i).succ)
  inj' i j h := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · simp only [Fin.cons_zero, Fin.cons_succ] at h
      exact False.elim (Fin.succ_ne_zero _ h.symm)
    · simp only [Fin.cons_zero, Fin.cons_succ] at h
      exact False.elim (Fin.succ_ne_zero _ h)
    · simp only [Fin.cons_succ, Fin.succ_inj] at h ⊢
      exact e.injective h

private theorem IsLinearGeneralPosition.ker {L : Fin n → E →ₗ[ℝ] ℝ} {f : E →ₗ[ℝ] ℝ}
    (h : IsLinearGeneralPosition (Fin.cons f L)) (hf : f ≠ 0) :
    IsLinearGeneralPosition (fun i ↦ (L i).comp f.ker.subtype) := by
  classical
  intro k hk e
  have hk' : k + 1 ≤ Module.finrank ℝ E := by rw [← finrank_ker_add_one hf]; omega
  have hli := h (k + 1) hk' (consZeroEmbedding e)
  obtain ⟨w, hw⟩ := exists_apply_eq_one hf
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let g : E →ₗ[ℝ] ℝ := ∑ j : Fin k, c j • L (e j)
  have hker : ∀ x : f.ker, g x = 0 := by
    intro x
    have he := LinearMap.congr_fun hc x
    simpa [g, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, Function.comp_def]
      using he
  have hg : g = g w • f := by
    ext1 x
    have hrem : x - (f x) • w ∈ f.ker := by simp [hw, smul_eq_mul]
    have he := hker ⟨x - (f x) • w, hrem⟩
    change g (x - (f x) • w) = 0 at he
    simp only [map_sub, map_smul, LinearMap.smul_apply, smul_eq_mul] at he ⊢
    linarith
  let b : Fin (k + 1) → ℝ := Fin.cons (-(g w)) c
  have hb : ∑ j, b j • (Fin.cons f L ∘ consZeroEmbedding e) j = 0 := by
    rw [Fin.sum_univ_succ]
    change (-(g w)) • f + ∑ j : Fin k, c j • L (e j) = 0
    change (-(g w)) • f + g = 0
    calc
      _ = (-(g w)) • f + g w • f := congrArg (fun u ↦ (-(g w)) • f + u) hg
      _ = _ := by
        ext x
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
        ring
  exact Fintype.linearIndependent_iff.mp hli b hb i.succ

end GeneralPosition

/-- The count obtained by deleting one homogeneous hyperplane and restricting
its predecessors to that hyperplane. -/
def signArrangementCount : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | n + 1, d + 1 => signArrangementCount n (d + 1) + signArrangementCount n d

/-- An arrangement in general position has the recursively specified number
of strict sign patterns. -/
theorem realizedLinearSigns_card_of_generalPosition {n : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (L : Fin n → E →ₗ[ℝ] ℝ)
    (h : IsLinearGeneralPosition L) :
    (realizedLinearSigns L).card = signArrangementCount n (Module.finrank ℝ E) := by
  classical
  induction n generalizing E with
  | zero =>
      have hall : realizedLinearSigns L = Finset.univ := by
        ext s
        refine ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ (mem_realizedLinearSigns L s).2 ?_⟩
        exact ⟨0, fun i ↦ Fin.elim0 i⟩
      rw [hall, signArrangementCount]
      simp
  | succ n ih =>
      by_cases hzero : Module.finrank ℝ E = 0
      · let : Subsingleton E := Module.finrank_zero_iff.mp hzero
        have he : realizedLinearSigns L = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.2
          intro s hs
          obtain ⟨x, hx⟩ := (mem_realizedLinearSigns L s).1 hs
          have hi := hx 0
          rw [Subsingleton.elim x 0, map_zero, mul_zero] at hi
          exact (lt_irrefl 0) hi
        rw [hzero, he, signArrangementCount, Finset.card_empty]
      · let f := L 0
        let L' := Fin.tail L
        have hc : Fin.cons f L' = L := Fin.cons_self_tail _
        have h' : IsLinearGeneralPosition (Fin.cons f L') := hc.symm ▸ h
        have hf := h'.head_ne_zero (Nat.pos_of_ne_zero hzero)
        rw [← hc, realizedLinearSigns_card_succ L' f hf, ih L' h'.tail,
          ih (fun i ↦ (L' i).comp f.ker.subtype) (h'.ker hf), ← finrank_ker_add_one hf]
        rfl

private theorem sum_range_choose_succ (n d : ℕ) :
    (∑ j ∈ Finset.range (d + 1), (n + 1).choose j) =
      (∑ j ∈ Finset.range (d + 1), n.choose j) + (∑ j ∈ Finset.range d, n.choose j) := by
  rw [Finset.sum_range_succ' (f := fun j ↦ (n + 1).choose j)]
  simp_rw [Nat.choose_succ_succ, Finset.sum_add_distrib, Nat.choose_zero_right]
  rw [Finset.sum_range_succ' (f := fun j ↦ n.choose j)]
  simp only [Nat.succ_eq_add_one, Nat.choose_zero_right]
  omega

/-- The closed binomial count used in the homogeneous Gaussian feasibility probabilities. -/
theorem signArrangementCount_eq_binomial (n d : ℕ) :
    signArrangementCount (n + 1) d = 2 * ∑ j ∈ Finset.range d, n.choose j := by
  induction n generalizing d with
  | zero =>
      cases d with
      | zero => rfl
      | succ d =>
        rw [signArrangementCount, signArrangementCount, signArrangementCount]
        have h : (∑ j ∈ Finset.range (d + 1), (0 : ℕ).choose j) = 1 := by
          rw [Finset.sum_range_succ' (f := fun j ↦ (0 : ℕ).choose j)]
          simp
        rw [h]
  | succ n ih =>
      cases d with
      | zero => rfl
      | succ d =>
        rw [signArrangementCount, ih, ih, sum_range_choose_succ, Nat.mul_add]

end Ye
