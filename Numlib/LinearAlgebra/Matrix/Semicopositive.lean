/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Existence

/-!
# Semicopositive matrices and principal S and S₀ blocks
-/

open Filter InnerProductSpace Set Topology

namespace Matrix

variable {ι κ : Type*} [Fintype κ]

/-- An S₀ matrix maps some nonzero nonnegative vector to a nonnegative vector. -/
def IsSZero (A : Matrix ι κ ℝ) : Prop :=
  ∃ x : κ → ℝ, x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧ ∀ i, 0 ≤ (A *ᵥ x) i

/-- With no columns there is no nonzero vector that can witness S₀. -/
theorem not_isSZero_of_isEmpty_cols [IsEmpty κ] (A : Matrix ι κ ℝ) : ¬ A.IsSZero := by
  rintro ⟨x, hx, _⟩
  exact hx (funext fun i ↦ isEmptyElim i)

/-- An S matrix maps some strictly positive vector to a strictly positive vector. -/
def IsS (A : Matrix ι κ ℝ) : Prop :=
  ∃ x : κ → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (A *ᵥ x) i

variable [Fintype ι]

/-- A nonnegative nonzero vector has a positive coordinate at which
the matrix image is nonnegative. -/
def IsSemicopositive (A : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, x ≠ 0 → (∀ i, 0 ≤ x i) → ∃ i, 0 < x i ∧ 0 ≤ (A *ᵥ x) i

/-- A nonnegative nonzero vector has a positive coordinate at which
the matrix image is strictly positive. -/
def IsStrictlySemicopositive (A : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, x ≠ 0 → (∀ i, 0 ≤ x i) → ∃ i, 0 < x i ∧ 0 < (A *ᵥ x) i

omit [Fintype ι] in
private theorem exists_positive_coord {x : ι → ℝ} (hx : x ≠ 0) (h : ∀ i, 0 ≤ x i) :
    ∃ i, 0 < x i := by
  by_contra! hn
  exact hx (funext fun i ↦ le_antisymm (hn i) (h i))

private theorem exists_simplex_minimum_on_support [Nonempty ι] (A : Matrix ι ι ℝ) :
    ∃ x : ι → ℝ, x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧
      ∀ i, 0 < x i → ∀ j, (A *ᵥ x) i ≤ (A *ᵥ x) j := by
  classical
  let E := EuclideanSpace ℝ ι
  let K : Set E := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1}
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm
  let A' := A.toEuclideanLin
  have hs (i : ι) : PiLp.single 2 i (1 : ℝ) ∈ K := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · by_cases h : j = i <;> simp [PiLp.single_apply, h]
    · simp [PiLp.single_apply, eq_comm]
  have hc (i : ι) : Continuous (fun y : E ↦ y i) := PiLp.continuous_apply 2 _ i
  have hKclosed : IsClosed K := by
    have he : K = (⋂ i, {y : E | 0 ≤ y i}) ∩ {y : E | ∑ i, y i = 1} := by
      ext y
      simp [K]
    rw [he]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (hc i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ hc i) continuous_const)
  have hKcmpct : IsCompact K := by
    refine ((isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).image L.continuous).of_isClosed_subset
      hKclosed ?_
    intro y hy
    refine ⟨WithLp.ofLp y, ?_, rfl⟩
    refine ⟨hy.1, fun i ↦ ?_⟩
    change y i ≤ 1
    exact (Finset.single_le_sum (fun j _ ↦ hy.1 j) (Finset.mem_univ i)).trans_eq hy.2
  have hKconv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
    change (∑ i, (a * x i + b * y i)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2, mul_one, mul_one]
    exact hab
  obtain ⟨z, hz⟩ := (compact_nonempty_setOf_isVariationalInequalitySolution
    ⟨_, hs (Classical.arbitrary ι)⟩ hKcmpct hKconv
    A'.continuous_of_finiteDimensional.continuousOn).1
  obtain ⟨hzK, hzVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hz
  let x := WithLp.ofLp z
  have hx : x ≠ 0 := fun heq ↦ by
    have hsum : (∑ i, x i) = 1 := hzK.2
    rw [heq] at hsum
    simp at hsum
  let q := inner ℝ (A' z) z
  have hmin (i : ι) : q ≤ (A *ᵥ x) i := by
    have ht := hzVI (PiLp.single 2 i 1) (hs i)
    rw [inner_sub_right, EuclideanSpace.inner_single_right] at ht
    exact sub_nonneg.mp (by simpa [A', x, q] using ht)
  have hsum : ∑ i, x i * ((A *ᵥ x) i - q) = 0 := by
    have he : q = ∑ i, x i * (A *ᵥ x) i := by
      change inner ℝ (A' z) z = _
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      rfl
    have hsumx : (∑ i, x i) = 1 := hzK.2
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumx, one_mul, ← he, sub_self]
  refine ⟨x, hx, hzK.1, fun i hi j ↦ ?_⟩
  have hnonneg (j : ι) : 0 ≤ x j * ((A *ᵥ x) j - q) :=
    mul_nonneg (hzK.1 j) (sub_nonneg.mpr (hmin j))
  have hterm : x i * ((A *ᵥ x) i - q) ≤ 0 :=
    (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)).trans_eq hsum
  exact (sub_nonpos.mp (nonpos_of_mul_nonpos_right hterm hi)).trans (hmin j)

/-- On a nonempty index set, semicopositivity implies S₀ feasibility. -/
theorem IsSemicopositive.isSZero [Nonempty ι] {A : Matrix ι ι ℝ} (h : A.IsSemicopositive) :
    A.IsSZero := by
  obtain ⟨x, hx, hxpos, hmin⟩ := exists_simplex_minimum_on_support A
  obtain ⟨i, hi, hAi⟩ := h x hx hxpos
  exact ⟨x, hx, hxpos, fun j ↦ hAi.trans (hmin i hi j)⟩

omit [Fintype ι] in
/-- A matrix with nonnegative test vector and strictly positive image
also has a strictly positive test vector. -/
theorem isS_of_nonneg_of_mulVec_pos (A : Matrix ι κ ℝ) (x : κ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hA : ∀ i, 0 < (A *ᵥ x) i) [Finite ι] : A.IsS := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let y (t : ℝ) := x + t • (1 : κ → ℝ)
  have hc (i : ι) : Continuous (fun t : ℝ ↦ (A *ᵥ y t) i) :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul
      (continuous_const.add (continuous_id.mul continuous_const))
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < (A *ᵥ y t) i := by
    apply Filter.eventually_all.mpr
    intro i
    have h₀ : 0 < (A *ᵥ y 0) i := by simpa [y] using hA i
    exact (hc i).continuousAt.eventually (lt_mem_nhds h₀)
  have hs' := hs.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htest⟩ := (hpos.and hs').exists
  refine ⟨y t, fun i ↦ ?_, htest⟩
  change 0 < x i + t * 1
  rw [mul_one]
  exact add_pos_of_nonneg_of_pos (hx i) ht

/-- Strict semicopositivity gives a strictly positive image of a strictly
positive vector. -/
theorem IsStrictlySemicopositive.isS [Nonempty ι] {A : Matrix ι ι ℝ}
    (h : A.IsStrictlySemicopositive) : A.IsS := by
  obtain ⟨x, hx, hxpos, hmin⟩ := exists_simplex_minimum_on_support A
  obtain ⟨i, hi, hAi⟩ := h x hx hxpos
  exact isS_of_nonneg_of_mulVec_pos A x hxpos (fun j ↦ hAi.trans_le (hmin i hi j))

section Principal

open scoped Classical in
private noncomputable def extendPrincipal (s : Finset ι) (x : s → ℝ) (i : ι) : ℝ :=
  if hi : i ∈ s then x ⟨i, hi⟩ else 0

omit [Fintype ι] in
private theorem extendPrincipal_ne_zero {s : Finset ι} {x : s → ℝ} (hx : x ≠ 0) :
    extendPrincipal s x ≠ 0 := fun heq ↦ hx (funext fun i ↦ by
  simpa [extendPrincipal, i.property] using congrFun heq i.val)

omit [Fintype ι] in
private theorem extendPrincipal_nonneg {s : Finset ι} {x : s → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ι) :
    0 ≤ extendPrincipal s x i := by
  classical
  unfold extendPrincipal
  split
  · exact hx _
  · exact le_rfl

private theorem mulVec_extendPrincipal (A : Matrix ι ι ℝ) {s : Finset ι} (x : s → ℝ) (i : s) :
    (A *ᵥ extendPrincipal s x) i =
      ((A.submatrix Subtype.val Subtype.val : Matrix s s ℝ) *ᵥ x) i := by
  classical
  change (∑ j : ι, A i j * extendPrincipal s x j) = ∑ j : s, A i j * x j
  have hxe (j : s) : extendPrincipal s x j = x j := by simp [extendPrincipal, j.property]
  simp_rw [← hxe]
  rw [Finset.sum_coe_sort (s := s) (f := fun j ↦ A i j * extendPrincipal s x j)]
  exact (Finset.sum_subset (Finset.subset_univ s) (fun j _ hj ↦ by
    simp [extendPrincipal, hj])).symm

/-- Semicopositivity passes to a principal submatrix. -/
theorem IsSemicopositive.submatrix {A : Matrix ι ι ℝ} (h : A.IsSemicopositive) (s : Finset ι) :
    (A.submatrix (Subtype.val : s → ι) Subtype.val).IsSemicopositive := by
  intro x hx hn
  obtain ⟨i, hi, hAi⟩ := h (extendPrincipal s x) (extendPrincipal_ne_zero hx)
    (extendPrincipal_nonneg hn)
  have his : i ∈ s := by
    by_contra hn'
    exact hi.not_ge (by simp [extendPrincipal, hn'])
  exact ⟨⟨i, his⟩, by simpa [extendPrincipal, his] using hi,
    (mulVec_extendPrincipal A x ⟨i, his⟩) ▸ hAi⟩

/-- Strict semicopositivity passes to a principal submatrix. -/
theorem IsStrictlySemicopositive.submatrix {A : Matrix ι ι ℝ} (h : A.IsStrictlySemicopositive)
    (s : Finset ι) : (A.submatrix (Subtype.val : s → ι) Subtype.val).IsStrictlySemicopositive := by
  intro x hx hn
  obtain ⟨i, hi, hAi⟩ := h (extendPrincipal s x) (extendPrincipal_ne_zero hx)
    (extendPrincipal_nonneg hn)
  have his : i ∈ s := by
    by_contra hn'
    exact hi.not_ge (by simp [extendPrincipal, hn'])
  exact ⟨⟨i, his⟩, by simpa [extendPrincipal, his] using hi,
    (mulVec_extendPrincipal A x ⟨i, his⟩) ▸ hAi⟩

private noncomputable def positiveSupport (x : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i ↦ 0 < x i)

private theorem mem_positiveSupport {x : ι → ℝ} {i : ι} :
    i ∈ positiveSupport x ↔ 0 < x i := by
  classical
  simp [positiveSupport]

/-- Removing the largest admissible positive multiple of a supported
nonnegative vector keeps the vector nonnegative and shrinks its support. -/
private theorem exists_sub_smul_smaller_support {x y : ι → ℝ}
    (hxn : ∀ i, 0 ≤ x i) (hyn : ∀ i, 0 ≤ y i) (hy : y ≠ 0)
    (hsub : positiveSupport y ⊆ positiveSupport x) :
    ∃ t > (0 : ℝ), (∀ i, 0 ≤ (x - t • y) i) ∧ positiveSupport (x - t • y) ⊂ positiveSupport x := by
  classical
  let f (i : ι) := x i / y i
  obtain ⟨j, hj⟩ := exists_positive_coord hy hyn
  have hne : (positiveSupport y).Nonempty := ⟨j, mem_positiveSupport.mpr hj⟩
  obtain ⟨k, hk, hmin⟩ := (positiveSupport y).exists_min_image f hne
  have hyk := mem_positiveSupport.mp hk
  have hxk := mem_positiveSupport.mp (hsub hk)
  have ht : 0 < f k := div_pos hxk hyk
  have hn (i : ι) : 0 ≤ (x - f k • y) i := by
    change 0 ≤ x i - f k * y i
    obtain hzero | hpos := (hyn i).eq_or_lt
    · rw [← hzero, mul_zero, sub_zero]
      exact hxn i
    · exact sub_nonneg.mpr ((le_div_iff₀ hpos).mp (hmin i (mem_positiveSupport.mpr hpos)))
  have hincl : positiveSupport (x - f k • y) ⊆ positiveSupport x := by
    intro i hi
    have hpos := mem_positiveSupport.mp hi
    change 0 < x i - f k * y i at hpos
    exact mem_positiveSupport.mpr (lt_of_lt_of_le hpos (sub_le_self _ (mul_nonneg ht.le (hyn i))))
  refine ⟨f k, ht, hn, Finset.ssubset_iff_subset_ne.mpr ⟨hincl, ?_⟩⟩
  intro heq
  have hpos := mem_positiveSupport.mp (heq.symm ▸ hsub hk)
  change 0 < x k - (x k / y k) * y k at hpos
  rw [div_mul_cancel₀ _ hyk.ne', sub_self] at hpos
  exact (lt_irrefl _ hpos)

/-- A forbidden sign configuration can be eliminated one support
coordinate at a time whenever every supported principal block provides
a feasible witness with the requisite opposite signs. -/
private theorem exists_good_coordinate_of_principal_witnesses (A : Matrix ι ι ℝ)
    {bad good : ℝ → Prop}
    (hcompat : ∀ {t q}, 0 < t → good q → ¬ bad (t * q))
    (hstable : ∀ {p q t}, bad p → good q → 0 < t → bad (p - t * q))
    (h : ∀ s : Finset ι, s.Nonempty →
      ∃ y : s → ℝ, y ≠ 0 ∧ (∀ i, 0 ≤ y i) ∧
        ∀ i, good (((A.submatrix Subtype.val Subtype.val : Matrix s s ℝ) *ᵥ y) i)) :
    ∀ x : ι → ℝ, x ≠ 0 → (∀ i, 0 ≤ x i) → ∃ i, 0 < x i ∧ ¬ bad ((A *ᵥ x) i) := by
  classical
  intro x hx hxn
  by_contra! hbadx
  let P (m : ℕ) := ∃ x : ι → ℝ, x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧
    (∀ i, 0 < x i → bad ((A *ᵥ x) i)) ∧ (positiveSupport x).card = m
  have he : ∃ m, P m := ⟨_, x, hx, hxn, hbadx, rfl⟩
  obtain ⟨v, hv, hvn, hvbad, hvcard⟩ := Nat.find_spec he
  let s := positiveSupport v
  obtain ⟨i, hi⟩ := exists_positive_coord hv hvn
  obtain ⟨w, hw, hwn, hwgood⟩ := h s ⟨i, mem_positiveSupport.mpr hi⟩
  let y := extendPrincipal s w
  have hy : y ≠ 0 := extendPrincipal_ne_zero hw
  have hyn : ∀ j, 0 ≤ y j := extendPrincipal_nonneg hwn
  have hysub : positiveSupport y ⊆ s := by
    intro j hj
    by_contra hh
    have hj' := mem_positiveSupport.mp hj
    exact hj'.not_ge (by simp [y, extendPrincipal, hh])
  obtain ⟨t, ht, hzn, hzsub⟩ := exists_sub_smul_smaller_support hvn hyn hy hysub
  let z := v - t • y
  have hgood (j : ι) (hj : j ∈ s) : good ((A *ᵥ y) j) := by
    rw [mulVec_extendPrincipal A w ⟨j, hj⟩]
    exact hwgood ⟨j, hj⟩
  have hz : z ≠ 0 := by
    intro heq
    have hvty : v = t • y := sub_eq_zero.mp heq
    have hAi := hvbad i hi
    rw [hvty, mulVec_smul, Pi.smul_apply, smul_eq_mul] at hAi
    exact hcompat ht (hgood i (mem_positiveSupport.mpr hi)) hAi
  have hzbad (j : ι) (hj : 0 < z j) : bad ((A *ᵥ z) j) := by
    have hj' := hzsub.1 (mem_positiveSupport.mpr hj)
    have hvj := hvbad j (mem_positiveSupport.mp hj')
    change bad ((A *ᵥ (v - t • y)) j)
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact hstable hvj (hgood j hj') ht
  have hle := Nat.find_min' he (show P (positiveSupport z).card from ⟨z, hz, hzn, hzbad, rfl⟩)
  exact (Finset.card_lt_card hzsub).not_ge (hvcard.trans_le hle)

/-- A matrix is semicopositive exactly when all of its nonempty principal
submatrices are S₀. -/
theorem isSemicopositive_iff_principal_isSZero (A : Matrix ι ι ℝ) :
    A.IsSemicopositive ↔ ∀ s : Finset ι, s.Nonempty →
      (A.submatrix (Subtype.val : s → ι) Subtype.val : Matrix s s ℝ).IsSZero := by
  refine ⟨fun h s hs ↦ ?_, fun h ↦ ?_⟩
  · let _ : Nonempty s := ⟨⟨hs.choose, hs.choose_spec⟩⟩
    exact (h.submatrix s).isSZero
  · have hw := exists_good_coordinate_of_principal_witnesses A
      (bad := fun q ↦ q < 0) (good := fun q ↦ 0 ≤ q)
      (fun ht hq ↦ not_lt_of_ge (mul_nonneg ht.le hq))
      (fun hp hq ht ↦ sub_neg.mpr (hp.trans_le (mul_nonneg ht.le hq))) h
    intro x hx hxn
    obtain ⟨i, hi, hAi⟩ := hw x hx hxn
    exact ⟨i, hi, le_of_not_gt hAi⟩

/-- A matrix is strictly semicopositive exactly when every nonempty
principal submatrix is S. The empty principal matrix also satisfies S. -/
theorem isStrictlySemicopositive_iff_principal_isS (A : Matrix ι ι ℝ) :
    A.IsStrictlySemicopositive ↔ ∀ s : Finset ι,
      (A.submatrix (Subtype.val : s → ι) Subtype.val : Matrix s s ℝ).IsS := by
  classical
  refine ⟨fun h s ↦ ?_, fun h ↦ ?_⟩
  · obtain hs | hs := s.eq_empty_or_nonempty
    · subst s
      exact ⟨0, fun i ↦ (Finset.notMem_empty _ i.property).elim,
        fun i ↦ (Finset.notMem_empty _ i.property).elim⟩
    · let _ : Nonempty s := ⟨⟨hs.choose, hs.choose_spec⟩⟩
      exact (h.submatrix s).isS
  · have h' (s : Finset ι) (hs : s.Nonempty) :
        ∃ y : s → ℝ, y ≠ 0 ∧ (∀ i, 0 ≤ y i) ∧
          ∀ i, 0 < ((A.submatrix Subtype.val Subtype.val : Matrix s s ℝ) *ᵥ y) i := by
      obtain ⟨y, hy, hAy⟩ := h s
      exact ⟨y, fun he ↦ (hy ⟨hs.choose, hs.choose_spec⟩).ne' (congrFun he _),
        fun i ↦ (hy i).le, hAy⟩
    have hw := exists_good_coordinate_of_principal_witnesses A
      (bad := fun q ↦ q ≤ 0) (good := fun q ↦ 0 < q)
      (fun ht hq ↦ not_le_of_gt (mul_pos ht hq))
      (fun hp hq ht ↦ (sub_nonpos.mpr (hp.trans (mul_pos ht hq).le))) h'
    intro x hx hxn
    obtain ⟨i, hi, hAi⟩ := hw x hx hxn
    exact ⟨i, hi, lt_of_not_ge hAi⟩

end Principal

end Matrix
