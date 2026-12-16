/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthAlgorithm
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Ye, Section 9.1: Exact analytic centers of growth sections

The first-order conditions of a growth barrier maximizer give (9.4)–(9.6)
of [ye1997interior] after dividing each coordinate by its primal slack.
The strictly feasible zero level therefore supplies a starting state
for Algorithm 9.1.
-/

open Matrix Set Filter
open scoped Matrix Topology

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem growthBarrier_stationary
    {A B : Matrix m n ℝ} {γ : ℝ} {y : n → ℝ}
    (hy : y ∈ strictGrowthLevelSet A B γ)
    (hmax : IsMaxOn (growthBarrier A B γ) (strictGrowthLevelSet A B γ) y)
    (v : n → ℝ) (hv : (∑ j, v j) = 0) :
    let F := B - γ • A
    (∑ i, (F *ᵥ v) i / (F *ᵥ y) i) + ∑ j, v j / y j = 0 := by
  let F := B - γ • A
  let L (t : ℝ) := y + t • v
  have hL (i : m) (t : ℝ) : (F *ᵥ L t) i = (F *ᵥ y) i + t * (F *ᵥ v) i := by
    simp only [L, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hzero : L 0 = y := by simp only [L, zero_smul, add_zero]
  have hsum (t : ℝ) : ∑ j, L t j = 1 := by
    simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hy.1, hv, mul_zero, add_zero]
  have hopen : IsOpen {t : ℝ | ∀ i, 0 < (F *ᵥ L t) i} := by
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
    simp only [hL]
    fun_prop
  have hopen' : IsOpen {t : ℝ | ∀ j, 0 < L t j} := by
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ?_
    change Continuous (fun t : ℝ => y j + t * v j)
    fun_prop
  have hn₁ : {t : ℝ | ∀ i, 0 < (F *ᵥ L t) i} ∈ 𝓝 0 :=
    hopen.mem_nhds (show ∀ i, 0 < (F *ᵥ L 0) i by rw [hzero]; exact hy.2.2)
  have hn₂ : {t : ℝ | ∀ j, 0 < L t j} ∈ 𝓝 0 :=
    hopen'.mem_nhds (show ∀ j, 0 < L 0 j by rw [hzero]; exact hy.2.1)
  let f (t : ℝ) := growthBarrier A B γ (L t)
  have hloc : IsLocalMax f 0 := by
    filter_upwards [hn₁, hn₂] with t ht ht'
    have hm : L t ∈ strictGrowthLevelSet A B γ := ⟨hsum t, ht', ht⟩
    change growthBarrier A B γ (L t) ≤ growthBarrier A B γ (L 0)
    rw [hzero]
    exact hmax hm
  have hder (a b : ℝ) (ha : 0 < a) :
      HasDerivAt (fun t : ℝ => Real.log (a + t * b)) (b / a) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
      simpa using ((hasDerivAt_id 0).mul_const b).const_add a
    have hne : a + (0 : ℝ) * b ≠ 0 := by simpa using ha.ne'
    simpa only [zero_mul, add_zero] using hlin.log hne
  have ha (i : m) : HasDerivAt (fun t => Real.log ((F *ᵥ L t) i))
      ((F *ᵥ v) i / (F *ᵥ y) i) 0 := by
    simp only [hL]
    exact hder _ _ (hy.2.2 i)
  have hb (j : n) : HasDerivAt (fun t => Real.log (L t j)) (v j / y j) 0 :=
    hder _ _ (hy.2.1 j)
  have hf := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => ha i)).add
    (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hb j))
  exact hloc.hasDerivAt_eq_zero hf

/-- An intensity maximizing the growth barrier satisfies (9.4)–(9.6)
with reciprocal output and intensity blocks. -/
theorem growthCentralPoint_of_isMaxOn
    {A B : Matrix m n ℝ} {γ : ℝ} {y : n → ℝ}
    (hy : y ∈ strictGrowthLevelSet A B γ)
    (hmax : IsMaxOn (growthBarrier A B γ) (strictGrowthLevelSet A B γ) y) :
    let s := (B - γ • A) *ᵥ y
    IsGrowthCentralPoint A B γ s (fun i => (s i)⁻¹) y (fun j => (y j)⁻¹) := by
  classical
  let F := B - γ • A
  let s := F *ᵥ y
  let x (i : m) := (s i)⁻¹
  let z (j : n) := (y j)⁻¹
  have hx (i : m) : 0 < x i := inv_pos.mpr (hy.2.2 i)
  have hz (j : n) : 0 < z j := inv_pos.mpr (hy.2.1 j)
  have hxs (i : m) : x i * s i = 1 := inv_mul_cancel₀ (hy.2.2 i).ne'
  have hzy (j : n) : z j * y j = 1 := inv_mul_cancel₀ (hy.2.1 j).ne'
  refine ⟨⟨rfl, hy.1, fun i => (hy.2.2 i).le, fun j => (hy.2.1 j).le⟩,
    ⟨?_, fun i => (hx i).le, fun j => (hz j).le⟩, hxs, hzy⟩
  funext j
  let e : n → ℝ := Pi.single j 1
  let v := e - y
  have hv : (∑ l, v l) = 0 := by simp [v, e, Finset.sum_sub_distrib, hy.1]
  have hstat := growthBarrier_stationary hy hmax v hv
  have hsum : x ⬝ᵥ (F *ᵥ v) + z ⬝ᵥ v = 0 := by
    simpa only [dotProduct, x, z, s, F, div_eq_mul_inv, mul_comm] using hstat
  rw [mulVec_sub, dotProduct_sub, dotProduct_sub] at hsum
  have htotal₁ : x ⬝ᵥ (F *ᵥ y) = Fintype.card m := by
    change (∑ i, x i * s i) = _
    simp only [hxs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have htotal₂ : z ⬝ᵥ y = Fintype.card n := by
    change (∑ j, z j * y j) = _
    simp only [hzy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hent : x ⬝ᵥ (F *ᵥ e) = (Fᵀ *ᵥ x) j := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
    simp [e]
  have hez : z ⬝ᵥ e = z j := by simp [e]
  change (Fᵀ *ᵥ x) j + z j = _
  linarith only [hsum, htotal₁, htotal₂, hent, hez]

/-- Every strictly feasible growth section has a pair satisfying
the exact central equations (9.4)–(9.6). -/
theorem growthCentralPoint_exists
    {A B : Matrix m n ℝ} {γ : ℝ} (hstrict : (strictGrowthLevelSet A B γ).Nonempty) :
    ∃ (s x : m → ℝ) (y z : n → ℝ), IsGrowthCentralPoint A B γ s x y z := by
  obtain ⟨y, hy, hm⟩ := growthMaxPotential_attained hstrict
  have hmax : IsMaxOn (growthBarrier A B γ) (strictGrowthLevelSet A B γ) y :=
    fun u hu => hm.2 ⟨u, hu, rfl⟩
  exact ⟨_, _, y, _, growthCentralPoint_of_isMaxOn hy hmax⟩

/-- An exact center of the zero level provides a feasible initial state of
Algorithm 9.1. This construction requires a nonzero output in each row. -/
theorem growthAlgorithm_initial_exists [Nonempty n]
    {A B : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hrow : growthNoZeroOutputRow B) :
    ∃ q : GrowthAlgorithmState A B, q.factor = 0 := by
  obtain ⟨s, x, y, z, h⟩ :=
    growthCentralPoint_exists (strictGrowthLevelSet_nonempty_of_nonpos hA hB hrow le_rfl)
  have he : growthCenterProximity s x y z = 0 := by
    have hv : Sum.elim (fun i => x i * s i - 1) (fun j => z j * y j - 1) = 0 := by
      funext i
      cases i with
      | inl i => simp only [Sum.elim_inl, h.2.2.1 i, sub_self, Pi.zero_apply]
      | inr j => simp only [Sum.elim_inr, h.2.2.2 j, sub_self, Pi.zero_apply]
    simp only [growthCenterProximity, hv, WithLp.toLp_zero, norm_zero]
  exact ⟨⟨0, s, x, y, z, le_rfl, h.1, h.2.1,
    he.le.trans (by norm_num [growthAlgorithmProximity])⟩, rfl⟩

end Ye
