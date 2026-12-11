/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.MixedPZero
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section07.SmoothedFischerBurmeister

/-!
# Complementary principal submatrices and reduced Schur complements
-/

open Set Filter Complementarity
open scoped Topology

namespace FacchineiPang.Chapter11

variable {ι Z : Type*} [AddCommGroup Z] [Module ℝ Z]

local notation "V" => ι → ℝ
local notation "W" => V × Z

/-- Indices where one of the two diagonal weights vanishes. -/
def complementaryZeroIndices (r s : V) : Set ι := {i | r i = 0 ∨ s i = 0}

/-- Indices retained after the complementary principal elimination. -/
def complementaryRetainedIndices (r s : V) : Set ι := (complementaryZeroIndices r s)ᶜ

private def restrictCoords (J : Set ι) : V →ₗ[ℝ] (J → ℝ) where
  toFun f i := f i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extend coordinates on a subset by zero. -/
noncomputable def extendComplementaryCoords (J : Set ι) : (J → ℝ) →ₗ[ℝ] V := by
  classical
  exact
    { toFun := fun f i => if hi : i ∈ J then f ⟨i, hi⟩ else 0
      map_add' := fun x y => by funext i; by_cases hi : i ∈ J <;> simp [hi]
      map_smul' := fun c x => by funext i; by_cases hi : i ∈ J <;> simp [hi] }

private noncomputable def selectCoords (S : Set ι) : V →ₗ[ℝ] V := by
  classical
  exact
    { toFun := fun f i => if i ∈ S then f i else 0
      map_add' := fun x y => by funext i; by_cases hi : i ∈ S <;> simp [hi]
      map_smul' := fun c x => by funext i; by_cases hi : i ∈ S <;> simp [hi] }

private noncomputable def selectedColumns (A B : V →ₗ[ℝ] W) (r s : V) :
    (complementaryZeroIndices r s → ℝ) →ₗ[ℝ] W :=
  (A.comp (selectCoords {i | r i = 0}) + B.comp (selectCoords {i | r i ≠ 0})).comp
    (extendComplementaryCoords (complementaryZeroIndices r s))

/-- The complementary principal block from §11.7 of
[facchinei2003finite]. At a selected index, take the column whose
diagonal coefficient vanishes, and restrict to the selected rows. -/
noncomputable def complementaryPrincipal (A B : V →ₗ[ℝ] W) (r s : V) :
    (complementaryZeroIndices r s → ℝ) →ₗ[ℝ] (complementaryZeroIndices r s → ℝ) :=
  ((restrictCoords (complementaryZeroIndices r s)).comp (LinearMap.fst ℝ V Z)).comp
    (selectedColumns A B r s)

private def retainedRows (r s : V) :
    W →ₗ[ℝ] ((complementaryRetainedIndices r s → ℝ) × Z) :=
  ((restrictCoords (complementaryRetainedIndices r s)).comp (LinearMap.fst ℝ V Z)).prod
    (LinearMap.snd ℝ V Z)

/-- The reduced Schur correction maps the remaining rows of any
retained column after eliminating the selected complementary columns. -/
noncomputable def reducedComplementarySchur (A B : V →ₗ[ℝ] W) (r s : V)
    (T : (complementaryZeroIndices r s → ℝ) ≃ₗ[ℝ] (complementaryZeroIndices r s → ℝ)) :
    W →ₗ[ℝ] ((complementaryRetainedIndices r s → ℝ) × Z) :=
  retainedRows r s -
    (retainedRows r s).comp ((selectedColumns A B r s).comp (T.symm.toLinearMap.comp
      ((restrictCoords (complementaryZeroIndices r s)).comp (LinearMap.fst ℝ V Z))))

/-- Lemma 11.7.4 of [facchinei2003finite]. For nonnegative diagonal
weights that never vanish simultaneously, the complementary principal
inverse and the mixed P₀ property of the reduced Schur blocks imply
injectivity of the limiting augmentation. -/
theorem lemma_11_7_4 (A B : V →ₗ[ℝ] W) (C : Z →ₗ[ℝ] W) (r s : V)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i) (hrs : ∀ i, 0 < r i + s i)
    (T : (complementaryZeroIndices r s → ℝ) ≃ₗ[ℝ] (complementaryZeroIndices r s → ℝ))
    (hT : T.toLinearMap = complementaryPrincipal A B r s)
    (hP : IsMixedPZero
      ((reducedComplementarySchur A B r s T).comp
        (A.comp (extendComplementaryCoords (complementaryRetainedIndices r s))))
      ((reducedComplementarySchur A B r s T).comp
        (B.comp (extendComplementaryCoords (complementaryRetainedIndices r s))))
      ((reducedComplementarySchur A B r s T).comp C)) :
    Function.Injective (mixedAugmentation A B C r s) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨u, v, w⟩ hv
  let J := complementaryZeroIndices r s
  let K := complementaryRetainedIndices r s
  let ju (i : J) := if r i = 0 then u i else v i
  let ku (i : K) := u i
  let kv (i : K) := v i
  have hcomp (i : ι) : r i * u i + s i * v i = 0 :=
    congrArg (fun x : V × W => x.1 i) hv
  have hbottom : A u + B v + C w = 0 := congrArg Prod.snd hv
  have hu : u = selectCoords {i | r i = 0} (extendComplementaryCoords J ju) +
      extendComplementaryCoords K ku := by
    funext i
    change u i = (if r i = 0 then (if hi : i ∈ J then ju ⟨i, hi⟩ else 0) else 0) +
      (if hi : i ∈ K then ku ⟨i, hi⟩ else 0)
    by_cases hi : r i = 0
    · have hj : i ∈ J := Or.inl hi
      have hk : i ∉ K := Set.notMem_compl_iff.mpr hj
      simp [hi, hj, hk, ju]
    · by_cases hsi : s i = 0
      · have hj : i ∈ J := Or.inr hsi
        have hk : i ∉ K := Set.notMem_compl_iff.mpr hj
        have hzero : u i = 0 := by
          simpa [hsi, mul_eq_zero, hi] using hcomp i
        simp [hi, hk, hzero]
      · have hk : i ∈ K := fun hj : r i = 0 ∨ s i = 0 => hj.elim hi hsi
        simp [hi, hk, ku]
  have hvv : v = selectCoords {i | r i ≠ 0} (extendComplementaryCoords J ju) +
      extendComplementaryCoords K kv := by
    funext i
    simp only [Pi.add_apply, selectCoords, extendComplementaryCoords, LinearMap.coe_mk,
      AddHom.coe_mk, mem_ofPred_eq]
    by_cases hi : r i = 0
    · have hj : i ∈ J := Or.inl hi
      have hk : i ∉ K := Set.notMem_compl_iff.mpr hj
      have hsi : s i ≠ 0 := by simpa [hi] using (hrs i).ne'
      have hzero : v i = 0 := by simpa [hi, mul_eq_zero, hsi] using hcomp i
      simp [hi, hk, hzero]
    · by_cases hsi : s i = 0
      · have hj : i ∈ J := Or.inr hsi
        have hk : i ∉ K := Set.notMem_compl_iff.mpr hj
        simp [hi, hj, hk, ju]
      · have hk : i ∈ K := fun hj : r i = 0 ∨ s i = 0 => hj.elim hi hsi
        have hj : i ∉ J := hk
        simp [hi, hj, hk, kv]
  let z : W := A (extendComplementaryCoords K ku) + B (extendComplementaryCoords K kv) + C w
  have heq : selectedColumns A B r s ju + z = 0 := by
    rw [hu, hvv, map_add, map_add] at hbottom
    change A (selectCoords {i | r i = 0} (extendComplementaryCoords J ju)) +
      B (selectCoords {i | r i ≠ 0} (extendComplementaryCoords J ju)) + z = 0
    unfold z
    convert hbottom using 1
    abel
  have hju₀ : T ju + restrictCoords J z.1 = 0 := by
    apply_fun (fun a : W => restrictCoords J a.1) at heq
    change complementaryPrincipal A B r s ju + restrictCoords J z.1 = 0 at heq
    rw [← hT] at heq
    exact heq
  have hju : ju = -T.symm (restrictCoords J z.1) := by
    apply T.injective
    rw [map_neg, T.apply_symm_apply]
    exact eq_neg_of_add_eq_zero_left hju₀
  have hred : reducedComplementarySchur A B r s T z = 0 := by
    have he := congrArg (retainedRows r s) heq
    change retainedRows r s (selectedColumns A B r s ju + z) = _ at he
    rw [hju, map_add, map_neg, map_neg, map_zero] at he
    change retainedRows r s z -
      retainedRows r s (selectedColumns A B r s (T.symm (restrictCoords J z.1))) = 0
    convert he using 1
    abel
  have hpos (i : K) : 0 < r i ∧ 0 < s i :=
    ⟨(hr i).lt_of_ne (Ne.symm (fun hi => i.2 (Or.inl hi))),
      (hs i).lt_of_ne (Ne.symm (fun hi => i.2 (Or.inr hi)))⟩
  obtain ⟨hu₀, hv₀, hw₀⟩ := isMixedPZero_iff_positive_augmentation.mp hP
    (fun i => r i) (fun i => s i) (fun i => (hpos i).1) (fun i => (hpos i).2) ku kv w
    (fun i => hcomp i) (by simpa only [LinearMap.comp_apply, ← map_add, ← map_add] using hred)
  have hz : z = 0 := by simp [z, hu₀, hv₀, hw₀]
  simp only [hz, Prod.fst_zero, map_zero, neg_zero] at hju
  rw [hu, hvv, hju, hu₀, hv₀, hw₀]
  simp

/-- Any coordinatewise limit of smoothed diagonal derivative pairs is
nonpositive, and the sum of their negatives is strictly positive. -/
theorem homotopy_diagonal_limit_sign {a b μ : ℕ → ℝ} (hμ : ∀ k, 0 < μ k)
    {r s : ℝ}
    (hr : Tendsto (fun k => a k / Real.sqrt (a k ^ 2 + b k ^ 2 + 2 * μ k) - 1) atTop (𝓝 r))
    (hs : Tendsto (fun k => b k / Real.sqrt (a k ^ 2 + b k ^ 2 + 2 * μ k) - 1) atTop (𝓝 s)) :
    0 ≤ -r ∧ 0 ≤ -s ∧ 0 < -r + -s := by
  let x (k : ℕ) := a k / Real.sqrt (a k ^ 2 + b k ^ 2 + 2 * μ k) - 1
  let y (k : ℕ) := b k / Real.sqrt (a k ^ 2 + b k ^ 2 + 2 * μ k) - 1
  have hxy (k : ℕ) : x k < 0 ∧ y k < 0 ∧ 3 - 2 * Real.sqrt 2 ≤ x k ^ 2 + y k ^ 2 := by
    have he := lemma_11_7_1_e (hμ k) (a k) (b k)
    dsimp only at he
    rw [smoothedFischerBurmeister_deriv_first (hμ k)] at he
    have hsym : (fun t => smoothedFischerBurmeister (μ k) (a k) t) =
        (fun t => smoothedFischerBurmeister (μ k) t (a k)) := by
      funext t
      unfold smoothedFischerBurmeister
      rw [add_comm (a k ^ 2) (t ^ 2)]
      ring
    rw [hsym, smoothedFischerBurmeister_deriv_first (hμ k), add_comm (b k ^ 2) (a k ^ 2)] at he
    exact ⟨he.1.2, he.2.1.2, he.2.2⟩
  have hn₁ := le_of_tendsto' hr fun k => (hxy k).1.le
  have hn₂ := le_of_tendsto' hs fun k => (hxy k).2.1.le
  have hn₃ := ge_of_tendsto' ((hr.pow 2).add (hs.pow 2)) fun k => (hxy k).2.2
  refine ⟨neg_nonneg.mpr hn₁, neg_nonneg.mpr hn₂, ?_⟩
  have hb : 0 < 3 - 2 * Real.sqrt 2 := by
    have hs₂ : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := by norm_num
    nlinarith only [hs₂, Real.sqrt_nonneg 2]
  by_contra! h
  have hr₀ : r = 0 := by linarith only [hn₁, hn₂, h]
  have hs₀ : s = 0 := by linarith only [hn₁, hn₂, h]
  rw [hr₀, hs₀] at hn₃
  norm_num at hn₃
  linarith only [hb, hn₃]

end FacchineiPang.Chapter11
