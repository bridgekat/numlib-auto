/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Set.Caratheodory
import Numlib.Optimization.Constrained.DirectionalKKT
import Numlib.Optimization.Constrained.ExtremeMultiplierSupport
import Numlib.Optimization.Constrained.ParametricAVI

/-!
# Directional equality sets and their bordered systems
-/

open InnerProductSpace Matrix Set
open scoped RealInnerProductSpace

namespace Constrained

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "E" => EuclideanSpace ℝ κ
local notation "M" => EuclideanSpace ℝ ι

/-- The directions satisfying equality in every active linearized inequality. -/
def directionalActiveEqualities (I : Set ι) (a : ι → E) (b : ι → ℝ) : Set E :=
  {z | ∀ i ∈ I, ⟪a i, z⟫ + b i = 0}

/-- A maximal independent block of active gradients can be specified by its spanning property. -/
def IsActiveGradientBasis (I : Set ι) (a : ι → E) (J : Finset ι) : Prop :=
  (J : Set ι) ⊆ I ∧ LinearIndependent ℝ (fun i : J => a i) ∧
    a '' I ⊆ Submodule.span ℝ (a '' (J : Set ι))

omit [Fintype ι] [Fintype κ] in
/-- An active gradient basis is precisely an inclusion-maximal independent active block. -/
theorem isActiveGradientBasis_iff_maximal
    {I : Set ι} {a : ι → E} {J : Finset ι} :
    IsActiveGradientBasis I a J ↔
      (J : Set ι) ⊆ I ∧ LinearIndepOn ℝ a (J : Set ι) ∧
        ∀ T : Set ι, T ⊆ I → (J : Set ι) ⊆ T → LinearIndepOn ℝ a T → T ⊆ J := by
  constructor
  · rintro ⟨hJI, hind, hspan⟩
    refine ⟨hJI, hind, fun T hTI hJT hT j hj => ?_⟩
    have hmem := hspan ⟨j, hTI hj, rfl⟩
    exact (LinearIndepOn.mem_span_iff hind).mp hmem (hT.mono (insert_subset hj hJT))
  · rintro ⟨hJI, hind, hmax⟩
    refine ⟨hJI, hind, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    apply (LinearIndepOn.mem_span_iff hind).mpr
    intro hind'
    exact hmax _ (insert_subset hi hJI) (subset_insert _ _) hind' (mem_insert _ _)

omit [Fintype κ] in
/-- A nonempty inequality multiplier set has an extreme point. -/
theorem exists_extreme_inequalityMultiplier (I : Set (ι)) (a : ι → E) (f : E)
    (hne : (inequalityMultiplierSet I a f).Nonempty) :
    ((inequalityMultiplierSet I a f).extremePoints ℝ).Nonempty := by
  classical
  obtain ⟨l, hl⟩ := hne
  let S := Finset.univ.filter (fun i => 0 < l i)
  have hS (i : ι) (hi : i ∈ S) : 0 < l i := (Finset.mem_filter.mp hi).2
  obtain ⟨J, w, hJ, hw, hind, he⟩ :=
    ConvexAnalysis.exists_subset_linearIndepOn_of_sum a S (fun i => l i) hS
  let ell : M := WithLp.toLp 2 (fun i => if i ∈ J then w i else 0)
  have heq (i : ι) : ell i = if i ∈ J then w i else 0 := rfl
  have hpos (i : ι) : 0 ≤ ell i := by
    rw [heq]
    split_ifs with hi
    · exact (hw i hi).le
    · exact le_rfl
  have hz (i : ι) (hi : i ∉ I) : ell i = 0 := by
    rw [heq, ite_eq_right]
    exact fun hj => (hS i (hJ hj)).ne' (hl.2.1 i hi)
  have hsum₁ : ∑ i ∈ J, w i • a i = ∑ i, ell i • a i := by
    calc
      _ = ∑ i ∈ J, ell i • a i := Finset.sum_congr rfl fun i hi => by rw [heq, ite_eq_left hi]
      _ = _ := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        rw [heq, ite_eq_right hi, zero_smul]
  have hsum₂ : ∑ i ∈ S, l i • a i = ∑ i, l i • a i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      have hn : ¬ 0 < l i := fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      rw [le_antisymm (le_of_not_gt hn) (hl.1 i), zero_smul]
  have hstation : f + ∑ i, ell i • a i = 0 := by
    rw [← hsum₁, he, hsum₂]
    exact hl.2.2
  have hsupp : multiplierSupport ell = J := by
    ext i
    rw [mem_multiplierSupport, heq]
    constructor
    · exact fun hn => by
        by_contra hi
        exact hn (ite_eq_right hi)
    · intro hi
      exact (ite_eq_left hi).trans_ne (hw i hi).ne'
  refine ⟨ell, (mem_extremePoints_inequalityMultiplierSet_iff I a f ell).mpr
    ⟨⟨hpos, hz, hstation⟩, ?_⟩⟩
  rwa [hsupp]

omit [Fintype κ] in
/-- An extreme multiplier's support extends to a maximal independent block. -/
theorem exists_activeGradientBasis_superset_support {I : Set ι} {a : ι → E} {f : E} {ell : M}
    (h : ell ∈ (inequalityMultiplierSet I a f).extremePoints ℝ) :
    ∃ J : Finset ι, IsActiveGradientBasis I a J ∧ multiplierSupport ell ⊆ J := by
  classical
  obtain ⟨hell, hind⟩ := (mem_extremePoints_inequalityMultiplierSet_iff I a f ell).mp h
  have hs : (multiplierSupport ell : Set ι) ⊆ I := by
    intro i hi
    by_contra hn
    exact (mem_multiplierSupport.mp hi) (hell.2.1 i hn)
  have hi : LinearIndepOn ℝ a (multiplierSupport ell : Set ι) := hind
  obtain ⟨J, hJI, hSJ, hspan, hJ⟩ := exists_linearIndepOn_extension hi hs
  refine ⟨J.toFinset, ?_, ?_⟩
  · have he : (J.toFinset : Set ι) = J := Set.coe_toFinset J
    change (J.toFinset : Set ι) ⊆ I ∧ LinearIndepOn ℝ a (J.toFinset : Set ι) ∧
      a '' I ⊆ Submodule.span ℝ (a '' (J.toFinset : Set ι))
    rw [he]
    exact ⟨hJI, hJ, hspan⟩
  · intro i hi'
    exact Set.mem_toFinset.mpr (hSJ hi')

omit [Fintype ι] in
/-- A consistent active equality system can be reduced to a gradient basis. -/
theorem directionalActiveEqualities_eq_of_basis
    {I : Set ι} {a : ι → E} {J : Finset ι} (hJ : IsActiveGradientBasis I a J)
    {b : ι → ℝ} {w : E} (hw : w ∈ directionalActiveEqualities I a b) :
    directionalActiveEqualities I a b = {z | ∀ i : J, ⟪z, a i⟫ + b i = 0} := by
  ext z
  constructor
  · intro hz i
    rw [real_inner_comm]
    exact hz i (hJ.1 i.2)
  · intro hz i hi
    let L : E →L[ℝ] ℝ := innerSL ℝ (z - w)
    have hspan : Submodule.span ℝ (a '' (J : Set ι)) ≤ L.ker := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      change ⟪z - w, a j⟫ = 0
      rw [inner_sub_left, real_inner_comm (a j) w]
      have he := hz ⟨j, hj⟩
      have hwe := hw j (hJ.1 hj)
      linarith only [he, hwe]
    have hzero : ⟪z - w, a i⟫ = 0 := hspan (hJ.2.2 ⟨i, hi, rfl⟩)
    rw [inner_sub_left, real_inner_comm (a i) z, real_inner_comm (a i) w] at hzero
    have hwi := hw i hi
    linarith only [hzero, hwi]

/-- Any direction satisfying all active equalities is primal-optimal
when a stationary nonnegative multiplier exists. -/
theorem directionalActiveEqualities_subset_directionalCriticalPrimalSet
    {I : Set ι} {a : ι → E} {b : ι → ℝ} {f : E} {ell : M}
    (hell : ell ∈ inequalityMultiplierSet I a f) :
    directionalActiveEqualities I a b ⊆ directionalCriticalPrimalSet I a b f := by
  intro z hz
  refine ⟨fun i hi => (hz i hi).le, isMinOn_iff.mpr fun w hw => ?_⟩
  have hnon : ∑ i, ell i * ⟪a i, w - z⟫ ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : i ∈ I
    · apply mul_nonpos_of_nonneg_of_nonpos (hell.1 i)
      rw [inner_sub_right]
      linarith only [hw i hi, hz i hi]
    · rw [hell.2.1 i hi, zero_mul]
  have hstat := congrArg (fun v : E => ⟪v, w - z⟫) hell.2.2
  simp only [inner_add_left, sum_inner, real_inner_smul_left, inner_zero_left, inner_sub_right f]
    at hstat
  linarith only [hnon, hstat]

/-- The signed bordered map for stationarity and linearized equalities. -/
noncomputable def equalityBorderedMap (A : E →ₗ[ℝ] E) (a : ι → E) :
    E × (ι → ℝ) →ₗ[ℝ] E × (ι → ℝ) where
  toFun z := (A z.1 + ∑ i, z.2 i • a i, fun i => -⟪z.1, a i⟫)
  map_add' z w := by
    ext
    · simp [add_smul, Finset.sum_add_distrib, add_add_add_comm]
    · simp [inner_add_left, add_comm]
  map_smul' q z := by
    ext
    · simp [smul_add, Finset.smul_sum, smul_smul]
    · simp [real_inner_smul_left, smul_eq_mul, mul_neg]

omit [Fintype ι] in
/-- A nonsingular signed KKT matrix gives an injective bordered map. -/
theorem equalityBorderedMap_injective_of_det_ne_zero [DecidableEq κ] [DecidableEq ι]
    {B : Matrix κ κ ℝ} {a : ι → E} {J : Finset ι}
    (h : (signedKKTMatrix (J := J) B a).det ≠ 0) :
    Function.Injective (equalityBorderedMap B.toEuclideanLin (fun i : J => a i)) := by
  classical
  let pack (z : E × (J → ℝ)) : κ ⊕ J → ℝ := Sum.elim z.1.ofLp z.2
  have hpack : Function.Injective pack := by
    intro z w he
    exact Prod.ext (PiLp.ext fun i => congrFun he (Sum.inl i))
      (funext fun j => congrFun he (Sum.inr j))
  let A := equalityBorderedMap B.toEuclideanLin (fun i : J => a i)
  have happly (z : E × (J → ℝ)) : signedKKTMatrix B a *ᵥ pack z = pack (A z) := by
    funext k
    cases k with
    | inl i =>
      simp [pack, A, equalityBorderedMap, signedKKTMatrix, mulVec, dotProduct,
        Fintype.sum_sum_type, mul_comm, PiLp.add_apply, smul_eq_mul]
      rfl
    | inr j =>
      simp only [mulVec, dotProduct, signedKKTMatrix, Fintype.sum_sum_type, fromBlocks_apply₂₁,
        Sum.elim_inl, Finset.univ_eq_attach, fromBlocks_apply₂₂, Matrix.zero_apply, Sum.elim_inr,
        zero_mul, Finset.sum_const_zero, add_zero, equalityBorderedMap, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, ← Finset.sum_neg_distrib, LinearMap.coe_mk, AddHom.coe_mk,
        pack, A]
      apply Finset.sum_congr rfl
      intro i _
      exact neg_mul (a j i) (z.1 i)
  intro z w he
  apply hpack
  apply Matrix.mulVec_injective_of_det_ne_zero h
  rw [happly, happly]
  exact congrArg pack he

/-- An affine VI on an equality set is equivalent to its bordered equations. -/
theorem isVariationalInequalitySolution_iff_exists_equalityBorderedMap
    (A : E →ₗ[ℝ] E) (a : ι → E) (b : ι → ℝ) (c z : E) :
    IsVariationalInequalitySolution (fun w => c + A w) 0 0
        {w | ∀ i, ⟪w, a i⟫ + b i = 0} z ↔
      ∃ ell, equalityBorderedMap A a (z, ell) = (-c, b) := by
  have hs : {w : E | ∀ i, ⟪w, a i⟫ + b i = 0} =
      {w | (∀ i, ⟪w, a i⟫ + b i = 0) ∧
        ∀ j : Fin 0, ⟪w, (Fin.elim0 j : E)⟫ + (Fin.elim0 j : ℝ) ≤ 0} := by
    ext w
    exact ⟨fun hw => ⟨hw, fun j => j.elim0⟩, And.left⟩
  rw [hs, isVariationalInequalitySolution_iff_exists_directionalKKT]
  constructor
  · rintro ⟨ell, ν, he, _, hstat⟩
    refine ⟨ell, Prod.ext ?_ (funext fun i => ?_)⟩
    · change A z + ∑ i, ell i • a i = -c
      apply eq_neg_of_add_eq_zero_right
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, add_assoc] using hstat
    · change -⟪z, a i⟫ = b i
      linarith only [he i]
  · rintro ⟨ell, he⟩
    refine ⟨ell, Fin.elim0, fun i => ?_, fun j => j.elim0, ?_⟩
    · have hi := congrFun (congrArg Prod.snd he) i
      change -⟪z, a i⟫ = b i at hi
      linarith only [hi]
    · have hstat := congrArg Prod.fst he
      change A z + ∑ i, ell i • a i = -c at hstat
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, add_assoc, hstat,
        add_neg_cancel]

end Constrained
