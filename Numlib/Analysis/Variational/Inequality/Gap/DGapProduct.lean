/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.DGapStationarity
import Numlib.Analysis.Variational.Inequality.Product.Coercivity

/-!
# D-gap stationarity on Cartesian products
-/

open Set

namespace DGap

variable {ι : Type*} {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

local notation "V" => PiLp 2 E

/-- Apply an endomorphism separately in each block of a finite Hilbert product. -/
def blockDiagonal (A : ∀ i, E i →ₗ[ℝ] E i) : V →ₗ[ℝ] V where
  toFun x := WithLp.toLp 2 (fun i => A i (x i))
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply, map_add]
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, map_smul, RingHom.id_apply]

/-- The block-diagonal map acts separately on each block. -/
@[simp]
theorem blockDiagonal_apply (A : ∀ i, E i →ₗ[ℝ] E i) (x : V) (i : ι) :
    blockDiagonal A x i = A i (x i) := rfl

variable [Fintype ι] [∀ i, FiniteDimensional ℝ (E i)]

/-- Symmetry and coercivity of each block give symmetry and coercivity of the full weight. -/
theorem isSymmetricCoercive_blockDiagonal {A : ∀ i, E i →ₗ[ℝ] E i}
    (hA : ∀ i, (A i).IsSymmetricCoercive) : (blockDiagonal A).IsSymmetricCoercive := by
  refine ⟨fun x y => ?_, (LinearMap.isCoercive_iff_forall_pos _).mpr fun x hx => ?_⟩
  · simp only [PiLp.inner_apply, blockDiagonal_apply]
    exact Finset.sum_congr rfl (fun i _ => (hA i).isSymmetric _ _)
  · have hi : ∃ i, x i ≠ 0 := by
      by_contra! h
      apply hx
      ext i
      exact h i
    obtain ⟨i, hi⟩ := hi
    have hnonneg (j : ι) : 0 ≤ inner ℝ (A j (x j)) (x j) := by
      obtain ⟨c, hc, hh⟩ := (hA j).isCoercive
      exact (mul_nonneg hc.le (sq_nonneg _)).trans (hh _)
    have hpos : 0 < inner ℝ (A i (x i)) (x i) := (hA i).isCoercive.inner_self_pos hi
    change 0 < inner ℝ (blockDiagonal A x) x
    simp only [PiLp.inner_apply, blockDiagonal_apply]
    exact Finset.sum_pos' (fun j _ => hnonneg j) ⟨i, Finset.mem_univ _, hpos⟩

variable {K : ∀ i, Set (E i)} {A : ∀ i, E i →ₗ[ℝ] E i}
  {F : PiLp 2 E → PiLp 2 E} {x : PiLp 2 E} {a b : ℝ}
  (hne : (ProductVI.feasible K).Nonempty) (hcl : ∀ i, IsClosed (K i))
  (hcv : ∀ i, Convex ℝ (K i)) (hA : ∀ i, (A i).IsSymmetricCoercive)

local notation "P" => ProductVI.feasible K
local notation "B" => blockDiagonal A

/-- The D-gap stationarity criteria on a product can test only directions with
nonpositive field pairings separately in each block. -/
theorem block_stationarity_criteria (ha : 0 < a) (hab : a < b) {D : V →L[ℝ] V}
    (hF : HasFDerivAt F D x) (hx : gradient (value P B F a b) x = 0) :
    let hKcl := ProductVI.isClosed_feasible hcl
    let hKcv := ProductVI.convex_feasible hcv
    let hB := (isSymmetricCoercive_blockDiagonal hA).isCoercive
    let yₐ := point hne hKcl hKcv hB ha F x
    let yᵦ := point hne hKcl hKcv hB (ha.trans hab) F x
    let T : Set V := {d | d ∈ posTangentConeAt P yᵦ ∧ -d ∈ posTangentConeAt P yₐ ∧
      ∀ i, inner ℝ (F x i) (d i) ≤ 0}
    (IsVariationalInequalitySolution F 0 0 P x ↔ ∀ d ∈ T, inner ℝ (F x) d = 0) ∧
      ((∀ d ∈ T, inner ℝ (F x) d = 0) ↔
        ∀ d ∈ T, -D.adjoint d ∈ PointedCone.dual (innerₗ V) T → inner ℝ (F x) d = 0) := by
  have hb := ha.trans hab
  let hKcl := ProductVI.isClosed_feasible hcl
  let hKcv := ProductVI.convex_feasible hcv
  let hB := (isSymmetricCoercive_blockDiagonal hA)
  let yₐ := point hne hKcl hKcv hB.isCoercive ha F x
  let yᵦ := point hne hKcl hKcv hB.isCoercive hb F x
  let T : Set V := {d | d ∈ posTangentConeAt P yᵦ ∧ -d ∈ posTangentConeAt P yₐ ∧
    ∀ i, inner ℝ (F x i) (d i) ≤ 0}
  have hsub : T ⊆ RegularizedGap.pairCone P (F x) yᵦ yₐ := by
    intro d hd
    refine ⟨hd.1, hd.2.1, ?_⟩
    rw [PiLp.inner_apply]
    exact Finset.sum_nonpos fun i _ => hd.2.2 i
  have hmₐ := sub_point_mem_pairCone hne hKcl hKcv hB.isCoercive ha hab F x
  have hd : yₐ - yᵦ ∈ T := by
    refine ⟨hmₐ.1, hmₐ.2.1, fun i => ?_⟩
    have hvₐ : IsVariationalInequalitySolution (fun z => F x + a • B (z - x)) 0 0 P yₐ :=
      isVariationalInequalitySolution_zero_zero_iff.mpr
        (point_spec hne hKcl hKcv hB.isCoercive ha F x)
    have hvᵦ : IsVariationalInequalitySolution (fun z => F x + b • B (z - x)) 0 0 P yᵦ :=
      isVariationalInequalitySolution_zero_zero_iff.mpr
        (point_spec hne hKcl hKcv hB.isCoercive hb F x)
    have hyₐ := isVariationalInequalitySolution_zero_zero_pi_iff.mp hvₐ
    have hyᵦ := isVariationalInequalitySolution_zero_zero_pi_iff.mp hvᵦ
    have htₐ := (hyₐ i).2 (yᵦ i) (hyᵦ i).1
    have htᵦ := (hyᵦ i).2 (yₐ i) (hyₐ i).1
    have hu : inner ℝ (F x i + a • A i (yₐ i - x i)) (yₐ i - yᵦ i) ≤ 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, blockDiagonal_apply] at htₐ
      rwa [← neg_sub (yₐ i) (yᵦ i), inner_neg_right, neg_nonneg] at htₐ
    have hw : 0 ≤ inner ℝ (F x i + b • A i (yᵦ i - x i)) (yₐ i - yᵦ i) := by
      simpa only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, blockDiagonal_apply] using htᵦ
    have hpair := scaled_pairing_bound ha.le hb.le hu hw
    obtain ⟨r, hr, hco⟩ := (hA i).isCoercive
    have hq : 0 ≤ inner ℝ (A i (yₐ i - yᵦ i)) (yₐ i - yᵦ i) :=
      (mul_nonneg hr.le (sq_nonneg _)).trans (hco _)
    exact nonpos_of_mul_nonpos_right
      (le_trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha.le hb.le) hq)) hpair)
      (sub_pos.mpr hab)
  exact stationarity_criteria_on hne hKcl hKcv hB.isCoercive hB.isSymmetric ha hab hF hx hsub hd

end DGap
