/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section05.LPBarrier

/-!
# Ye, Section 2.5: The LP central path from dual lower-level analytic centers

Section 2.5.1 of [ye1997interior] associates a central point to the
analytic center of the dual level set in equation (2.13). The homogeneous
program appends one primal coordinate and one dual slack corresponding
to the objective lower bound.
-/

open Filter Matrix Set Topology
open scoped Matrix Topology

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Equation (2.13)** of [ye1997interior]. The dual lower level
consists of dual vectors with nonnegative slack and value at least $z$. -/
def lpDualLowerLevel (P : LinearProgram m n) (z : ℝ) : Set (m → ℝ) :=
  {y | 0 ≤ P.c - P.Aᵀ *ᵥ y ∧ z ≤ P.b ⬝ᵥ y}

omit [Fintype n] in
/-- A larger lower bound gives a smaller dual level set. -/
theorem antitone_lpDualLowerLevel (P : LinearProgram m n) :
    Antitone (lpDualLowerLevel P) :=
  fun _ _ h _ hy ↦ ⟨hy.1, h.trans hy.2⟩

/-- The dual lower level is bounded under strict primal and dual feasibility
and full row rank. -/
theorem lpDualLowerLevel_isBounded {P : LinearProgram m n} (z : ℝ)
    (hA : Function.Injective P.Aᵀ.mulVec) (hp : P.primalInterior.Nonempty)
    (hd : P.dualInterior.Nonempty) :
    Bornology.IsBounded (lpDualLowerLevel P z) := by
  obtain ⟨x₀, hx₀⟩ := hp
  obtain ⟨ys₀, hys₀⟩ := hd
  let f : (n → ℝ) × ((m → ℝ) × (n → ℝ)) → (m → ℝ) := fun p ↦ p.2.1
  have hf : LipschitzWith 1 f := by
    simpa only [f, Function.comp_def, mul_one] using
      (show LipschitzWith 1 (@Prod.fst (m → ℝ) (n → ℝ)) from LipschitzWith.prod_fst).comp
        (show LipschitzWith 1 (@Prod.snd (n → ℝ) ((m → ℝ) × (n → ℝ))) from
          LipschitzWith.prod_snd)
  refine (hf.isBounded_image
    (isBounded_lpGapSublevel hx₀ hys₀ hA (P.primalObjective x₀ - z))).subset ?_
  intro y hy
  let ys := (y, P.c - P.Aᵀ *ᵥ y)
  have hd' : ys ∈ P.dualFeasible :=
    P.mem_dualFeasible.mpr ⟨by
      change P.Aᵀ *ᵥ y + (P.c - P.Aᵀ *ᵥ y) = P.c
      rw [add_comm, sub_add_cancel], hy.1⟩
  refine ⟨(x₀, ys), ⟨hx₀.1, hd', ?_⟩, rfl⟩
  rw [← LinearProgram.dualityGap_eq_dotProduct hx₀.1 hd']
  exact sub_le_sub_left hy.2 _

/-- The strictly positive domain of the dual level set in equation (2.13). -/
def lpDualLowerLevelInterior (P : LinearProgram m n) (z : ℝ) :
    Set ((m → ℝ) × (n → ℝ)) :=
  {ys | ys ∈ P.dualInterior ∧ z < P.dualObjective ys}

/-- The log potential to maximize at the analytic center of the dual
level set. The objective lower bound contributes one logarithm. -/
noncomputable def lpDualLowerLevelLogPotential (P : LinearProgram m n) (z : ℝ)
    (ys : (m → ℝ) × (n → ℝ)) : ℝ :=
  Real.log (P.dualObjective ys - z) + dualAnalyticPotential ys.2

private def lpLowerLevelProgram (P : LinearProgram m n) (z : ℝ) :
    LinearProgram m (Option n) where
  A i j := j.elim (-P.b i) (P.A i)
  b := 0
  c j := j.elim (-z) P.c

private def lpLowerLevelDualPair (P : LinearProgram m n) (z : ℝ)
    (ys : (m → ℝ) × (n → ℝ)) : (m → ℝ) × (Option n → ℝ) :=
  (ys.1, fun j ↦ j.elim (P.dualObjective ys - z) ys.2)

omit [Fintype n] in
private theorem lpLowerLevelDualPair_mem {P : LinearProgram m n} {z : ℝ}
    {ys : (m → ℝ) × (n → ℝ)} (hy : ys ∈ lpDualLowerLevelInterior P z) :
    lpLowerLevelDualPair P z ys ∈ (lpLowerLevelProgram P z).dualInterior := by
  rw [LinearProgram.mem_dualInterior]
  refine ⟨funext fun j ↦ ?_, fun j ↦ ?_⟩
  · cases j with
    | none =>
      change (∑ i, (-P.b i) * ys.1 i) + (P.dualObjective ys - z) = -z
      simp only [neg_mul, Finset.sum_neg_distrib, LinearProgram.dualObjective, dotProduct]
      ring
    | some j =>
      exact congrFun (P.mem_dualInterior.mp hy.1).1 j
  · cases j with
    | none => exact sub_pos.mpr hy.2
    | some j => exact hy.1.2 j

omit [Fintype n] in
private theorem lpLowerLevelDualPair_extract {P : LinearProgram m n} {z : ℝ}
    {ys : (m → ℝ) × (Option n → ℝ)} (hy : ys ∈ (lpLowerLevelProgram P z).dualInterior) :
    let v : (m → ℝ) × (n → ℝ) := (ys.1, fun j ↦ ys.2 (some j))
    v ∈ lpDualLowerLevelInterior P z ∧ lpLowerLevelDualPair P z v = ys := by
  let v : (m → ℝ) × (n → ℝ) := (ys.1, fun j ↦ ys.2 (some j))
  have heq := ((lpLowerLevelProgram P z).mem_dualInterior.mp hy).1
  have h₀ : ys.2 none = P.dualObjective v - z := by
    have h := congrFun heq none
    change (∑ i, (-P.b i) * ys.1 i) + ys.2 none = -z at h
    simp only [neg_mul, Finset.sum_neg_distrib] at h
    change ys.2 none = (∑ i, P.b i * ys.1 i) - z
    linarith only [h]
  refine ⟨⟨P.mem_dualInterior.mpr ⟨funext fun j ↦ congrFun heq (some j),
    fun j ↦ hy.2 (some j)⟩, sub_pos.mp (h₀ ▸ hy.2 none)⟩, Prod.ext rfl ?_⟩
  funext j
  cases j with
  | none => exact h₀.symm
  | some j => rfl

omit [Fintype m] in
private theorem lpLowerLevelProgram_primalInterior {P : LinearProgram m n}
    (z : ℝ) {x : n → ℝ} (hx : x ∈ P.primalInterior) :
    (fun j : Option n ↦ j.elim 1 x) ∈ (lpLowerLevelProgram P z).primalInterior := by
  rw [LinearProgram.mem_primalInterior]
  refine ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩
  · change ∑ j : Option n, j.elim (-P.b i) (P.A i) * j.elim 1 x = 0
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, mul_one]
    change -P.b i + (P.A *ᵥ x) i = 0
    rw [show P.A *ᵥ x = P.b from hx.1.1, neg_add_cancel]
  · cases j with
    | none => exact zero_lt_one
    | some j => exact hx.2 j

private theorem lpLowerLevelBarrier_eq {P : LinearProgram m n} {z : ℝ}
    (ys : (m → ℝ) × (n → ℝ)) :
    lpDualBarrier (lpLowerLevelProgram P z) 1 (lpLowerLevelDualPair P z ys) =
      lpDualLowerLevelLogPotential P z ys := by
  simp only [lpDualBarrier, LinearProgram.dualObjective, lpLowerLevelProgram, zero_dotProduct,
    one_mul, zero_add, lpDualLowerLevelLogPotential, dualAnalyticPotential, lpLowerLevelDualPair,
    Fintype.sum_option, Option.elim_none, Option.elim_some]

/-- **Section 2.5.1** of [ye1997interior]. A dual lower level with a
strictly feasible point has an analytic center whenever the LP is
strictly feasible on the primal side. Normalizing the homogeneous
primal vector at the center gives an LP central triple at parameter
$b^T y-z$. -/
theorem lpDualLowerLevel_exists_analyticCenter {P : LinearProgram m n} {z : ℝ}
    (hp : P.primalInterior.Nonempty) (hd : (lpDualLowerLevelInterior P z).Nonempty) :
    ∃ (x' : n → ℝ) (x₀ : ℝ) (ys : (m → ℝ) × (n → ℝ)),
      0 < x₀ ∧ ys ∈ lpDualLowerLevelInterior P z ∧
      IsMaxOn (lpDualLowerLevelLogPotential P z) (lpDualLowerLevelInterior P z) ys ∧
      P.A *ᵥ x' = x₀ • P.b ∧ (∀ j, x' j * ys.2 j = 1) ∧
      x₀ * (P.dualObjective ys - z) = 1 ∧
      IsLPCentralPoint P (P.dualObjective ys - z) (fun j ↦ x' j / x₀) ys ∧
      (∀ ts ∈ lpDualLowerLevelInterior P z,
        IsMaxOn (lpDualLowerLevelLogPotential P z) (lpDualLowerLevelInterior P z) ts →
          ts.2 = ys.2) := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hd
  obtain ⟨x, s, hc⟩ := exists_isLPCentralPoint (P := lpLowerLevelProgram P z) zero_lt_one
    ⟨_, lpLowerLevelProgram_primalInterior z hu⟩ ⟨_, lpLowerLevelDualPair_mem hv⟩
  let ys : (m → ℝ) × (n → ℝ) := (s.1, fun j ↦ s.2 (some j))
  let x' : n → ℝ := fun j ↦ x (some j)
  let x₀ : ℝ := x none
  obtain ⟨hys, hs⟩ := lpLowerLevelDualPair_extract hc.2.1
  have hx₀ : 0 < x₀ := hc.1.2 none
  have hmax := (lpDualBarrier_isMaxOn_iff zero_lt_one ⟨x, hc.1⟩ hc.2.1).mpr ⟨x, hc⟩
  have hymax : IsMaxOn (lpDualLowerLevelLogPotential P z) (lpDualLowerLevelInterior P z) ys := by
    refine isMaxOn_iff.mpr fun t ht ↦ ?_
    have h := isMaxOn_iff.mp hmax (lpLowerLevelDualPair P z t) (lpLowerLevelDualPair_mem ht)
    rw [← hs, lpLowerLevelBarrier_eq, lpLowerLevelBarrier_eq] at h
    exact h
  have hA : P.A *ᵥ x' = x₀ • P.b := by
    funext i
    have he := congrFun hc.1.1.1 i
    change (∑ j : Option n, j.elim (-P.b i) (P.A i) * x j) = 0 at he
    rw [Fintype.sum_option] at he
    simp only [Option.elim_none, Option.elim_some, neg_mul] at he
    change -(P.b i * x₀) + (P.A *ᵥ x') i = 0 at he
    change (P.A *ᵥ x') i = x₀ * P.b i
    linarith only [he]
  have hprod (j : n) : x' j * ys.2 j = 1 := hc.2.2.2 (some j)
  have hprod₀ : x₀ * (P.dualObjective ys - z) = 1 := by
    have h := hc.2.2.2 none
    rw [← hs] at h
    exact h
  refine ⟨x', x₀, ys, hx₀, hys, hymax, hA, hprod, hprod₀,
    ⟨P.mem_primalInterior.mpr ⟨?_, fun j ↦ div_pos (hc.1.2 (some j)) hx₀⟩,
      hys.1, sub_pos.mpr hys.2, fun j ↦ ?_⟩, ?_⟩
  · funext i
    simp only [mulVec, dotProduct, ← mul_div_assoc, ← Finset.sum_div]
    change (P.A *ᵥ x') i / x₀ = P.b i
    rw [hA, Pi.smul_apply, smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hx₀.ne']
  · rw [div_mul_eq_mul_div, hprod]
    exact ((eq_div_iff hx₀.ne').mpr (by rwa [mul_comm])).symm
  · intro ts ht htmax
    by_contra hne
    have hne' : (lpLowerLevelDualPair P z ts).2 ≠ s.2 := fun he ↦
      hne (funext fun j ↦ congrFun he (some j))
    have hlt := hc.dual_barrier_lt (lpLowerLevelDualPair_mem ht) hne'
    rw [← hs, lpLowerLevelBarrier_eq, lpLowerLevelBarrier_eq] at hlt
    exact hlt.not_ge (isMaxOn_iff.mp htmax ys hys)

omit [Fintype n] in
/-- **Section 2.4.1** of [ye1997interior]. When the dual is strictly feasible,
every strict lower bound on a feasible dual value admits a strictly feasible
dual pair above the bound. -/
theorem lpDualLowerLevelInterior_nonempty {P : LinearProgram m n} {z : ℝ}
    (hd : P.dualInterior.Nonempty) (hz : ∃ ys ∈ P.dualFeasible, z < P.dualObjective ys) :
    (lpDualLowerLevelInterior P z).Nonempty := by
  obtain ⟨u, hu, hval⟩ := hz
  obtain ⟨v, hv⟩ := hd
  let y (t : ℝ) : (m → ℝ) × (n → ℝ) := (1 - t) • u + t • v
  have hy (t : ℝ) : P.dualObjective (y t) =
      (1 - t) * P.dualObjective u + t * P.dualObjective v := by
    simp [LinearProgram.dualObjective, y, dotProduct_add, dotProduct_smul]
  have hcont : Continuous (fun t : ℝ ↦ P.dualObjective (y t)) := by
    simp only [hy]
    fun_prop
  have hval₀ : z < P.dualObjective (y 0) := by simpa only [hy, sub_zero, one_mul, zero_mul,
    add_zero] using hval
  have hhigh : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), z < P.dualObjective (y t) :=
    nhdsWithin_le_nhds (hcont.continuousAt.eventually_mem (Ioi_mem_nhds hval₀))
  have ht₀ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have ht₁ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨t, ht, ht', htval⟩ := (ht₀.and (ht₁.and hhigh)).exists
  refine ⟨y t, P.mem_dualInterior.mpr ⟨?_, ?_⟩, htval⟩
  · change (P.Aᵀ *ᵥ ((1 - t) • u.1 + t • v.1)) + ((1 - t) • u.2 + t • v.2) = P.c
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, add_add_add_comm,
      ← smul_add, ← smul_add, hu.1, hv.1.1, ← add_smul, sub_add_cancel, one_smul]
  · intro j
    change 0 < (1 - t) * u.2 j + t * v.2 j
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht'.le) (hu.2 j))
      (mul_pos ht (hv.2 j))

/-- If the LP has full row rank, the dual lower-level analytic center is unique. -/
theorem lpDualLowerLevel_existsUnique_analyticCenter {P : LinearProgram m n} {z : ℝ}
    (hA : Function.Injective P.Aᵀ.mulVec) (hp : P.primalInterior.Nonempty)
    (hd : (lpDualLowerLevelInterior P z).Nonempty) :
    ∃! ys, ys ∈ lpDualLowerLevelInterior P z ∧
      IsMaxOn (lpDualLowerLevelLogPotential P z) (lpDualLowerLevelInterior P z) ys := by
  obtain ⟨_, _, ys, _, hy, hymax, _, _, _, _, hyuniq⟩ :=
    lpDualLowerLevel_exists_analyticCenter hp hd
  refine ⟨ys, ⟨hy, hymax⟩, fun ts ⟨ht, htmax⟩ ↦ ?_⟩
  have he := hyuniq ts ht htmax
  have hy' := (P.mem_dualInterior.mp hy.1).1
  have ht' := (P.mem_dualInterior.mp ht.1).1
  rw [he] at ht'
  exact Prod.ext (hA (add_right_cancel (ht'.trans hy'.symm))) he

end Ye
