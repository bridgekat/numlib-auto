/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section05

/-!
# Ye, Section 2.5: The optimal-face analytic centers at the end of the LP central path

Theorem 2.17(iii) of [ye1997interior] follows by passing the normalized
cross-complementarity equality to cluster points. The resulting
stationarity equations on the two positive supports determine the limits.
-/

open Matrix Set Filter Topology
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- On the primal optimal face, the analytic center maximizes the log
potential on the positive part of the specified primal support. -/
def IsPrimalOptimalFaceAnalyticCenter (P : LinearProgram m n) (B : Finset n)
    (x : n → ℝ) : Prop :=
  x ∈ P.primalOptimal ∧ (∀ j ∈ B, 0 < x j) ∧
    IsMaxOn (fun z ↦ ∑ j ∈ B, Real.log (z j))
      {z | z ∈ P.primalOptimal ∧ ∀ j ∈ B, 0 < z j} x

/-- On the dual optimal face, the analytic center maximizes the log
potential of the positive slack coordinates. -/
def IsDualOptimalFaceAnalyticCenter (P : LinearProgram m n) (Z : Finset n)
    (s : n → ℝ) : Prop :=
  s ∈ Prod.snd '' P.dualOptimal ∧ (∀ j ∈ Z, 0 < s j) ∧
    IsMaxOn (fun t ↦ ∑ j ∈ Z, Real.log (t j))
      {t | t ∈ Prod.snd '' P.dualOptimal ∧ ∀ j ∈ Z, 0 < t j} s

private theorem centralCrossSum_eq {P : LinearProgram m n} {μ : ℝ}
    {x z : n → ℝ} {ys zs : (m → ℝ) × (n → ℝ)} (h : IsLPCentralPoint P μ x ys)
    (hz : z ∈ P.primalFeasible) (ht : zs ∈ P.dualFeasible)
    (he : P.primalObjective z = P.dualObjective zs) :
    z ⬝ᵥ ys.2 + x ⬝ᵥ zs.2 = Fintype.card n * μ := by
  rw [← LinearProgram.dualityGap_eq_dotProduct hz h.dualFeasible,
    ← LinearProgram.dualityGap_eq_dotProduct h.primalFeasible ht, ← h.dotProduct_eq,
    ← LinearProgram.dualityGap_eq_dotProduct h.primalFeasible h.dualFeasible,
    LinearProgram.dualityGap, LinearProgram.dualityGap, LinearProgram.dualityGap, he]
  ring

private theorem lpCentral_cross_ratios {P : LinearProgram m n} {μ : ℝ}
    {x z : n → ℝ} {ys zs : (m → ℝ) × (n → ℝ)} (h : IsLPCentralPoint P μ x ys)
    (hz : z ∈ P.primalFeasible) (ht : zs ∈ P.dualFeasible)
    (he : P.primalObjective z = P.dualObjective zs) {B Z : Finset n}
    (hzB : ∀ i ∉ B, z i = 0) (htZ : ∀ i ∉ Z, zs.2 i = 0) :
    (∑ i ∈ B, z i / x i) + ∑ i ∈ Z, zs.2 i / ys.2 i = Fintype.card n := by
  have hc := h.2.2.2
  have hx (i : n) : 0 < x i := h.1.2 i
  have hs (i : n) : 0 < ys.2 i := h.2.1.2 i
  have h₁ (i : n) : μ * (z i / x i) = z i * ys.2 i := by
    rw [← hc i]
    field_simp [(hx i).ne']
  have h₂ (i : n) : μ * (zs.2 i / ys.2 i) = x i * zs.2 i := by
    rw [← hc i]
    field_simp [(hs i).ne']
  have hxsum : (∑ i ∈ B, z i * ys.2 i) = z ⬝ᵥ ys.2 := by
    apply Finset.sum_subset (Finset.subset_univ B)
    intro i _ hi
    rw [hzB i hi, zero_mul]
  have hssum : (∑ i ∈ Z, x i * zs.2 i) = x ⬝ᵥ zs.2 := by
    apply Finset.sum_subset (Finset.subset_univ Z)
    intro i _ hi
    rw [htZ i hi, mul_zero]
  apply mul_left_cancel₀ h.2.2.1.ne'
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl (fun i _ ↦ h₁ i),
    Finset.sum_congr rfl (fun i _ ↦ h₂ i), hxsum, hssum,
    centralCrossSum_eq h hz ht he, mul_comm]

private theorem lpCentral_dominates_optimal {P : LinearProgram m n} {μ : ℝ}
    {x z : n → ℝ} {ys zs : (m → ℝ) × (n → ℝ)} (h : IsLPCentralPoint P μ x ys)
    (hz : z ∈ P.primalFeasible) (ht : zs ∈ P.dualFeasible)
    (he : P.primalObjective z = P.dualObjective zs) (i : n) :
    z i ≤ Fintype.card n * x i ∧ zs.2 i ≤ Fintype.card n * ys.2 i := by
  have hg := centralCrossSum_eq h hz ht he
  have hn₁ (j : n) : 0 ≤ z j * ys.2 j := mul_nonneg (hz.2 j) (h.2.1.2 j).le
  have hn₂ (j : n) : 0 ≤ x j * zs.2 j := mul_nonneg (h.1.2 j).le (ht.2 j)
  have h₁ : z i * ys.2 i ≤ Fintype.card n * μ :=
    (Finset.single_le_sum (fun j _ ↦ hn₁ j) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hn₂ j)).trans_eq hg)
  have h₂ : x i * zs.2 i ≤ Fintype.card n * μ :=
    (Finset.single_le_sum (fun j _ ↦ hn₂ j) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ hn₁ j)).trans_eq hg)
  rw [← h.2.2.2 i, ← mul_assoc] at h₁
  rw [← h.2.2.2 i, mul_left_comm] at h₂
  exact ⟨le_of_mul_le_mul_right h₁ (h.2.1.2 i), le_of_mul_le_mul_left h₂ (h.1.2 i)⟩

omit [Fintype m] [Fintype n] in
private theorem log_sum_max_of_ratio_sum {I : Finset n} {x z : n → ℝ}
    (hx : ∀ i ∈ I, 0 < x i) (hz : ∀ i ∈ I, 0 < z i)
    (h : ∑ i ∈ I, z i / x i = (I.card : ℝ)) :
    (∑ i ∈ I, Real.log (z i)) ≤ (∑ i ∈ I, Real.log (x i)) ∧
      (((∑ i ∈ I, Real.log (x i)) ≤ ∑ i ∈ I, Real.log (z i)) →
        ∀ i ∈ I, z i = x i) := by
  have hterm (i : n) (hi : i ∈ I) :
      Real.log (z i) - Real.log (x i) ≤ z i / x i - 1 := by
    rw [← Real.log_div (hz i hi).ne' (hx i hi).ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hz i hi) (hx i hi))
  have hsum : (∑ i ∈ I, (z i / x i - 1)) = 0 := by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, nsmul_eq_mul, mul_one, sub_self]
  constructor
  · have ht := Finset.sum_le_sum hterm
    rwa [Finset.sum_sub_distrib, hsum, sub_nonpos] at ht
  · intro hle i hi
    by_contra hne
    have hstrict : Real.log (z i) - Real.log (x i) < z i / x i - 1 := by
      rw [← Real.log_div (hz i hi).ne' (hx i hi).ne']
      exact Real.log_lt_sub_one_of_pos (div_pos (hz i hi) (hx i hi)) fun he ↦
        hne ((div_eq_one_iff_eq (hx i hi).ne').mp he)
    have ht := Finset.sum_lt_sum hterm ⟨i, hi, hstrict⟩
    rw [Finset.sum_sub_distrib, hsum, sub_neg] at ht
    exact ht.not_ge hle

private theorem primal_dual_optimal_of_dotProduct_eq_zero {P : LinearProgram m n}
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (hx : x ∈ P.primalFeasible)
    (hy : ys ∈ P.dualFeasible) (hgap : x ⬝ᵥ ys.2 = 0) :
    x ∈ P.primalOptimal ∧ ys ∈ P.dualOptimal := by
  have heq : P.primalObjective x = P.dualObjective ys := sub_eq_zero.mp
    ((LinearProgram.dualityGap_eq_dotProduct hx hy).trans hgap)
  exact ⟨(P.strong_duality_theorem_1_12 x).mpr ⟨hx, ys, hy, heq⟩,
    ⟨hy, isMaxOn_iff.mpr fun z hz ↦ heq ▸ LinearProgram.weak_duality_theorem_1_11 hx hz⟩⟩

private theorem objective_eq_of_optimal {P : LinearProgram m n}
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (hx : x ∈ P.primalOptimal)
    (hy : ys ∈ P.dualOptimal) : P.primalObjective x = P.dualObjective ys := by
  obtain ⟨_, zs, hz, hval⟩ := (P.strong_duality_theorem_1_12 x).mp hx
  exact (hval.le.trans (isMaxOn_iff.mp hy.2 zs hz)).antisymm
    (LinearProgram.weak_duality_theorem_1_11 hx.1 hy.1)

omit [Fintype n] in
private theorem sum_div_self_of_pos {I : Finset n} {x : n → ℝ}
    (hx : ∀ i ∈ I, 0 < x i) : (∑ i ∈ I, x i / x i) = (I.card : ℝ) := by
  rw [Finset.sum_congr rfl (fun i hi ↦ div_self (hx i hi).ne'), Finset.sum_const,
    nsmul_eq_mul, mul_one]

private theorem primalOptimal_eq_zero_off_support {P : LinearProgram m n}
    {xr z : n → ℝ} {ysr : (m → ℝ) × (n → ℝ)} (hr : P.strictlyComplementary xr ysr)
    {B : Finset n} (hB : ∀ i, i ∈ B ↔ 0 < xr i) (hz : z ∈ P.primalOptimal)
    {i : n} (hi : i ∉ B) : z i = 0 := by
  rw [P.primalOptimal_eq_face_of_strictlyComplementary hr] at hz
  have hxr : xr i = 0 := le_antisymm (le_of_not_gt ((hB i).not.mp hi)) (hr.1.2 i)
  exact hz.2 i (by simpa only [Set.mem_ofPred_eq, hxr, zero_add] using hr.2.2.2 i)

private theorem dualOptimal_eq_zero_off_support {P : LinearProgram m n}
    {xr : n → ℝ} {ysr zs : (m → ℝ) × (n → ℝ)} (hr : P.strictlyComplementary xr ysr)
    {Z : Finset n} (hZ : ∀ i, i ∈ Z ↔ 0 < ysr.2 i) (hz : zs ∈ P.dualOptimal)
    {i : n} (hi : i ∉ Z) : zs.2 i = 0 := by
  rw [P.dualOptimal_eq_face_of_strictlyComplementary hr] at hz
  have hsr : ysr.2 i = 0 := le_antisymm (le_of_not_gt ((hZ i).not.mp hi)) (hr.2.1.2 i)
  exact hz.2 i (by simpa only [Set.mem_ofPred_eq, hsr, add_zero] using hr.2.2.2 i)

private theorem lpCentral_cluster_ratios {P : LinearProgram m n}
    {p : ℝ → (n → ℝ) × (n → ℝ)} {y : ℝ → m → ℝ}
    (hp : ∀ μ > 0, IsLPCentralPoint P μ (p μ).1 (y μ, (p μ).2))
    {xr : n → ℝ} {ysr : (m → ℝ) × (n → ℝ)} (hr : P.strictlyComplementary xr ysr)
    {B Z : Finset n} (hB : ∀ i, i ∈ B ↔ 0 < xr i) (hZ : ∀ i, i ∈ Z ↔ 0 < ysr.2 i)
    (hcard : (B.card : ℝ) + Z.card = Fintype.card n)
    {a : (n → ℝ) × (n → ℝ)} (ha : MapClusterPt a (𝓝[>] (0 : ℝ)) p) :
    a.1 ∈ P.primalOptimal ∧ (∃ u : m → ℝ, (u, a.2) ∈ P.dualOptimal) ∧
      (∀ i ∈ B, 0 < a.1 i) ∧ (∀ i ∈ Z, 0 < a.2 i) ∧
      (∀ z ∈ P.primalOptimal, (∑ i ∈ B, z i / a.1 i) = (B.card : ℝ)) ∧
      (∀ zs ∈ P.dualOptimal, (∑ i ∈ Z, zs.2 i / a.2 i) = (Z.card : ℝ)) := by
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp ha
  have hcent : ∀ᶠ μ in (U : Filter ℝ), IsLPCentralPoint P μ (p μ).1 (y μ, (p μ).2) :=
    hU ((show ∀ᶠ μ : ℝ in 𝓝[>] (0 : ℝ), 0 < μ from self_mem_nhdsWithin).mono
      fun μ hμ ↦ hp μ hμ)
  have hμlim : Tendsto id (U : Filter ℝ) (𝓝 (0 : ℝ)) :=
    (tendsto_id.mono_left hU).mono_right nhdsWithin_le_nhds
  have hlimx : Tendsto (fun μ ↦ (p μ).1) (U : Filter ℝ) (𝓝 a.1) :=
    continuousAt_fst.tendsto.comp hlim
  have hlims : Tendsto (fun μ ↦ (p μ).2) (U : Filter ℝ) (𝓝 a.2) :=
    continuousAt_snd.tendsto.comp hlim
  have hxc (i : n) : Tendsto (fun μ ↦ (p μ).1 i) (U : Filter ℝ) (𝓝 (a.1 i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hlimx
  have hsc (i : n) : Tendsto (fun μ ↦ (p μ).2 i) (U : Filter ℝ) (𝓝 (a.2 i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hlims
  have hax : a.1 ∈ P.primalFeasible :=
    (primalFeasible_isClosed P).mem_of_tendsto hlimx (hcent.mono fun _ h ↦ h.primalFeasible)
  have hrange : P.c - a.2 ∈ LinearMap.range P.Aᵀ.mulVecLin := by
    apply (LinearMap.range P.Aᵀ.mulVecLin).isClosed_of_finiteDimensional.mem_of_tendsto
      (tendsto_const_nhds.sub hlims)
    filter_upwards [hcent] with μ h
    exact ⟨y μ, eq_sub_of_add_eq h.dualFeasible.1⟩
  obtain ⟨u, hu⟩ := hrange
  have hau : (u, a.2) ∈ P.dualFeasible := ⟨
    sub_add_cancel P.c a.2 ▸ congrArg (fun r : n → ℝ ↦ r + a.2) hu,
    fun i ↦ ge_of_tendsto (hsc i) (hcent.mono fun _ h ↦ (h.2.1.2 i).le)⟩
  have hd : Continuous (fun q : (n → ℝ) × (n → ℝ) ↦ q.1 ⬝ᵥ q.2) := by
    unfold dotProduct
    fun_prop
  have hgap : a.1 ⬝ᵥ a.2 = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq (hd.continuousAt.tendsto.comp hlim)
      (by simpa only [mul_zero] using hμlim.const_mul (Fintype.card n : ℝ))
    exact hcent.mono fun _ h ↦ h.dotProduct_eq
  obtain ⟨haxopt, hauopt⟩ := primal_dual_optimal_of_dotProduct_eq_zero hax hau hgap
  have hrobj := (LinearProgram.objective_eq_iff_complementary hr.1 hr.2.1).mpr hr.2.2.1
  have hapB (i : n) (hi : i ∈ B) : 0 < a.1 i := by
    have hb := ge_of_tendsto ((hxc i).const_mul (Fintype.card n : ℝ))
      (hcent.mono fun _ h ↦ (lpCentral_dominates_optimal h hr.1 hr.2.1 hrobj i).1)
    exact pos_of_mul_pos_right (((hB i).mp hi).trans_le hb) (Nat.cast_nonneg _)
  have hapZ (i : n) (hi : i ∈ Z) : 0 < a.2 i := by
    have hb := ge_of_tendsto ((hsc i).const_mul (Fintype.card n : ℝ))
      (hcent.mono fun _ h ↦ (lpCentral_dominates_optimal h hr.1 hr.2.1 hrobj i).2)
    exact pos_of_mul_pos_right (((hZ i).mp hi).trans_le hb) (Nat.cast_nonneg _)
  have hsum (z : n → ℝ) (hz : z ∈ P.primalOptimal) (zs : (m → ℝ) × (n → ℝ))
      (hs : zs ∈ P.dualOptimal) :
      (∑ i ∈ B, z i / a.1 i) + ∑ i ∈ Z, zs.2 i / a.2 i = (Fintype.card n : ℝ) := by
    have hxsum := tendsto_finsetSum B fun i hi ↦
      (tendsto_const_nhds (x := z i)).div (hxc i) (hapB i hi).ne'
    have hssum := tendsto_finsetSum Z fun i hi ↦
      (tendsto_const_nhds (x := zs.2 i)).div (hsc i) (hapZ i hi).ne'
    exact tendsto_nhds_unique_of_eventuallyEq (hxsum.add hssum) tendsto_const_nhds
      (hcent.mono fun _ h ↦ lpCentral_cross_ratios h hz.1 hs.1 (objective_eq_of_optimal hz hs)
        (fun _ ↦ primalOptimal_eq_zero_off_support hr hB hz)
        (fun _ ↦ dualOptimal_eq_zero_off_support hr hZ hs))
  refine ⟨haxopt, ⟨u, hauopt⟩, hapB, hapZ, fun z hz ↦ ?_, fun zs hs ↦ ?_⟩
  · have ht := hsum z hz (u, a.2) hauopt
    rw [show (∑ i ∈ Z, (u, a.2).2 i / a.2 i) = (Z.card : ℝ) from
      sum_div_self_of_pos hapZ, ← hcard, add_left_inj] at ht
    exact ht
  · have ht := hsum a.1 haxopt zs hs
    rw [sum_div_self_of_pos hapB, ← hcard, add_right_inj] at ht
    exact ht

/-- **Theorem 2.17(iii)** of [ye1997interior]. As the parameter tends to zero
through positive values, the central pairs $(x(mu),s(mu))$ converge to the
analytic centers of the corresponding optimal faces. The positive supports
are those of any strictly complementary pair. -/
theorem theorem_2_17_iii {P : LinearProgram m n}
    {p : ℝ → (n → ℝ) × (n → ℝ)} {y : ℝ → m → ℝ}
    (hp : ∀ μ > 0, IsLPCentralPoint P μ (p μ).1 (y μ, (p μ).2))
    {xr : n → ℝ} {ysr : (m → ℝ) × (n → ℝ)} (hr : P.strictlyComplementary xr ysr) :
    ∃ a, Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 a) ∧ ∀ b,
      (IsPrimalOptimalFaceAnalyticCenter P (Finset.univ.filter fun i ↦ 0 < xr i) b.1 ∧
        IsDualOptimalFaceAnalyticCenter P (Finset.univ.filter fun i ↦ 0 < ysr.2 i) b.2) ↔
        b = a := by
  classical
  let B := Finset.univ.filter fun i ↦ 0 < xr i
  let Z := Finset.univ.filter fun i ↦ 0 < ysr.2 i
  have hB (i : n) : i ∈ B ↔ 0 < xr i := by simp [B]
  have hZ (i : n) : i ∈ Z ↔ 0 < ysr.2 i := by simp [Z]
  have hdis : Disjoint B Z := Finset.disjoint_left.mpr fun i hi hj ↦
    (mul_pos ((hB i).mp hi) ((hZ i).mp hj)).ne' (hr.2.2.1 i)
  have hpart : B ∪ Z = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    rw [Finset.mem_union, hB, hZ]
    by_contra! hn
    exact (hr.2.2.2 i).not_ge (add_nonpos hn.1 hn.2)
  have hcard : (B.card : ℝ) + Z.card = Fintype.card n := by
    exact_mod_cast (Finset.card_union_of_disjoint hdis).symm.trans
      (by rw [hpart, Finset.card_univ])
  let S : Set ((n → ℝ) × (n → ℝ)) :=
    {a | ∃ μ ≤ (1 : ℝ), ∃ v : m → ℝ, IsLPCentralPoint P μ a.1 (v, a.2)}
  have hS : IsCompact (closure S) := (theorem_2_17_i (hp 1 zero_lt_one)).isCompact_closure
  have hm : ∀ᶠ μ : ℝ in 𝓝[>] (0 : ℝ), p μ ∈ closure S := by
    have hlt : ∀ᶠ μ : ℝ in 𝓝[>] (0 : ℝ), μ < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    have hpos : ∀ᶠ μ : ℝ in 𝓝[>] (0 : ℝ), 0 < μ := self_mem_nhdsWithin
    filter_upwards [hpos, hlt] with μ hμ₀ hμ₁
    exact subset_closure ⟨μ, hμ₁.le, y μ, hp μ hμ₀⟩
  obtain ⟨a, _, ha⟩ :=
    hS.exists_mapClusterPt (Filter.le_principal_iff.mpr (Filter.mem_map.mpr hm))
  have hcenter {b : (n → ℝ) × (n → ℝ)}
      (hb : MapClusterPt b (𝓝[>] (0 : ℝ)) p) :
      IsPrimalOptimalFaceAnalyticCenter P B b.1 ∧ IsDualOptimalFaceAnalyticCenter P Z b.2 := by
    obtain ⟨hbopt, ⟨yb, hvopt⟩, hbpos, htpos, hbratio, htratio⟩ :=
      lpCentral_cluster_ratios hp hr hB hZ hcard hb
    refine ⟨⟨hbopt, hbpos, isMaxOn_iff.mpr fun z hz ↦ ?_⟩,
      ⟨⟨(yb, b.2), hvopt, rfl⟩, htpos, isMaxOn_iff.mpr ?_⟩⟩
    · exact (log_sum_max_of_ratio_sum hbpos hz.2 (hbratio z hz.1)).1
    · rintro t ⟨⟨zs, hzs, rfl⟩, ht⟩
      exact (log_sum_max_of_ratio_sum htpos ht (htratio zs hzs)).1
  obtain ⟨haopt, ⟨ya, hyopt⟩, hapos, hspos, haratio, hsratio⟩ :=
    lpCentral_cluster_ratios hp hr hB hZ hcard ha
  have hunique (b : (n → ℝ) × (n → ℝ)) (hb : IsPrimalOptimalFaceAnalyticCenter P B b.1)
      (hc : IsDualOptimalFaceAnalyticCenter P Z b.2) : b = a := by
    obtain ⟨zs, hvopt, hslack⟩ := hc.1
    have hvopt' : (zs.1, b.2) ∈ P.dualOptimal := by simpa only [← hslack, Prod.eta] using hvopt
    have heqx := (log_sum_max_of_ratio_sum hapos hb.2.1 (haratio _ hb.1)).2
      (isMaxOn_iff.mp hb.2.2 a.1 ⟨haopt, hapos⟩)
    have heqs := (log_sum_max_of_ratio_sum hspos hc.2.1 (hsratio _ hvopt')).2
      (isMaxOn_iff.mp hc.2.2 a.2 ⟨⟨(ya, a.2), hyopt, rfl⟩, hspos⟩)
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ B
      · exact heqx i hi
      · rw [primalOptimal_eq_zero_off_support hr hB hb.1 hi,
          primalOptimal_eq_zero_off_support hr hB haopt hi]
    · funext i
      by_cases hi : i ∈ Z
      · exact heqs i hi
      · exact (dualOptimal_eq_zero_off_support hr hZ hvopt' hi).trans
          (dualOptimal_eq_zero_off_support hr hZ hyopt hi).symm
  refine ⟨a, hS.tendsto_nhds_of_unique_mapClusterPt hm ?_, fun b ↦ ?_⟩
  · intro b _ hb
    exact hunique b (hcenter hb).1 (hcenter hb).2
  · exact ⟨fun h ↦ hunique b h.1 h.2, fun h ↦ h.symm ▸ hcenter ha⟩

end Ye
