/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Domain.Affine
import Numlib.Analysis.Sobolev.Extension.ExtensionHigher
import Numlib.Analysis.Sobolev.Zero
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Higher-order smooth density on bounded convex open sets

Inward homotheties approximate the identity in the Sobolev norm. The contracted
function is Sobolev on a neighborhood of the closed domain, so cutting it off
there reduces the approximation to whole-space smooth density.
-/

open EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal Topology

noncomputable section

namespace SobolevEuclidean

variable {N : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "BasisE" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin N) ℝ)
local notation "μ[" Ω "]" => (volume.restrict (Ω : Set V))
local notation "H[" k "," Ω "]" => SobolevEuclidean N k 2 Ω

private def contractScale (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private theorem contractScale_half_le (n : ℕ) : 1 / 2 ≤ contractScale n := by
  have h : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  unfold contractScale
  linarith

private theorem contractScale_pos (n : ℕ) : 0 < contractScale n :=
  (by norm_num : (0 : ℝ) < 1 / 2).trans_le (contractScale_half_le n)

private theorem contractScale_lt (n : ℕ) : contractScale n < 1 :=
  sub_lt_self _ (by positivity)

private theorem tendsto_contractScale : Tendsto contractScale atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
    have h' := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    convert h' using 1
    funext n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  change Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using tendsto_const_nhds.sub h

private def contract (a : V) (n : ℕ) : V → V := AffineMap.homothety a (contractScale n)

private theorem tendsto_contract (a x : V) : Tendsto (fun n => contract a n x) atTop (𝓝 x) := by
  simpa only [contract, AffineMap.homothety_eq_lineMap, Function.comp_def] using
    ((AffineMap.lineMap_continuous.tendsto' 1 x (AffineMap.lineMap_apply_one a x)).comp
      tendsto_contractScale)

private def contractLinear (n : ℕ) : V ≃L[ℝ] V :=
  (LinearEquiv.smulOfNeZero ℝ V (contractScale n) (contractScale_pos n).ne').toContinuousLinearEquiv

private theorem contractLinear_apply (n : ℕ) (x : V) : contractLinear n x = contractScale n • x :=
  rfl

private def contractOffset (a : V) (n : ℕ) : V := (1 - contractScale n) • a

private theorem contract_eq_affine (a : V) (n : ℕ) (x : V) :
    contract a n x = contractLinear n x + contractOffset a n := by
  rw [contract, AffineMap.homothety_apply, contractLinear_apply, contractOffset]
  simp only [vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]
  abel

private theorem mapsTo_contract {Ω : Opens V} (hc : Convex ℝ (Ω : Set V))
    {a : V} (ha : a ∈ Ω) (n : ℕ) : MapsTo (contract a n) (closure (Ω : Set V)) Ω := by
  intro x hx
  have hmem : contract a n x ∈ openSegment ℝ a x := by
    rw [contract, AffineMap.homothety_eq_lineMap, openSegment_eq_image_lineMap]
    exact mem_image_of_mem _ ⟨contractScale_pos n, contractScale_lt n⟩
  have hai : a ∈ interior (Ω : Set V) := by rwa [Ω.isOpen.interior_eq]
  have hi := hc.openSegment_interior_closure_subset_interior hai hx hmem
  rwa [Ω.isOpen.interior_eq] at hi

private theorem contractLinear_det (n : ℕ) :
    LinearMap.det (contractLinear (N := N) n).toLinearEquiv.toLinearMap = contractScale n ^ N := by
  have he : (contractLinear (N := N) n).toLinearEquiv.toLinearMap =
      contractScale n • LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact contractLinear_apply n x
  rw [he, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]

private theorem eLpNorm_contract_le {Ω : Opens V} {a : V} {n : ℕ}
    (hm : MapsTo (contract a n) Ω Ω) (f : V → ℝ) :
    eLpNorm (f ∘ contract a n) 2 μ[Ω] ≤
      (4 : ℝ≥0∞) ^ N * eLpNorm f 2 μ[Ω] := by
  let T : V ≃L[ℝ] V := contractLinear n
  let c := contractOffset a n
  have hmono : (Ω : Set V) ⊆ (fun x => T x + c) ⁻¹' (Ω : Set V) := by
    intro x hx
    change T x + c ∈ Ω
    rw [show T x + c = contract a n x from (contract_eq_affine a n x).symm]
    exact hm hx
  have ht := contractScale_pos n
  have hbound : |((contractScale n ^ N)⁻¹ : ℝ)| ≤ (4 : ℝ) ^ N := by
    rw [abs_of_nonneg (by positivity), ← inv_pow]
    apply pow_le_pow_left₀ (by positivity) _ _
    rw [← one_div, div_le_iff₀ ht]
    linarith [contractScale_half_le n]
  rw [show f ∘ contract a n = (fun x => f (T x + c)) from funext fun x => congrArg f
    (contract_eq_affine a n x)]
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono hmono le_rfl)).trans ?_
  rw [eLpNorm_comp_affine T c Ω.isOpen.measurableSet, contractLinear_det]
  apply mul_le_mul_left
  have hp : 0 ≤ (1 / (2 : ℝ≥0∞)).toReal := ENNReal.toReal_nonneg
  calc
    _ ≤ (ENNReal.ofReal ((4 : ℝ) ^ N)) ^ (1 / (2 : ℝ≥0∞)).toReal :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hbound) hp
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ N) ^ (1 : ℝ) :=
      ENNReal.rpow_le_rpow_of_exponent_le (by
        rw [ENNReal.one_le_ofReal]
        exact one_le_pow₀ (by norm_num)) (by norm_num)
    _ = _ := by simp [ENNReal.ofReal_pow]

private theorem memLp_contract {Ω : Opens V} {a : V} {n : ℕ}
    (hm : MapsTo (contract a n) Ω Ω) {f : V → ℝ} (hf : MemLp f 2 μ[Ω]) :
    MemLp (f ∘ contract a n) 2 μ[Ω] := by
  have h := memLp_comp_affine (contractLinear n) (contractOffset a n)
    Ω.isOpen.measurableSet hf
  have hle : (Ω : Set V) ⊆ (fun x => contractLinear n x + contractOffset a n) ⁻¹' (Ω : Set V) :=
    by
      intro x hx
      change contractLinear n x + contractOffset a n ∈ Ω
      rw [← contract_eq_affine]
      exact hm hx
  exact MemLp.ae_eq (Eventually.of_forall fun x => (congrArg f (contract_eq_affine a n x)).symm)
    (h.mono_measure (Measure.restrict_mono hle le_rfl))

private def weightedContract (a : V) (m n : ℕ) (f : V → ℝ) : V → ℝ :=
  fun x => contractScale n ^ m * f (contract a n x)

private theorem contractScale_pow_le_one (m n : ℕ) : contractScale n ^ m ≤ 1 :=
  pow_le_one₀ (contractScale_pos n).le (contractScale_lt n).le

private theorem memLp_weightedContract {Ω : Opens V} {a : V} {n : ℕ}
    (h : MapsTo (contract a n) Ω Ω) (m : ℕ) {f : V → ℝ} (hf : MemLp f 2 μ[Ω]) :
    MemLp (weightedContract a m n f) 2 μ[Ω] :=
  (memLp_contract h hf).const_mul _

private theorem eLpNorm_weightedContract_le {Ω : Opens V} {a : V} {n : ℕ}
    (h : MapsTo (contract a n) Ω Ω) (m : ℕ) (f : V → ℝ) :
    eLpNorm (weightedContract a m n f) 2 μ[Ω] ≤ (4 : ℝ≥0∞) ^ N * eLpNorm f 2 μ[Ω] := by
  change eLpNorm (contractScale n ^ m • (f ∘ contract a n)) 2 μ[Ω] ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (pow_nonneg (contractScale_pos n).le _)]
  exact (mul_le_of_le_one_left' (by simpa using contractScale_pow_le_one m n)).trans
    (eLpNorm_contract_le h f)

private theorem eLpNorm_weightedContract_sub_tendsto
    {Ω : Opens V} (hb : Bornology.IsBounded (Ω : Set V)) {a : V}
    (hm : ∀ n, MapsTo (contract a n) Ω Ω) (m : ℕ) {f : V → ℝ} (hf : MemLp f 2 μ[Ω]) :
    Tendsto (fun n => eLpNorm (weightedContract a m n f - f) 2 μ[Ω]) atTop (𝓝 0) := by
  let : IsFiniteMeasure μ[Ω] := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let C : ℝ := (4 : ℝ) ^ N
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  by_cases hεt : ε = ⊤
  · subst ε
    exact Eventually.of_forall fun _ => le_top
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  let δ : ℝ := ε.toReal / (4 * (C + 1))
  have hδ : 0 < δ := div_pos hεr (by positivity)
  obtain ⟨g, hgc, hfg, hg, hgLp⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.mpr hδ).ne'
  have hgf : eLpNorm (g - f) 2 μ[Ω] ≤ ENNReal.ofReal δ := by
    rw [← eLpNorm_neg, neg_sub]
    exact hfg
  obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hg
  have hB₀ : 0 ≤ B := (norm_nonneg (g 0)).trans (hB 0)
  have hMg (n : ℕ) : MemLp (weightedContract a m n g) 2 μ[Ω] :=
    memLp_weightedContract (hm n) m hgLp
  have hlimit : Tendsto (fun n => eLpNorm (weightedContract a m n g - g) 2 μ[Ω])
      atTop (𝓝 0) := by
    apply tendsto_eLpNorm_sub_of_tendsto_ae (by norm_num) ENNReal.ofNat_ne_top
      (fun n => (hMg n).aestronglyMeasurable) hg.aestronglyMeasurable
      (memLp_const B)
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [weightedContract, norm_mul, Real.norm_of_nonneg (pow_nonneg (contractScale_pos n).le _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (contractScale_pow_le_one m n)).trans (hB _)
    · refine Eventually.of_forall fun x => ?_
      simpa only [weightedContract, one_pow, one_mul, Function.comp_apply] using
        ((tendsto_contractScale.pow m).mul (hg.continuousAt.tendsto.comp (tendsto_contract a x)))
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hlimit (ENNReal.ofReal (ε.toReal / 2))
    (ENNReal.ofReal_pos.mpr (half_pos hεr))] with n hn
  have heq : weightedContract a m n f - f =
      (weightedContract a m n (f - g) + (weightedContract a m n g - g)) + (g - f) := by
    funext x
    simp only [weightedContract, Pi.sub_apply, Pi.add_apply]
    ring
  rw [heq]
  apply le_of_lt
  calc
    _ ≤ (eLpNorm (weightedContract a m n (f - g)) 2 μ[Ω] +
        eLpNorm (weightedContract a m n g - g) 2 μ[Ω]) + eLpNorm (g - f) 2 μ[Ω] :=
      (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
        (add_le_add_left (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)) _)
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal δ + ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal δ :=
      add_le_add (add_le_add
        ((eLpNorm_weightedContract_le (hm n) m (f - g)).trans
          (by rw [show (4 : ℝ≥0∞) ^ N = ENNReal.ofReal C by simp [C, ENNReal.ofReal_pow]];
              exact mul_le_mul_right hfg _)) hn) hgf
    _ < ε := by
      rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (mul_nonneg hC hδ.le) (half_pos hεr).le,
        ← ENNReal.ofReal_add (by positivity) hδ.le]
      have hδ' : (C + 1) * δ = ε.toReal / 4 := by
        dsimp [δ]
        field_simp
      have hreal : C * δ + ε.toReal / 2 + δ < ε.toReal := by
        linarith [hδ']
      exact (ENNReal.ofReal_lt_ofReal_iff hεr).2 hreal |>.trans_le
        (ENNReal.ofReal_toReal hεt).le

private def contractDomain (Ω : Opens V) (a : V) (n : ℕ) : Opens V :=
  affinePreimage (contractLinear n) (contractOffset a n) Ω

private theorem closure_subset_contractDomain {Ω : Opens V} (hc : Convex ℝ (Ω : Set V))
    {a : V} (ha : a ∈ Ω) (n : ℕ) : closure (Ω : Set V) ⊆ contractDomain Ω a n := by
  intro x hx
  change contractLinear n x + contractOffset a n ∈ Ω
  rw [← contract_eq_affine]
  exact mapsTo_contract hc ha n hx

private theorem exists_contract_extension {Ω : Opens V} (hc : Convex ℝ (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) {a : V} (ha : a ∈ Ω) (n : ℕ)
    {k : ℕ} (u : H[k,Ω]) :
    ∃ U : H[k,⊤], fn (restrictL ℝ BasisE k 2 volume (le_top : Ω ≤ ⊤) U)
      =ᵐ[μ[Ω]] fn u ∘ contract a n := by
  let D := contractDomain Ω a n
  have hsub := closure_subset_contractDomain hc ha n
  obtain ⟨χ, hχ, hχone, hχc, hχD⟩ := hb.isCompact_closure.exists_contDiff_eqOn_one_hasCompactSupport
    D.isOpen hsub
  have hu : MemSobolevMultiIndex BasisE (fn u ∘ contract a n) k 2 D volume := by
    rw [show fn u ∘ contract a n = (fun x => fn u (contractLinear n x + contractOffset a n)) from
      funext fun x => congrArg (fn u) (contract_eq_affine a n x)]
    exact (memSobolev_comp_affine (contractLinear n) (contractOffset a n)
        (memSobolevMultiIndex u).memSobolev).memSobolevMultiIndex (b := BasisE)
  have hU : MemSobolevMultiIndex BasisE ((D : Set V).indicator (fun x => χ x •
      fn u (contract a n x))) k 2 ⊤ volume :=
    hu.indicator_smul_of_tsupport_subset (by norm_num) le_top hχ hχc
      (inter_subset_left.trans hχD)
  obtain ⟨U, hU⟩ := hU.exists_sobolevMultiIndex
  refine ⟨U, (fn_restrictL le_top U).trans ?_⟩
  have hU' := hU.filter_mono (ae_mono (Measure.restrict_mono (le_top : Ω ≤ ⊤) le_rfl))
  filter_upwards [hU', ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  have hxcl : x ∈ closure (Ω : Set V) := subset_closure hxΩ
  change fn U x = (D : Set V).indicator (fun x => χ x • fn u (contract a n x)) x at hx
  rw [indicator_of_mem (hsub hxcl), hχone hxcl, Pi.one_apply, one_smul] at hx
  exact hx

private theorem tendsto_contract_sobolev {Ω : Opens V} (hc : Convex ℝ (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) {a : V} (ha : a ∈ Ω) {k : ℕ}
    (u : H[k,Ω]) (w : ℕ → H[k,Ω])
    (hw : ∀ n, fn (w n) =ᵐ[μ[Ω]] fn u ∘ contract a n) : Tendsto w atTop (𝓝 u) := by
  apply tendsto_of_forall_tendsto_eLpNorm_weakDeriv_sub
  intro α
  let m := ∑ i, α.1 i
  let y := multiIndexTuple BasisE α.1
  obtain ⟨d, hd, hdp⟩ := (memSobolevMultiIndex u).memSobolev.exists_hasWeakIteratedFDerivOn
    (n := m) (by exact_mod_cast α.property)
  let f : V → ℝ := fun x => d x y
  have hfu : (weakDeriv u α : V → ℝ) =ᵐ[μ[Ω]] f :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).2
      ((hasWeakIteratedLineDerivOn u α).ae_eq (hd.lineDeriv y))
  have hf : MemLp f 2 μ[Ω] := MemLp.ae_eq hfu (Lp.memLp _)
  have hfw (n : ℕ) : (weakDeriv (w n) α : V → ℝ) =ᵐ[μ[Ω]] weightedContract a m n f := by
    have haff := (hd.comp_affineEquiv (contractLinear n) (contractOffset a n)).mono
      (Ω' := Ω) (subset_closure.trans (closure_subset_contractDomain hc ha n))
    have hline := haff.lineDeriv y
    have heq : (fun x => ((d (contractLinear n x + contractOffset a n)).compContinuousLinearMap
        fun _ => (contractLinear (N := N) n).toContinuousLinearMap) y) =
          weightedContract a m n f := by
      funext x
      change d (contractLinear n x + contractOffset a n) (fun i => contractLinear n (y i)) =
        contractScale n ^ m * d (contract a n x) y
      rw [← contract_eq_affine]
      simp only [contractLinear_apply]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
        (d (contract a n x)).map_smul_univ (fun _ => contractScale n) y
    have hfn : fn (w n) =ᵐ[μ[Ω]] fun x => fn u (contractLinear n x + contractOffset a n) :=
      (hw n).trans (Eventually.of_forall fun x => congrArg (fn u) (contract_eq_affine a n x))
    have hl := (hasWeakIteratedLineDerivOn (w n) α).congr_ae hfn EventuallyEq.rfl
    rw [← heq]
    exact (ae_restrict_iff' Ω.isOpen.measurableSet).2 (hl.ae_eq hline)
  exact (eLpNorm_weightedContract_sub_tendsto hb
    (fun n => (mapsTo_contract hc ha n).mono_left subset_closure) m hf).congr fun n =>
      (eLpNorm_congr_ae ((hfw n).sub hfu)).symm

/-- On any nonempty bounded convex open set, ambient smooth compactly
supported functions are dense in the physical Sobolev space (W^{k,2}). -/
theorem exists_seq_contDiff_hasCompactSupport_tendsto_of_convex {Ω : Opens V}
    (hc : Convex ℝ (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hne : (Ω : Set V).Nonempty) {k : ℕ} (u : H[k,Ω]) :
    ∃ g : ℕ → V → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      ∃ w : ℕ → H[k,Ω], (∀ n, fn (w n) =ᵐ[μ[Ω]] g n) ∧ Tendsto w atTop (𝓝 u) := by
  obtain ⟨a, ha⟩ := hne
  choose U hU using fun n => exists_contract_extension hc hb ha n u
  let R : H[k,⊤] →L[ℝ] H[k,Ω] := restrictL ℝ BasisE k 2 volume le_top
  have ht : Tendsto (fun n => R (U n)) atTop (𝓝 u) :=
    tendsto_contract_sobolev hc hb ha u _ hU
  have hext : IsSobolevExtensionDomainOfOrder N k 2 ⊤ :=
    ⟨ContinuousLinearMap.id ℝ _, fun _ => EventuallyEq.rfl⟩
  have happ (n : ℕ) : ∃ (g : V → ℝ) (W : H[k,⊤]),
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ fn W =ᵐ[μ[⊤]] g ∧
        dist (R W) (R (U n)) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨g, hgs, hgc, W, hW, hWt⟩ :=
      exists_seq_contDiff_hasCompactSupport_tendsto_of_order ENNReal.ofNat_ne_top hext (U n)
    have hlimit := (R.continuous.tendsto (U n)).comp hWt
    have hδ : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    obtain ⟨i, hi⟩ := Metric.tendsto_atTop.mp hlimit _ hδ
    exact ⟨g i, W i, hgs i, hgc i, hW i, hi i le_rfl⟩
  choose g W hgs hgc hW hclose using happ
  refine ⟨g, hgs, hgc, fun n => R (W n), fun n => ?_, ?_⟩
  · exact (fn_restrictL le_top (W n)).trans
      ((hW n).filter_mono (ae_mono (Measure.restrict_mono (le_top : Ω ≤ ⊤) le_rfl)))
  · apply Metric.tendsto_atTop.2
    intro ε hε
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp h1 (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ht (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hclose' := hclose n
    have hN₁' := hN₁ n ((le_max_left _ _).trans hn)
    have hN₂' := hN₂ n ((le_max_right _ _).trans hn)
    have htri := dist_triangle (R (W n)) (R (U n)) u
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN₁'
    linarith

end SobolevEuclidean

end
