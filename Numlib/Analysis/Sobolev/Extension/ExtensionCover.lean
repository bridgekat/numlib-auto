/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Function.Holder
import Numlib.Analysis.Sobolev.Extension.ExtensionHigher

/-!
# Gluing Sobolev extensions on a finite open cover

Multiplication by a $C^k$ function constant off a compact set defines a bounded operator on scalar
$W^{k,p}$. Given extensions on $\Omega \cap U_i$, multiply each ambient extension by a cutoff
supported in $U_i$ and sum. A partition of unity on $\Omega$ makes the result an extension. For a
compact closure, a finite open cover provides the partition.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal Topology

noncomputable section

namespace SobolevMultiIndex

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] [LinearOrder ι]
  {b : Basis ι ℝ E} {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Ω : Opens E} {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem exists_mulConstOffCompactL {c : E → ℝ} (hc : IsContDiffConstOffCompact k c) :
    ∃ M : SobolevMultiIndex ℝ b k p Ω μ →L[ℝ] SobolevMultiIndex ℝ b k p Ω μ,
      ∀ u, fn (M u) =ᵐ[μ.restrict (Ω : Set E)] fun x ↦ c x * fn u x := by
  obtain ⟨C, hC⟩ := hc.exists_bound
  let ν := μ.restrict (Ω : Set E)
  have hcTop : MemLp c ∞ ν :=
    memLp_top_of_bound hc.continuous.aestronglyMeasurable C (.of_forall hC)
  let B := ContinuousLinearMap.mul ℝ ℝ
  let G := (B.holderL ν ∞ p p (hcTop.toLp c)).comp (fnL ℝ b k p Ω μ)
  have hG (u : SobolevMultiIndex ℝ b k p Ω μ) :
      (G u : E → ℝ) =ᵐ[ν] fun x ↦ c x * fn u x := by
    filter_upwards [B.coeFn_holder (r := p) (hcTop.toLp c) (fnL ℝ b k p Ω μ u),
      hcTop.coeFn_toLp] with x hx hx'
    change B.holder p (hcTop.toLp c) (fnL ℝ b k p Ω μ u) x = c x * fn u x
    rw [hx, hx']
    rfl
  obtain ⟨M, hM⟩ := exists_continuousLinearMap_of_forall_memSobolevMultiIndex G
    (fun u ↦ (MemSobolevMultiIndex.mul_of_isContDiffConstOffCompact k hc
      (SobolevMultiIndex.memSobolevMultiIndex u)).congr_ae (hG u).symm)
  exact ⟨M, fun u ↦ by simpa only [← hM u, fnL_apply] using hG u⟩

/-- Multiplication by a $C^k$ function constant off a compact set, as a bounded linear operator
on scalar $W^{k,p}(\Omega)$ for $1 \le p \le \infty$. -/
def mulConstOffCompactL {c : E → ℝ} (hc : IsContDiffConstOffCompact k c) :
    SobolevMultiIndex ℝ b k p Ω μ →L[ℝ] SobolevMultiIndex ℝ b k p Ω μ :=
  (exists_mulConstOffCompactL (b := b) (p := p) (Ω := Ω) (μ := μ) hc).choose

/-- The function of the Sobolev multiplier is the pointwise product almost everywhere. -/
theorem fn_mulConstOffCompactL {c : E → ℝ} (hc : IsContDiffConstOffCompact k c)
    (u : SobolevMultiIndex ℝ b k p Ω μ) :
    fn (mulConstOffCompactL hc u) =ᵐ[μ.restrict (Ω : Set E)] fun x ↦ c x * fn u x :=
  (exists_mulConstOffCompactL hc).choose_spec u

end SobolevMultiIndex

namespace SobolevEuclidean

open SobolevMultiIndex

variable {N k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {I : Type*} [Fintype I]

local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "W[" D "]" => SobolevEuclidean N k p D
local notation "𝓑" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin N) ℝ)
local notation "sfn" => SobolevMultiIndex.fn (b := 𝓑) (k := k) (p := p) (μ := volume)

variable {Ω : Opens (EuclideanSpace ℝ (Fin N))}
  {U : I → Opens (EuclideanSpace ℝ (Fin N))}
  (P : ∀ i, SobolevEuclidean N k p (Ω ⊓ U i) →L[ℝ] SobolevEuclidean N k p ⊤)
  {χ : I → EuclideanSpace ℝ (Fin N) → ℝ}
  (hχ : ∀ i, ContDiff ℝ k (χ i)) (hc : ∀ i, HasCompactSupport (χ i))

/-- The operator obtained by restricting to each patch, extending to the ambient space, multiplying
by the corresponding cutoff, and summing. -/
def extensionOfCoverL : W[Ω] →L[ℝ] W[⊤] :=
  ∑ i, (mulConstOffCompactL (IsContDiffConstOffCompact.of_hasCompactSupport (hχ i) (hc i))).comp
    ((P i).comp (restrictL ℝ 𝓑 k p volume inf_le_left))

/-- The norm of the glued map is bounded by the sum of the products of the patch extension and
cutoff multiplication norms. Each patch restriction has norm at most one. -/
theorem norm_extensionOfCoverL_le :
    ‖extensionOfCoverL P hχ hc‖ ≤ ∑ i,
      ‖mulConstOffCompactL (b := 𝓑) (p := p) (Ω := ⊤) (μ := volume)
        (IsContDiffConstOffCompact.of_hasCompactSupport (hχ i) (hc i))‖ * ‖P i‖ := by
  unfold extensionOfCoverL
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_restrictL_le inf_le_left)

/-- The glued Sobolev element has the expected sum of weighted patch extensions as its
representative almost everywhere in the ambient space. -/
theorem fn_extensionOfCoverL (u : W[Ω]) :
    sfn (extensionOfCoverL P hχ hc u) =ᵐ[(volume : Measure V)] fun x ↦
      ∑ i, χ i x * sfn (P i (restrictL ℝ 𝓑 k p volume inf_le_left u)) x := by
  let v (i : I) := mulConstOffCompactL
    (IsContDiffConstOffCompact.of_hasCompactSupport (hχ i) (hc i))
    (P i (restrictL ℝ 𝓑 k p volume inf_le_left u))
  have hsum : sfn (extensionOfCoverL P hχ hc u) = sfn (∑ i, v i) := by
    rw [extensionOfCoverL, sum_apply]
    rfl
  have hfn : sfn (∑ i, v i) =ᵐ[(volume : Measure V).restrict ((⊤ : Opens V) : Set V)]
      fun x ↦ ∑ i, sfn (v i) x := by
    change ⇑(fnL ℝ 𝓑 k p ⊤ volume (∑ i, v i)) =ᵐ[_] _
    rw [map_sum]
    exact Lp.coeFn_fun_finsetSum _ _
  have hv (i : I) : sfn (v i) =ᵐ[(volume : Measure V).restrict ((⊤ : Opens V) : Set V)]
      fun x ↦ χ i x * sfn (P i (restrictL ℝ 𝓑 k p volume inf_le_left u)) x :=
    fn_mulConstOffCompactL _ _
  rw [hsum]
  apply ae_mono (show (volume : Measure V) ≤ volume.restrict ((⊤ : Opens V) : Set V) by simp)
  filter_upwards [hfn, ae_all_iff.2 hv] with x hx hxi
  exact hx.trans (Finset.sum_congr rfl fun i _ ↦ hxi i)

/-- If each patch operator extends its argument, the cutoffs are subordinate to the ambient
opens, and the cutoffs sum to one on $\Omega$, then the glued operator extends its argument. -/
theorem fn_extensionOfCoverL_ae_eq
    (hP : ∀ i (w : W[Ω ⊓ U i]),
      sfn (P i w) =ᵐ[volume.restrict ((Ω ⊓ U i : Opens V) : Set V)] sfn w)
    (hsub : ∀ i, tsupport (χ i) ⊆ (U i : Set V))
    (hpart : ∀ x : V, x ∈ (Ω : Set V) → ∑ i, χ i x = 1) (u : W[Ω]) :
    sfn (extensionOfCoverL P hχ hc u) =ᵐ[volume.restrict (Ω : Set V)] sfn u := by
  have hterm (i : I) : ∀ᵐ x ∂volume.restrict (Ω : Set V),
      χ i x * sfn (P i (restrictL ℝ 𝓑 k p volume inf_le_left u)) x = χ i x * sfn u x := by
    have hpatch := (hP i (restrictL ℝ 𝓑 k p volume inf_le_left u)).trans
      (fn_restrictL inf_le_left u)
    have himp := (ae_restrict_iff' (Ω ⊓ U i).isOpen.measurableSet).1 hpatch
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, ae_restrict_of_ae himp] with x hx hxi
    by_cases hi : x ∈ (U i : Set V)
    · rw [hxi ⟨hx, hi⟩]
    · rw [image_eq_zero_of_notMem_tsupport (fun hs ↦ hi (hsub i hs))]
      simp
  filter_upwards [ae_restrict_of_ae (fn_extensionOfCoverL P hχ hc u),
    ae_restrict_mem Ω.isOpen.measurableSet, ae_all_iff.2 hterm] with x hx hxΩ hxi
  calc
    _ = ∑ i, χ i x * sfn (P i (restrictL ℝ 𝓑 k p volume inf_le_left u)) x := hx
    _ = ∑ i, χ i x * sfn u x := Finset.sum_congr rfl fun i _ ↦ hxi i
    _ = sfn u x := by rw [← Finset.sum_mul, hpart x hxΩ, one_mul]

/-- The glued extension is a right inverse of the Sobolev restriction to $\Omega$. -/
theorem restrictL_comp_extensionOfCoverL
    (hP : ∀ i (w : W[Ω ⊓ U i]),
      sfn (P i w) =ᵐ[volume.restrict ((Ω ⊓ U i : Opens V) : Set V)] sfn w)
    (hsub : ∀ i, tsupport (χ i) ⊆ (U i : Set V))
    (hpart : ∀ x : V, x ∈ (Ω : Set V) → ∑ i, χ i x = 1) :
    (restrictL ℝ 𝓑 k p volume (le_top : Ω ≤ ⊤)).comp (extensionOfCoverL P hχ hc) =
      ContinuousLinearMap.id ℝ W[Ω] := by
  apply ContinuousLinearMap.ext
  intro u
  exact ext_of_fn_ae_eq ((fn_restrictL le_top _).trans
    (fn_extensionOfCoverL_ae_eq P hχ hc hP hsub hpart u))

end SobolevEuclidean

namespace IsSobolevExtensionDomainOfOrder

variable {N k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {I : Type*}

local notation "V" => EuclideanSpace ℝ (Fin N)

variable {Ω : Opens (EuclideanSpace ℝ (Fin N))}
  {U : I → Opens (EuclideanSpace ℝ (Fin N))}

variable [Fintype I] in
/-- A finite subordinate partition of unity glues $W^{k,p}$ extension domains
$\Omega \cap U_i$ into a $W^{k,p}$ extension domain $\Omega$. -/
theorem of_partitionOfUnity
    (hlocal : ∀ i, IsSobolevExtensionDomainOfOrder N k p (Ω ⊓ U i))
    {χ : I → V → ℝ} (hχ : ∀ i, ContDiff ℝ k (χ i)) (hc : ∀ i, HasCompactSupport (χ i))
    (hsub : ∀ i, tsupport (χ i) ⊆ (U i : Set V))
    (hpart : ∀ x : V, x ∈ (Ω : Set V) → ∑ i, χ i x = 1) :
    IsSobolevExtensionDomainOfOrder N k p Ω := by
  choose P hP using hlocal
  exact ⟨SobolevEuclidean.extensionOfCoverL P hχ hc,
    SobolevEuclidean.fn_extensionOfCoverL_ae_eq P hχ hc hP hsub hpart⟩

/-- Let the compact closure of $\Omega$ be covered by finitely many ambient opens $U_i$.
If each $\Omega \cap U_i$ is a $W^{k,p}$ extension domain, so is $\Omega$. -/
theorem of_finiteCover [Finite I] (hcompact : IsCompact (closure (Ω : Set V)))
    (hcover : closure (Ω : Set V) ⊆ ⋃ i : I, (U i : Set V))
    (hlocal : ∀ i, IsSobolevExtensionDomainOfOrder N k p (Ω ⊓ U i)) :
    IsSobolevExtensionDomainOfOrder N k p Ω := by
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨θ₀, χ, _, hχ, _, _, hsum, hc, hsub, hdisj⟩ :=
    hcompact.exists_contDiff_partitionOfUnity (fun i ↦ (U i).isOpen) hcover
  refine of_partitionOfUnity hlocal (fun i ↦ (hχ i).of_le (by simp)) hc hsub fun x hx ↦ ?_
  have hzero : θ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
    Set.disjoint_left.1 hdisj h (subset_closure hx)
  simpa only [hzero, zero_add] using hsum x

end IsSobolevExtensionDomainOfOrder
