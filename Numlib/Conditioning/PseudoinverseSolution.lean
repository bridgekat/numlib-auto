/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Normed.Operator.Spectrum.DavisKahan
import Numlib.LinearAlgebra.GeneralizedInverse.MoorePenrose

/-!
# Perturbation of the range projection and of the pseudoinverse solution

Let $E$ be a finite-dimensional inner product space over $\mathbb{K} = \mathbb{R}$ or
$\mathbb{C}$, and let $H$ and $\tilde H$ be symmetric operators on $E$. Assume that the nonzero
part of the spectrum of $H$ is bounded away from $0$, $\gamma \|v\| \le \|Hv\|$ for
$v \in \operatorname{range} H$ (equivalently $\|H^\dagger\| \le 1/\gamma$), and that
$\|(\tilde H - H)x\| \le \varepsilon \|x\|$ with $0 \le \varepsilon < \gamma$. The rank may jump up,
so neither $\tilde H^\dagger \to H^\dagger$ nor
$P_{\operatorname{range} \tilde H} \to P_{\operatorname{range} H}$ holds in general. This module
bounds what does survive, along one vector $g$, following Section 2 and Lemma 3.1 of
[liu2021convergence]. Write $P = P_{\operatorname{range} H}$,
$\tilde P = P_{\operatorname{range} \tilde H}$ and $g^\perp = g - Pg$.

The key construction splits $\operatorname{range} \tilde H$ into orthogonal $\tilde H$-invariant
parts $R_1 \oplus R_2$ (`LinearMap.IsPerturbedRangeSplit`). The part $R_1$ is spanned by the
eigenvectors of $\tilde H$ whose indices, in the decreasing order of eigenvalues, carry a nonzero
eigenvalue of $H$. So $\dim R_1 = \operatorname{rank} H$, and by Weyl's inequality
$|\lambda| \ge \gamma - \varepsilon$ on $R_1$ and $|\lambda| \le \varepsilon$ on $R_1^\perp$. This
is the block decomposition (2.13) of the source, with $R_1$, $R_2$ and $\ker \tilde H$ spanned by
$\tilde U_1$, $\tilde U_2$ and $\tilde U_\perp$. The Davis–Kahan theorem with $\beta = \varepsilon$
gives $\operatorname{gap}(\operatorname{range} H, R_1) \le 2\varepsilon/\gamma$.

## Main definitions

* `LinearMap.IsPerturbedRangeSplit`: the properties of the splitting $R_1 \oplus R_2$.

## Main results

* `LinearMap.IsSymmetric.exists_perturbedRange_split`: the splitting exists.
* `LinearMap.IsSymmetric.norm_starProjection_range_sub_le`:
  $\|(P - \tilde P) g\| \le \frac{4\varepsilon}{\gamma}\|g\| + \|g^\perp\|$ (Theorem 2.3).
* `LinearMap.IsSymmetric.gap_range_le_of_finrank_eq` and
  `LinearMap.IsSymmetric.norm_starProjection_range_sub_le_of_finrank_eq`: if
  $\operatorname{rank} \tilde H = \operatorname{rank} H$, then
  $\|P - \tilde P\| \le 2\varepsilon/\gamma$ (Theorem 2.3, acute case).
* `LinearMap.IsSymmetric.norm_starProjection_range_sq_ge`:
  $\|\tilde P g\|^2 \ge \|Pg\|^2 - \frac{2\varepsilon}{\gamma}\|g\|^2$, without any rank
  condition (a strengthening of Lemma 2.4).
* `LinearMap.IsSymmetric.norm_pinv_apply_le_of_perturb`: if moreover
  $\mu \|v\| \le \|\tilde H v\|$ on $\operatorname{range} \tilde H$, then
  $\|\tilde H^\dagger g\| \le \frac{\|g\|}{\gamma - \varepsilon} +
  \frac{1}{\mu}\bigl(\frac{2\varepsilon}{\gamma}\|g\| + \|g^\perp\|\bigr)$ (Lemma 3.1).
* `LinearMap.IsSymmetric.norm_pinv_apply_le_of_finrank_eq`: in the equal-rank case,
  $\|\tilde H^\dagger g\| \le \|g\|/(\gamma - \varepsilon)$ (Lemma 3.1, acute case).

## Implementation notes

* Perturbation hypotheses are pointwise, `∀ x, ‖(H' - H) x‖ ≤ ε * ‖x‖`; range lower bounds are
  `∀ v ∈ LinearMap.range H, γ * ‖v‖ ≤ ‖H v‖`; projections are
  `(LinearMap.range H).starProjection`; the equal-rank hypothesis is
  `Module.finrank 𝕜 (LinearMap.range H') = Module.finrank 𝕜 (LinearMap.range H)`.
* The bounds are stated with the vector $g^\perp$, not with the constant $\nu$ of the source,
  which bounds $\|g^\perp\| \le \sqrt{1 - \nu}\|g\|$.
* The full-rank perturbation theory of least-squares solutions, where the pseudoinverse is
  continuous, is `Numlib.Conditioning.LeastSquares`.
-/

open Module Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Let $K$ and $L$ be orthogonal subspaces with orthogonal projections, and let $M = K \oplus L$
have an orthogonal projection. Then $P_M x = P_K x + P_L x$ for every $x$. -/
theorem Submodule.IsOrtho.starProjection_apply_eq_add {K L M : Submodule 𝕜 E}
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] [M.HasOrthogonalProjection]
    (h : K ⟂ L) (hM : K ⊔ L = M) (x : E) :
    M.starProjection x = K.starProjection x + L.starProjection x := by
  refine eq_starProjection_of_mem_orthogonal
    (hM ▸ add_mem_sup (K.starProjection_apply_mem x) (L.starProjection_apply_mem x)) ?_
  rw [← hM, ← inf_orthogonal, mem_inf]
  constructor
  · rw [← sub_sub]
    exact sub_mem (K.sub_starProjection_mem_orthogonal x)
      (h.symm.le (L.starProjection_apply_mem x))
  · rw [sub_add_eq_sub_sub_swap]
    exact sub_mem (L.sub_starProjection_mem_orthogonal x)
      (h.le (K.starProjection_apply_mem x))

namespace LinearMap

variable [FiniteDimensional 𝕜 E]

/-- Let $H, \tilde H$ be operators on a finite-dimensional inner product space $E$, and let
$\gamma, \varepsilon \in \mathbb{R}$. A pair of subspaces $(R_1, R_2)$ is a **perturbed range
split** if $R_1 \perp R_2$, $R_1 \oplus R_2 = \operatorname{range} \tilde H$, both are
$\tilde H$-invariant, $\dim R_1 = \operatorname{rank} H$, $(\gamma - \varepsilon) \|v\| \le
\|\tilde H v\|$ for $v \in R_1$, $\|\tilde H v\| \le \varepsilon \|v\|$ for $v \in R_1^\perp$, and
$\operatorname{gap}(\operatorname{range} H, R_1) \le 2 \varepsilon / \gamma$.

`LinearMap.IsSymmetric.exists_perturbedRange_split` constructs one for symmetric $H, \tilde H$
with $\|\tilde H - H\| \le \varepsilon < \gamma$ and $\gamma \|v\| \le \|Hv\|$ on
$\operatorname{range} H$. -/
structure IsPerturbedRangeSplit (H H' : E →ₗ[𝕜] E) (γ ε : ℝ) (R₁ R₂ : Submodule 𝕜 E) : Prop where
  /-- The two parts are orthogonal. -/
  isOrtho : R₁ ⟂ R₂
  /-- The two parts span the range of $\tilde H$. -/
  sup_eq_range : R₁ ⊔ R₂ = range H'
  /-- The first part is $\tilde H$-invariant. -/
  left_mem_invtSubmodule : R₁ ∈ End.invtSubmodule H'
  /-- The second part is $\tilde H$-invariant. -/
  right_mem_invtSubmodule : R₂ ∈ End.invtSubmodule H'
  /-- The first part has the dimension of the range of $H$. -/
  finrank_left : finrank 𝕜 R₁ = finrank 𝕜 (range H)
  /-- $\tilde H$ stretches the first part by at least $\gamma - \varepsilon$. -/
  mul_norm_le_left : ∀ v ∈ R₁, (γ - ε) * ‖v‖ ≤ ‖H' v‖
  /-- $\tilde H$ stretches the orthogonal complement of the first part by at most
  $\varepsilon$. -/
  norm_le_mul_orthogonal_left : ∀ v ∈ R₁ᗮ, ‖H' v‖ ≤ ε * ‖v‖
  /-- The first part is close to the range of $H$. -/
  gap_le : (range H).gap R₁ ≤ 2 * ε / γ

namespace IsPerturbedRangeSplit

variable {H H' : E →ₗ[𝕜] E} {γ ε : ℝ} {R₁ R₂ : Submodule 𝕜 E}
  (h : IsPerturbedRangeSplit H H' γ ε R₁ R₂)
include h

/-- The first part lies in the range of $\tilde H$. -/
theorem left_le_range : R₁ ≤ range H' := h.sup_eq_range ▸ le_sup_left

/-- The second part lies in the range of $\tilde H$. -/
theorem right_le_range : R₂ ≤ range H' := h.sup_eq_range ▸ le_sup_right

/-- The projection onto $\operatorname{range} \tilde H$ splits: $P_{\operatorname{range} \tilde H}
\, g = P_{R_1} g + P_{R_2} g$. -/
theorem starProjection_range_apply (g : E) :
    (range H').starProjection g = R₁.starProjection g + R₂.starProjection g :=
  h.isOrtho.starProjection_apply_eq_add h.sup_eq_range g

/-- With $P = P_{\operatorname{range} H}$, the part of $g$ along $R_2$ is bounded by
$$\|P_{R_2} g\| \le \frac{2 \varepsilon}{\gamma} \|g\| + \|g - Pg\|.$$ -/
theorem norm_starProjection_right_le (g : E) :
    ‖R₂.starProjection g‖ ≤ 2 * ε / γ * ‖g‖ + ‖g - (range H).starProjection g‖ := by
  have h1 : ‖R₂.starProjection g‖ ≤ ‖R₁ᗮ.starProjection g‖ := by
    rw [← starProjection_comp_starProjection_of_le h.isOrtho.symm.le,
      ContinuousLinearMap.comp_apply]
    exact R₂.norm_starProjection_apply_le _
  have h2 : ‖(range H).starProjection g - R₁.starProjection g‖ ≤ 2 * ε / γ * ‖g‖ :=
    ((range H).norm_starProjection_sub_le_gap_mul R₁ g).trans
      (mul_le_mul_of_nonneg_right h.gap_le (norm_nonneg g))
  rw [starProjection_orthogonal_val] at h1
  calc ‖R₂.starProjection g‖ ≤ ‖g - R₁.starProjection g‖ := h1
    _ = ‖(g - (range H).starProjection g) +
        ((range H).starProjection g - R₁.starProjection g)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- If $\operatorname{rank} \tilde H = \operatorname{rank} H$, the second part is $0$. -/
theorem right_eq_bot_of_finrank_eq (hr : finrank 𝕜 (range H') = finrank 𝕜 (range H)) :
    R₂ = ⊥ := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq R₁ R₂
  rw [h.isOrtho.disjoint.eq_bot, finrank_bot, add_zero, h.sup_eq_range, hr, h.finrank_left]
    at hsum
  exact finrank_eq_zero.mp (by omega)

/-- If $\operatorname{rank} \tilde H = \operatorname{rank} H$, the first part is
$\operatorname{range} \tilde H$. -/
theorem left_eq_range_of_finrank_eq (hr : finrank 𝕜 (range H') = finrank 𝕜 (range H)) :
    R₁ = range H' := by
  rw [← h.sup_eq_range, h.right_eq_bot_of_finrank_eq hr, sup_bot_eq]

end IsPerturbedRangeSplit

namespace IsSymmetric

variable {H H' : E →ₗ[𝕜] E} (hH : H.IsSymmetric) (hH' : H'.IsSymmetric) {γ ε : ℝ}
  (hγ : ∀ v ∈ range H, γ * ‖v‖ ≤ ‖H v‖) (hε : ∀ x, ‖(H' - H) x‖ ≤ ε * ‖x‖) (hε0 : 0 ≤ ε)
  (hεγ : ε < γ)
include hH hH' hγ hε hε0 hεγ

/-- **Splitting of a perturbed range.** Let $H, \tilde H$ be symmetric operators on a
finite-dimensional inner product space $E$, and let $0 \le \varepsilon < \gamma$ with
$\gamma\|v\| \le \|Hv\|$ for $v \in \operatorname{range} H$ and
$\|(\tilde H - H)x\| \le \varepsilon\|x\|$ for all $x$. Then there are subspaces $R_1, R_2$ of $E$
with $R_1 \perp R_2$, $R_1 \oplus R_2 = \operatorname{range} \tilde H$, both $\tilde H$-invariant,
$\dim R_1 = \operatorname{rank} H$, $(\gamma - \varepsilon)\|v\| \le \|\tilde H v\|$ for
$v \in R_1$, $\|\tilde H v\| \le \varepsilon \|v\|$ for $v \in R_1^\perp$, and
$$\operatorname{gap}(\operatorname{range} H, R_1) \le \frac{2\varepsilon}{\gamma}.$$
In the equal-rank case $R_2 = 0$
(`LinearMap.IsPerturbedRangeSplit.right_eq_bot_of_finrank_eq`).

This replaces the block decomposition (2.13) of [liu2021convergence]. The part $R_1$ is spanned by
the eigenvectors $\tilde v_i$ of $\tilde H$ (`LinearMap.IsSymmetric.eigenvectorBasis`, eigenvalues
in decreasing order) with $\lambda_i(H) \ne 0$, and $R_2$ by those with $\lambda_i(H) = 0 \ne
\lambda_i(\tilde H)$. The bounds follow from Weyl's inequality
(`LinearMap.IsSymmetric.abs_eigenvalues_sub_le`) and the gap bound from
`LinearMap.IsSymmetric.gap_le_davisKahan` with $\beta = \varepsilon$. -/
theorem exists_perturbedRange_split :
    ∃ R₁ R₂ : Submodule 𝕜 E, IsPerturbedRangeSplit H H' γ ε R₁ R₂ := by
  classical
  have hγ0 : 0 < γ := hε0.trans_lt hεγ
  set n := finrank 𝕜 E
  have hn : finrank 𝕜 E = n := rfl
  set b := hH.eigenvectorBasis hn
  set b' := hH'.eigenvectorBasis hn
  set lam := hH.eigenvalues hn
  set lam' := hH'.eigenvalues hn
  have hb : ∀ i, H (b i) = ((lam i : ℝ) : 𝕜) • b i := hH.apply_eigenvectorBasis hn
  have hb' : ∀ i, H' (b' i) = ((lam' i : ℝ) : 𝕜) • b' i := hH'.apply_eigenvectorBasis hn
  have hweyl : ∀ i, |lam' i - lam i| ≤ ε := hH'.abs_eigenvalues_sub_le hH hn hε
  set S : Finset (Fin n) := {i | lam i ≠ 0}
  have hS : ∀ i, i ∈ S ↔ lam i ≠ 0 := fun i => by simp [S]
  have hrange : range H = span 𝕜 (b '' S) := by
    rw [b.range_eq_span_image_of_apply_eq_smul hb]
    congr 2
    ext i
    simp [hS]
  -- On `S`, the eigenvalues of `H` are at least `γ` in absolute value.
  have hlarge : ∀ i ∈ S, γ ≤ |lam i| := by
    intro i hi
    have hmem : b i ∈ range H := hrange ▸ subset_span ⟨i, hi, rfl⟩
    have := hγ _ hmem
    rwa [hb, norm_smul, b.norm_eq_one, mul_one, mul_one, RCLike.norm_ofReal] at this
  have hlarge' : ∀ i ∈ S, γ - ε ≤ |lam' i| := fun i hi => by
    have h1 := hlarge i hi
    have h2 := hweyl i
    have h3 := abs_sub_abs_le_abs_sub (lam i) (lam' i)
    rw [abs_sub_comm] at h3
    linarith
  have hsmall : ∀ i ∉ S, |lam' i| ≤ ε := fun i hi => by
    have : lam i = 0 := by simpa [hS] using hi
    simpa [this] using hweyl i
  set R₁ := span 𝕜 (b' '' S)
  set R₂ := span 𝕜 (b' '' {i | lam i = 0 ∧ lam' i ≠ 0})
  have hR₁perp : R₁ᗮ = span 𝕜 (b' '' (↑S)ᶜ) := b'.orthogonal_span_image _
  have hupper : ∀ v ∈ R₁ᗮ, ‖H' v‖ ≤ ε * ‖v‖ := by
    intro v hv
    rw [hR₁perp] at hv
    refine b'.norm_apply_le_mul_norm_of_apply_eq_smul hb' hε0 (fun i hi => ?_) hv
    rw [RCLike.norm_ofReal]
    exact hsmall i hi
  have hfin : finrank 𝕜 R₁ = finrank 𝕜 (range H) := by
    rw [hrange, b'.finrank_span_image, b.finrank_span_image]
  refine ⟨R₁, R₂, ⟨?_, ?_, ?_, ?_, hfin, ?_, hupper, ?_⟩⟩
  · rw [isOrtho_comm, isOrtho_iff_le, hR₁perp]
    refine span_mono (Set.image_mono fun i hi => ?_)
    simpa [hS] using hi.1
  · rw [b'.range_eq_span_image_of_apply_eq_smul hb', ← span_union, ← Set.image_union]
    congr 2
    ext i
    simp only [Set.mem_union, Finset.mem_coe, hS, Set.mem_ofPred_eq, ne_eq,
      RCLike.ofReal_eq_zero]
    constructor
    · rintro (h | h)
      · intro h0
        have := hlarge' i ((hS i).2 h)
        rw [h0, abs_zero] at this
        linarith
      · exact h.2
    · intro h
      by_cases h0 : lam i = 0
      · exact Or.inr ⟨h0, h⟩
      · exact Or.inl h0
  · exact b'.span_image_mem_invtSubmodule_of_apply_eq_smul hb' _
  · exact b'.span_image_mem_invtSubmodule_of_apply_eq_smul hb' _
  · intro v hv
    refine b'.mul_norm_le_norm_apply_of_apply_eq_smul hb' (fun i hi => ?_) hv
    rw [RCLike.norm_ofReal]
    exact hlarge' i hi
  · -- Davis–Kahan with `U = range H`, `W = R₁ᗮ`, `β = ε`.
    have hU : range H ∈ End.invtSubmodule H := by
      rw [End.mem_invtSubmodule_iff_forall_mem_of_mem]
      exact fun x _ => mem_range_self H x
    have hdk := hH'.gap_le_davisKahan hε0 hε hU hγ
      (hH'.orthogonalComplement_mem_invtSubmodule
        (b'.span_image_mem_invtSubmodule_of_apply_eq_smul hb' _))
      hupper hε0 hεγ (by rw [orthogonal_orthogonal, hfin])
    rw [gap_congr _ _ (orthogonal_orthogonal R₁)] at hdk
    rcases le_or_gt (2 * ε) γ with h2 | h2
    · refine hdk.trans ?_
      rw [div_le_div_iff₀ (sub_pos.mpr hεγ) hγ0]
      nlinarith
    · refine ((range H).gap_le_one R₁).trans ?_
      rw [le_div_iff₀ hγ0]
      linarith

/-- **Perturbation of the projected vector** (Theorem 2.3 of [liu2021convergence], general form).
Under the hypotheses of `LinearMap.IsSymmetric.exists_perturbedRange_split`, for every $g \in E$,
with $P = P_{\operatorname{range} H}$ and $\tilde P = P_{\operatorname{range} \tilde H}$,
$$\|(P - \tilde P) g\| \le \frac{4\varepsilon}{\gamma}\|g\| + \|g - Pg\| .$$

The proof splits $\tilde P = P_{R_1} + P_{R_2}$ and bounds
$\|P_{R_2} g\| \le \|g - P_{R_1} g\| \le \|(P - P_{R_1})g\| + \|g - Pg\|$. -/
theorem norm_starProjection_range_sub_le (g : E) :
    ‖(range H).starProjection g - (range H').starProjection g‖ ≤
      4 * ε / γ * ‖g‖ + ‖g - (range H).starProjection g‖ := by
  obtain ⟨R₁, R₂, h⟩ := hH.exists_perturbedRange_split hH' hγ hε hε0 hεγ
  have h1 : ‖(range H).starProjection g - R₁.starProjection g‖ ≤ 2 * ε / γ * ‖g‖ :=
    ((range H).norm_starProjection_sub_le_gap_mul R₁ g).trans
      (mul_le_mul_of_nonneg_right h.gap_le (norm_nonneg g))
  have h2 := h.norm_starProjection_right_le g
  rw [h.starProjection_range_apply, ← sub_sub]
  refine (norm_sub_le _ _).trans ?_
  have : 4 * ε / γ * ‖g‖ = 2 * ε / γ * ‖g‖ + 2 * ε / γ * ‖g‖ := by ring
  linarith

/-- **The gap between the ranges for an acute perturbation.** Under the hypotheses of
`LinearMap.IsSymmetric.exists_perturbedRange_split` and $\operatorname{rank} \tilde H =
\operatorname{rank} H$,
$$\operatorname{gap}(\operatorname{range} H, \operatorname{range} \tilde H) \le
\frac{2\varepsilon}{\gamma}.$$
This is the display after Theorem 2.1 of [liu2021convergence]. -/
theorem gap_range_le_of_finrank_eq
    (hr : finrank 𝕜 (range H') = finrank 𝕜 (range H)) :
    (range H).gap (range H') ≤ 2 * ε / γ := by
  obtain ⟨R₁, R₂, h⟩ := hH.exists_perturbedRange_split hH' hγ hε hε0 hεγ
  rw [← gap_congr _ _ (h.left_eq_range_of_finrank_eq hr)]
  exact h.gap_le

/-- **Perturbation of the projected vector, acute case** (Theorem 2.3 of [liu2021convergence]).
Under the hypotheses of `LinearMap.IsSymmetric.exists_perturbedRange_split` and
$\operatorname{rank} \tilde H = \operatorname{rank} H$, for every $g \in E$
$$\|(P_{\operatorname{range} H} - P_{\operatorname{range} \tilde H}) g\| \le
\frac{2\varepsilon}{\gamma}\|g\| .$$ -/
theorem norm_starProjection_range_sub_le_of_finrank_eq
    (hr : finrank 𝕜 (range H') = finrank 𝕜 (range H)) (g : E) :
    ‖(range H).starProjection g - (range H').starProjection g‖ ≤ 2 * ε / γ * ‖g‖ :=
  ((range H).norm_starProjection_sub_le_gap_mul _ g).trans
    (mul_le_mul_of_nonneg_right (hH.gap_range_le_of_finrank_eq hH' hγ hε hε0 hεγ hr)
      (norm_nonneg g))

/-- **The projected vector keeps its size** (Lemma 2.4 of [liu2021convergence], strengthened).
Under the hypotheses of `LinearMap.IsSymmetric.exists_perturbedRange_split`, for every $g \in E$
$$\|P_{\operatorname{range} \tilde H}\, g\|^2 \ge \|P_{\operatorname{range} H}\, g\|^2 -
  \frac{2\varepsilon}{\gamma}\|g\|^2 .$$

No rank condition is needed. The source proves the weaker bound with
$\frac{4\varepsilon}{\gamma}\|g\|^2 + \|g - P_{\operatorname{range} H} g\|^2$ in general and this
bound in the equal-rank case; both follow. The proof uses $\|\tilde P g\| \ge \|P_{R_1} g\|$ and
$\|Pg\|^2 - \|P_{R_1} g\|^2 = \operatorname{Re}\langle (P - P_{R_1}) g, g\rangle$. -/
theorem norm_starProjection_range_sq_ge (g : E) :
    ‖(range H).starProjection g‖ ^ 2 - 2 * ε / γ * ‖g‖ ^ 2 ≤
      ‖(range H').starProjection g‖ ^ 2 := by
  obtain ⟨R₁, R₂, h⟩ := hH.exists_perturbedRange_split hH' hγ hε hε0 hεγ
  have hsq : ∀ (K : Submodule 𝕜 E) [K.HasOrthogonalProjection],
      ‖K.starProjection g‖ ^ 2 = RCLike.re (inner 𝕜 (K.starProjection g) g) := by
    intro K _
    rw [re_inner_starProjection_eq_normSq, starProjection_apply, norm_coe]
  have h1 : ‖R₁.starProjection g‖ ≤ ‖(range H').starProjection g‖ := by
    rw [← starProjection_comp_starProjection_of_le h.left_le_range,
      ContinuousLinearMap.comp_apply]
    exact R₁.norm_starProjection_apply_le _
  have h2 : ‖(range H).starProjection g‖ ^ 2 - ‖R₁.starProjection g‖ ^ 2 ≤
      2 * ε / γ * ‖g‖ ^ 2 := by
    rw [hsq, hsq, ← map_sub, ← inner_sub_left]
    refine (re_inner_le_norm _ _).trans ?_
    calc ‖(range H).starProjection g - R₁.starProjection g‖ * ‖g‖
        ≤ 2 * ε / γ * ‖g‖ * ‖g‖ := mul_le_mul_of_nonneg_right
          (((range H).norm_starProjection_sub_le_gap_mul R₁ g).trans
            (mul_le_mul_of_nonneg_right h.gap_le (norm_nonneg g))) (norm_nonneg g)
      _ = 2 * ε / γ * ‖g‖ ^ 2 := by ring
  nlinarith [norm_nonneg (R₁.starProjection g)]

/-- **Stability of the perturbed pseudoinverse solution** (Lemma 3.1 of [liu2021convergence],
general form). Under the hypotheses of `LinearMap.IsSymmetric.exists_perturbedRange_split`, let
moreover $\mu > 0$ with $\mu\|v\| \le \|\tilde H v\|$ for $v \in \operatorname{range} \tilde H$.
Then for every $g \in E$
$$\|\tilde H^\dagger g\| \le \frac{\|g\|}{\gamma - \varepsilon} + \frac{1}{\mu}\Bigl(
  \frac{2\varepsilon}{\gamma}\|g\| + \|g - P_{\operatorname{range} H}\, g\|\Bigr).$$

The pseudoinverse is `LinearMap.pinv`. The proof writes $\tilde H^\dagger g = \tilde H^\dagger
P_{R_1} g + \tilde H^\dagger P_{R_2} g$ and bounds the two terms by the stretch of $\tilde H$ on
$R_1$ and on $\operatorname{range} \tilde H$. The source bounds the norm by
$\sqrt{a^2 + b^2} \le a + b$; the sum bound is proved directly. -/
theorem norm_pinv_apply_le_of_perturb {μ : ℝ} (hμ : 0 < μ)
    (hμH' : ∀ v ∈ range H', μ * ‖v‖ ≤ ‖H' v‖) (g : E) :
    ‖H'.pinv g‖ ≤ ‖g‖ / (γ - ε) +
      (2 * ε / γ * ‖g‖ + ‖g - (range H).starProjection g‖) / μ := by
  obtain ⟨R₁, R₂, h⟩ := hH.exists_perturbedRange_split hH' hγ hε hε0 hεγ
  have hγε : 0 < γ - ε := sub_pos.mpr hεγ
  have hpinv : H'.pinv g = H'.pinv (R₁.starProjection g) + H'.pinv (R₂.starProjection g) := by
    rw [← map_add, ← h.starProjection_range_apply, eq_comm, ← sub_eq_zero, ← map_sub,
      ← mem_ker, hH'.ker_pinv, ← hH'.orthogonal_range, ← neg_sub]
    exact neg_mem ((range H').sub_starProjection_mem_orthogonal g)
  have h1 : ‖H'.pinv (R₁.starProjection g)‖ ≤ ‖g‖ / (γ - ε) := by
    obtain ⟨x, hx, hHx, hxn⟩ := LinearMap.exists_mem_apply_eq_of_mul_norm_le
      h.left_mem_invtSubmodule hγε h.mul_norm_le_left (R₁.starProjection_apply_mem g)
    have hx' : x ∈ (ker H')ᗮ := hH'.range_eq_orthogonal_ker ▸ h.left_le_range hx
    rw [← hHx, H'.pinv_apply_apply_of_mem hx', le_div_iff₀ hγε, mul_comm]
    exact hxn.trans (R₁.norm_starProjection_apply_le g)
  have h2 : ‖H'.pinv (R₂.starProjection g)‖ ≤ ‖R₂.starProjection g‖ / μ := by
    have := (hH'.norm_pinv_apply_le_iff (by positivity : (0 : ℝ) ≤ 1 / μ)).mpr
      (fun x hx => by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hμ, mul_comm]
        exact hμH' x hx) (R₂.starProjection g)
    rwa [one_div, ← div_eq_inv_mul] at this
  rw [hpinv]
  refine (norm_add_le _ _).trans (add_le_add h1 (h2.trans ?_))
  exact div_le_div_of_nonneg_right (h.norm_starProjection_right_le g) hμ.le

/-- **Stability of the perturbed pseudoinverse, acute case** (Lemma 3.1 of
[liu2021convergence]). Under the hypotheses of `LinearMap.IsSymmetric.exists_perturbedRange_split`
and $\operatorname{rank} \tilde H = \operatorname{rank} H$, for every $g \in E$
$$\|\tilde H^\dagger g\| \le \frac{\|g\|}{\gamma - \varepsilon},$$
that is $\|\tilde H^\dagger\| \le 1/(\gamma - \varepsilon)$. -/
theorem norm_pinv_apply_le_of_finrank_eq
    (hr : finrank 𝕜 (range H') = finrank 𝕜 (range H)) (g : E) :
    ‖H'.pinv g‖ ≤ ‖g‖ / (γ - ε) := by
  obtain ⟨R₁, R₂, h⟩ := hH.exists_perturbedRange_split hH' hγ hε hε0 hεγ
  have hγε : 0 < γ - ε := sub_pos.mpr hεγ
  have := (hH'.norm_pinv_apply_le_iff (by positivity : (0 : ℝ) ≤ 1 / (γ - ε))).mpr
    (fun x hx => by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hγε, mul_comm]
      exact h.mul_norm_le_left x (h.left_eq_range_of_finrank_eq hr ▸ hx)) g
  rwa [one_div, ← div_eq_inv_mul] at this

end IsSymmetric

end LinearMap
