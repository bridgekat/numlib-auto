/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Semisimple
import Numlib.Analysis.InnerProductSpace.Projection.Gap
import Numlib.Analysis.Normed.Operator.Spectrum.MinMax

/-!
# The Davis–Kahan sin Θ theorem

Let $E$ be an inner product space over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, and let $A$ and
$B$ be operators on $E$ with $\|(B - A)x\| \le \varepsilon \|x\|$ for all $x$. Let $U$ be a
finite-dimensional $A$-invariant subspace on which $A$ stretches by at least $\gamma$
($\gamma \|u\| \le \|Au\|$), and let $W$ be a $B$-invariant subspace on which $B$ stretches by at
most $\beta$, with $0 \le \beta < \gamma$ and $B$ symmetric. The **sin Θ theorem** of Davis and
Kahan [davis1970rotation] bounds the part of $U$ that $W$ sees:
$$\|P_W u\| \le \frac{\varepsilon}{\gamma - \beta} \|u\| \qquad (u \in U).$$
When $\dim U = \dim W^\perp$, this is the gap bound
$\operatorname{gap}(U, W^\perp) \le \varepsilon / (\gamma - \beta)$.

For two symmetric operators with orthonormal eigenbases sorted by decreasing $|\lambda|$, the
spans $U_j$ and $\tilde U_j$ of the first $j$ eigenvectors (the dominant singular subspaces)
satisfy the modified Davis–Kahan–Wedin bound of O'Rourke, Vu and Wang [orourke2018random],
Theorem 19:
$$\operatorname{gap}(U_j, \tilde U_j) \le \frac{2 \varepsilon}{\sigma_{j-1}(A) - \sigma_j(A)},$$
with singular values indexed from $0$. This is Theorem 2.1 of [liu2021convergence] with the
eigenvectors ordered by $|\lambda|$ (singular vectors) instead of by $\lambda$ and with a positive
gap $\sigma_{j-1}(A) > \sigma_j(A)$; ordered by algebraic eigenvalue, the printed statement fails
for indefinite operators.

## Main results

* `OrthonormalBasis.mul_norm_le_norm_apply_of_apply_eq_smul`,
  `OrthonormalBasis.norm_apply_le_mul_norm_of_apply_eq_smul`: in an orthonormal eigenbasis, the
  stretch of $T$ on a span of eigenvectors is bounded by the moduli of their eigenvalues.
* `OrthonormalBasis.range_eq_span_image_of_apply_eq_smul`: the range of $T$ is the span of the
  eigenvectors with nonzero eigenvalue.
* `LinearMap.IsSymmetric.davisKahan`: the sin Θ theorem in projection form.
* `LinearMap.IsSymmetric.gap_le_davisKahan`: the sin Θ theorem in gap form.
* `LinearMap.IsSymmetric.gap_span_eigenvectors_le`: the modified Davis–Kahan–Wedin bound for the
  dominant eigenvector spans of two symmetric operators.

## Proof outline

For $u \in U$ write $u = Ay$ with $y \in U$ and $\gamma \|y\| \le \|u\|$: $A$ is injective on
$U$, hence onto $U$ in finite dimension. Since $W$ is $B$-invariant and $B$ is symmetric, $P_W$
commutes with $B$, so $P_W u = B P_W y - P_W (B - A) y$. With $s = \|P_W|_U\|$ this gives
$\|P_W u\| \le (\beta s + \varepsilon) \|u\| / \gamma$, hence $s \gamma \le \beta s + \varepsilon$.
For the dominant spans, either $\varepsilon \ge (\sigma_{j-1} - \sigma_j)/2$ and the gap is at
most $1$, or the theorem applies with $U = U_j$, $\gamma = \sigma_{j-1}(A)$,
$W = \tilde U_j^\perp$ and $\beta = \sigma_j(\tilde A) \le \sigma_j(A) + \varepsilon$ (Weyl).

## Implementation notes

* Invariance is membership in Mathlib's `Module.End.invtSubmodule`. The perturbation hypothesis is
  the pointwise bound `∀ x, ‖(B - A) x‖ ≤ ε * ‖x‖`, which needs no continuity.
* The projection form needs neither completeness nor finite dimension of $E$, only finite
  dimension of $U$ and an orthogonal projection onto $W$.
* The single-vector residual bounds, such as
  `LinearMap.IsSymmetric.dist_eigenvectorSpan_le_norm_residual_div`, are in
  `Numlib.Analysis.Normed.Operator.Spectrum.Perturbation`.
-/

open Module Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-! ### Spans of vectors of an orthonormal eigenbasis -/

namespace OrthonormalBasis

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 E)

/-- Let $(b_i)$ be an orthonormal basis and $s$ a set of indices. A vector $x$ lies in
$\operatorname{span}\{b_i : i \in s\}$ if and only if its coordinates $\langle b_i, x \rangle$
vanish for all $i \notin s$. -/
theorem mem_span_image_iff {s : Set ι} {x : E} :
    x ∈ span 𝕜 (b '' s) ↔ ∀ i ∉ s, b.repr x i = 0 := by
  rw [← b.coe_toBasis, b.toBasis.mem_span_image, Finsupp.support_subset_iff]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply]

/-- Let $(b_i)$ be an orthonormal basis and $s$ a set of indices. Then
$\operatorname{span}\{b_i : i \in s\}^\perp = \operatorname{span}\{b_i : i \notin s\}$. -/
theorem orthogonal_span_image (s : Set ι) : (span 𝕜 (b '' s))ᗮ = span 𝕜 (b '' sᶜ) := by
  ext x
  rw [← span_singleton_le_iff_mem, ← isOrtho_iff_le, isOrtho_comm, isOrtho_span,
    b.mem_span_image_iff]
  simp only [Set.mem_image, Set.mem_singleton_iff, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, forall_eq, OrthonormalBasis.repr_apply_apply, Set.mem_compl_iff,
    not_not]

/-- Let $(b_i)$ be an orthonormal basis and $s$ a finite set of indices. Then
$\dim \operatorname{span}\{b_i : i \in s\} = |s|$. -/
theorem finrank_span_image (s : Finset ι) : finrank 𝕜 (span 𝕜 (b '' s)) = s.card := by
  have hli : LinearIndependent 𝕜 fun j : (s : Set ι) => b j :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  rw [Set.image_eq_range, finrank_span_eq_card hli]
  simp

section Eigenbasis

variable {T : E →ₗ[𝕜] E} {μ : ι → 𝕜} (hb : ∀ i, T (b i) = μ i • b i)
include hb

/-- In an orthonormal eigenbasis $T b_i = \mu_i b_i$,
$\|Tx\|^2 = \sum_i |\mu_i|^2 |x_i|^2$ with $x_i = \langle b_i, x \rangle$. -/
theorem norm_apply_sq_of_apply_eq_smul (x : E) :
    ‖T x‖ ^ 2 = ∑ i, ‖μ i‖ ^ 2 * ‖b.repr x i‖ ^ 2 := by
  rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [b.repr_apply_of_apply_eq_smul hb, norm_mul, mul_pow]

/-- In an orthonormal eigenbasis $T b_i = \mu_i b_i$, every span of basis vectors is invariant
under $T$. -/
theorem span_image_mem_invtSubmodule_of_apply_eq_smul (s : Set ι) :
    span 𝕜 (b '' s) ∈ End.invtSubmodule T := by
  rw [End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  rw [b.mem_span_image_iff] at hx ⊢
  intro i hi
  rw [b.repr_apply_of_apply_eq_smul hb, hx i hi, mul_zero]

/-- Let $T b_i = \mu_i b_i$ in an orthonormal basis, let $s$ be a set of indices and $c \in
\mathbb{R}$ with $c \le |\mu_i|$ for every $i \in s$. Then $c \|x\| \le \|Tx\|$ for every
$x \in \operatorname{span}\{b_i : i \in s\}$. -/
theorem mul_norm_le_norm_apply_of_apply_eq_smul {s : Set ι} {c : ℝ}
    (hc : ∀ i ∈ s, c ≤ ‖μ i‖) {x : E} (hx : x ∈ span 𝕜 (b '' s)) : c * ‖x‖ ≤ ‖T x‖ := by
  rcases le_or_gt c 0 with hc0 | hc0
  · exact (mul_nonpos_of_nonpos_of_nonneg hc0 (norm_nonneg x)).trans (norm_nonneg _)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, b.norm_apply_sq_of_apply_eq_smul hb, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ s
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0.le (hc i hi) 2) (sq_nonneg _)
  · rw [(b.mem_span_image_iff).mp hx i hi]
    simp

/-- Let $T b_i = \mu_i b_i$ in an orthonormal basis, let $s$ be a set of indices and $c \ge 0$
with $|\mu_i| \le c$ for every $i \in s$. Then $\|Tx\| \le c \|x\|$ for every
$x \in \operatorname{span}\{b_i : i \in s\}$. -/
theorem norm_apply_le_mul_norm_of_apply_eq_smul {s : Set ι} {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ i ∈ s, ‖μ i‖ ≤ c) {x : E} (hx : x ∈ span 𝕜 (b '' s)) : ‖T x‖ ≤ c * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, b.norm_apply_sq_of_apply_eq_smul hb, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ s
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc i hi) 2)
      (sq_nonneg _)
  · rw [(b.mem_span_image_iff).mp hx i hi]
    simp

/-- In an orthonormal eigenbasis $T b_i = \mu_i b_i$, the range of $T$ is spanned by the
eigenvectors with nonzero eigenvalue: $\operatorname{range} T = \operatorname{span}\{b_i :
\mu_i \neq 0\}$. -/
theorem range_eq_span_image_of_apply_eq_smul :
    LinearMap.range T = span 𝕜 (b '' {i | μ i ≠ 0}) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [b.mem_span_image_iff]
    intro i hi
    rw [b.repr_apply_of_apply_eq_smul hb, not_not.mp hi, zero_mul]
  · rw [span_le]
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨(μ i)⁻¹ • b i, ?_⟩
    rw [map_smul, hb, smul_smul, inv_mul_cancel₀ hi, one_smul]

end Eigenbasis

end OrthonormalBasis

/-! ### The sin Θ theorem -/

namespace LinearMap.IsSymmetric

variable {A B : E →ₗ[𝕜] E}

/-- Let $B$ be symmetric and let $W$ be a $B$-invariant subspace with an orthogonal projection
$P_W$. Then $P_W$ commutes with $B$: $P_W (Bx) = B (P_W x)$ for every $x$. -/
theorem starProjection_apply_comm (hB : B.IsSymmetric) {W : Submodule 𝕜 E}
    [W.HasOrthogonalProjection] (hW : W ∈ End.invtSubmodule B) (x : E) :
    W.starProjection (B x) = B (W.starProjection x) := by
  refine eq_starProjection_of_mem_orthogonal (hW (W.starProjection_apply_mem x)) ?_
  rw [← map_sub]
  exact hB.orthogonalComplement_mem_invtSubmodule hW (W.sub_starProjection_mem_orthogonal x)

/-- If $\gamma > 0$, $U$ is finite-dimensional and $A$-invariant, and $\gamma \|u\| \le \|Au\|$
for every $u \in U$, then $A$ maps $U$ onto $U$: every $u \in U$ is $Ay$ for some $y \in U$ with
$\gamma \|y\| \le \|u\|$. -/
theorem _root_.LinearMap.exists_mem_apply_eq_of_mul_norm_le {U : Submodule 𝕜 E}
    [FiniteDimensional 𝕜 U] (hU : U ∈ End.invtSubmodule A) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : ∀ u ∈ U, γ * ‖u‖ ≤ ‖A u‖) {u : E} (hu : u ∈ U) :
    ∃ y ∈ U, A y = u ∧ γ * ‖y‖ ≤ ‖u‖ := by
  have hinj : Function.Injective (A.restrict hU) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h1 := hγ y y.2
    have h2 : A y = 0 := congrArg Subtype.val hy
    rw [h2, norm_zero] at h1
    have : ‖(y : E)‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 hγ0) (norm_nonneg _)
    exact Subtype.ext (norm_eq_zero.mp this)
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨u, hu⟩
  have hAy : A y = u := congrArg Subtype.val hy
  exact ⟨y, y.2, hAy, hAy ▸ hγ y y.2⟩

/-- **Davis–Kahan sin Θ theorem** (projection form). Let $A, B : E \to E$ be linear with $B$
symmetric and $\|(B - A)x\| \le \varepsilon \|x\|$ for all $x$. Let $U$ be a finite-dimensional
$A$-invariant subspace with $\gamma \|u\| \le \|Au\|$ for $u \in U$, and let $W$ be a $B$-invariant
subspace with an orthogonal projection $P_W$ and $\|Bw\| \le \beta \|w\|$ for $w \in W$, where
$0 \le \beta < \gamma$. Then for every $u \in U$
$$\|P_W u\| \le \frac{\varepsilon}{\gamma - \beta} \|u\|.$$
This is the sin Θ theorem of [davis1970rotation] with interval–complement separation.

The proof writes $u = Ay$ with $y \in U$ and uses that $P_W$ commutes with $B$. -/
theorem davisKahan (hB : B.IsSymmetric) {ε γ β : ℝ} (hε : ∀ x, ‖(B - A) x‖ ≤ ε * ‖x‖)
    {U W : Submodule 𝕜 E} [FiniteDimensional 𝕜 U] [W.HasOrthogonalProjection]
    (hU : U ∈ End.invtSubmodule A) (hγ : ∀ u ∈ U, γ * ‖u‖ ≤ ‖A u‖)
    (hW : W ∈ End.invtSubmodule B) (hβ : ∀ w ∈ W, ‖B w‖ ≤ β * ‖w‖) (hβ0 : 0 ≤ β)
    (hβγ : β < γ) {u : E} (hu : u ∈ U) :
    ‖W.starProjection u‖ ≤ ε / (γ - β) * ‖u‖ := by
  have hγ0 : 0 < γ := hβ0.trans_lt hβγ
  rcases lt_or_ge ε 0 with hε0 | hε0
  · have : u = 0 := norm_le_zero_iff.mp <| le_of_not_gt fun hpos =>
      (norm_nonneg _).not_gt ((hε u).trans_lt (mul_neg_of_neg_of_pos hε0 hpos))
    simp [this]
  let T : U →L[𝕜] E := W.starProjection ∘L U.subtypeL
  have hT : ∀ v : U, T v = W.starProjection (v : E) := fun _ => rfl
  set s := ‖T‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg _
  -- The key estimate: $\|P_W A y\| \le (\beta s + \varepsilon) \|y\|$ for $y \in U$.
  have hkey : ∀ y ∈ U, ‖W.starProjection (A y)‖ ≤ (β * s + ε) * ‖y‖ := by
    intro y hy
    have hsplit : W.starProjection (A y) =
        B (W.starProjection y) - W.starProjection ((B - A) y) := by
      rw [← hB.starProjection_apply_comm hW, ← map_sub, LinearMap.sub_apply, sub_sub_cancel]
    have h1 : ‖B (W.starProjection y)‖ ≤ β * (s * ‖y‖) :=
      (hβ _ (W.starProjection_apply_mem y)).trans
        (mul_le_mul_of_nonneg_left (by simpa [hT] using T.le_opNorm ⟨y, hy⟩) hβ0)
    have h2 : ‖W.starProjection ((B - A) y)‖ ≤ ε * ‖y‖ :=
      (W.norm_starProjection_apply_le _).trans (hε y)
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    nlinarith
  have hbound : ∀ u ∈ U, ‖W.starProjection u‖ ≤ (β * s + ε) / γ * ‖u‖ := by
    intro u hu
    obtain ⟨y, hy, rfl, hyu⟩ := LinearMap.exists_mem_apply_eq_of_mul_norm_le hU hγ0 hγ hu
    refine (hkey y hy).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ0, mul_assoc, mul_comm (‖y‖) γ]
    exact mul_le_mul_of_nonneg_left hyu (by positivity)
  have hsle : s ≤ (β * s + ε) / γ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      simpa [hT] using hbound v v.2
  have hsle' : s ≤ ε / (γ - β) := by
    rw [le_div_iff₀ hγ0] at hsle
    rw [le_div_iff₀ (sub_pos.mpr hβγ)]
    nlinarith
  calc ‖W.starProjection u‖ = ‖T ⟨u, hu⟩‖ := rfl
    _ ≤ s * ‖u‖ := T.le_opNorm _
    _ ≤ ε / (γ - β) * ‖u‖ := mul_le_mul_of_nonneg_right hsle' (norm_nonneg _)

/-- **Davis–Kahan sin Θ theorem** (gap form). Let $E$ be finite-dimensional, and let $A$, $B$,
$U$, $W$, $\varepsilon$, $\gamma$, $\beta$ be as in `LinearMap.IsSymmetric.davisKahan`, with
moreover $\varepsilon \ge 0$ and $\dim U = \dim W^\perp$. Then
$$\operatorname{gap}(U, W^\perp) \le \frac{\varepsilon}{\gamma - \beta}.$$

For equal dimensions the gap is the one-sided gap $\|P_W P_U\|$
(`Submodule.gap_eq_norm_orthogonal_mul_of_finrank_eq`). -/
theorem gap_le_davisKahan [FiniteDimensional 𝕜 E] (hB : B.IsSymmetric) {ε γ β : ℝ}
    (hε0 : 0 ≤ ε) (hε : ∀ x, ‖(B - A) x‖ ≤ ε * ‖x‖) {U W : Submodule 𝕜 E}
    (hU : U ∈ End.invtSubmodule A) (hγ : ∀ u ∈ U, γ * ‖u‖ ≤ ‖A u‖)
    (hW : W ∈ End.invtSubmodule B) (hβ : ∀ w ∈ W, ‖B w‖ ≤ β * ‖w‖) (hβ0 : 0 ≤ β)
    (hβγ : β < γ) (hUW : finrank 𝕜 U = finrank 𝕜 Wᗮ) :
    U.gap Wᗮ ≤ ε / (γ - β) := by
  have hc : 0 ≤ ε / (γ - β) := div_nonneg hε0 (sub_pos.mpr hβγ).le
  rw [gap_eq_norm_orthogonal_mul_of_finrank_eq _ _ hUW]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have hx : U.starProjection x ∈ U := U.starProjection_apply_mem x
  have h := hB.davisKahan hε hU hγ hW hβ hβ0 hβγ hx
  simp only [mul_apply_eq_comp, starProjection_orthogonal_val, sub_sub_cancel]
  exact h.trans (mul_le_mul_of_nonneg_left (U.norm_starProjection_apply_le x) hc)

/-- **Modified Davis–Kahan–Wedin bound** ([orourke2018random], Theorem 19). Let $A, \tilde A$ be
symmetric operators on a finite-dimensional inner product space $E$ of dimension $n$, with
$\|(\tilde A - A)x\| \le \varepsilon \|x\|$ for all $x$. Let $(u_i, \mu_i)_{i < n}$ and
$(\tilde u_i, \tilde\mu_i)_{i < n}$ be orthonormal eigenbases of $A$ and $\tilde A$ with real
eigenvalues, $A u_i = \mu_i u_i$ and $\tilde A \tilde u_i = \tilde\mu_i \tilde u_i$, such that
$i \mapsto |\mu_i|$ and $i \mapsto |\tilde\mu_i|$ are antitone. Let $j \in \mathbb{N}$ with
$\sigma_j(A) < \sigma_{j-1}(A)$. Then, with $U_j = \operatorname{span}\{u_i : i < j\}$ and
$\tilde U_j = \operatorname{span}\{\tilde u_i : i < j\}$,
$$\operatorname{gap}(U_j, \tilde U_j) \le \frac{2\varepsilon}{\sigma_{j-1}(A) - \sigma_j(A)}.$$

The singular values are `LinearMap.singularValues`, indexed from $0$ and $0$ from index $n$ on;
for a symmetric operator they are the sorted moduli $|\mu_i|$
(`LinearMap.IsSymmetric.singularValues_eq_abs`). The hypothesis $\sigma_j(A) < \sigma_{j-1}(A)$
forces $1 \le j \le n$. The operator $\tilde A$ is `B` and its eigenbasis is `v`. -/
theorem gap_span_eigenvectors_le [FiniteDimensional 𝕜 E] (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n) {ε : ℝ}
    (hε : ∀ x, ‖(B - A) x‖ ≤ ε * ‖x‖) (u v : OrthonormalBasis (Fin n) 𝕜 E) {μ ν : Fin n → ℝ}
    (hu : ∀ i, A (u i) = (μ i : 𝕜) • u i) (hv : ∀ i, B (v i) = (ν i : 𝕜) • v i)
    (hμ : Antitone fun i => |μ i|) (hν : Antitone fun i => |ν i|) {j : ℕ}
    (hj : A.singularValues j < A.singularValues (j - 1)) :
    (span 𝕜 (u '' {i | (i : ℕ) < j})).gap (span 𝕜 (v '' {i | (i : ℕ) < j})) ≤
      2 * ε / (A.singularValues (j - 1) - A.singularValues j) := by
  classical
  set g := A.singularValues (j - 1) - A.singularValues j with hg
  have hg0 : 0 < g := sub_pos.mpr hj
  have hpos : 0 < A.singularValues (j - 1) :=
    (A.singularValues_nonneg j).trans_lt hj
  have hj1 : j - 1 < n := hn ▸ A.lt_finrank_of_singularValues_pos hpos
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact lt_irrefl _ hj
  have hn0 : 0 < n := by omega
  have hε0 : 0 ≤ ε := by
    have h := hε (u ⟨0, hn0⟩)
    rw [u.norm_eq_one, mul_one] at h
    exact (norm_nonneg _).trans h
  rcases le_or_gt g (2 * ε) with hbig | hsmall
  · refine (gap_le_one _ _).trans ?_
    rw [le_div_iff₀ hg0, one_mul]
    exact hbig
  set s : Finset (Fin n) := {i | (i : ℕ) < j}
  have hs : ({i | (i : ℕ) < j} : Set (Fin n)) = ↑s := by
    ext i
    simp [s]
  set γ := A.singularValues (j - 1)
  set β := B.singularValues j
  have hγ_eq : γ = |μ ⟨j - 1, hj1⟩| := hA.singularValues_eq_abs hn u hu hμ ⟨j - 1, hj1⟩
  have hβ0 : 0 ≤ β := B.singularValues_nonneg j
  have hweyl : |β - A.singularValues j| ≤ ε := abs_singularValues_sub_le hε0 hε j
  have hβγ : g / 2 < γ - β := by
    have := (abs_le.mp hweyl).2
    linarith
  have hγ : ∀ x ∈ span 𝕜 (u '' {i | (i : ℕ) < j}), γ * ‖x‖ ≤ ‖A x‖ := by
    intro x hx
    refine u.mul_norm_le_norm_apply_of_apply_eq_smul hu (fun i hi => ?_) hx
    rw [RCLike.norm_ofReal, hγ_eq]
    exact hμ (Fin.mk_le_mk.mpr (by simp only [Set.mem_ofPred_eq] at hi; omega))
  have hβ : ∀ w ∈ (span 𝕜 (v '' {i | (i : ℕ) < j}))ᗮ, ‖B w‖ ≤ β * ‖w‖ := by
    intro w hw
    rw [v.orthogonal_span_image] at hw
    refine v.norm_apply_le_mul_norm_of_apply_eq_smul hv hβ0 (fun i hi => ?_) hw
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hi
    have hjn : j < n := lt_of_le_of_lt hi i.2
    have hβ_eq : β = |ν ⟨j, hjn⟩| := hB.singularValues_eq_abs hn v hv hν ⟨j, hjn⟩
    rw [RCLike.norm_ofReal, hβ_eq]
    exact hν (Fin.mk_le_mk.mpr hi)
  have hU := u.span_image_mem_invtSubmodule_of_apply_eq_smul hu {i | (i : ℕ) < j}
  have hW := hB.orthogonalComplement_mem_invtSubmodule
    (v.span_image_mem_invtSubmodule_of_apply_eq_smul hv {i | (i : ℕ) < j})
  have hdk := hB.gap_le_davisKahan hε0 hε hU hγ hW hβ hβ0 (by linarith) (by
    rw [orthogonal_orthogonal, hs, u.finrank_span_image, v.finrank_span_image])
  rw [gap_congr _ _ (orthogonal_orthogonal _)] at hdk
  refine hdk.trans ?_
  calc ε / (γ - β) ≤ ε / (g / 2) := div_le_div_of_nonneg_left hε0 (by positivity) hβγ.le
    _ = 2 * ε / g := by field_simp

end LinearMap.IsSymmetric
