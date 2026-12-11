/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Conjugation
import Numlib.Analysis.InnerProductSpace.Orthogonality.GramSchmidt
import Numlib.NumericalLinearAlgebra.Krylov.Hessenberg

/-!
# The Saunders process for complex-symmetric operators

Let $E$ be a vector space over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, let $C : E \to E$ be
conjugate-linear and $A : E \to E$ linear, and let $b \in E$. The map $T x = A(Cx)$ is
conjugate-linear; for matrices and entrywise conjugation it is $x \mapsto A \bar x$. The **Saunders
subspaces** are the $\mathbb{K}$-spans
$$\mathcal{S}_m(A, b) = \operatorname{span}\{b, Tb, \dots, T^{m-1} b\}
= \operatorname{span}\{b, A \bar b, A \bar A b, A \bar A A \bar b, \dots\},$$
and the **grade** of $b$ for the Saunders process is the dimension of their union. As for Krylov
subspaces, $\dim \mathcal{S}_m(A, b) = \min\{m, g\}$, where $g$ is the grade. The square
$T^2 = ACAC$ is linear ($A \bar A$ for matrices), and $\mathcal{S}_m(A, b)$ is the sum of the
Krylov subspaces $\mathcal{K}_{\lceil m/2 \rceil}(T^2, b)$ and
$\mathcal{K}_{\lfloor m/2 \rfloor}(T^2, Tb)$, which is direct for $m \le g$; this is (2.4) of
[liu2025obtaining].

On an inner product space, the **Saunders process** ([saunders1988two], [choi2013minimal],
Appendix A of [liu2025obtaining]) is the normalized Gram–Schmidt orthogonalization
$v_0, v_1, \dots$ of $b, Tb, T^2 b, \dots$, with the coefficients
$h_{ij} = \langle v_i, A(C v_j) \rangle$. When $C$ is a conjugation and $A$ is complex symmetric,
the array $(h_{ij})$ is symmetric and tridiagonal, with real nonnegative off-diagonal entries
$\beta_j = h_{j+1,j}$, and with $\alpha_j = h_{jj}$ the vectors satisfy the three-term recurrence
(A.2) of [liu2025obtaining]:
$$A(C v_{j+1}) = \beta_j v_j + \alpha_{j+1} v_{j+1} + \beta_{j+1} v_{j+2}.$$

## Main definitions

* `Krylov.saundersSubspace`: the Saunders subspace $\mathcal{S}_m(A, b)$.
* `Krylov.saundersFullSubspace`: the span of all $T^i b$.
* `Krylov.saundersGrade`: the grade, the dimension of the full Saunders space.
* `Saunders.vec`: the Saunders vectors $v_j$.
* `Saunders.coeff`, `Saunders.alpha`, `Saunders.beta`: the coefficients $h_{ij}$, $\alpha_j$ and
  $\beta_j$.

## Main results

* `Krylov.finrank_saundersSubspace`: $\dim \mathcal{S}_m(A, b) = \min\{m, g\}$.
* `Krylov.saundersSubspace_eq_of_saundersGrade_le`: $\mathcal{S}_m = \mathcal{S}_g$ for $m \ge g$.
* `Krylov.map_saundersSubspace_saundersGrade_le`: $\mathcal{S}_g$ is invariant under $T$.
* `Krylov.saundersSubspace_eq_sup`, `Krylov.disjoint_subspace_of_le_saundersGrade`: the even and
  odd parts, display (2.4) of [liu2025obtaining].
* `Krylov.map_saundersSubspace_of_semiconj`: an intertwining linear map carries Saunders subspaces
  onto Saunders subspaces.
* `Saunders.span_vec`, `Saunders.orthonormal`, `Saunders.vec_eq_zero_iff`: the Saunders vectors
  span the Saunders subspaces, are orthonormal below the grade, and vanish from the grade on.
* `Saunders.hessenbergRelation`: $A(C v_j) = \sum_{i \le j+1} h_{ij} v_i$.
* `Saunders.apply_conj_vec`: the three-term recurrence (A.2).
* `Saunders.beta_eq_zero_iff`: $\beta_j = 0$ if and only if $j + 1 \ge g$.

## Implementation notes

* The map $T$ is the semilinear map `A ∘ₛₗ C`, and $T^i b$ is the iterate `(A ∘ₛₗ C)^[i] b`. Since
  $T$ is not linear, `Krylov.subspace` does not apply to it; the Saunders subspaces are defined
  directly, following `Numlib.NumericalLinearAlgebra.Krylov.Subspace`.
* Indices start at $0$, as in `Numlib.NumericalLinearAlgebra.Krylov.Arnoldi`: the vector $v_j$ of
  [liu2025obtaining] is `Saunders.vec C A b (j - 1)`, and its $\beta_{j+1}$ is
  `Saunders.beta C A b (j - 1)`.
* The definitions take any conjugate-linear $C$ and linear $A$. The hypotheses that $C$ is a
  conjugation and $A$ complex symmetric (`Numlib.Analysis.InnerProductSpace.Conjugation`) appear
  only in the results on the coefficients.
-/

open Module

variable {𝕜 E : Type*} [RCLike 𝕜]

namespace Krylov

section Subspace

variable [AddCommGroup E] [Module 𝕜 E] (C : E →ₗ⋆[𝕜] E) (A : E →ₗ[𝕜] E) (b : E)

/-- Let $C : E \to E$ be conjugate-linear, $A : E \to E$ linear and $b \in E$, and let
$T x = A(Cx)$. The $m$-th **Saunders subspace** is
$$\mathcal{S}_m(A, b) = \operatorname{span}_{\mathbb{K}}\{b, Tb, \dots, T^{m-1} b\}.$$
For matrices and entrywise conjugation, $T x = A \bar x$, and this is the Saunders subspace (2.4)
of [liu2025obtaining].

The map $T$ is the semilinear map `A ∘ₛₗ C`. For $m = 0$ the span is $0$. -/
def saundersSubspace (m : ℕ) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (Set.range fun i : Fin m => (A ∘ₛₗ C)^[i] b)

/-- The **full Saunders space** $\operatorname{span}_{\mathbb{K}}\{T^i b : i \in \mathbb{N}\}$,
where $T x = A(Cx)$. It is the union of the Saunders subspaces. -/
def saundersFullSubspace : Submodule 𝕜 E :=
  Submodule.span 𝕜 (Set.range fun i : ℕ => (A ∘ₛₗ C)^[i] b)

/-- The **grade** of $b$ for the Saunders process: the dimension of the full Saunders space.

If the full Saunders space is finite-dimensional, then
$\dim \mathcal{S}_m(A, b) = \min\{m, g\}$ (`Krylov.finrank_saundersSubspace`), the Saunders
subspaces are constant from step $g$ on (`Krylov.saundersSubspace_eq_of_saundersGrade_le`), and
$\mathcal{S}_g(A, b)$ is invariant under $T x = A(Cx)$
(`Krylov.map_saundersSubspace_saundersGrade_le`). This is the grade of Definition 1.2 of
[liu2025obtaining] in the complex-symmetric case.

The grade is `Module.finrank`, so it is $0$ when the full Saunders space is
infinite-dimensional. -/
noncomputable def saundersGrade : ℕ := finrank 𝕜 (saundersFullSubspace C A b)

instance (m : ℕ) : Module.Finite 𝕜 (saundersSubspace C A b m) :=
  Module.Finite.span_of_finite 𝕜 (Set.finite_range _)

/-- The next Saunders vector is $T^{i+1} b = A(C(T^i b))$. -/
theorem iterate_succ_apply (i : ℕ) :
    (A ∘ₛₗ C)^[i + 1] b = A (C ((A ∘ₛₗ C)^[i] b)) :=
  Function.iterate_succ_apply' _ _ _

/-- The Saunders subspace of step $0$ is $0$. -/
@[simp]
theorem saundersSubspace_zero : saundersSubspace C A b 0 = ⊥ := by
  simp [saundersSubspace]

/-- The Saunders subspace of step $1$ is the line through $b$. -/
theorem saundersSubspace_one : saundersSubspace C A b 1 = 𝕜 ∙ b := by
  simp [saundersSubspace, Set.range_unique]

/-- If $i < m$, then $T^i b \in \mathcal{S}_m(A, b)$. -/
theorem iterate_mem_saundersSubspace {i m : ℕ} (h : i < m) :
    (A ∘ₛₗ C)^[i] b ∈ saundersSubspace C A b m :=
  Submodule.subset_span ⟨⟨i, h⟩, rfl⟩

/-- The Saunders subspace $\mathcal{S}_m(A, b)$ is the span of the image of
$\{i \in \mathbb{N} : i < m\}$ under $i \mapsto T^i b$. -/
theorem saundersSubspace_eq_span_image_Iio (m : ℕ) :
    saundersSubspace C A b m = Submodule.span 𝕜 ((fun i : ℕ => (A ∘ₛₗ C)^[i] b) '' Set.Iio m) := by
  rw [saundersSubspace]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_image, Set.mem_Iio, Fin.exists_iff]
  tauto

/-- The Saunders subspaces increase with $m$. -/
theorem saundersSubspace_mono : Monotone (saundersSubspace C A b) := by
  intro m n h
  simp only [saundersSubspace_eq_span_image_Iio]
  exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

/-- Every Saunders subspace lies in the full Saunders space. -/
theorem saundersSubspace_le_saundersFullSubspace (m : ℕ) :
    saundersSubspace C A b m ≤ saundersFullSubspace C A b :=
  Submodule.span_mono <| by rintro _ ⟨i, rfl⟩; exact ⟨(i : ℕ), rfl⟩

/-- The map $T x = A(Cx)$ carries $\mathcal{S}_m(A, b)$ into $\mathcal{S}_{m+1}(A, b)$. -/
theorem map_saundersSubspace_le (m : ℕ) :
    (saundersSubspace C A b m).map (A ∘ₛₗ C) ≤ saundersSubspace C A b (m + 1) := by
  rw [saundersSubspace, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  have h : (A ∘ₛₗ C) ((A ∘ₛₗ C)^[i] b) = (A ∘ₛₗ C)^[(i : ℕ) + 1] b :=
    (Function.iterate_succ_apply' _ _ _).symm
  rw [SetLike.mem_coe, h]
  exact iterate_mem_saundersSubspace C A b (Nat.succ_lt_succ i.2)

/-- If $x \in \mathcal{S}_m(A, b)$, then $A(Cx) \in \mathcal{S}_{m+1}(A, b)$. -/
theorem apply_mem_saundersSubspace {x : E} {m : ℕ} (hx : x ∈ saundersSubspace C A b m) :
    A (C x) ∈ saundersSubspace C A b (m + 1) :=
  map_saundersSubspace_le C A b m ⟨x, hx, rfl⟩

/-- The Saunders subspaces stop growing at step $m$ exactly when $T^m b \in \mathcal{S}_m(A, b)$:
$$\mathcal{S}_{m+1}(A, b) = \mathcal{S}_m(A, b) \iff T^m b \in \mathcal{S}_m(A, b).$$
-/
theorem saundersSubspace_succ_eq_iff (m : ℕ) :
    saundersSubspace C A b (m + 1) = saundersSubspace C A b m ↔
      (A ∘ₛₗ C)^[m] b ∈ saundersSubspace C A b m := by
  constructor
  · intro h
    rw [← h]
    exact iterate_mem_saundersSubspace C A b m.lt_succ_self
  · intro h
    refine le_antisymm ?_ (saundersSubspace_mono C A b m.le_succ)
    rw [saundersSubspace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 i.2) with hi | hi
    · exact iterate_mem_saundersSubspace C A b hi
    · rw [SetLike.mem_coe]
      change (A ∘ₛₗ C)^[(i : ℕ)] b ∈ saundersSubspace C A b m
      rw [hi]
      exact h

/-- If $T^n b \in \mathcal{S}_n(A, b)$ and $n \le m$, then $T^m b \in \mathcal{S}_m(A, b)$, and
$\mathcal{S}_m(A, b) = \mathcal{S}_n(A, b)$: once the sequence closes up, it stays closed. -/
theorem iterate_mem_and_saundersSubspace_eq {n : ℕ}
    (h : (A ∘ₛₗ C)^[n] b ∈ saundersSubspace C A b n) {m : ℕ} (hm : n ≤ m) :
    (A ∘ₛₗ C)^[m] b ∈ saundersSubspace C A b m ∧
      saundersSubspace C A b m = saundersSubspace C A b n := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨h, rfl⟩
  | succ m hm ih =>
    have hS : saundersSubspace C A b (m + 1) = saundersSubspace C A b m :=
      (saundersSubspace_succ_eq_iff C A b m).2 ih.1
    refine ⟨?_, hS.trans ih.2⟩
    rw [hS, iterate_succ_apply]
    exact hS ▸ apply_mem_saundersSubspace C A b ih.1

/-- If $T^n b \in \mathcal{S}_n(A, b)$, then the Saunders subspaces are constant from step $n$ on,
and $\mathcal{S}_n(A, b)$ is the full Saunders space. -/
theorem saundersFullSubspace_eq_of_iterate_mem {n : ℕ}
    (h : (A ∘ₛₗ C)^[n] b ∈ saundersSubspace C A b n) :
    saundersFullSubspace C A b = saundersSubspace C A b n := by
  refine le_antisymm ?_ (saundersSubspace_le_saundersFullSubspace C A b n)
  rw [saundersFullSubspace, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rcases lt_or_ge i n with hi | hi
  · exact iterate_mem_saundersSubspace C A b hi
  · have := iterate_mem_and_saundersSubspace_eq C A b h hi
    exact this.2 ▸ this.1

/-- The vectors $b, Tb, \dots, T^{m-1} b$ are linearly independent if and only if
$T^k b \notin \mathcal{S}_k(A, b)$ for every $k < m$. -/
theorem linearIndependent_iff_forall_iterate_notMem {m : ℕ} :
    LinearIndependent 𝕜 (fun i : Fin m => (A ∘ₛₗ C)^[i] b) ↔
      ∀ k < m, (A ∘ₛₗ C)^[k] b ∉ saundersSubspace C A b k := by
  induction m with
  | zero => exact iff_of_true linearIndependent_empty_type (by simp)
  | succ m ih =>
    have hinit : Fin.init (fun i : Fin (m + 1) => (A ∘ₛₗ C)^[i] b)
        = fun i : Fin m => (A ∘ₛₗ C)^[i] b := rfl
    rw [linearIndependent_finSucc', hinit, ih]
    constructor
    · rintro ⟨h₁, h₂⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
      · exact h₁ k hk'
      · exact h₂
    · intro h
      exact ⟨fun k hk => h k (hk.trans m.lt_succ_self), h m m.lt_succ_self⟩

/-- The full Saunders space is finite-dimensional if and only if $T^m b \in \mathcal{S}_m(A, b)$
for some $m$. -/
theorem finiteDimensional_saundersFullSubspace_iff :
    FiniteDimensional 𝕜 (saundersFullSubspace C A b) ↔
      ∃ m, (A ∘ₛₗ C)^[m] b ∈ saundersSubspace C A b m := by
  constructor
  · intro h
    by_contra hc
    have hc' : ∀ m, (A ∘ₛₗ C)^[m] b ∉ saundersSubspace C A b m := fun m hm => hc ⟨m, hm⟩
    set n := finrank 𝕜 (saundersFullSubspace C A b) with hn
    have hli : LinearIndependent 𝕜 (fun i : Fin (n + 1) => (A ∘ₛₗ C)^[i] b) :=
      (linearIndependent_iff_forall_iterate_notMem C A b).2 fun k _ => hc' k
    have h₁ : finrank 𝕜 (saundersSubspace C A b (n + 1)) = n + 1 := by
      rw [saundersSubspace]
      simpa using finrank_span_eq_card hli
    have h₂ : finrank 𝕜 (saundersSubspace C A b (n + 1)) ≤ n :=
      hn ▸ Submodule.finrank_mono (saundersSubspace_le_saundersFullSubspace C A b (n + 1))
    omega
  · rintro ⟨m, hm⟩
    rw [saundersFullSubspace_eq_of_iterate_mem C A b hm]
    infer_instance

section FiniteGrade

variable [FiniteDimensional 𝕜 (saundersFullSubspace C A b)]

/-- If the full Saunders space is finite-dimensional, the grade is the least $m$ with
$T^m b \in \mathcal{S}_m(A, b)$. -/
theorem saundersGrade_eq_sInf :
    saundersGrade C A b = sInf {m | (A ∘ₛₗ C)^[m] b ∈ saundersSubspace C A b m} := by
  set n := sInf {m | (A ∘ₛₗ C)^[m] b ∈ saundersSubspace C A b m} with hn
  have hne := (finiteDimensional_saundersFullSubspace_iff C A b).1 ‹_›
  have hmem : (A ∘ₛₗ C)^[n] b ∈ saundersSubspace C A b n :=
    Nat.sInf_mem (s := {m | (A ∘ₛₗ C)^[m] b ∈ saundersSubspace C A b m}) hne
  have hli : LinearIndependent 𝕜 (fun i : Fin n => (A ∘ₛₗ C)^[i] b) :=
    (linearIndependent_iff_forall_iterate_notMem C A b).2 fun k hk =>
      Nat.notMem_of_lt_sInf (hn ▸ hk)
  rw [saundersGrade, saundersFullSubspace_eq_of_iterate_mem C A b hmem, saundersSubspace]
  simpa using finrank_span_eq_card hli

/-- If the full Saunders space is finite-dimensional, then for every $m$,
$$g \le m \iff T^m b \in \mathcal{S}_m(A, b),$$
where $g$ is the grade. -/
theorem saundersGrade_le_iff {m : ℕ} :
    saundersGrade C A b ≤ m ↔ (A ∘ₛₗ C)^[m] b ∈ saundersSubspace C A b m := by
  have hne := (finiteDimensional_saundersFullSubspace_iff C A b).1 ‹_›
  have hg : (A ∘ₛₗ C)^[saundersGrade C A b] b ∈ saundersSubspace C A b (saundersGrade C A b) := by
    rw [saundersGrade_eq_sInf]
    exact Nat.sInf_mem (s := {m | (A ∘ₛₗ C)^[m] b ∈ saundersSubspace C A b m}) hne
  exact ⟨fun h => (iterate_mem_and_saundersSubspace_eq C A b hg h).1, fun h => by
    rw [saundersGrade_eq_sInf]; exact Nat.sInf_le h⟩

/-- If the full Saunders space is finite-dimensional and $m \ge g$, the grade, then
$\mathcal{S}_m(A, b) = \mathcal{S}_g(A, b)$. -/
theorem saundersSubspace_eq_of_saundersGrade_le {m : ℕ} (h : saundersGrade C A b ≤ m) :
    saundersSubspace C A b m = saundersSubspace C A b (saundersGrade C A b) :=
  (iterate_mem_and_saundersSubspace_eq C A b ((saundersGrade_le_iff C A b).1 le_rfl) h).2

/-- If the full Saunders space is finite-dimensional, then $\mathcal{S}_g(A, b)$ is the full
Saunders space, where $g$ is the grade. -/
theorem saundersSubspace_saundersGrade_eq :
    saundersSubspace C A b (saundersGrade C A b) = saundersFullSubspace C A b :=
  (saundersFullSubspace_eq_of_iterate_mem C A b ((saundersGrade_le_iff C A b).1 le_rfl)).symm

/-- If the full Saunders space is finite-dimensional, then $\mathcal{S}_g(A, b)$ is invariant under
$T x = A(Cx)$, where $g$ is the grade. -/
theorem map_saundersSubspace_saundersGrade_le :
    (saundersSubspace C A b (saundersGrade C A b)).map (A ∘ₛₗ C) ≤
      saundersSubspace C A b (saundersGrade C A b) := by
  have h := (saundersSubspace_succ_eq_iff C A b _).2 ((saundersGrade_le_iff C A b).1 le_rfl)
  have h' := map_saundersSubspace_le C A b (saundersGrade C A b)
  rwa [h] at h'

/-- If the full Saunders space is finite-dimensional and $m$ is at most the grade, then
$b, Tb, \dots, T^{m-1} b$ are linearly independent. -/
theorem linearIndependent_of_le_saundersGrade {m : ℕ} (h : m ≤ saundersGrade C A b) :
    LinearIndependent 𝕜 (fun i : Fin m => (A ∘ₛₗ C)^[i] b) :=
  (linearIndependent_iff_forall_iterate_notMem C A b).2 fun _ hk hmem =>
    absurd ((saundersGrade_le_iff C A b).2 hmem) (not_le.2 (hk.trans_le h))

/-- Let the full Saunders space be finite-dimensional, with grade $g$. Then for every $m$,
$$\dim \mathcal{S}_m(A, b) = \min\{m, g\}.$$
This is the defining property of the grade in Definition 1.2 of [liu2025obtaining]. -/
theorem finrank_saundersSubspace (m : ℕ) :
    finrank 𝕜 (saundersSubspace C A b m) = min m (saundersGrade C A b) := by
  rcases le_total m (saundersGrade C A b) with h | h
  · rw [min_eq_left h, saundersSubspace]
    simpa using finrank_span_eq_card (linearIndependent_of_le_saundersGrade C A b h)
  · rw [min_eq_right h, saundersSubspace_eq_of_saundersGrade_le C A b h, saundersSubspace]
    simpa using finrank_span_eq_card (linearIndependent_of_le_saundersGrade C A b le_rfl)

end FiniteGrade

/-! ### The even and odd parts -/

/-- The square $T^2 = ACAC$ is linear, and $(T^2)^i x = T^{2i} x$. -/
theorem pow_comp_apply_eq_iterate (i : ℕ) (x : E) :
    ((((A ∘ₛₗ C) ∘ₛₗ (A ∘ₛₗ C) : E →ₗ[𝕜] E)) ^ i) x = (A ∘ₛₗ C)^[2 * i] x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih, show 2 * (i + 1) = 2 + 2 * i by ring,
      Function.iterate_add_apply]
    rfl

/-- **Display (2.4)** of [liu2025obtaining]. Let $T x = A(Cx)$, so that $T^2 = ACAC$ is linear
($A \bar A$ for matrices). For every $m$,
$$\mathcal{S}_m(A, b) = \mathcal{K}_{\lceil m/2 \rceil}(T^2, b)
  + \mathcal{K}_{\lfloor m/2 \rfloor}(T^2, Tb).$$

The linear map $T^2$ is `(A ∘ₛₗ C) ∘ₛₗ (A ∘ₛₗ C)`. The index $\lceil m/2 \rceil$ is the natural
number division `(m + 1) / 2`. The
sum is direct when $m$ is at most the grade (`Krylov.disjoint_subspace_of_le_saundersGrade`); the
paper writes $\oplus$ for every $m$. -/
theorem saundersSubspace_eq_sup (m : ℕ) :
    saundersSubspace C A b m =
      subspace ((A ∘ₛₗ C) ∘ₛₗ (A ∘ₛₗ C)) b ((m + 1) / 2) ⊔
        subspace ((A ∘ₛₗ C) ∘ₛₗ (A ∘ₛₗ C)) ((A ∘ₛₗ C) b) (m / 2) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [saundersSubspace_eq_span_image_Iio, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    simp only [Set.mem_Iio] at hj
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    · refine Submodule.mem_sup_left ?_
      dsimp only
      rw [← pow_comp_apply_eq_iterate]
      exact pow_apply_mem_subspace _ _ (by omega)
    · refine Submodule.mem_sup_right ?_
      dsimp only
      rw [Function.iterate_succ_apply, ← pow_comp_apply_eq_iterate]
      exact pow_apply_mem_subspace _ _ (by omega)
  · rw [subspace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, pow_comp_apply_eq_iterate]
    exact iterate_mem_saundersSubspace C A b (by omega)
  · rw [subspace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, pow_comp_apply_eq_iterate, ← Function.iterate_succ_apply]
    exact iterate_mem_saundersSubspace C A b (by omega)

/-- **Display (2.4)** of [liu2025obtaining], directness. If the full Saunders space is
finite-dimensional and $m$ is at most the grade, then the two Krylov subspaces of
`Krylov.saundersSubspace_eq_sup` intersect in $0$:
$$\mathcal{K}_{\lceil m/2 \rceil}(T^2, b) \cap \mathcal{K}_{\lfloor m/2 \rfloor}(T^2, Tb) = 0.$$

For $m$ above the grade the sum need not be direct: for $A = I$ on $\mathbb{C}^n$ and a real
vector $b \ne 0$, both subspaces are $\mathbb{C} b$ as soon as $m \ge 2$. -/
theorem disjoint_subspace_of_le_saundersGrade [FiniteDimensional 𝕜 (saundersFullSubspace C A b)]
    {m : ℕ} (hm : m ≤ saundersGrade C A b) :
    Disjoint (subspace ((A ∘ₛₗ C) ∘ₛₗ (A ∘ₛₗ C)) b ((m + 1) / 2))
      (subspace ((A ∘ₛₗ C) ∘ₛₗ (A ∘ₛₗ C)) ((A ∘ₛₗ C) b) (m / 2)) := by
  set K₁ := subspace ((A ∘ₛₗ C) ∘ₛₗ (A ∘ₛₗ C)) b ((m + 1) / 2)
  set K₂ := subspace ((A ∘ₛₗ C) ∘ₛₗ (A ∘ₛₗ C)) ((A ∘ₛₗ C) b) (m / 2)
  have h₁ : finrank 𝕜 K₁ ≤ (m + 1) / 2 := by
    have := finrank_range_le_card (R := 𝕜)
      (fun i : Fin ((m + 1) / 2) => (((A ∘ₛₗ C) ∘ₛₗ (A ∘ₛₗ C) : E →ₗ[𝕜] E) ^ (i : ℕ)) b)
    rwa [Fintype.card_fin] at this
  have h₂ : finrank 𝕜 K₂ ≤ m / 2 := by
    have := finrank_range_le_card (R := 𝕜)
      (fun i : Fin (m / 2) =>
        (((A ∘ₛₗ C) ∘ₛₗ (A ∘ₛₗ C) : E →ₗ[𝕜] E) ^ (i : ℕ)) ((A ∘ₛₗ C) b))
    rwa [Fintype.card_fin] at this
  have hsup : finrank 𝕜 ↥(K₁ ⊔ K₂) = m := by
    rw [← saundersSubspace_eq_sup, finrank_saundersSubspace, min_eq_left hm]
  have h := Submodule.finrank_sup_add_finrank_inf_eq K₁ K₂
  rw [disjoint_iff, ← Submodule.finrank_eq_zero]
  omega

/-! ### Saunders subspaces under an intertwining map -/

/-- Let $C$, $C'$ be conjugate-linear and $A$, $A'$ linear on $E$ and $E'$, and let
$N : E' \to E$ be a linear map that intertwines $T' x = A'(C' x)$ and $T x = A(Cx)$:
$$N(A'(C' x)) = A(C(N x)) \qquad (x \in E').$$
Then $N$ carries the Saunders subspaces onto Saunders subspaces:
$$N \mathcal{S}_m(A', b') = \mathcal{S}_m(A, N b') \qquad (b' \in E',\ m \in \mathbb{N}).$$

This is the semilinear analogue of `Krylov.map_subspace_of_semiconj`, and the abstract form of
Lemma B.1 of [liu2025obtaining]. -/
theorem map_saundersSubspace_of_semiconj {E' : Type*} [AddCommGroup E'] [Module 𝕜 E']
    {C' : E' →ₗ⋆[𝕜] E'} {A' : E' →ₗ[𝕜] E'} {N : E' →ₗ[𝕜] E}
    (h : ∀ x, N (A' (C' x)) = A (C (N x))) (b' : E') (m : ℕ) :
    (saundersSubspace C' A' b' m).map N = saundersSubspace C A (N b') m := by
  have hsc : Function.Semiconj N (A' ∘ₛₗ C') (A ∘ₛₗ C) := fun x => h x
  rw [saundersSubspace, saundersSubspace, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i
  exact hsc.iterate_right i b'

/-! ### The first vector and the next step -/

/-- If $m > 0$, then $b \in \mathcal{S}_m(A, b)$. -/
theorem self_mem_saundersSubspace {m : ℕ} (hm : 0 < m) : b ∈ saundersSubspace C A b m :=
  iterate_mem_saundersSubspace C A b (i := 0) hm

/-- The next Saunders subspace is spanned by $b$ and the image of the current one under
$T x = A(Cx)$:
$$\mathcal{S}_{m+1}(A, b) = \mathbb{K} b + T\,\mathcal{S}_m(A, b).$$
The image $T\,\mathcal{S}_m(A, b)$ is `((saundersSubspace C A b m).map C).map A`. -/
theorem saundersSubspace_succ_eq_sup_map (m : ℕ) :
    saundersSubspace C A b (m + 1) = (𝕜 ∙ b) ⊔ ((saundersSubspace C A b m).map C).map A := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [saundersSubspace_eq_span_image_Iio, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rcases j with _ | j
    · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self b)
    · refine Submodule.mem_sup_right ?_
      change (A ∘ₛₗ C)^[j + 1] b ∈ _
      rw [iterate_succ_apply]
      exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem
        (iterate_mem_saundersSubspace C A b (by simpa using hj)))
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact self_mem_saundersSubspace C A b m.succ_pos
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact apply_mem_saundersSubspace C A b hy

/-- If the full Saunders space is finite-dimensional and $b \ne 0$, then the grade is positive. -/
theorem saundersGrade_pos_of_ne_zero [FiniteDimensional 𝕜 (saundersFullSubspace C A b)]
    (hb : b ≠ 0) : 0 < saundersGrade C A b := by
  have h := finrank_saundersSubspace C A b 1
  rw [saundersSubspace_one, finrank_span_singleton hb] at h
  omega

end Subspace

end Krylov

/-! ### The Saunders process -/

namespace Saunders

open Krylov

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The **Saunders vectors** $v_0, v_1, \dots$: the normalized Gram–Schmidt orthogonalization of
the sequence $b, Tb, T^2 b, \dots$, where $T x = A(Cx)$. Thus $v_j = u_j / \|u_j\|$, where $u_j$ is
the component of $T^j b$ orthogonal to $\mathcal{S}_j(A, b)$, and $v_j = 0$ if $u_j = 0$. This is
the Saunders process of Appendix A of [liu2025obtaining].

The definition is `InnerProductSpace.gramSchmidtNormed` of $i \mapsto T^i b$. Indices start at
$0$: the vector $v_j$ of [liu2025obtaining] is `Saunders.vec C A b (j - 1)`. -/
noncomputable def vec (C : E →ₗ⋆[𝕜] E) (A : E →ₗ[𝕜] E) (b : E) : ℕ → E :=
  InnerProductSpace.gramSchmidtNormed 𝕜 fun i : ℕ => (A ∘ₛₗ C)^[i] b

/-- The first Saunders vector is $v_0 = b / \|b\|$, and $v_0 = 0$ if $b = 0$. -/
theorem vec_zero (C : E →ₗ⋆[𝕜] E) (A : E →ₗ[𝕜] E) (b : E) :
    vec C A b 0 = (‖b‖ : 𝕜)⁻¹ • b := by
  have h : InnerProductSpace.gramSchmidt 𝕜 (fun i : ℕ => (A ∘ₛₗ C)^[i] b) 0 = b :=
    InnerProductSpace.gramSchmidt_bot 𝕜 _
  rw [vec, InnerProductSpace.gramSchmidtNormed, h]

/-- The right-hand side is $b = \|b\| v_0$. -/
theorem eq_norm_smul_vec_zero (C : E →ₗ⋆[𝕜] E) (A : E →ₗ[𝕜] E) (b : E) :
    b = (‖b‖ : 𝕜) • vec C A b 0 := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · rw [vec_zero, smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hb)),
      one_smul]

/-- The **Saunders coefficients** $h_{ij} = \langle v_i, A(C v_j) \rangle$. -/
noncomputable def coeff (C : E →ₗ⋆[𝕜] E) (A : E →ₗ[𝕜] E) (b : E) (i j : ℕ) : 𝕜 :=
  inner 𝕜 (vec C A b i) (A (C (vec C A b j)))

/-- The **diagonal Saunders coefficient** $\alpha_j = h_{jj} = \langle v_j, A(C v_j) \rangle$. It is
complex in general. -/
noncomputable def alpha (C : E →ₗ⋆[𝕜] E) (A : E →ₗ[𝕜] E) (b : E) (j : ℕ) : 𝕜 := coeff C A b j j

/-- The **off-diagonal Saunders coefficient** $\beta_j = \operatorname{Re} h_{j+1,j}$. The number
$h_{j+1,j}$ is real and nonnegative for every $C$ and $A$ (`Saunders.coe_beta`,
`Saunders.beta_nonneg`), so $\beta_j = h_{j+1,j}$. -/
noncomputable def beta (C : E →ₗ⋆[𝕜] E) (A : E →ₗ[𝕜] E) (b : E) (j : ℕ) : ℝ :=
  RCLike.re (coeff C A b (j + 1) j)

variable (C : E →ₗ⋆[𝕜] E) (A : E →ₗ[𝕜] E) (b : E)

/-- The unnormalized Gram–Schmidt vectors $u_j$ of $b, Tb, T^2 b, \dots$. -/
private noncomputable def gs : ℕ → E :=
  InnerProductSpace.gramSchmidt 𝕜 fun i : ℕ => (A ∘ₛₗ C)^[i] b

private theorem vec_eq_smul_gs (j : ℕ) : vec C A b j = (‖gs C A b j‖ : 𝕜)⁻¹ • gs C A b j := rfl

private theorem span_gs (m : ℕ) :
    Submodule.span 𝕜 (gs C A b '' Set.Iio m) = saundersSubspace C A b m := by
  rw [saundersSubspace_eq_span_image_Iio]
  exact InnerProductSpace.span_gramSchmidt_Iio 𝕜 _ m

private theorem sub_gs_mem (j : ℕ) :
    (A ∘ₛₗ C)^[j] b - gs C A b j ∈ saundersSubspace C A b j := by
  rw [saundersSubspace_eq_span_image_Iio]
  exact InnerProductSpace.sub_gramSchmidt_mem_span _ j

private theorem gs_mem_orthogonal (j : ℕ) : gs C A b j ∈ (saundersSubspace C A b j)ᗮ := by
  rw [saundersSubspace_eq_span_image_Iio]
  exact InnerProductSpace.gramSchmidt_mem_orthogonal _ j

private theorem gs_eq_zero_iff (j : ℕ) :
    gs C A b j = 0 ↔ (A ∘ₛₗ C)^[j] b ∈ saundersSubspace C A b j := by
  constructor
  · intro h
    simpa [h] using sub_gs_mem C A b j
  · intro h
    have hmem : gs C A b j ∈ saundersSubspace C A b j := by
      simpa using Submodule.sub_mem _ h (sub_gs_mem C A b j)
    exact Submodule.inf_orthogonal_eq_bot _ |>.le ⟨hmem, gs_mem_orthogonal C A b j⟩ |>
      (Submodule.mem_bot 𝕜).1

/-- The Saunders vectors span the Saunders subspaces:
$$\operatorname{span}\{v_0, \dots, v_{m-1}\} = \mathcal{S}_m(A, b).$$

With `Saunders.orthonormal` and `Saunders.vec_eq_zero_iff`: the vectors $v_j$ with $j$ below the
grade are orthonormal, and $v_j = 0$ exactly when $j$ is at least the grade. -/
theorem span_vec (m : ℕ) :
    Submodule.span 𝕜 (vec C A b '' Set.Iio m) = saundersSubspace C A b m := by
  rw [vec, InnerProductSpace.span_gramSchmidtNormed]
  exact span_gs C A b m

/-- The Saunders vector $v_j$ lies in $\mathcal{S}_{j+1}(A, b)$. -/
theorem vec_mem_saundersSubspace (j : ℕ) : vec C A b j ∈ saundersSubspace C A b (j + 1) := by
  rw [← span_vec]
  exact Submodule.subset_span ⟨j, j.lt_succ_self, rfl⟩

/-- The Saunders vector $v_j$ lies in $\mathcal{S}_m(A, b)$ for $j < m$. -/
theorem vec_mem_saundersSubspace_of_lt {j m : ℕ} (h : j < m) :
    vec C A b j ∈ saundersSubspace C A b m :=
  saundersSubspace_mono C A b h (vec_mem_saundersSubspace C A b j)

/-- The Saunders vector $v_j$ is orthogonal to $\mathcal{S}_j(A, b)$. -/
theorem vec_mem_orthogonal (j : ℕ) : vec C A b j ∈ (saundersSubspace C A b j)ᗮ := by
  rw [vec_eq_smul_gs]
  exact Submodule.smul_mem _ _ (gs_mem_orthogonal C A b j)

/-- Distinct Saunders vectors are orthogonal. -/
theorem inner_vec_eq_zero {i j : ℕ} (h : i ≠ j) : inner 𝕜 (vec C A b i) (vec C A b j) = 0 :=
  InnerProductSpace.inner_gramSchmidtNormed_eq_zero _ h

/-- A Saunders vector that is not $0$ has norm $1$. -/
theorem norm_vec_eq_one_of_ne_zero {j : ℕ} (h : vec C A b j ≠ 0) : ‖vec C A b j‖ = 1 :=
  InnerProductSpace.gramSchmidtNormed_unit_length' h

section FiniteGrade

variable [FiniteDimensional 𝕜 (saundersFullSubspace C A b)]

/-- If the full Saunders space is finite-dimensional, then $v_j = 0$ if and only if $j$ is at least
the grade $g$: the Saunders process breaks down exactly at the grade. -/
theorem vec_eq_zero_iff (j : ℕ) : vec C A b j = 0 ↔ saundersGrade C A b ≤ j := by
  rw [saundersGrade_le_iff, ← gs_eq_zero_iff, vec_eq_smul_gs, smul_eq_zero, inv_eq_zero,
    RCLike.ofReal_eq_zero, norm_eq_zero, or_self]

/-- If the full Saunders space is finite-dimensional and $j$ is less than the grade, then
$\|v_j\| = 1$. -/
theorem norm_vec_eq_one_of_lt_saundersGrade {j : ℕ} (h : j < saundersGrade C A b) :
    ‖vec C A b j‖ = 1 :=
  norm_vec_eq_one_of_ne_zero C A b fun hz => absurd ((vec_eq_zero_iff C A b j).1 hz) (not_le.2 h)

/-- If the full Saunders space is finite-dimensional, with grade $g$, then $v_0, \dots, v_{g-1}$ is
an orthonormal family. -/
theorem orthonormal : Orthonormal 𝕜 (fun i : Fin (saundersGrade C A b) => vec C A b i) :=
  ⟨fun i => norm_vec_eq_one_of_lt_saundersGrade C A b i.2,
    fun _ _ hij => inner_vec_eq_zero C A b fun h => hij (Fin.val_injective h)⟩

end FiniteGrade

/-! ### The coefficients -/

/-- The image $A(C v_j)$ lies in $\mathcal{S}_{j+2}(A, b)$. -/
theorem apply_conj_vec_mem (j : ℕ) : A (C (vec C A b j)) ∈ saundersSubspace C A b (j + 2) :=
  apply_mem_saundersSubspace C A b (vec_mem_saundersSubspace C A b j)

/-- Every $x \in \mathcal{S}_m(A, b)$ is its own expansion in the Saunders vectors:
$x = \sum_{i < m} \langle v_i, x \rangle v_i$. -/
theorem eq_sum_inner_smul_vec {x : E} {m : ℕ} (hx : x ∈ saundersSubspace C A b m) :
    x = ∑ i ∈ Finset.range m, inner 𝕜 (vec C A b i) x • vec C A b i := by
  rw [← span_vec] at hx
  exact InnerProductSpace.eq_sum_inner_smul_gramSchmidtNormed _ hx

/-- The coefficients vanish below the subdiagonal: $h_{ij} = 0$ for $i > j + 1$. -/
theorem coeff_eq_zero_of_lt {i j : ℕ} (h : j + 1 < i) : coeff C A b i j = 0 :=
  Submodule.inner_right_of_mem_orthogonal
    (saundersSubspace_mono C A b (by omega : j + 2 ≤ i) (apply_conj_vec_mem C A b j))
    (vec_mem_orthogonal C A b i) |> fun h' => by rw [coeff, inner_eq_zero_symm]; exact h'

/-- The **Saunders relation**: for every $j$,
$$A(C v_j) = \sum_{i=0}^{j+1} h_{ij} v_i,$$
and $h_{ij} = 0$ for $i > j + 1$. This is the relation $A \bar V_t = V_{t+1} \hat T_t$ of
Appendix A of [liu2025obtaining], as a two-family Hessenberg relation with $z_j = C v_j$; it holds
for every conjugate-linear $C$ and every linear $A$. -/
theorem hessenbergRelation :
    HessenbergRelation₂ A (fun j => C (vec C A b j)) (vec C A b) (coeff C A b) where
  apply_eq j := eq_sum_inner_smul_vec C A b (apply_conj_vec_mem C A b j)
  eq_zero_of_lt _ _ h := coeff_eq_zero_of_lt C A b h

/-- The subdiagonal coefficient is a nonnegative real number:
$h_{j+1,j} = \|u_{j+1}\| / \|u_j\|$, where $u_j$ are the unnormalized Gram–Schmidt vectors. -/
private theorem coeff_succ_self_eq (j : ℕ) :
    coeff C A b (j + 1) j = ((‖gs C A b (j + 1)‖ / ‖gs C A b j‖ : ℝ) : 𝕜) := by
  have hT : A (C (vec C A b j)) = (‖gs C A b j‖⁻¹ : 𝕜) • (A ∘ₛₗ C)^[j + 1] b -
      (‖gs C A b j‖⁻¹ : 𝕜) • A (C ((A ∘ₛₗ C)^[j] b - gs C A b j)) := by
    rw [vec_eq_smul_gs, ← smul_sub, iterate_succ_apply, ← map_sub, ← map_sub, sub_sub_cancel,
      LinearMap.map_smulₛₗ, map_smul, RCLike.conj_inv, RCLike.conj_ofReal]
  have hperp : inner 𝕜 (vec C A b (j + 1)) (A (C ((A ∘ₛₗ C)^[j] b - gs C A b j))) = 0 := by
    rw [inner_eq_zero_symm]
    exact Submodule.inner_right_of_mem_orthogonal
      (apply_mem_saundersSubspace C A b (sub_gs_mem C A b j)) (vec_mem_orthogonal C A b _)
  rw [coeff, hT, inner_sub_right, inner_smul_right, inner_smul_right, hperp, mul_zero, sub_zero,
    vec, InnerProductSpace.inner_gramSchmidtNormed_self]
  push_cast
  rw [div_eq_inv_mul]
  rfl

/-- The subdiagonal Saunders coefficient is real: $\beta_j = h_{j+1,j}$. -/
theorem coe_beta (j : ℕ) : (beta C A b j : 𝕜) = coeff C A b (j + 1) j := by
  rw [beta, coeff_succ_self_eq, RCLike.ofReal_re]

/-- The off-diagonal Saunders coefficients are nonnegative: $\beta_j \ge 0$. -/
theorem beta_nonneg (j : ℕ) : 0 ≤ beta C A b j := by
  rw [beta, coeff_succ_self_eq, RCLike.ofReal_re]
  positivity

/-- If the full Saunders space is finite-dimensional, then $\beta_j = 0$ if and only if the grade
is at most $j + 1$: the Saunders process breaks down exactly at the grade. -/
theorem beta_eq_zero_iff [FiniteDimensional 𝕜 (saundersFullSubspace C A b)] (j : ℕ) :
    beta C A b j = 0 ↔ saundersGrade C A b ≤ j + 1 := by
  rw [beta, coeff_succ_self_eq, RCLike.ofReal_re, div_eq_zero_iff, norm_eq_zero, norm_eq_zero,
    gs_eq_zero_iff, gs_eq_zero_iff, ← saundersGrade_le_iff, ← saundersGrade_le_iff]
  omega

section ComplexSymmetric

variable {C A} (hC : InnerProductSpace.IsConjugation C) (hA : A.IsComplexSymmetric C)
include hC hA

/-- Let $C$ be a conjugation and $A$ complex symmetric with respect to $C$. Then the Saunders
coefficients are symmetric: $h_{ij} = h_{ji}$. -/
theorem coeff_comm (i j : ℕ) : coeff C A b i j = coeff C A b j i := by
  rw [coeff, coeff, ← inner_conj_symm, hA.inner_apply_apply_left hC, inner_conj_symm]

/-- Let $C$ be a conjugation and $A$ complex symmetric with respect to $C$. Then the Saunders
coefficients vanish above the superdiagonal: $h_{ij} = 0$ for $j > i + 1$. -/
theorem coeff_eq_zero_of_lt' {i j : ℕ} (h : i + 1 < j) : coeff C A b i j = 0 := by
  rw [coeff_comm b hC hA]
  exact coeff_eq_zero_of_lt C A b h

omit hC hA in
/-- The first step of the Saunders process is $A(C v_0) = \alpha_0 v_0 + \beta_0 v_1$, for every
conjugate-linear $C$ and linear $A$. -/
theorem apply_conj_vec_zero :
    A (C (vec C A b 0)) = alpha C A b 0 • vec C A b 0 + (beta C A b 0 : 𝕜) • vec C A b 1 := by
  rw [(hessenbergRelation C A b).apply_eq, Finset.sum_range_succ, Finset.sum_range_one, alpha,
    coe_beta]

/-- **The three-term recurrence (A.2)** of [liu2025obtaining]. Let $C$ be a conjugation of $E$ and
let $A$ be complex symmetric with respect to $C$. Then the Saunders vectors satisfy
$$A(C v_{j+1}) = \beta_j v_j + \alpha_{j+1} v_{j+1} + \beta_{j+1} v_{j+2}$$
for every $j$, where $\alpha_j = h_{jj}$ and $\beta_j = h_{j+1,j} \ge 0$ are the Saunders
coefficients. The first step is `Saunders.apply_conj_vec_zero`.

Equivalently, the coefficients of `Saunders.hessenbergRelation` form the complex-symmetric
tridiagonal matrix $\hat T_t$ of (A.1): $h_{ij} = h_{ji}$ (`Saunders.coeff_comm`) and $h_{ij} = 0$
for $|i - j| > 1$. The vectors are $0$ after breakdown, and $\beta_j = 0$ exactly when $j + 1$ is
at least the grade (`Saunders.beta_eq_zero_iff`). In the indexing of the paper, $v_j$ here is
$v_{j+1}$ there. -/
theorem apply_conj_vec (j : ℕ) :
    A (C (vec C A b (j + 1))) = (beta C A b j : 𝕜) • vec C A b j +
      alpha C A b (j + 1) • vec C A b (j + 1) + (beta C A b (j + 1) : 𝕜) • vec C A b (j + 2) := by
  rw [(hessenbergRelation C A b).apply_eq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, alpha, coe_beta, coe_beta,
    coeff_comm b hC hA j (j + 1)]
  intro i hi
  rw [coeff_eq_zero_of_lt' b hC hA (by have := Finset.mem_range.1 hi; omega), zero_smul]

end ComplexSymmetric

end Saunders
