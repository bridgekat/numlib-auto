/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Numlib.Analysis.Normed.Algebra.PrimaryFunctionalCalculus.Basic
import Numlib.LinearAlgebra.Matrix.Spectrum.Aeval
import Numlib.LinearAlgebra.Matrix.Complexify
import Numlib.LinearAlgebra.Matrix.Spectrum.Jordan

/-!
# Functions of matrices: the matrix forms of the primary functional calculus

Let $\mathbb{K}$ be a nontrivially normed field, let $A \in \mathbb{K}^{n \times n}$, and let
$f : \mathbb{K} \to \mathbb{K}$. The matrix function $f(A)$ is `pfc f A`, the primary functional
calculus of `Numlib.Analysis.Normed.Algebra.PrimaryFunctionalCalculus.Basic`: $f(A) = p(A)$, where
$p$ is the Hermite interpolant of $f$ and its derivatives at the eigenvalues of $A$, each eigenvalue
to its index. This file proves the matrix forms of this calculus that [golub2013matrix],
§9.1.1–9.1.2, uses: the rules for similar, diagonal, block diagonal and reindexed matrices, the
value at a Jordan block, the Jordan-form expression (9.1.3), which is the definition of $f(A)$ in
[golub2013matrix], the transpose, and the realness of $f(A)$ for a real matrix $A$.

For a Jordan block $J_k(\mu)$, with $\mu$ on the diagonal and $1$ on the superdiagonal, the result
is the upper triangular Toeplitz matrix
$$f(J_k(\mu)) = \sum_{j<k} \frac{f^{(j)}(\mu)}{j!} N^j, \qquad N = J_k(0).$$

## Main results

* `Matrix.pfc_conj`: $f(P A P^{-1}) = P f(A) P^{-1}$ for invertible $P$ ((9.1.8) of
  [golub2013matrix]).
* `Matrix.pfc_diagonal`, `Matrix.pfc_blockDiagonal'`, `Matrix.pfc_fromBlocks_zero` and
  `Matrix.pfc_reindex`: $f$ acts entrywise on a diagonal matrix, blockwise on a block diagonal
  matrix, and commutes with a reindexing.
* `Matrix.pfc_jordanBlock` and `Matrix.pfc_jordanBlock_apply`: the value at a Jordan block,
  (9.1.4)–(9.1.6) of [golub2013matrix].
* `Matrix.pfc_conj_jordanForm`: the Jordan-form expression (9.1.3) of [golub2013matrix], here a
  theorem.
* `Matrix.pfc_transpose`: $f(A^T) = f(A)^T$.
* `Matrix.pfc_map_conj` and `Matrix.pfc_complexify_of_conj`: $f(\bar{A}) = \overline{\bar{f}(A)}$
  for $\bar{f}(z) = \overline{f(\bar{z})}$, so $f(A)$ is real for a real $A$ when $f$ commutes with
  conjugation near the eigenvalues.

## Implementation notes

* A matrix algebra is finite-dimensional, so every matrix is integral
  (`Algebra.IsIntegral.isIntegral`). The only hypothesis that `pfc` needs is then that the minimal
  polynomial splits, and this holds over an algebraically closed field (`IsAlgClosed.splits`). Most
  results here do not need even this hypothesis. They use `pfc_eq_aeval_of_isJetInterpolant` with an
  explicit multiset of eigenvalues (the diagonal entries, or the eigenvalue of a Jordan block), or
  algebra equivalences (`AlgEquiv.map_pfc`, for similarity, reindexing and the transpose).
* The derivatives $f^{(j)}$ are `iteratedDeriv`. Mathlib sets a derivative to $0$ at a point where
  the function is not differentiable, so the results on Jordan blocks need no hypothesis on $f$.
* A real matrix is read as a complex matrix through `Matrix.complexify`.
-/

open Polynomial Hermite

namespace Matrix

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Similarity, diagonal and block diagonal matrices -/

/-- **Similarity.** Let $P \in \mathbb{K}^{n \times n}$ be invertible, let
$A \in \mathbb{K}^{n \times n}$, and let $f : \mathbb{K} \to \mathbb{K}$. Then
$$f(P A P^{-1}) = P f(A) P^{-1}.$$
This is (9.1.8) of [golub2013matrix].

[golub2013matrix] prints (9.1.8) as $f(X^{-1} A X) = X f(A) X^{-1}$, with $X$ and $X^{-1}$
exchanged on one side. There is no hypothesis on $f$ or on the minimal polynomial of $A$. -/
theorem pfc_conj {P : Matrix n n 𝕜} (hP : IsUnit P) (f : 𝕜 → 𝕜) (A : Matrix n n 𝕜) :
    pfc f (P * A * P⁻¹) = P * pfc f A * P⁻¹ := by
  have h := pfc_units_conj (𝕜 := 𝕜) hP.unit f A
  rwa [coe_units_inv, IsUnit.unit_spec] at h

/-- **Diagonal matrices.** For every $d \in \mathbb{K}^n$ and every $f : \mathbb{K} \to \mathbb{K}$,
$$f(\operatorname{diag}(d_1, \dots, d_n)) = \operatorname{diag}(f(d_1), \dots, f(d_n)).$$
There is no hypothesis on $f$. -/
theorem pfc_diagonal (f : 𝕜 → 𝕜) (d : n → 𝕜) : pfc f (diagonal d) = diagonal (f ∘ d) := by
  classical
  set s := (Finset.univ.image d).val
  have hmem : ∀ i, d i ∈ s := fun i => Finset.mem_image_of_mem d (Finset.mem_univ i)
  have hdiag : ∀ p : 𝕜[X], aeval (diagonal d) p = diagonal fun i => p.eval (d i) := fun p => by
    rw [← diagonalAlgHom_apply 𝕜, aeval_algHom_apply, aeval_pi_apply]
    simp [coe_aeval_eq_eval]
  have hdvd : minpoly 𝕜 (diagonal d) ∣ nodalMultiset s := by
    refine minpoly.dvd 𝕜 _ ?_
    rw [hdiag, ← diagonal_zero]
    congr 1
    funext i
    rw [eval_nodalMultiset]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨d i, hmem i, sub_self _⟩)
  have hP := isJetInterpolant_interpolateJet s (taylorJet f)
  rw [pfc_eq_aeval_of_isJetInterpolant hdvd hP, hdiag]
  congr 1
  funext i
  exact eval_interpolateJet_taylorJet (hmem i)

section BlockDiagonal

variable {o : Type*} [Fintype o] [DecidableEq o] {m : o → Type*} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)]

/-- **Block diagonal matrices.** Let $M_1, \dots, M_k$ be square matrices over $\mathbb{K}$ whose
minimal polynomials split over $\mathbb{K}$. Then for every $f : \mathbb{K} \to \mathbb{K}$,
$$f(\operatorname{diag}(M_1, \dots, M_k)) = \operatorname{diag}(f(M_1), \dots, f(M_k)).$$

The splitting hypothesis holds over $\mathbb{C}$. The blocks are indexed by a finite type, and
the block diagonal matrix is `Matrix.blockDiagonal'`. -/
theorem pfc_blockDiagonal' {M : ∀ i, Matrix (m i) (m i) 𝕜}
    (hs : ∀ i, (minpoly 𝕜 (M i)).Splits) (f : 𝕜 → 𝕜) :
    pfc f (blockDiagonal' M) = blockDiagonal' fun i => pfc f (M i) := by
  classical
  set s := ∑ i, (minpoly 𝕜 (M i)).roots
  have hdvd : ∀ i, minpoly 𝕜 (M i) ∣ nodalMultiset s := fun i =>
    (minpoly_dvd_nodalMultiset_roots (Algebra.IsIntegral.isIntegral _) (hs i)).trans
      (nodalMultiset_dvd_nodalMultiset
        (Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ i)))
  have hdvd' : minpoly 𝕜 (blockDiagonal' M) ∣ nodalMultiset s := by
    refine minpoly.dvd 𝕜 _ ?_
    rw [aeval_blockDiagonal', ← blockDiagonal'_zero]
    congr 1
    funext i
    exact (minpoly.dvd_iff).mp (hdvd i)
  have hP := isJetInterpolant_interpolateJet s (taylorJet f)
  rw [pfc_eq_aeval_of_isJetInterpolant hdvd' hP, aeval_blockDiagonal']
  congr 1
  funext i
  exact (pfc_eq_aeval_of_isJetInterpolant (hdvd i) hP).symm

end BlockDiagonal

section FromBlocks

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- **Two diagonal blocks.** Let $B$ and $C$ be square matrices over $\mathbb{K}$ whose minimal
polynomials split over $\mathbb{K}$. Then for every $f : \mathbb{K} \to \mathbb{K}$,
$$f\Bigl(\begin{bmatrix} B & 0 \\ 0 & C \end{bmatrix}\Bigr) = \begin{bmatrix} f(B) & 0 \\ 0 &
  f(C) \end{bmatrix}.$$
-/
theorem pfc_fromBlocks_zero {B : Matrix l l 𝕜} {C : Matrix n n 𝕜} (hB : (minpoly 𝕜 B).Splits)
    (hC : (minpoly 𝕜 C).Splits) (f : 𝕜 → 𝕜) :
    pfc f (fromBlocks B 0 0 C) = fromBlocks (pfc f B) 0 0 (pfc f C) := by
  classical
  set s := (minpoly 𝕜 B).roots + (minpoly 𝕜 C).roots
  have hdB : minpoly 𝕜 B ∣ nodalMultiset s :=
    (minpoly_dvd_nodalMultiset_roots (Algebra.IsIntegral.isIntegral _) hB).trans
      (nodalMultiset_dvd_nodalMultiset (Multiset.le_add_right _ _))
  have hdC : minpoly 𝕜 C ∣ nodalMultiset s :=
    (minpoly_dvd_nodalMultiset_roots (Algebra.IsIntegral.isIntegral _) hC).trans
      (nodalMultiset_dvd_nodalMultiset (Multiset.le_add_left _ _))
  have hd : minpoly 𝕜 (fromBlocks B 0 0 C) ∣ nodalMultiset s := by
    refine minpoly.dvd 𝕜 _ ?_
    rw [aeval_fromBlocks_zero, minpoly.dvd_iff.mp hdB, minpoly.dvd_iff.mp hdC, fromBlocks_zero]
  have hP := isJetInterpolant_interpolateJet s (taylorJet f)
  rw [pfc_eq_aeval_of_isJetInterpolant hd hP, aeval_fromBlocks_zero,
    pfc_eq_aeval_of_isJetInterpolant hdB hP, pfc_eq_aeval_of_isJetInterpolant hdC hP]

end FromBlocks

/-- **Reindexing.** Let $e$ be a bijection between the index sets, and let $A'$ be the matrix $A$
with rows and columns renumbered by $e$. Then $f(A')$ is $f(A)$ with rows and columns renumbered
by $e$.

The renumbering is `Matrix.reindex e e`. There is no hypothesis on $f$. -/
theorem pfc_reindex {l : Type*} [Fintype l] [DecidableEq l] (e : n ≃ l) (f : 𝕜 → 𝕜)
    (A : Matrix n n 𝕜) : pfc f (reindex e e A) = reindex e e (pfc f A) :=
  ((reindexAlgEquiv 𝕜 𝕜 e).map_pfc f A).symm

/-! ### Jordan blocks and the Jordan form -/

section Jordan

variable (f : 𝕜 → 𝕜) (k : ℕ) (μ : 𝕜)

/-- The nodal polynomial of the multiset with $k$ copies of $\mu$ is $(X - \mu)^k$. -/
private theorem nodalMultiset_replicate :
    nodalMultiset (Multiset.replicate k μ) = (X - C μ) ^ k := by
  simp [nodalMultiset, Multiset.map_replicate, Multiset.prod_replicate]

/-- **A Jordan block.** Let $J_k(\mu)$ be the Jordan block of order $k$ with eigenvalue $\mu$, and
let $N = J_k(0)$ be the nilpotent shift. Then for every $f : \mathbb{K} \to \mathbb{K}$,
$$f(J_k(\mu)) = \sum_{j=0}^{k-1} \frac{f^{(j)}(\mu)}{j!} N^j.$$
This is (9.1.5)–(9.1.6) of [golub2013matrix].

The coefficient $f^{(j)}(\mu) / j!$ is `Hermite.taylorJet f μ j`, with the derivatives of
`iteratedDeriv`. There is no hypothesis on $f$. -/
theorem pfc_jordanBlock :
    pfc f (jordanBlock k μ) = ∑ j ∈ Finset.range k, taylorJet f μ j • jordanBlock k 0 ^ j := by
  classical
  have hdvd : minpoly 𝕜 (jordanBlock k μ) ∣ nodalMultiset (Multiset.replicate k μ) := by
    rw [nodalMultiset_replicate, ← charpoly_jordanBlock]
    exact minpoly_dvd_charpoly _
  have hP : IsJetInterpolant (Multiset.replicate k μ) (taylorJet f)
      (jetPoly (taylorJet f μ) μ k) := by
    intro x hx
    obtain rfl := Multiset.eq_of_mem_replicate hx
    rw [Multiset.count_replicate_self, sub_self]
    exact dvd_zero _
  rw [pfc_eq_aeval_of_isJetInterpolant hdvd hP, jetPoly, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, aeval_C, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one μ,
    jordanBlock_sub_smul_one, sub_self, ← Algebra.smul_def]

/-- **The entries of a function of a Jordan block.** For every $f : \mathbb{K} \to \mathbb{K}$ and
all $i, j < k$,
$$f(J_k(\mu))_{ij} = \begin{cases} \dfrac{f^{(j-i)}(\mu)}{(j-i)!} & \text{if } i \le j, \\ 0 &
  \text{otherwise.} \end{cases}$$
So $f(J_k(\mu))$ is upper triangular and Toeplitz. This is (9.1.4) of [golub2013matrix]. -/
theorem pfc_jordanBlock_apply (i j : Fin k) :
    pfc f (jordanBlock k μ) i j = if i ≤ j then taylorJet f μ (j - i) else 0 := by
  rw [pfc_jordanBlock, Matrix.sum_apply]
  simp only [Matrix.smul_apply, jordanBlock_zero_pow_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ((j : ℕ) - i) (fun b _ hb => ?_) (fun hb => ?_)]
    · rw [ite_eq_left_iff.mpr]; intro h'; exact absurd (by rw [Fin.le_def] at h; omega) h'
    · rw [ite_eq_right_iff.mpr]; intro h'; omega
    · exact absurd (Finset.mem_range.mpr (by omega)) hb
  · exact Finset.sum_eq_zero fun b _ => by
      rw [ite_eq_right_iff.mpr]; intro h'; rw [Fin.le_def] at h; omega

end Jordan

/-- **The Jordan-form expression.** Let $A, P \in \mathbb{K}^{n \times n}$ with $P$ invertible, and
let $P^{-1} A P = \operatorname{diag}(J_{e_1}(\mu_1), \dots, J_{e_r}(\mu_r))$ be a Jordan form
of $A$. Then for every $f : \mathbb{K} \to \mathbb{K}$,
$$f(A) = P \operatorname{diag}\bigl(f(J_{e_1}(\mu_1)), \dots, f(J_{e_r}(\mu_r))\bigr) P^{-1}.$$
This is (9.1.3) of [golub2013matrix], which is the definition of $f(A)$ there. Here it is a
theorem, and in particular the right side does not depend on the choice of the Jordan
decomposition.

The Jordan form is `Matrix.jordanForm e μ`, with rows and columns renumbered by a bijection `σ`
onto the index set of $A$. Each block is given by `Matrix.pfc_jordanBlock`. -/
theorem pfc_conj_jordanForm {ι : Type*} [Finite ι] [DecidableEq ι] {e : ι → ℕ} {μ : ι → 𝕜}
    (σ : (Σ i, Fin (e i)) ≃ n) {A P : Matrix n n 𝕜} (hP : IsUnit P)
    (h : P⁻¹ * A * P = reindex σ σ (jordanForm e μ)) (f : 𝕜 → 𝕜) :
    pfc f A =
      P * reindex σ σ (blockDiagonal' fun i => pfc f (jordanBlock (e i) (μ i))) * P⁻¹ := by
  have := Fintype.ofFinite ι
  have hdet := (isUnit_iff_isUnit_det P).mp hP
  have hA : A = P * (P⁻¹ * A * P) * P⁻¹ := by
    simp only [← mul_assoc, mul_nonsing_inv _ hdet, one_mul]
    rw [mul_assoc, mul_nonsing_inv _ hdet, mul_one]
  rw [hA, pfc_conj hP, h, pfc_reindex, jordanForm_def,
    pfc_blockDiagonal' fun _ => splits_minpoly_jordanBlock]

/-! ### The transpose -/

/-- **The transpose.** For every $A \in \mathbb{K}^{n \times n}$ and every
$f : \mathbb{K} \to \mathbb{K}$, $f(A^T) = f(A)^T$. -/
theorem pfc_transpose (f : 𝕜 → 𝕜) (A : Matrix n n 𝕜) : pfc f Aᵀ = (pfc f A)ᵀ := by
  classical
  rw [pfc_def, pfc_def, minpoly_transpose, aeval_transpose]

/-! ### Complex conjugation and real matrices -/

section Conj

open ComplexConjugate

/-- **Conjugation.** Let $A \in \mathbb{C}^{n \times n}$ and $f : \mathbb{C} \to \mathbb{C}$, and
let $\bar{f}(z) = \overline{f(\bar{z})}$. Then
$$f(\bar{A}) = \overline{\bar{f}(A)},$$
where the bar on a matrix is the entrywise complex conjugate. See [golub2013matrix], §9.1. There
is no hypothesis on $f$. -/
theorem pfc_map_conj (f : ℂ → ℂ) (A : Matrix n n ℂ) :
    pfc f (A.map conj) = (pfc (conj ∘ f ∘ conj) A).map conj := by
  classical
  set s := (minpoly ℂ A).roots
  set P := interpolateJet s (taylorJet (conj ∘ f ∘ conj))
  have hP := isJetInterpolant_interpolateJet s (taylorJet (conj ∘ f ∘ conj))
  have hA : IsIntegral ℂ A := Algebra.IsIntegral.isIntegral _
  have hnodal : nodalMultiset (s.map conj) = (nodalMultiset s).map conj := by
    simp [nodalMultiset, Polynomial.map_multiset_prod, Multiset.map_map]
  have hdvd : minpoly ℂ (A.map conj) ∣ nodalMultiset (s.map conj) := by
    refine minpoly.dvd ℂ _ ?_
    rw [hnodal, ← map_aeval,
      minpoly.dvd_iff.mp (minpoly_dvd_nodalMultiset_roots hA (IsAlgClosed.splits _))]
    exact Matrix.map_zero _ (map_zero _)
  have hP' : IsJetInterpolant (s.map conj) (taylorJet f) (P.map conj) := by
    refine isJetInterpolant_iff_coeff_taylor.mpr fun x hx j hj => ?_
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    rw [Multiset.count_map_eq_count' _ _ (RingHom.injective _)] at hj
    rw [← map_taylor, coeff_map, isJetInterpolant_iff_coeff_taylor.mp hP y hy j hj, taylorJet,
      taylorJet, iteratedDeriv_conj_conj, map_div₀, map_natCast]
    simp
  rw [pfc_eq_aeval_of_isJetInterpolant hdvd hP', pfc_def, map_aeval]

/-- **Real matrices.** Let $B \in \mathbb{R}^{n \times n}$, and let $f : \mathbb{C} \to \mathbb{C}$
satisfy $\overline{f(\bar{z})} = f(z)$ for all $z$ in a neighbourhood of each eigenvalue of $B$.
Then $f(B)$ is real: there is $C \in \mathbb{R}^{n \times n}$ with $f(B) = C$. See
[golub2013matrix], §9.1.

Examples of such $f$ are $\exp$, $\sin$ and $\cos$, and also `Complex.log` and $z^{1/2}$ when no
eigenvalue lies in $(-\infty, 0]$. The real matrices are read as complex matrices through
`Matrix.complexify`. -/
theorem pfc_complexify_of_conj {f : ℂ → ℂ} (B : Matrix n n ℝ)
    (hf : ∀ μ ∈ spectrum ℂ (complexify B), (conj ∘ f ∘ conj) =ᶠ[nhds μ] f) :
    ∃ C : Matrix n n ℝ, pfc f (complexify B) = complexify C := by
  set A := complexify B
  have hconj : A.map conj = A := by
    ext i j
    simp [A]
  have h1 : pfc f A = (pfc (conj ∘ f ∘ conj) A).map conj := by rw [← pfc_map_conj, hconj]
  have h2 : pfc (conj ∘ f ∘ conj) A = pfc f A := pfc_congr_of_eventuallyEq hf
  have hfix : (pfc f A).map conj = pfc f A := by
    rw [h2] at h1
    exact h1.symm
  refine ⟨(pfc f A).map Complex.re, ?_⟩
  ext i j
  have h := congrFun (congrFun hfix i) j
  simp only [map_apply] at h
  rw [complexify_apply, map_apply]
  exact (Complex.conj_eq_iff_re.mp h).symm

end Conj

end Matrix
