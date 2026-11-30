/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Dimension.Finite
import Numlib.Approximation.Interpolation.NodalInterpolation

/-!
# Tensor-product Lagrange elements

The tensor-product shape functions on a Cartesian grid are products of univariate Lagrange
polynomials. Their span is the polynomial space with a separate degree bound in each coordinate.
Nodal interpolation reproduces this space. Fixing one coordinate at a node gives a trace that
depends only on the nodal data with that coordinate fixed.
-/

namespace Approximation.TensorLagrange

open Polynomial

variable {𝕜 ι κ : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The Cartesian node indexed by a choice of univariate node in each coordinate. -/
def node (v : κ → 𝕜) (a : ι → κ) : ι → 𝕜 := v ∘ a

/-- The shape function at a Cartesian node is the product of its one-dimensional shape
functions. -/
noncomputable def shape (v : κ → 𝕜) (a : ι → κ) (x : ι → 𝕜) : 𝕜 :=
  ∏ i, (Lagrange.basis Finset.univ v (a i)).eval (x i)

/-- The separate-degree polynomial space is spanned by products of polynomials of degree below
the number of univariate nodes in each coordinate. -/
noncomputable def space (𝕜 ι : Type*) [Field 𝕜] [Fintype ι] (m : ℕ) :
    Submodule 𝕜 ((ι → 𝕜) → 𝕜) :=
  Submodule.span 𝕜 {f | ∃ p : ι → 𝕜[X], (∀ i, (p i).degree < m) ∧
    f = fun x => ∏ i, (p i).eval (x i)}

omit [DecidableEq ι] in
/-- The tensor-product basis is nodal whenever the univariate nodes are distinct. -/
theorem isNodalBasis {v : κ → 𝕜} (hv : Function.Injective v) :
    IsNodalBasis (node (ι := ι) v) (shape v) where
  eval_self a := Finset.prod_eq_one fun i _ =>
    Lagrange.eval_basis_self hv.injOn (Finset.mem_univ (a i))
  eval_of_ne a b hab := by
    classical
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (Lagrange.eval_basis_of_ne hi (Finset.mem_univ (b i)))

omit [DecidableEq ι] in
/-- Each tensor-product shape function has the required separate degree. -/
theorem shape_mem_space {v : κ → 𝕜} (hv : Function.Injective v) (a : ι → κ) :
    shape v a ∈ space 𝕜 ι (Fintype.card κ) := by
  apply Submodule.subset_span
  refine ⟨fun i => Lagrange.basis Finset.univ v (a i), fun i => ?_, rfl⟩
  have hi := Finset.mem_univ (a i)
  rw [Lagrange.degree_basis hv.injOn hi, ← Finset.card_univ]
  exact_mod_cast Nat.pred_lt (Finset.card_ne_zero_of_mem hi)

private theorem eval_eq_sum_lagrange {v : κ → 𝕜} (hv : Function.Injective v)
    {p : 𝕜[X]} (hp : p.degree < Fintype.card κ) (x : 𝕜) :
    p.eval x = ∑ a, p.eval (v a) * (Lagrange.basis Finset.univ v a).eval x := by
  have h := congrArg (Polynomial.eval x)
    (Lagrange.eq_interpolate (s := Finset.univ) hv.injOn (by simpa using hp))
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] using h

/-- Every function of the separate-degree space is recovered by tensor-product nodal
interpolation. -/
theorem nodalInterp_eq {v : κ → 𝕜} (hv : Function.Injective v)
    {f : (ι → 𝕜) → 𝕜} (hf : f ∈ space 𝕜 ι (Fintype.card κ)) :
    nodalInterp (node v) (shape v) f = f := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨p, hp, rfl⟩ := hg
    funext x
    rw [show (∏ i, (p i).eval (x i)) =
        ∏ i, ∑ j, (p i).eval (v j) * (Lagrange.basis Finset.univ v j).eval (x i) from
      Finset.prod_congr rfl (fun i _ => eval_eq_sum_lagrange hv (hp i) (x i))]
    rw [Fintype.prod_sum]
    simp only [nodalInterp_apply, shape, node, Function.comp_apply, smul_eq_mul,
      Finset.prod_mul_distrib, mul_comm]
  | zero =>
    funext x
    simp [nodalInterp]
  | add u w _ _ hu hw =>
    funext x
    simpa [nodalInterp, mul_add, Finset.sum_add_distrib] using
      congrArg (fun g : (ι → 𝕜) → 𝕜 => g x) (congrArg₂ (· + ·) hu hw)
  | smul c u _ hu =>
    funext x
    simpa [nodalInterp, smul_eq_mul, Finset.mul_sum, mul_left_comm] using
      congrArg (fun g : (ι → 𝕜) → 𝕜 => g x) (congrArg (c • ·) hu)

/-- The tensor interpolant takes values in the separate-degree space. -/
theorem nodalInterp_mem_space {v : κ → 𝕜} (hv : Function.Injective v) (f : (ι → 𝕜) → 𝕜) :
    nodalInterp (node v) (shape v) f ∈ space 𝕜 ι (Fintype.card κ) := by
  have h : nodalInterp (node v) (shape v) f = ∑ a, f (node v a) • shape v a := by
    ext x
    simp [nodalInterp, mul_comm]
  rw [h]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (shape_mem_space hv a)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Two separate-degree polynomials with the same Cartesian nodal values coincide. -/
theorem eq_of_eval_eq {v : κ → 𝕜} (hv : Function.Injective v)
    {f g : (ι → 𝕜) → 𝕜} (hf : f ∈ space 𝕜 ι (Fintype.card κ))
    (hg : g ∈ space 𝕜 ι (Fintype.card κ)) (h : ∀ a, f (node v a) = g (node v a)) :
    f = g := by
  classical
  rw [← nodalInterp_eq hv hf, ← nodalInterp_eq hv hg]
  ext x
  simp only [nodalInterp_apply, h]

private theorem eval_sum_shapes {v : κ → 𝕜} (hv : Function.Injective v)
    (c : (ι → κ) → 𝕜) (a : ι → κ) :
    (∑ b, c b • shape v b) (node v a) = c a := by
  simp only [Finset.sum_apply, Pi.smul_apply]
  have hn := isNodalBasis (ι := ι) hv
  rw [Finset.sum_eq_single a]
  · rw [hn.eval_self, smul_eq_mul, mul_one]
  · intro b _ hba
    rw [hn.eval_of_ne b a hba, smul_zero]
  · exact fun ha => (ha (Finset.mem_univ a)).elim

/-- Nodal values identify the separate-degree space with the vector space of data on
the Cartesian grid. The inverse sends a data vector to the linear combination of the
shape functions with those coefficients. -/
noncomputable def evaluationEquiv {v : κ → 𝕜} (hv : Function.Injective v) :
    space 𝕜 ι (Fintype.card κ) ≃ₗ[𝕜] ((ι → κ) → 𝕜) where
  toFun f a := f.1 (node v a)
  invFun c := ⟨∑ a, c a • shape v a,
    Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (shape_mem_space hv a))⟩
  left_inv f := by
    apply Subtype.ext
    exact eq_of_eval_eq hv (Submodule.sum_mem _
      (fun a _ => Submodule.smul_mem _ _ (shape_mem_space hv a))) f.2
      (eval_sum_shapes hv (f.1 ∘ node v))
  right_inv c := funext (eval_sum_shapes hv c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq ι] [DecidableEq κ] in
/-- The dimension equals the number of Cartesian nodes. -/
theorem finrank_space {v : κ → 𝕜} (hv : Function.Injective v) :
    Module.finrank 𝕜 (space 𝕜 ι (Fintype.card κ)) = (Fintype.card κ) ^ Fintype.card ι := by
  classical
  rw [(evaluationEquiv (ι := ι) hv).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fun]

/-- The shape functions sum to one. -/
theorem sum_shape [Nonempty κ] {v : κ → 𝕜} (hv : Function.Injective v) (x : ι → 𝕜) :
    ∑ a, shape v a x = 1 := by
  unfold shape
  rw [← Fintype.prod_sum (fun i a => (Lagrange.basis Finset.univ v a).eval (x i))]
  simp only [← eval_finsetSum, Lagrange.sum_basis hv.injOn Finset.univ_nonempty,
    eval_one, Finset.prod_const_one]

/-- Two interpolants with the same data at all face nodes have the same trace on that face. -/
theorem nodalInterp_congr_on_face (v : κ → 𝕜)
    {f g : (ι → 𝕜) → 𝕜} {i : ι} {b : κ}
    (h : ∀ a, a i = b → f (node v a) = g (node v a))
    {x : ι → 𝕜} (hx : x i = v b) :
    nodalInterp (node v) (shape v) f x = nodalInterp (node v) (shape v) g x := by
  simp only [nodalInterp_apply]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a i = b
  · rw [h a ha]
  · have hz : shape v a x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [hx, Lagrange.eval_basis_of_ne ha (Finset.mem_univ b)])
    simp [hz]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Two separate-degree polynomials agree on a coordinate face if their data
agree at every node of that face. -/
theorem eqOn_face_of_eval_eq {v : κ → 𝕜} (hv : Function.Injective v)
    {f g : (ι → 𝕜) → 𝕜} (hf : f ∈ space 𝕜 ι (Fintype.card κ))
    (hg : g ∈ space 𝕜 ι (Fintype.card κ)) {i : ι} {b : κ}
    (h : ∀ a, a i = b → f (node v a) = g (node v a)) :
    Set.EqOn f g {x | x i = v b} := by
  classical
  intro x hx
  simpa only [nodalInterp_eq hv hf, nodalInterp_eq hv hg] using
    (nodalInterp_congr_on_face v h hx)

end Approximation.TensorLagrange
