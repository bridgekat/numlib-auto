/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.NaturalMap
import Numlib.Topology.WeakUnivalence
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section05.Coercivity

/-!
# Natural residuals and weak univalence

Translation identifies a natural-map fiber with the solution set of a shifted
VI. Positive regularization of a globally P₀ field makes these fibers singletons.
-/

open Set

namespace FacchineiPang.Chapter03

/-- **Lemma 3.6.1** of [facchinei2003finite]. A natural-map residual value
corresponds to a solution of the translated variational inequality. -/
theorem lemma_3_6_1 {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hne : K.Nonempty) (hcl : IsClosed K) (hc : Convex ℝ K)
    (q x : EuclideanSpace ℝ (Fin n)) :
    variationalInequalityNaturalMap K F x = q ↔
      IsVariationalInequalitySolution (fun y => F (q + y) - q) 0 0 K (x - q) :=
  ProductVI.naturalMap_eq_iff_solution_translate hne hcl hc q x

variable {N : ℕ} {d : Fin N → ℕ}

local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

/-- **Corollary 3.6.2** of [facchinei2003finite]. Positive identity
regularization of a globally P₀ field gives an injective natural residual.
For an empty feasible set, the totalized projection is the identity and
the natural residual is the regularized P field itself. -/
theorem corollary_3_6_2 {K : ∀ i, Set (Blocks i)} {F : Profile → Profile}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hP : ProductVI.IsPZeroOn F univ) {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (variationalInequalityNaturalMap (equation_3_5_1 K)
      (fun x => F x + ε • x)) := by
  let G (x : Profile) := F x + ε • x
  have hG : ProductVI.IsPOn G univ := hP.isPOn_regularization hε
  by_cases hne : (equation_3_5_1 K).Nonempty
  · exact hG.injective_naturalMap hne hcl hc
  · have hp (x : Profile) : bestApprox (equation_3_5_1 K) x = x := by
      have hn : ¬ ∃ y, IsBestApprox (equation_3_5_1 K) x y := fun ⟨y, hy⟩ => hne ⟨y, hy.1⟩
      simp [bestApprox, hn]
    intro x y he
    have hGxy : G x = G y := by
      simpa only [variationalInequalityNaturalMap, hp, sub_sub_cancel] using he
    by_contra hxy
    obtain ⟨i, hi⟩ := hG (mem_univ x) (mem_univ y) hxy
    simp [ProductVI.blockPairing, hGxy] at hi

/-- **Definition 3.6.3** of [facchinei2003finite]. The approximants are
continuous injections on the domain and converge uniformly on its bounded
subsets. -/
abbrev definition_3_6_3 {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsWeaklyUnivalentOn f D

/-- The natural map of a continuous globally P₀ field on a nonempty closed
convex product is weakly univalent. -/
theorem isWeaklyUnivalentOn_naturalMap {K : ∀ i, Set (Blocks i)} {F : Profile → Profile}
    (hne : (equation_3_5_1 K).Nonempty) (hcl : ∀ i, IsClosed (K i))
    (hc : ∀ i, Convex ℝ (K i)) (hF : Continuous F) (hP : ProductVI.IsPZeroOn F univ) :
    IsWeaklyUnivalentOn (variationalInequalityNaturalMap (equation_3_5_1 K) F) univ := by
  have hf := ProductVI.continuous_naturalMap hne
    (ProductVI.isClosed_feasible hcl) (ProductVI.convex_feasible hc) hF
  obtain ⟨G, hG, hlim⟩ := hP.exists_openEmbedding_approximation_naturalMap hF hne hcl hc
  exact ⟨hf.continuousOn, G, fun n => ⟨(hG n).continuous.continuousOn, (hG n).injective.injOn⟩,
    fun S _ hS => hlim S hS⟩

end FacchineiPang.Chapter03
