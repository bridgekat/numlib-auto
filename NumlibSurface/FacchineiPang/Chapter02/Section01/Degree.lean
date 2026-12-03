/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.IndexApproximation
import Numlib.Topology.Degree.Translation

/-!
# Axiomatic degree theory

Section 2.1.1 of [facchinei2003finite] starts from the three degree axioms.
The target and domain conclusions below apply to any assignment satisfying
those axioms. The max norm on `Fin n → ℝ` agrees with the norm used in the
textbook's nearness statements.
-/

open Asymptotics Filter Metric Set
open scoped Topology

namespace FacchineiPang.Chapter02

variable {n : ℕ}

/-- **Definition 2.1.1** of [facchinei2003finite]. A degree assignment satisfies
normalization, additivity, and homotopy invariance on admissible triples. -/
abbrev definition_2_1_1 (n : ℕ) := BrouwerDegree (Fin n → ℝ)

variable (d : definition_2_1_1 n) {U V : Set (Fin n → ℝ)}
  {f g : (Fin n → ℝ) → (Fin n → ℝ)} {p q x : Fin n → ℝ}

/-- **Theorem 2.1.2** of [facchinei2003finite]. Nonzero degree ensures a preimage
in the domain, and the degree vanishes outside the closure of the image. -/
theorem theorem_2_1_2 (h : BrouwerDegree.Admissible f U p) :
    (d.value f U p ≠ 0 → ∃ x ∈ U, f x = p) ∧
    (p ∉ closure (f '' U) → d.value f U p = 0) :=
  ⟨d.exists_preimage_of_value_ne_zero h, d.value_eq_zero_of_notMem_closure_image h⟩

/-- **Proposition 2.1.3(a)** of [facchinei2003finite]. The target can be translated to zero. -/
theorem proposition_2_1_3_a (h : BrouwerDegree.Admissible f U p) :
    d.value f U p = d.value (fun x => f x - p) U 0 :=
  d.value_sub_target h

/-- **Proposition 2.1.3(b)** of [facchinei2003finite]. Translating the domain by
$-a$ and precomposing the map with translation by $a$ preserves the degree. -/
theorem proposition_2_1_3_b (h : BrouwerDegree.Admissible f U p) (a : Fin n → ℝ) :
    d.value (fun y => f (y + a)) ((fun y => y + a) ⁻¹' U) p = d.value f U p :=
  d.value_translate_domain h a

/-- **Proposition 2.1.3(c)** of [facchinei2003finite]. A uniform change in the map
smaller than the distance to the boundary image preserves the degree. -/
theorem proposition_2_1_3_c (h : BrouwerDegree.Admissible f U p)
    (hg : ContinuousOn g (closure U))
    (hclose : ∀ x ∈ closure U, ‖f x - g x‖ < infDist p (f '' frontier U)) :
    d.value f U p = d.value g U p :=
  d.value_eq_of_dist_lt_infDist h hg (fun x hx => by rw [dist_eq_norm]; exact hclose x hx)

/-- **Proposition 2.1.3(d)** of [facchinei2003finite]. Boundary values determine the degree. -/
theorem proposition_2_1_3_d (h : BrouwerDegree.Admissible f U p)
    (hg : ContinuousOn g (closure U)) (heq : EqOn f g (frontier U)) :
    d.value f U p = d.value g U p :=
  d.value_eq_of_eqOn_frontier h hg heq

/-- **Proposition 2.1.3(e)** of [facchinei2003finite], target nearness. -/
theorem proposition_2_1_3_e (h : BrouwerDegree.Admissible f U p)
    (hclose : ‖p - q‖ < infDist p (f '' frontier U)) :
    d.value f U p = d.value f U q := by
  apply d.value_eq_at_nearby_target h
  intro x hx
  rw [dist_eq_norm, dist_comm (f x)]
  exact hclose.trans_le (infDist_le_dist_of_mem (mem_image_of_mem f hx))

/-- **Proposition 2.1.3(e)** of [facchinei2003finite], the connected component clause,
which shares the label (e) with the preceding target-nearness clause. -/
theorem proposition_2_1_3_e_component (h : BrouwerDegree.Admissible f U p)
    (hq : q ∈ connectedComponentIn (f '' frontier U)ᶜ p) :
    d.value f U p = d.value f U q :=
  d.value_eq_on_connectedComponent h hq

/-- **Proposition 2.1.3(f)** of [facchinei2003finite]. Excision preserves degree. -/
theorem proposition_2_1_3_f (h : BrouwerDegree.Admissible f U p) (hV : V ⊆ U)
    (ho : IsOpen V) (hp : p ∉ f '' (U \ V)) :
    d.value f U p = d.value f V p :=
  d.excision h hV ho (fun x hx he => by_contradiction fun hn => hp ⟨x, ⟨hx, hn⟩, he⟩)

/-- **Proposition 2.1.3(g)** of [facchinei2003finite]. The degree is additive on
a decomposition of the domain into two disjoint open subsets. -/
theorem proposition_2_1_3_g (h : BrouwerDegree.Admissible f U p) {U₁ U₂ : Set (Fin n → ℝ)}
    (h₁ : IsOpen U₁) (h₂ : IsOpen U₂) (hd : Disjoint U₁ U₂) (he : U₁ ∪ U₂ = U) :
    d.value f U p = d.value f U₁ p + d.value f U₂ p :=
  d.value_disjoint_union h h₁ h₂ hd he

/-- **Proposition 2.1.5** of [facchinei2003finite]. A first-order approximation
with a local positive lower linear growth has the same local index. Both
maps have the same isolated value at the reference point. -/
theorem proposition_2_1_5 (ho : IsOpen U) (hx : x ∈ U)
    (hf : ContinuousOn f (closure U)) (hg : ContinuousOn g (closure U))
    (hsmall : (fun y => f y - g y) =o[𝓝 x] (fun y => y - x))
    (hlarge : ∃ c > (0 : ℝ), ∀ᶠ y in 𝓝 x, c * ‖y - x‖ ≤ ‖g y - g x‖) :
    f x = g x ∧ (∃ V, BrouwerDegree.IsIsolatingNeighborhood f x V ∧
      BrouwerDegree.IsIsolatingNeighborhood g x V) ∧ d.index f x = d.index g x := by
  obtain ⟨c, hc, hgrowth⟩ := hlarge
  exact d.index_eq_of_firstOrderApproximation ho hx hf hg hsmall hc hgrowth

/-- **Proposition 2.1.6** of [facchinei2003finite]. The degree is the sum of local
indices at the points of a finite preimage. -/
theorem proposition_2_1_6 (h : BrouwerDegree.Admissible f U p) (hfin : {x ∈ U | f x = p}.Finite) :
    d.value f U p = ∑ x ∈ hfin.toFinset, d.index f x :=
  d.value_eq_sum_index h hfin

/-- **Theorem 2.1.7** of [facchinei2003finite]. The sequence of degrees stabilizes
at the degree of the uniform limit. The boundary exclusion is the consequence
of the source's preimage containment hypothesis used in the proof. -/
theorem theorem_2_1_7 {F : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} (h : BrouwerDegree.Admissible f U p)
    (hF : ∀ k, ContinuousOn (F k) (closure U))
    (hconv : TendstoUniformlyOn F f atTop (closure U)) :
    ∀ᶠ k in atTop, BrouwerDegree.Admissible (F k) U p ∧ d.value (F k) U p = d.value f U p :=
  d.eventually_admissible_and_value_eq h hF hconv

end FacchineiPang.Chapter02
