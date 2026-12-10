/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.InnerProductSpace.Projection.Parameter
import Numlib.Analysis.Variational.Inequality.QuasiProjection
import Numlib.Topology.Degree.Brouwer

/-!
# Existence for quasi-variational inequalities

Section 2.8 of [facchinei2003finite] uses the projection onto the moving set
to reformulate the QVI and apply the axioms of Brouwer degree.
-/

open Bornology Filter Set
open scoped Topology

namespace FacchineiPang.Chapter02

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Equation (2.8.1) of [facchinei2003finite], the natural map of the QVI. -/
noncomputable abbrev equation_2_8_1 (K : E → Set E) (F : E → E) (x : E) : E :=
  quasiVariationalInequalityNaturalMap K F x

/-- **Proposition 2.8.1** of [facchinei2003finite]. Where the projection is
defined, the natural map zeros are the QVI solutions. -/
theorem proposition_2_8_1 {K : E → Set E} {F : E → E} {x : E} (hne : (K x).Nonempty)
    (hcl : IsClosed (K x)) (hconv : Convex ℝ (K x)) :
    IsQuasiVariationalInequalitySolution K F x ↔ equation_2_8_1 K F x = 0 :=
  isQuasiVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hconv

/-- **Lemma 2.8.2** of [facchinei2003finite]. The joint continuity of the projection
is equivalent to agreement of the inner and outer limits with the reference set. -/
theorem lemma_2_8_2 {K : EuclideanSpace ℝ (Fin m) → Set E} {x : EuclideanSpace ℝ (Fin m)}
    (hcl : ∀ t, IsClosed (K t)) (hc : ∀ t, Convex ℝ (K t)) (hx : (K x).Nonempty) :
    ((∀ᶠ t in 𝓝 x, (K t).Nonempty) ∧
      ∀ y : E, ContinuousAt (fun p : EuclideanSpace ℝ (Fin m) × E => bestApprox (K p.1) p.2)
        (x, y)) ↔ Multifunction.innerLimit K x = K x ∧ Multifunction.outerLimit K x = K x :=
  eventually_nonempty_and_continuousAt_bestApprox_iff_setLimits hcl hc hx

private theorem continuousAt_projector_of_setLimits {K : E → Set E} {x y : E}
    (hcl : ∀ t, IsClosed (K t)) (hc : ∀ t, Convex ℝ (K t)) (hx : (K x).Nonempty)
    (hlim : Multifunction.innerLimit K x = K x ∧ Multifunction.outerLimit K x = K x) :
    ContinuousAt (fun p : E × E => bestApprox (K p.1) p.2) (x, y) :=
  ((eventually_nonempty_and_continuousAt_bestApprox_iff_setLimits hcl hc hx).mpr hlim).2 y

/-- **Theorem 2.8.3** of [facchinei2003finite]. A nonzero degree of the natural
map on a bounded open domain implies that a QVI solution lies in the domain. -/
theorem theorem_2_8_3 (d : BrouwerDegree E) {K : E → Set E} {F : E → E} {U : Set E}
    (hcl : ∀ x, IsClosed (K x)) (hc : ∀ x, Convex ℝ (K x)) (hF : Continuous F)
    (ho : IsOpen U) (hb : IsBounded U) (hne : ∀ x ∈ closure U, (K x).Nonempty)
    (hlim : ∀ x ∈ closure U, Multifunction.innerLimit K x = K x ∧
      Multifunction.outerLimit K x = K x)
    (hfront : 0 ∉ equation_2_8_1 K F '' frontier U) (hdeg : d.value (equation_2_8_1 K F) U 0 ≠ 0) :
    ∃ x ∈ U, IsQuasiVariationalInequalitySolution K F x := by
  have hN : ContinuousOn (equation_2_8_1 K F) (closure U) := by
    intro x hx
    have hp := continuousAt_projector_of_setLimits hcl hc (hne x hx) (hlim x hx)
      (y := x - F x)
    have he : Continuous (fun y : E => (y, y - F y)) :=
      continuous_id.prodMk (continuous_id.sub hF)
    exact (continuousAt_id.sub (hp.comp_of_eq he.continuousAt rfl)).continuousWithinAt
  obtain ⟨x, hx, he⟩ := d.exists_preimage_of_value_ne_zero ⟨ho, hb, hN, hfront⟩ hdeg
  exact ⟨x, hx, (proposition_2_8_1 (hne x (subset_closure hx)) (hcl x) (hc x)).mpr he⟩

/-- **Corollary 2.8.4** of [facchinei2003finite]. If a common feasible reference
point lies in the open set and the radial pairing is nonnegative at feasible
boundary points, there is a QVI solution. -/
theorem corollary_2_8_4 (d : BrouwerDegree E) {K : E → Set E} {F : E → E} {U : Set E} {u : E}
    (hcl : ∀ x, IsClosed (K x)) (hc : ∀ x, Convex ℝ (K x)) (hF : Continuous F)
    (ho : IsOpen U) (hb : IsBounded U) (hu : u ∈ U)
    (hlim : ∀ x ∈ closure U, Multifunction.innerLimit K x = K x ∧
      Multifunction.outerLimit K x = K x)
    (hcommon : ∀ x ∈ closure U, u ∈ K x)
    (hRad : ∀ x ∈ frontier U, x ∈ K x → 0 ≤ inner ℝ (F x) (x - u)) :
    ∃ x, IsQuasiVariationalInequalitySolution K F x := by
  let G (t : ℝ) (x : E) := t • F x + (1 - t) • (x - u)
  let H (p : ℝ × E) := equation_2_8_1 K (G p.1) p.2
  have hne (x : E) (hx : x ∈ closure U) : (K x).Nonempty := ⟨u, hcommon x hx⟩
  have hG (p : ℝ × E) : G p.1 p.2 = p.1 • F p.2 + (1 - p.1) • (p.2 - u) := rfl
  have hGcont : Continuous (fun p : ℝ × E => G p.1 p.2) :=
    (continuous_fst.smul (hF.comp continuous_snd)).add
      ((continuous_const.sub continuous_fst).smul (continuous_snd.sub continuous_const))
  have hH : ContinuousOn H (Icc 0 1 ×ˢ closure U) := by
    intro p hp
    have hproj := continuousAt_projector_of_setLimits hcl hc (hne p.2 hp.2) (hlim p.2 hp.2)
      (y := p.2 - G p.1 p.2)
    have he : Continuous (fun a : ℝ × E => (a.2, a.2 - G a.1 a.2)) :=
      continuous_snd.prodMk (continuous_snd.sub hGcont)
    have hP := hproj.comp_of_eq he.continuousAt rfl
    exact (continuous_snd.continuousAt.sub hP).continuousWithinAt
  by_contra! hnone
  have havoid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ frontier U) :
      H (t, x) ≠ 0 := by
    intro hzero
    have hxU := frontier_subset_closure hx
    have hvi := (proposition_2_8_1 (hne x hxU) (hcl x) (hc x)).mpr hzero
    rcases lt_or_eq_of_le ht.2 with ht' | rfl
    · obtain ⟨hxK, htest⟩ := isQuasiVariationalInequalitySolution_iff.mp hvi
      have hsign := htest u (hcommon x hxU)
      have hnx : x ≠ u := by
        rintro rfl
        exact hx.2 (ho.interior_eq.symm ▸ hu)
      have hp : 0 < (1 - t) * ‖x - u‖ ^ 2 :=
        mul_pos (sub_pos.mpr ht') (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hnx)))
      rw [show u - x = -(x - u) by abel, inner_neg_right, neg_nonneg,
        hG (t, x), inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at hsign
      linarith only [hsign, hp, mul_nonneg ht.1 (hRad x hx hxK)]
    · apply hnone x
      simpa only [G, one_smul, sub_self, zero_smul, add_zero] using hvi
  have hhom := d.homotopy_invariance ho hb hH (continuousOn_const (c := (0 : E))) havoid
    0 (by simp) 1 (by simp)
  have h0 : EqOn (fun x => H (0, x)) (fun x => x - u) (closure U) := by
    intro x hx
    change x - bestApprox (K x) (x - G 0 x) = x - u
    simp only [G, zero_smul, sub_zero, one_smul, zero_add, sub_sub_cancel]
    rw [show bestApprox (K x) u = u from bestApprox_eq_self_of_mem (hc x) (hcommon x hx)]
  have h1 : (fun x => H (1, x)) = equation_2_8_1 K F := by
    funext x
    simp only [H, G, one_smul, sub_self, zero_smul, add_zero]
  have hId : BrouwerDegree.Admissible id U u := by
    refine ⟨ho, hb, continuousOn_id, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact hx.2 (ho.interior_eq.symm ▸ hu)
  have hs : BrouwerDegree.Admissible (fun x => x - u) U 0 := by
    refine ⟨ho, hb, continuous_id.continuousOn.sub continuousOn_const, ?_⟩
    rintro ⟨x, hx, he⟩
    have hxu : x = u := sub_eq_zero.mp he
    exact hx.2 (ho.interior_eq.symm ▸ (hxu.symm ▸ hu))
  have hHad : BrouwerDegree.Admissible (fun x => H (0, x)) U 0 :=
    ⟨ho, hb, hs.2.2.1.congr h0, fun ⟨x, hx, he⟩ =>
      hs.2.2.2 ⟨x, hx, (h0 (frontier_subset_closure hx)).symm.trans he⟩⟩
  have hdeg0 : d.value (fun x => H (0, x)) U 0 = 1 :=
    (d.congr hHad hs h0).trans ((d.value_sub_target hId).symm.trans (d.normalization ho hb hu))
  rw [h1, hdeg0] at hhom
  have hfront : 0 ∉ equation_2_8_1 K F '' frontier U := by
    rintro ⟨x, hx, he⟩
    exact havoid 1 (by simp) x hx (congrFun h1 x ▸ he)
  obtain ⟨x, -, hx⟩ := theorem_2_8_3 d hcl hc hF ho hb hne hlim hfront (hhom ▸ one_ne_zero)
  exact hnone x hx

end FacchineiPang.Chapter02
