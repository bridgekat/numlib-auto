/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section04.WeakSharpMinima

/-!
# The quadratic program associated with an affine VI

Nonnegative complementarity products furnish a lower bound for the
quadratic objective on its feasible region.
-/

open Set ConvexAnalysis InnerProductSpace

namespace FacchineiPang.Chapter06

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

local notation "W" => EuclideanSpace ℝ ι
local notation "V" => WithLp 2 (E × W)

/-- The joint primal and multiplier feasible region of (6.4.4) of [facchinei2003finite]. -/
noncomputable def affineKKTQuadraticFeasible (A : E →ₗ[ℝ] E) (q : E)
    (D : E →ₗ[ℝ] W) (b : W) : Set V :=
  {z | q + A z.fst + D.adjoint z.snd = 0 ∧
    (∀ i, D z.fst i ≤ b i) ∧ ∀ i, 0 ≤ z.snd i}

omit [FiniteDimensional ℝ E] in
/-- The objective of the quadratic program (6.4.4) of [facchinei2003finite]. -/
noncomputable def affineKKTQuadraticObjective (A : E →ₗ[ℝ] E) (q : E) (b : W)
    (z : V) : ℝ := inner ℝ (q + A z.fst) z.fst + inner ℝ z.snd b

private theorem affineKKTQuadraticFeasible_polyhedral (A : E →ₗ[ℝ] E) (q : E)
    (D : E →ₗ[ℝ] W) (b : W) : Polyhedral (affineKKTQuadraticFeasible A q D b) := by
  let P : V →ₗ[ℝ] E := WithLp.fstₗ 2 ℝ E W
  let Q : V →ₗ[ℝ] W := WithLp.sndₗ 2 ℝ E W
  let L := A.comp P + D.adjoint.comp Q
  let e (i : ι) : W →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap
  have heq : affineKKTQuadraticFeasible A q D b =
      L ⁻¹' {-q} ∩ ((⋂ i, {z | ((e i).comp (D.comp P)) z ≤ b i}) ∩
        (⋂ i, {z | (-((e i).comp Q)) z ≤ 0})) := by
    ext z
    simp only [affineKKTQuadraticFeasible, mem_ofPred_eq, mem_inter_iff, mem_preimage,
      mem_singleton_iff, mem_iInter, L, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.neg_apply, neg_nonpos, e]
    change (q + A z.fst + D.adjoint z.snd = 0 ∧ _) ↔
      (A z.fst + D.adjoint z.snd = -q ∧ _)
    rw [add_assoc, add_eq_zero_iff_eq_neg']
    rfl
  rw [heq]
  exact ((polyhedral_singleton (-q)).comap L).inter
    ((polyhedral_iInter (fun i => polyhedral_halfSpace ((e i).comp (D.comp P)) (b i))).inter
      (polyhedral_iInter (fun i => polyhedral_halfSpace (-((e i).comp Q)) 0)))

private theorem affineKKTQuadraticObjective_nonneg (A : E →ₗ[ℝ] E) (q : E)
    (D : E →ₗ[ℝ] W) (b : W) {z : V} (hz : z ∈ affineKKTQuadraticFeasible A q D b) :
    0 ≤ affineKKTQuadraticObjective A q b z := by
  obtain ⟨hs, hDx, hmult⟩ := hz
  rw [add_eq_zero_iff_eq_neg] at hs
  rw [affineKKTQuadraticObjective, hs, inner_neg_left, D.adjoint_inner_left,
    ← sub_eq_neg_add, ← inner_sub_right, PiLp.inner_apply]
  exact Finset.sum_nonneg fun i _ => by
    simpa only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, mul_comm] using
      mul_nonneg (hmult i) (sub_nonneg.mpr (hDx i))

/-- **Lemma 6.4.3** of [facchinei2003finite]. The quadratic program
associated with an affine VI has weak sharp minima exactly when its
linearization at every minimizer has the same minimizers. -/
theorem lemma_6_4_3 (A : E →ₗ[ℝ] E) (q : E) (D : E →ₗ[ℝ] W) (b : W)
    (hA : ∀ x, 0 ≤ inner ℝ (A x) x) (hne : (affineKKTQuadraticFeasible A q D b).Nonempty) :
    let K := affineKKTQuadraticFeasible A q D b
    let f := affineKKTQuadraticObjective A q b
    IsWeakSharpMinima f K ↔
      ∀ u ∈ K, IsMinOn f K u →
        {x ∈ K | IsMinOn f K x} = {x ∈ K | inner ℝ (gradient f u) (x - u) ≤ 0} := by
  let P := WithLp.fstₗ 2 ℝ E W
  let Q := WithLp.sndₗ 2 ℝ E W
  let N : V →ₗ[ℝ] V := (WithLp.linearEquiv 2 ℝ (E × W)).symm.toLinearMap.comp
    ((A.comp P + D.adjoint.comp Q).prod (-(D.comp P)))
  let p : V := WithLp.toLp 2 (q, b)
  have hn (z : V) : inner ℝ (N z) z = inner ℝ (A z.fst) z.fst := by
    rw [WithLp.prod_inner_apply]
    change inner ℝ (A z.fst + D.adjoint z.snd) z.fst +
      inner ℝ (-(D z.fst)) z.snd = _
    rw [inner_add_left, D.adjoint_inner_left, inner_neg_left, real_inner_comm z.snd (D z.fst)]
    ring
  have he : (fun z => inner ℝ (N z) z + inner ℝ p z) = affineKKTQuadraticObjective A q b := by
    funext z
    rw [hn, WithLp.prod_inner_apply, affineKKTQuadraticObjective, inner_add_left]
    change inner ℝ (A z.fst) z.fst + (inner ℝ q z.fst + inner ℝ b z.snd) =
      inner ℝ q z.fst + inner ℝ (A z.fst) z.fst + inner ℝ z.snd b
    rw [real_inner_comm b z.snd]
    ring
  have hB : BddBelow (affineKKTQuadraticObjective A q b '' affineKKTQuadraticFeasible A q D b) :=
    ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact affineKKTQuadraticObjective_nonneg A q D b hz⟩
  have h := proposition_6_4_4 (affineKKTQuadraticFeasible_polyhedral A q D b) hne N p
    (fun z => (hn z).symm ▸ hA z.fst) (he.symm ▸ hB)
  simpa only [he] using h

end FacchineiPang.Chapter06
