/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.AmbientCRCQ
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section02.BoundedCRCQMultipliers

/-!
# Sequential multiplier bounds under ambient CRCQ
-/

open Bornology Constrained Filter InnerProductSpace Set Topology

namespace FacchineiPang.Chapter03

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "D" => ((ι ⊕ ι) ⊕ κ)

private def signedRows (h : ι → E → ℝ) (g : κ → E → ℝ) : D → E → ℝ :=
  Sum.elim (Sum.elim h (fun i y => -h i y)) g

private def rowIndex : D → (ι ⊕ κ) := Sum.elim (Sum.elim Sum.inl Sum.inl) Sum.inr

omit [Fintype ι] [Fintype κ] in
private theorem signedRows_feasible (h : ι → E → ℝ) (g : κ → E → ℝ) :
    inequalityFeasible (signedRows h g) = feasible h g := by
  ext y
  change (∀ j, signedRows h g j y ≤ 0) ↔ _
  rw [mem_feasible, Sum.forall, Sum.forall]
  constructor
  · rintro ⟨⟨hp, hn⟩, hg⟩
    exact ⟨fun i => le_antisymm (hp i) (neg_nonpos.mp (hn i)), hg⟩
  · rintro ⟨hh, hg⟩
    exact ⟨⟨fun i => (hh i).le, fun i => neg_nonpos.mpr (hh i).ge⟩, hg⟩

private theorem gradient_neg_row {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    gradient (fun y => -f y) x = -gradient f x := by
  apply (toDual ℝ E).injective
  rw [toDual_gradient, map_neg, toDual_gradient]
  change fderiv ℝ (-f) x = -fderiv ℝ f x
  exact hf.hasFDerivAt.neg.fderiv

omit [Fintype ι] [Fintype κ] in
private theorem signedRows_span [DecidableEq ι] [DecidableEq κ] {h : ι → E → ℝ} {g : κ → E → ℝ}
    (hh : ∀ i, ContDiff ℝ 2 (h i)) (J : Finset D) (y : E) :
    Submodule.span ℝ (range fun j : J => gradient (signedRows h g j) y) =
      Submodule.span ℝ (range fun j : J.image rowIndex =>
        gradient (Sum.elim h g j) y) := by
  classical
  let A := Submodule.span ℝ (range fun j : J => gradient (signedRows h g j) y)
  let B := Submodule.span ℝ (range fun j : J.image rowIndex => gradient (Sum.elim h g j) y)
  have hA (j : D) (hj : j ∈ J) : gradient (signedRows h g j) y ∈ A :=
    Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  have hB (j : D) (hj : j ∈ J) : gradient (Sum.elim h g (rowIndex j)) y ∈ B :=
    Submodule.subset_span ⟨⟨rowIndex j, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩, rfl⟩
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨⟨j, hj⟩, rfl⟩
    rcases j with (i | i) | i
    · exact hB _ hj
    · change gradient (fun w => -h i w) y ∈ B
      rw [gradient_neg_row ((hh i).differentiable (by decide) y)]
      exact B.neg_mem (hB (Sum.inl (Sum.inr i)) hj)
    · exact hB _ hj
  · rintro _ ⟨⟨j, hj⟩, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rcases i with (i | i) | i
    · exact hA _ hi
    · have hm := A.neg_mem (hA (Sum.inl (Sum.inr i)) hi)
      change -(gradient (fun y => -h i y) y) ∈ A at hm
      rw [gradient_neg_row ((hh i).differentiable (by decide) y), neg_neg] at hm
      exact hm
    · exact hA _ hi

omit [Fintype ι] [Fintype κ] in
private theorem signedRows_crcq [Finite ι] [Finite κ] {h : ι → E → ℝ} {g : κ → E → ℝ} {x : E}
    (hC : IsAmbientCRCQPoint h g x) (hh : ∀ i, ContDiff ℝ 2 (h i)) :
    IsInequalityCRCQPoint (signedRows h g) x := by
  classical
  refine ⟨by rw [signedRows_feasible]; exact hC.1, ?_⟩
  filter_upwards [hC.2.filter_mono
    (show 𝓝[inequalityFeasible (signedRows h g)] x ≤ 𝓝 x from nhdsWithin_le_nhds)]
    with y hr J hJ
  have hJ' (j : ι ⊕ κ) (hj : j ∈ J.image rowIndex) (k : κ) (he : j = Sum.inr k) :
      k ∈ activeSet g x := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rcases i with (i | i) | i
    · exact (Sum.inl_ne_inr (show (Sum.inl i : ι ⊕ κ) = Sum.inr k from he)).elim
    · exact (Sum.inl_ne_inr (show (Sum.inl i : ι ⊕ κ) = Sum.inr k from he)).elim
    · have he' : i = k := Sum.inr.inj he
      exact he' ▸ hJ hi
  rw [signedRows_span hh, signedRows_span hh]
  exact hr (J.image rowIndex) hJ'

private theorem signedRows_multiplier_sum {h : ι → E → ℝ} {g : κ → E → ℝ}
    (hh : ∀ i, ContDiff ℝ 2 (h i)) (y : E) (l : D → ℝ) :
    (∑ i, l i • gradient (signedRows h g i) y) =
      (∑ i, (l (.inl (.inl i)) - l (.inl (.inr i))) • gradient (h i) y) +
      ∑ j, l (.inr j) • gradient (g j) y := by
  simp only [Fintype.sum_sum_type, signedRows, Sum.elim_inl, Sum.elim_inr]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [gradient_neg_row ((hh i).differentiable (by decide) y), smul_neg, sub_smul, sub_eq_add_neg]

private noncomputable def signedRows_multiplier_fold : (D → ℝ) →ₗ[ℝ] (ι → ℝ) × (κ → ℝ) where
  toFun l := (fun i => l (.inl (.inl i)) - l (.inl (.inr i)), fun j => l (.inr j))
  map_add' l m := by
    apply Prod.ext
    · funext i
      simp only [Pi.add_apply, Prod.fst_add]
      abel
    · rfl
  map_smul' a l := by
    apply Prod.ext
    · funext i
      simp [mul_sub]
    · rfl

/-- **Lemma 3.2.8** of [facchinei2003finite] under ambient CRCQ for a
smooth finite system of equality and inequality constraints. Ambient CRCQ
supplies local multiplier existence through Abadie's condition. -/
theorem lemma_3_2_8_of_ambient_crcq
    {h : ι → E → ℝ} {g : κ → E → ℝ} {F : E → E} {x : E}
    (hh : ∀ i, ContDiff ℝ 2 (h i)) (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hx : IsVariationalInequalitySolution F 0 0 (feasible h g) x)
    (hF : ContinuousWithinAt F (feasible h g) x) (hC : IsAmbientCRCQPoint h g x) :
    HasFixedVISBCQAt F h g x := by
  let c := signedRows h g
  let h₀ (i : Fin 0) (_ : E) : ℝ := i.elim0
  have hc (i : D) : ContDiff ℝ 2 (c i) := by
    rcases i with (i | i) | j
    · exact hh i
    · exact (hh i).neg
    · exact hg j
  have hK : inequalityFeasible c = feasible h g := signedRows_feasible h g
  have hx' : IsVariationalInequalitySolution F 0 0 (inequalityFeasible c) x := by rwa [hK]
  have hM : ∀ᶠ y in 𝓝 x, IsVariationalInequalitySolution F 0 0 (inequalityFeasible c) y →
      (inequalityMultiplierSet (activeSet c y) (fun j => gradient (c j) y) (F y)).Nonempty := by
    filter_upwards [hC.eventually (fun j => (hg j).continuous.continuousAt)] with y hcy
    intro hy
    have hy' := hK ▸ hy
    obtain ⟨μ, ν, hyK⟩ := exists_viKKTPoint_of_isAbadiePoint hy'
      ((hcy hy'.1).isAbadiePoint hh hg)
    let l : D → ℝ := Sum.elim (Sum.elim (fun i => max (μ i) 0) (fun i => max (-(μ i)) 0)) ν
    refine ⟨WithLp.toLp 2 l, ?_, ?_, ?_⟩
    · rintro ((i | i) | i)
      · exact le_max_right _ _
      · exact le_max_right _ _
      · exact hyK.nonneg i
    · intro j hj
      rcases j with (i | i) | i
      · exact (hj ((mem_feasible.mp hy'.1).1 i)).elim
      · exact (hj (by change -(h i y) = 0; rw [(mem_feasible.mp hy'.1).1 i, neg_zero])).elim
      · exact hyK.eq_zero_of_notMem_activeSet hj
    · change F y + ∑ j, l j • gradient (c j) y = 0
      rw [signedRows_multiplier_sum hh]
      have hstat := (isVIKKTPoint_iff.mp hyK).2.1
      simpa only [l, Sum.elim_inl, Sum.elim_inr, max_zero_sub_max_neg_zero_eq_self,
        ← add_assoc, vectorLagrangian] using hstat
  have hfixed := lemma_3_2_8_crcq_of_eventually_exists_multiplier hc
    (signedRows_crcq hC hh) hx' (hK.symm ▸ hF) hM
  have hK₀ : feasible h₀ c = feasible h g := by
    rw [← hK]
    ext y
    simp [mem_feasible, inequalityFeasible]
  refine ⟨hx, fun u hu hut => ?_⟩
  obtain ⟨p, hp, hprop⟩ := hfixed.2 u (fun k => hK₀.symm ▸ hu k) hut
  let fold : (D → ℝ) →L[ℝ] (ι → ℝ) × (κ → ℝ) :=
    signedRows_multiplier_fold.toContinuousLinearMap
  let out (k : ℕ) := fold (p k).2
  have hbo : IsBounded (range out) := by
    let L := fold.comp (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (D → ℝ))
    change IsBounded (range (L ∘ p))
    rw [range_comp]
    exact L.lipschitzWith.isBounded_image hp
  refine ⟨out, hbo, ?_⟩
  filter_upwards [hprop] with k hk
  rw [isVIKKTPoint_iff]
  refine ⟨(hu k).1, ?_, fun j => hk.nonneg (.inr j), fun j => ?_⟩
  · have he := (isVIKKTPoint_iff.mp hk).2.1
    simp only [vectorLagrangian, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at he
    change F (u k) + ∑ i, (p k).2 i • gradient (signedRows h g i) (u k) = 0 at he
    rw [signedRows_multiplier_sum hh] at he
    change F (u k) +
      (∑ i, ((p k).2 (.inl (.inl i)) - (p k).2 (.inl (.inr i))) • gradient (h i) (u k)) +
      ∑ j, (p k).2 (.inr j) • gradient (g j) (u k) = 0
    simpa only [add_assoc] using he
  · exact (isVIKKTPoint_iff.mp hk).2.2.2 (.inr j)

end FacchineiPang.Chapter03
