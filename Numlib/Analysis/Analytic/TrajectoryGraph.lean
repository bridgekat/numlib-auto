/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticGraphOperations

/-!
# Planar graphs of squared distances along regularization trajectories
-/

open Bornology Metric Set

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Triple" => (ℝ × E) × E

/-- A bounded portion of a uniquely determined trajectory's squared-distance
graph is subanalytic whenever its field and projector have subanalytic graphs. -/
theorem isSubanalytic_truncated_squaredDistanceGraph {F P : E → E} {u : ℝ → E}
    (hF : Continuous F) (hFg : IsSubanalytic (range fun x => (x, F x)))
    (hPg : IsSubanalytic (range fun x => (x, P x)))
    (hu : ∀ t > (0 : ℝ), ∀ x, P (x - (F x + t • x)) = x ↔ x = u t)
    (R : ℝ) (z : E) :
    IsSubanalytic ((fun t => (t, ‖u t - z‖ ^ 2)) ''
      {t ∈ Ioo (0 : ℝ) 1 | u t ∈ closedBall 0 R}) := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : E) R).image hF).isBounded.exists_norm_le
  let r : Triple → ℝ := fun p => p.1.1
  let x : Triple → E := fun p => p.1.2
  let y : Triple → E := Prod.snd
  have hr : AnalyticOnNhd ℝ r univ :=
    analyticOnNhd_fst.comp analyticOnNhd_fst (mapsTo_univ _ _)
  have hx : AnalyticOnNhd ℝ x univ :=
    analyticOnNhd_snd.comp analyticOnNhd_fst (mapsTo_univ _ _)
  have hy : AnalyticOnNhd ℝ y univ := analyticOnNhd_snd
  let C := (Ioo (0 : ℝ) 1 ×ˢ closedBall (0 : E) R) ×ˢ closedBall (0 : E) M
  have ht : IsSubanalytic (Ioo (0 : ℝ) 1) := by
    have h₁ := isSemianalytic_setOf_lt (analyticOnNhd_const (v := (0 : ℝ)))
      (analyticOnNhd_id : AnalyticOnNhd ℝ (id : ℝ → ℝ) univ)
    have h₂ := isSemianalytic_setOf_lt
      (analyticOnNhd_id : AnalyticOnNhd ℝ (id : ℝ → ℝ) univ) (analyticOnNhd_const (v := (1 : ℝ)))
    exact (h₁.inter h₂).isSubanalytic
  have hC : IsSubanalytic C :=
    (ht.prod (isSemianalytic_closedBall (0 : E) R).isSubanalytic).prod
      (isSemianalytic_closedBall (0 : E) M).isSubanalytic
  let X (p : Triple) := (x p, y p)
  let Y (p : Triple) := (x p - (y p + r p • x p), x p)
  let A := C ∩ (X ⁻¹' range (fun x => (x, F x)) ∩ Y ⁻¹' range (fun x => (x, P x)))
  have hA : IsSubanalytic A := hC.inter ((hFg.preimage (hx.prod hy)).inter
    (hPg.preimage ((hx.sub (hy.add (hr.smul hx))).prod hx)))
  have hAb : IsBounded A := (((isBounded_Ioo (a := (0 : ℝ)) (b := 1)).prod
    (isBounded_closedBall (x := (0 : E)) (r := R))).prod
      (isBounded_closedBall (x := (0 : E)) (r := M))).subset inter_subset_left
  let q (p : Triple) := ‖x p - z‖ ^ 2
  have hq : AnalyticOnNhd ℝ q univ :=
    analyticOnNhd_norm_sq.comp (hx.sub analyticOnNhd_const) (mapsTo_univ _ _)
  let B : Set ((ℝ × ℝ) × Triple) := {(p, v) | p.1 = r v ∧ p.2 = q v} ∩ Prod.snd ⁻¹' A
  have hB : IsSubanalytic B := by
    have h₁ : AnalyticOnNhd ℝ (fun p : (ℝ × ℝ) × Triple => p.1.1) univ :=
      analyticOnNhd_fst.comp analyticOnNhd_fst (mapsTo_univ _ _)
    have h₂ : AnalyticOnNhd ℝ (fun p : (ℝ × ℝ) × Triple => p.1.2) univ :=
      analyticOnNhd_snd.comp analyticOnNhd_fst (mapsTo_univ _ _)
    have hp : AnalyticOnNhd ℝ (Prod.snd : (ℝ × ℝ) × Triple → Triple) univ := analyticOnNhd_snd
    have h₃ := hr.comp hp (mapsTo_univ _ _)
    have h₄ := hq.comp hp (mapsTo_univ _ _)
    have hEq := (isSemianalytic_setOf_eq h₁ h₃).inter (isSemianalytic_setOf_eq h₂ h₄)
    exact hEq.isSubanalytic.inter (hA.preimage analyticOnNhd_snd)
  have hBb : IsBounded B := by
    have hcont : Continuous (fun p : Triple => ((r p, q p), p)) :=
      continuousOn_univ.mp ((hr.continuousOn.prodMk hq.continuousOn).prodMk continuousOn_id)
    apply ((hAb.isCompact_closure.image hcont).isBounded).subset
    rintro ⟨⟨s, d⟩, pt⟩ ⟨⟨hs, hd⟩, hpt⟩
    refine ⟨pt, subset_closure hpt, ?_⟩
    exact Prod.ext (Prod.ext hs.symm hd.symm) rfl
  have he : Prod.fst '' B = ((fun t => (t, ‖u t - z‖ ^ 2)) ''
      {t ∈ Ioo (0 : ℝ) 1 | u t ∈ closedBall 0 R}) := by
    ext p
    constructor
    · rintro ⟨⟨⟨s, d⟩, ⟨⟨t, v⟩, f⟩⟩, ⟨⟨hs, hd⟩, ⟨⟨⟨ht, hv⟩, _⟩, hF', hP'⟩⟩, rfl⟩
      have hf : F v = f := by
        obtain ⟨v', he⟩ := hF'
        have hv' : v' = v := congrArg Prod.fst he
        subst v'
        exact congrArg Prod.snd he
      have hp : P (v - (f + t • v)) = v := by
        obtain ⟨v', he⟩ := hP'
        have hv' : v' = v - (f + t • v) := congrArg Prod.fst he
        subst v'
        exact congrArg Prod.snd he
      have hvu : v = u t := (hu t ht.1 v).mp (by rwa [hf])
      refine ⟨t, ⟨ht, hvu ▸ hv⟩, Prod.ext hs.symm ?_⟩
      change d = ‖v - z‖ ^ 2 at hd
      change ‖u t - z‖ ^ 2 = d
      rw [← hvu, hd]
    · rintro ⟨t, ⟨ht, hv⟩, rfl⟩
      let pt : Triple := ((t, u t), F (u t))
      have hm : F (u t) ∈ closedBall 0 M := by
        rw [mem_closedBall, dist_zero_right]
        exact hM _ (mem_image_of_mem F hv)
      have hp : P (u t - (F (u t) + t • u t)) = u t := (hu t ht.1 _).mpr rfl
      refine ⟨((t, ‖u t - z‖ ^ 2), pt), ⟨⟨rfl, rfl⟩, ⟨⟨⟨ht, hv⟩, hm⟩, ⟨u t, rfl⟩, ?_⟩⟩, rfl⟩
      exact ⟨u t - (F (u t) + t • u t), Prod.ext rfl hp⟩
  rw [← he]
  exact hB.image_fst_of_isCompact_closure hBb.isCompact_closure

end RealAnalyticGeometry
