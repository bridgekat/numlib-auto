/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticGraphOperations

/-!
# Subanalytic graphs of fixed-point trajectories
-/

open Bornology Metric Set

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The fixed-point description of a trajectory gives a subanalytic
graph on the positive half-line when the field is continuous and the
field and projector graphs are subanalytic. -/
theorem isSubanalytic_graph_fixedPointTrajectory {F P : E → E} {u : ℝ → E}
    (hF : Continuous F) (hFg : IsSubanalytic (range fun x => (x, F x)))
    (hPg : IsSubanalytic (range fun x => (x, P x)))
    (hu : ∀ t > (0 : ℝ), ∀ x, P (x - (F x + t • x)) = x ↔ x = u t) :
    IsSubanalytic ((fun t => (t, u t)) '' Ioi (0 : ℝ)) := by
  intro p
  obtain ⟨M, hM⟩ := ((isCompact_closedBall p 1).image
    (hF.comp (continuous_snd : Continuous (Prod.snd : ℝ × E → E)))).isBounded.exists_norm_le
  let r (w : (ℝ × E) × E) := w.1.1
  let x (w : (ℝ × E) × E) := w.1.2
  let y (w : (ℝ × E) × E) := w.2
  let X (w : (ℝ × E) × E) := (x w, y w)
  let Y (w : (ℝ × E) × E) := (x w - (y w + r w • x w), x w)
  let C := closedBall p 1 ×ˢ closedBall (0 : E) M
  let A := C ∩ ({w | 0 < r w} ∩
    (X ⁻¹' range (fun x => (x, F x)) ∩ Y ⁻¹' range (fun x => (x, P x))))
  have hr : AnalyticOnNhd ℝ r univ :=
    analyticOnNhd_fst.comp analyticOnNhd_fst (mapsTo_univ _ _)
  have hx : AnalyticOnNhd ℝ x univ :=
    analyticOnNhd_snd.comp analyticOnNhd_fst (mapsTo_univ _ _)
  have hy : AnalyticOnNhd ℝ y univ := analyticOnNhd_snd
  have hball : IsSemianalytic (closedBall p 1) := by
    rw [← Prod.eta p, ← closedBall_prod_same]
    exact (isSemianalytic_closedBall p.1 1).prod (isSemianalytic_closedBall p.2 1)
  have hC : IsSubanalytic C :=
    (hball.prod (isSemianalytic_closedBall (0 : E) M)).isSubanalytic
  have hA : IsSubanalytic A :=
    hC.inter ((isSemianalytic_setOf_lt analyticOnNhd_const hr).isSubanalytic.inter
      ((hFg.preimage (hx.prod hy)).inter
        (hPg.preimage ((hx.sub (hy.add (hr.smul hx))).prod hx))))
  have hAb : IsBounded A :=
    (isBounded_closedBall.prod isBounded_closedBall).subset inter_subset_left
  have he : Prod.fst '' A = ((fun t => (t, u t)) '' Ioi (0 : ℝ)) ∩ closedBall p 1 := by
    ext z
    constructor
    · rintro ⟨⟨⟨t, v⟩, f⟩, ⟨⟨hb, _⟩, ht, hFt, hPt⟩, rfl⟩
      obtain ⟨w, hw⟩ := hFt
      have hw' : w = v := congrArg Prod.fst hw
      subst w
      have hf : F v = f := congrArg Prod.snd hw
      obtain ⟨s, hs⟩ := hPt
      have hs' : s = v - (f + t • v) := congrArg Prod.fst hs
      subst s
      have hp : P (v - (F v + t • v)) = v := by rw [hf]; exact congrArg Prod.snd hs
      exact ⟨⟨t, ht, Prod.ext rfl ((hu t ht v).mp hp).symm⟩, hb⟩
    · rintro ⟨⟨t, ht, rfl⟩, hb⟩
      have hbf : F (u t) ∈ closedBall (0 : E) M := by
        rw [mem_closedBall, dist_zero_right]
        exact hM _ (mem_image_of_mem (F ∘ Prod.snd) hb)
      have hp := (hu t ht (u t)).mpr rfl
      exact ⟨((t, u t), F (u t)), ⟨⟨hb, hbf⟩, ht, ⟨u t, rfl⟩,
        ⟨u t - (F (u t) + t • u t), Prod.ext rfl hp⟩⟩, rfl⟩
  have hproj := hA.image_fst_of_isCompact_closure hAb.isCompact_closure
  refine (hproj p).congr_on_open isOpen_ball (mem_ball_self one_pos) ?_
  rw [he]
  ext z
  exact ⟨fun hz => ⟨⟨hz.1, ball_subset_closedBall hz.2⟩, hz.2⟩,
    fun hz => ⟨hz.1.1, hz.2⟩⟩

end RealAnalyticGeometry
