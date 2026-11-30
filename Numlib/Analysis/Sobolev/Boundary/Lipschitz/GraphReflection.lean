/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Divergence.Lipschitz

/-!
# Vertical folding across a Lipschitz boundary graph
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace EuclideanSpace

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin (d + 1))
local notation "V'" => EuclideanSpace ℝ (Fin d)

/-- Reflection across the graph along the last coordinate. -/
def graphVerticalReflection (g : V' → ℝ) (x : V) : V :=
  snocLast (init x) (2 * g (init x) - x (Fin.last d))

/-- Fold the lower graph region into the upper region along each vertical line. -/
def graphVerticalFold (g : V' → ℝ) (x : V) : V :=
  snocLast (init x) (g (init x) + |x (Fin.last d) - g (init x)|)

/-- The vertical fold fixes each point on or above the graph. -/
theorem graphVerticalFold_of_ge {g : V' → ℝ} {x : V} (hx : g (init x) ≤ x (Fin.last d)) :
    graphVerticalFold g x = x := by
  unfold graphVerticalFold
  have hlast : g (init x) + (x (Fin.last d) - g (init x)) = x (Fin.last d) := by ring
  rw [abs_of_nonneg (sub_nonneg.mpr hx), hlast, snocLast_init_last]

/-- The vertical fold agrees with vertical reflection on or below the graph. -/
theorem graphVerticalFold_of_le {g : V' → ℝ} {x : V} (hx : x (Fin.last d) ≤ g (init x)) :
    graphVerticalFold g x = graphVerticalReflection g x := by
  unfold graphVerticalFold graphVerticalReflection
  rw [abs_of_nonpos (sub_nonpos.mpr hx)]
  congr 1
  ring

/-- Vertical reflection across the graph of a continuous function is continuous. -/
theorem continuous_graphVerticalReflection {g : V' → ℝ} (hg : Continuous g) :
    Continuous (graphVerticalReflection g) :=
  continuous_snocLast.comp (continuous_init.prodMk
    ((continuous_const.mul (hg.comp continuous_init)).sub continuous_apply_last))

/-- The vertical fold across the graph of a $K$-Lipschitz function is $(2+2K)$-Lipschitz. -/
theorem lipschitzWith_graphVerticalFold {g : V' → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) :
    LipschitzWith (2 + 2 * K) (graphVerticalFold g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  let a (z : V) := z (Fin.last d) - g (init z)
  let b (z : V) := g (init z) + |a z|
  have he : graphVerticalFold g x - graphVerticalFold g y =
      snocLast (init (x - y)) (b x - b y) := by
    ext i
    induction i using Fin.lastCases <;> simp [graphVerticalFold, b, a, PiLp.sub_apply, init_apply]
  have hlast : |(x - y) (Fin.last d)| ≤ ‖x - y‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (Fin.last d)
  have hgraph : |g (init x) - g (init y)| ≤ (K : ℝ) * ‖x - y‖ := by
    refine (hg.norm_sub_le (init x) (init y)).trans ?_
    have hinit : init x - init y = init (x - y) := by ext i; simp [init_apply, PiLp.sub_apply]
    rw [hinit]
    exact mul_le_mul_of_nonneg_left (norm_init_le _) K.coe_nonneg
  have ha : |a x - a y| ≤ (1 + (K : ℝ)) * ‖x - y‖ := by
    have hh : a x - a y = (x - y) (Fin.last d) - (g (init x) - g (init y)) := by
      simp only [a, PiLp.sub_apply]
      ring
    rw [hh]
    calc
      _ ≤ |(x - y) (Fin.last d)| + |g (init x) - g (init y)| := abs_sub _ _
      _ ≤ _ := by rw [add_mul, one_mul]; exact add_le_add hlast hgraph
  have hb : |b x - b y| ≤ (1 + 2 * (K : ℝ)) * ‖x - y‖ := by
    have hh : b x - b y = (g (init x) - g (init y)) + (|a x| - |a y|) := by
      dsimp only [b]
      ring
    rw [hh]
    calc
      _ ≤ |g (init x) - g (init y)| + |(|a x| - |a y|)| := abs_add_le _ _
      _ ≤ (K : ℝ) * ‖x - y‖ + (1 + (K : ℝ)) * ‖x - y‖ :=
        add_le_add hgraph ((abs_abs_sub_abs_le_abs_sub _ _).trans ha)
      _ = _ := by ring
  rw [he]
  calc
    _ ≤ ‖init (x - y)‖ + |b x - b y| := norm_snocLast_le _ _
    _ ≤ ‖x - y‖ + (1 + 2 * (K : ℝ)) * ‖x - y‖ := add_le_add (norm_init_le _) hb
    _ = _ := by push_cast; ring

/-- The vertical reflection preserves Euclidean volume, by translation
and reflection of each one-dimensional volume measure. -/
theorem measurePreserving_graphVerticalReflection {g : V' → ℝ} (hg : Continuous g) :
    MeasurePreserving (graphVerticalReflection g) volume volume := by
  have hr := (continuous_graphVerticalReflection hg).measurable
  refine ⟨hr, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hr hs, ← lintegral_indicator_one (hs.preimage hr),
    ← lintegral_indicator_one hs]
  have h₁ : (s.indicator (1 : V → ℝ≥0∞)) ∘ graphVerticalReflection g =
      (graphVerticalReflection g ⁻¹' s).indicator 1 := by
    ext x
    rfl
  rw [← h₁]
  have hm : Measurable (s.indicator (1 : V → ℝ≥0∞)) := measurable_const.indicator hs
  rw [lintegral_lastInit _ (hm.comp hr).aemeasurable, lintegral_lastInit _ hm.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hp : MeasurePreserving (fun t : ℝ ↦ 2 * g x - t) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg, add_comm] using
      (measurePreserving_add_right (volume : Measure ℝ) (2 * g x)).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hx : Measurable (fun t : ℝ ↦ s.indicator (1 : V → ℝ≥0∞) (snocLast x t)) :=
    hm.comp (continuous_snocLast.comp (continuous_const.prodMk continuous_id)).measurable
  simpa only [Function.comp_apply, graphVerticalReflection, init_snocLast, snocLast_apply_last]
    using hp.lintegral_comp hx

private theorem volume_eq_zero_graph {g : V' → ℝ} (hg : Continuous g) :
    volume {x : V | g (init x) = x (Fin.last d)} = 0 := by
  let G := {x : V | g (init x) = x (Fin.last d)}
  have hG : MeasurableSet G :=
    (isClosed_eq (hg.comp continuous_init) continuous_apply_last).measurableSet
  have hm : Measurable (G.indicator (1 : V → ℝ≥0∞)) := measurable_const.indicator hG
  rw [← lintegral_indicator_one hG, lintegral_lastInit _ hm.aemeasurable]
  have hi (x : V') :
      (fun t : ℝ ↦ G.indicator (1 : V → ℝ≥0∞) (snocLast x t)) =
        ({g x} : Set ℝ).indicator 1 := by
    funext t
    have ht : snocLast x t ∈ G ↔ t ∈ ({g x} : Set ℝ) := by
      simp [G, eq_comm]
    by_cases h : t ∈ ({g x} : Set ℝ)
    · rw [indicator_of_mem (ht.mpr h), indicator_of_mem h]
      rfl
    · rw [indicator_of_notMem (fun hs ↦ h (ht.mp hs)), indicator_of_notMem h]
  simp only [hi, lintegral_indicator_one (measurableSet_singleton _), measure_singleton,
    lintegral_zero]

/-- Each point strictly above the graph has two preimages under the
vertical fold, with the graph itself forming a volume-null set. -/
theorem map_volume_graphVerticalFold {g : V' → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) :
    Measure.map (graphVerticalFold g) volume = (2 : ℕ) • volume.restrict (epigraph g) := by
  let A := epigraph g
  let R := graphVerticalReflection g
  let F := graphVerticalFold g
  have hA : MeasurableSet A := (isOpen_epigraph hg.continuous).measurableSet
  have hR : MeasurePreserving R volume volume :=
    measurePreserving_graphVerticalReflection hg.continuous
  have hF : Measurable F := (lipschitzWith_graphVerticalFold hg).continuous.measurable
  have hG : ∀ᵐ x : V ∂volume, g (init x) ≠ x (Fin.last d) :=
    ae_iff.2 (by simpa only [not_ne_iff] using volume_eq_zero_graph hg.continuous)
  have hcomp : Aᶜ =ᵐ[volume] R ⁻¹' A := by
    filter_upwards [hG] with x hne
    apply propext
    change (¬ g (init x) < x (Fin.last d)) ↔ g (init (R x)) < R x (Fin.last d)
    simp only [R, graphVerticalReflection, init_snocLast, snocLast_apply_last]
    constructor
    · intro h
      have hlt : x (Fin.last d) < g (init x) := lt_of_le_of_ne (not_lt.mp h) hne.symm
      linarith
    · intro h hwrong
      linarith
  have hup : Measure.map F (volume.restrict A) = volume.restrict A := by
    rw [show Measure.map F (volume.restrict A) = Measure.map id (volume.restrict A) from
      Measure.map_congr ((ae_restrict_mem hA).mono fun x hx ↦
        graphVerticalFold_of_ge (mem_epigraph.mp hx).le), Measure.map_id]
  have hdown : Measure.map F (volume.restrict Aᶜ) = volume.restrict A := by
    have hFR : F =ᵐ[volume.restrict Aᶜ] R :=
      (ae_restrict_mem hA.compl).mono fun _ hx ↦ graphVerticalFold_of_le
        (not_lt.mp fun hz ↦ hx (mem_epigraph.mpr hz))
    rw [Measure.map_congr hFR, Measure.restrict_congr_set hcomp]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hR.measurable hs,
      Measure.restrict_apply (hR.measurable hs), Measure.restrict_apply hs,
      ← preimage_inter, hR.measure_preimage (hs.inter hA).nullMeasurableSet]
  change Measure.map F volume = (2 : ℕ) • volume.restrict A
  calc
    _ = Measure.map F (volume.restrict A + volume.restrict Aᶜ) :=
      congrArg (Measure.map F) (Measure.restrict_add_restrict_compl hA).symm
    _ = _ := by rw [Measure.map_add _ _ hF, hup, hdown, two_nsmul]

end EuclideanSpace
