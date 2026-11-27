/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.QuadrilateralTreeDefect

/-! # Gluing weighted graphs of physical patch moments -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace Filter Function MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "m[" D "]" => volume.restrict (D : Set V)

/-- A signed patch graph with one flux weight per edge. -/
structure StokesWeightedPatchGraph (A E : Type*) where
  tail : E → A
  head : E → A
  weight : E → ℝ

/-- The Euclidean norm weighted by the square roots of the vertex masses. -/
def stokesPatchWeightedNorm {A : Type*} [Fintype A] (mass z : A → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 fun a => Real.sqrt (mass a) * z a : EuclideanSpace ℝ A)‖

/-- For nonnegative masses, its square is the weighted sum of squares. -/
theorem stokesPatchWeightedNorm_sq {A : Type*} [Fintype A]
    (mass : A → ℝ) (hm : ∀ a, 0 ≤ mass a) (z : A → ℝ) :
    stokesPatchWeightedNorm mass z ^ 2 = ∑ a, mass a * z a ^ 2 := by
  unfold stokesPatchWeightedNorm
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hm a)]

namespace StokesWeightedPatchGraph

variable {A E : Type*}

/-- The Euclidean norm of the weighted differences along the signed edges. -/
def edgeNorm [Fintype E] (G : StokesWeightedPatchGraph A E) (z : A → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 fun e => G.weight e * (z (G.tail e) - z (G.head e)) :
    EuclideanSpace ℝ E)‖

private theorem edgeNorm_sq [Fintype E] (G : StokesWeightedPatchGraph A E) (z : A → ℝ) :
    G.edgeNorm z ^ 2 = ∑ e, (G.weight e * (z (G.tail e) - z (G.head e))) ^ 2 := by
  unfold edgeNorm
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]

/-- A weighted potential estimate after subtracting the value at the chosen
root vertex. The vertex masses can be physical patch areas. -/
def AnchoredBound [Fintype A] [Fintype E] (G : StokesWeightedPatchGraph A E)
    (mass : A → ℝ) (root : A) (C : ℝ) : Prop :=
  ∀ z : A → ℝ, stokesPatchWeightedNorm mass (fun a => z a - z root) ≤ C * G.edgeNorm z

section Gluing

variable {J : A → Type*} {F : A → Type*}
  (G : StokesWeightedPatchGraph A E) (Glocal : ∀ a, StokesWeightedPatchGraph (J a) (F a))
  (portal : ∀ a, J a)

/-- Keep each local edge in its cluster and attach every coarse edge to the
fixed portal vertex at each of its two endpoints. -/
def glue : StokesWeightedPatchGraph (Sigma J) (Sigma F ⊕ E) where
  tail := Sum.elim (fun e => ⟨e.1, (Glocal e.1).tail e.2⟩) (fun e => ⟨G.tail e, portal _⟩)
  head := Sum.elim (fun e => ⟨e.1, (Glocal e.1).head e.2⟩) (fun e => ⟨G.head e, portal _⟩)
  weight := Sum.elim (fun e => (Glocal e.1).weight e.2) G.weight

variable [Fintype A] [Fintype E] [∀ a, Fintype (J a)] [∀ a, Fintype (F a)]

omit [∀ a, Fintype (J a)] in
private theorem glue_edgeNorm_sq (z : Sigma J → ℝ) :
    (G.glue Glocal portal).edgeNorm z ^ 2 =
      (∑ a, (Glocal a).edgeNorm (fun j => z ⟨a, j⟩) ^ 2) +
        G.edgeNorm (fun a => z ⟨a, portal a⟩) ^ 2 := by
  simp only [edgeNorm_sq, Fintype.sum_sum_type, Fintype.sum_sigma, glue, Sum.elim_inl,
    Sum.elim_inr]

private theorem weighted_add_le {K : Type*} [Fintype K] (mass f g : K → ℝ) :
    stokesPatchWeightedNorm mass (fun k => f k + g k) ≤
      stokesPatchWeightedNorm mass f + stokesPatchWeightedNorm mass g := by
  unfold stokesPatchWeightedNorm
  let x : EuclideanSpace ℝ K := WithLp.toLp 2 fun k => Real.sqrt (mass k) * f k
  let y : EuclideanSpace ℝ K := WithLp.toLp 2 fun k => Real.sqrt (mass k) * g k
  have h : (WithLp.toLp 2 fun k => Real.sqrt (mass k) * (f k + g k) :
      EuclideanSpace ℝ K) = x + y := by
    apply PiLp.ext
    intro k
    change Real.sqrt (mass k) * (f k + g k) = _
    rw [mul_add]
    rfl
  rw [h]
  exact norm_add_le _ _

omit [Fintype E] in
private theorem localPortalDifference_le
    (mass : Sigma J → ℝ) (hm : ∀ v, 0 ≤ mass v)
    {C₁ : ℝ} (h₁ : 0 ≤ C₁)
    (hloc : ∀ a, (Glocal a).AnchoredBound (fun j => mass ⟨a, j⟩) (portal a) C₁)
    (z : Sigma J → ℝ) :
    stokesPatchWeightedNorm mass (fun v => z v - z ⟨v.1, portal v.1⟩) ≤
      C₁ * Real.sqrt (∑ a, (Glocal a).edgeNorm (fun j => z ⟨a, j⟩) ^ 2) := by
  let f (v : Sigma J) := z v - z ⟨v.1, portal v.1⟩
  let P := Real.sqrt (∑ a, (Glocal a).edgeNorm (fun j => z ⟨a, j⟩) ^ 2)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hP2 : P ^ 2 = ∑ a, (Glocal a).edgeNorm (fun j => z ⟨a, j⟩) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  change stokesPatchWeightedNorm mass f ≤ C₁ * P
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h₁ hP)).mp
  change stokesPatchWeightedNorm mass f ^ 2 ≤ (C₁ * P) ^ 2
  rw [stokesPatchWeightedNorm_sq mass hm, Fintype.sum_sigma, mul_pow, hP2, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hn := hloc a (fun j => z ⟨a, j⟩)
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h₁ (norm_nonneg _))).mpr hn
  change stokesPatchWeightedNorm (fun j : J a => mass ⟨a, j⟩)
      (fun j => z ⟨a, j⟩ - z ⟨a, portal a⟩) ^ 2 ≤ _ at hs
  rw [stokesPatchWeightedNorm_sq _ (fun j => hm ⟨a, j⟩), mul_pow] at hs
  exact hs

set_option maxHeartbeats 2000000 in
-- Split the potential into local portal differences and lifted coarse differences.
/-- Anchored estimates are closed under gluing weighted patch graphs at
portals. Coarse masses are the sums of the masses in each cluster, and
local and coarse constants combine by the square root of the sum of squares. -/
theorem anchoredBound_glue (mass : Sigma J → ℝ) (hm : ∀ v, 0 ≤ mass v)
    (root : A) {C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (hloc : ∀ a, (Glocal a).AnchoredBound (fun j => mass ⟨a, j⟩) (portal a) C₁)
    (hcoarse : G.AnchoredBound (fun a => ∑ j : J a, mass ⟨a, j⟩) root C₂) :
    (G.glue Glocal portal).AnchoredBound mass ⟨root, portal root⟩
      (Real.sqrt (C₁ ^ 2 + C₂ ^ 2)) := by
  intro z
  let zc (a : A) := z ⟨a, portal a⟩
  let f (v : Sigma J) := z v - zc v.1
  let g (v : Sigma J) := zc v.1 - zc root
  let P := Real.sqrt (∑ a, (Glocal a).edgeNorm (fun j => z ⟨a, j⟩) ^ 2)
  let Q := G.edgeNorm zc
  let H := (G.glue Glocal portal).edgeNorm z
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hQ : 0 ≤ Q := norm_nonneg _
  have hH : 0 ≤ H := norm_nonneg _
  have hP2 : P ^ 2 = ∑ a, (Glocal a).edgeNorm (fun j => z ⟨a, j⟩) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hH2 : H ^ 2 = P ^ 2 + Q ^ 2 := by
    rw [hP2]
    exact G.glue_edgeNorm_sq Glocal portal z
  have hf : stokesPatchWeightedNorm mass f ≤ C₁ * P :=
    localPortalDifference_le Glocal portal mass hm h₁ hloc z
  have hg : stokesPatchWeightedNorm mass g ≤ C₂ * Q := by
    have he : stokesPatchWeightedNorm mass g =
        stokesPatchWeightedNorm (fun a => ∑ j : J a, mass ⟨a, j⟩)
          (fun a => zc a - zc root) := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change stokesPatchWeightedNorm mass g ^ 2 =
        stokesPatchWeightedNorm (fun a => ∑ j : J a, mass ⟨a, j⟩)
          (fun a => zc a - zc root) ^ 2
      rw [stokesPatchWeightedNorm_sq mass hm, stokesPatchWeightedNorm_sq _
        (fun a => Finset.sum_nonneg fun j _ => hm ⟨a, j⟩), Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun a _ => ?_
      change (∑ j : J a, mass ⟨a, j⟩ * (zc a - zc root) ^ 2) =
        (∑ j : J a, mass ⟨a, j⟩) * (zc a - zc root) ^ 2
      rw [Finset.sum_mul]
    rw [he]
    exact hcoarse zc
  have he : (fun v : Sigma J => z v - zc root) = (fun v => f v + g v) := by
    funext v
    dsimp only [f, g]
    ring
  change stokesPatchWeightedNorm mass (fun v => z v - zc root) ≤ _
  rw [he]
  refine (weighted_add_le mass f g).trans ((add_le_add hf hg).trans ?_)
  change C₁ * P + C₂ * Q ≤ Real.sqrt (C₁ ^ 2 + C₂ ^ 2) * H
  apply (sq_le_sq₀ (by positivity) (mul_nonneg (Real.sqrt_nonneg _) hH)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), hH2]
  nlinarith only [sq_nonneg (C₁ * Q - C₂ * P)]

end Gluing
end StokesWeightedPatchGraph

section Physical

variable {D : Opens V} [IsFiniteMeasure m[D]] {A : Type*} [Fintype A]
  (T : StokesElementPartition D A)

omit [Fintype A] in
private theorem patchFinite (a : A) : IsFiniteMeasure m[T.cell a] :=
  isFiniteMeasure_of_le m[D] (Measure.restrict_mono (T.cell_le a) le_rfl)

private def patchPressure (c : A → ℝ) : StokesPressure D :=
  ∑ a, c a • stokesCellConstantPressure T a (patchFinite T a)

set_option maxHeartbeats 1250000 in
-- Use the almost-everywhere disjoint volume partition for the pressure hats.
private theorem patchPressure_onCell (c : A → ℝ) (a : A) :
    (patchPressure T c : V → ℝ) =ᵐ[m[T.cell a]] fun _ => c a := by
  classical
  let hat (b : A) := stokesCellConstantPressure T b (patchFinite T b)
  let w (b : A) := c b • hat b
  have hm : m[T.cell a] ≤ m[D] := Measure.restrict_mono (T.cell_le a) le_rfl
  have hh (b : A) : (hat b : V → ℝ) =ᵐ[m[T.cell a]]
      (T.cell b : Set V).indicator (fun _ => (1 : ℝ)) := by
    let _ : IsFiniteMeasure m[T.cell b] := patchFinite T b
    exact (stokesCellPressureExtension_ae T b (fun _ => 1) (memLp_const (1 : ℝ))).filter_mono
      (ae_mono hm)
  have hw (b : A) : (w b : V → ℝ) =ᵐ[m[T.cell a]] fun _ => if b = a then c a else 0 := by
    have hsmul := (Lp.coeFn_smul (c b) (hat b)).filter_mono (ae_mono hm)
    by_cases he : b = a
    · subst b
      filter_upwards [hsmul, hh a, ae_restrict_mem (T.cell a).isOpen.measurableSet] with x h hx hxa
      rw [h, Pi.smul_apply, hx, indicator_of_mem hxa, smul_eq_mul, mul_one, ite_eq_left rfl]
    · have hout : ∀ᵐ x ∂m[T.cell a], x ∉ (T.cell b : Set V) := by
        rw [ae_iff]
        simp only [not_not]
        change m[T.cell a] (T.cell b : Set V) = 0
        rw [Measure.restrict_apply (T.cell b).isOpen.measurableSet, inter_comm]
        exact (T.disjoint (Ne.symm he)).eq
      filter_upwards [hsmul, hh b, hout] with x h hx hxb
      rw [h, Pi.smul_apply, hx, indicator_of_notMem hxb, smul_zero, ite_eq_right he]
  change (⇑(∑ b, w b) : V → ℝ) =ᵐ[m[T.cell a]] fun _ => c a
  filter_upwards [(Lp.coeFn_fun_finsetSum Finset.univ w).filter_mono (ae_mono hm), ae_all_iff.2 hw]
    with x hx h
  rw [hx, Finset.sum_eq_single a]
  · exact (h a).trans (ite_eq_left rfl)
  · exact fun b _ hb => (h b).trans (ite_eq_right hb)
  · simp

private theorem patchPressure_pair (p : StokesPressure D) (c : A → ℝ) :
    ⟪p, patchPressure T c⟫_ℝ = ∑ a, (∫ x in (T.cell a : Set V), p x) * c a := by
  rw [L2.inner_eq_integral_mul, T.integral_mul_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_congr_ae ((patchPressure_onCell T c a).mono fun _ h =>
    congrArg (fun r : ℝ => _ * r) h), integral_mul_const]

private def patchArea (a : A) : ℝ := (volume (T.cell a : Set V)).toReal

omit [IsFiniteMeasure m[D]] in
private theorem integral_partition {f : V → ℝ} (hf : Integrable f m[D]) :
    (∫ x, f x ∂m[D]) = ∑ a, ∫ x, f x ∂m[T.cell a] := by
  have hμ : m[D] = ∑ a, m[T.cell a] := by
    rw [← Measure.restrict_congr_set T.cover]
    exact (Measure.restrict_iUnion_ae T.disjoint (fun a =>
      (T.cell a).isOpen.measurableSet.nullMeasurableSet)).trans (Measure.sum_fintype _)
  exact (congrArg (fun μ : Measure V => ∫ x, f x ∂μ) hμ).trans
    (integral_finsetSum_measure fun a _ =>
      hf.mono_measure (Measure.restrict_mono (T.cell_le a) le_rfl))

private theorem patchPressure_integral (c : A → ℝ) (a : A) :
    (∫ x in (T.cell a : Set V), patchPressure T c x) = patchArea T a * c a := by
  rw [integral_congr_ae (patchPressure_onCell T c a)]
  simp [patchArea, MeasureTheory.measureReal_def]

private theorem patchPressure_norm (c : A → ℝ) :
    ‖patchPressure T c‖ = stokesPatchWeightedNorm (patchArea T) c := by
  have hn : 0 ≤ stokesPatchWeightedNorm (patchArea T) c := norm_nonneg _
  apply (sq_eq_sq₀ (norm_nonneg _) hn).mp
  rw [← real_inner_self_eq_norm_sq, patchPressure_pair T,
    stokesPatchWeightedNorm_sq (patchArea T) (fun _ => ENNReal.toReal_nonneg)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [patchPressure_integral T]
  ring

set_option maxHeartbeats 1250000 in
-- Pair a physical pressure with the cellwise portal-subtracted potential.
/-- A graph estimate weighted by actual open-patch areas bounds the
physical mean-zero volume defect in the seam graph norm. -/
theorem stokesMacroelement_graphDefect_of_anchoredBound {E : Type*} [Fintype E]
    (G : StokesWeightedPatchGraph A E) (root : A) {C : ℝ}
    (h : G.AnchoredBound (fun a => (volume (T.cell a : Set V)).toReal) root C)
    (p : stokesMeanZeroPressure D) (z : A → ℝ) :
    |∑ a, (∫ x in (T.cell a : Set V), (p : StokesPressure D) x) * z a| ≤
      C * ‖p‖ * G.edgeNorm z := by
  let ψ : StokesPressure D := p
  let r (a : A) := ∫ x in (T.cell a : Set V), ψ x
  let c (a : A) := z a - z root
  have hr : ∑ a, r a = 0 :=
    (integral_partition T ((Lp.memLp ψ).integrable (by norm_num))).symm.trans
      ((mem_stokesMeanZeroPressure D ψ).mp p.property)
  have hpair : (∑ a, r a * z a) = ⟪ψ, patchPressure T c⟫_ℝ := by
    rw [patchPressure_pair T]
    change (∑ a, r a * z a) = ∑ a, r a * (z a - z root)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hr, zero_mul, sub_zero]
  change |∑ a, r a * z a| ≤ C * ‖ψ‖ * G.edgeNorm z
  rw [hpair]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [patchPressure_norm T]
  exact (mul_le_mul_of_nonneg_left (h z) (norm_nonneg ψ)).trans_eq (by ring)

/-- The coarse mass in a glued graph is the physical area of the union of
its fine patches whenever they give an almost-everywhere cover. -/
theorem stokesMacroelement_clusterArea_eq_sum
    {I : Type*} {J : I → Type*} [∀ i, Fintype (J i)]
    (T : StokesElementPartition D (Sigma J)) (i : I) (U : Opens V)
    (hcover : (⋃ j : J i, (T.cell ⟨i, j⟩ : Set V)) =ᵐ[volume] (U : Set V)) :
    (volume (U : Set V)).toReal = ∑ j : J i, (volume (T.cell ⟨i, j⟩ : Set V)).toReal := by
  have hdis : Pairwise (AEDisjoint volume on fun j : J i => (T.cell ⟨i, j⟩ : Set V)) := by
    intro j k hjk
    exact T.disjoint (fun he => hjk (sigma_mk_injective he))
  rw [← measure_congr hcover, measure_iUnion₀ hdis (fun j =>
    (T.cell ⟨i, j⟩).isOpen.measurableSet.nullMeasurableSet), tsum_fintype, ENNReal.toReal_sum]
  intro j _
  have hμ := (Measure.restrict_mono (T.cell_le ⟨i, j⟩) le_rfl :
    m[T.cell ⟨i, j⟩] ≤ m[D]) univ
  rw [Measure.restrict_apply_univ] at hμ
  exact (hμ.trans_lt (measure_lt_top _ univ)).ne

end Physical

/-- The directed graph of the rooted tree, with the given edge moments. -/
def StokesRootedPatchTree.weightedGraph {E : Type*} (G : StokesRootedPatchTree E)
    (weight : E → ℝ) : StokesWeightedPatchGraph (Option E) E :=
  ⟨some, G.parent, weight⟩

set_option maxHeartbeats 1700000 in
-- Test exact subtree routing against the physical pressure of the anchored potential.
open scoped Classical in
/-- The physical ancestor-load bound gives the anchored hypothesis needed
for graph gluing. The root pressure coefficient vanishes in the test, so
no division by the area of the root patch is needed. -/
theorem stokesMacroelement_anchoredBound_of_treeLoad
    {D : Opens V} [IsFiniteMeasure m[D]] {E : Type*} [Fintype E]
    (T : StokesElementPartition D (Option E)) (G : StokesRootedPatchTree E)
    (L : ℕ) (hL : ∀ e, G.depth (some e) ≤ L)
    (weight : E → ℝ) (hweight : ∀ e, 0 < weight e) {C : ℝ} (hC : 0 ≤ C)
    (hload : ∀ v, (∑ e ∈ Finset.univ.filter (fun e => v ∈ G.subtree L e),
      stokesMacroelement_treeSubtreeArea T G L e / weight e ^ 2) ≤ C ^ 2) :
    (G.weightedGraph weight).AnchoredBound
      (fun a => (volume (T.cell a : Set V)).toReal) none C := by
  classical
  intro z
  let c (a : Option E) := z a - z none
  let q := patchPressure T c
  let rleaf (e : E) := ∫ x in (T.cell (some e) : Set V), q x
  let r (a : Option E) := a.elim (-∑ e, rleaf e) rleaf
  let f := stokesMacroelement_treeSubtreeFlow T G L q
  let d : EuclideanSpace ℝ E := WithLp.toLp 2 fun e => f e / weight e
  let b : EuclideanSpace ℝ E := WithLp.toLp 2 fun e => weight e * (z (some e) - z (G.parent e))
  have hr : ∑ a, r a = 0 := by
    rw [Fintype.sum_option]
    change -(∑ e, rleaf e) + ∑ e, rleaf e = 0
    exact neg_add_cancel _
  have hq : ‖q‖ ^ 2 = ∑ a, r a * z a := by
    rw [← real_inner_self_eq_norm_sq, patchPressure_pair T, Fintype.sum_option, Fintype.sum_option]
    change (∫ x in (T.cell none : Set V), q x) * (z none - z none) +
      (∑ e, rleaf e * (z (some e) - z none)) =
      (-(∑ e, rleaf e)) * z none + ∑ e, rleaf e * z (some e)
    simp only [sub_self, mul_zero, zero_add, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hf : ‖d‖ ≤ C * ‖q‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [PiLp.norm_sq_eq_of_L2, mul_pow]
    simp only [Real.norm_eq_abs, sq_abs]
    exact stokesMacroelement_treeSubtreeFlow_bound T G L weight hweight hload q
  have hp : (∑ e, f e * (z (some e) - z (G.parent e))) = ⟪d, b⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Real.inner_apply]
    change _ = (f e / weight e) * (weight e * (z (some e) - z (G.parent e)))
    rw [← mul_assoc, div_mul_cancel₀ _ (hweight e).ne']
  have he : ‖q‖ ^ 2 = ⟪d, b⟫_ℝ := by
    rw [hq, G.sum_pairing_eq_subtree L hL r z hr]
    exact hp
  have hle : ‖q‖ ^ 2 ≤ (C * ‖b‖) * ‖q‖ :=
    (le_abs_self _).trans ((congrArg abs he).le.trans
      ((abs_real_inner_le_norm d b).trans
        ((mul_le_mul_of_nonneg_right hf (norm_nonneg _)).trans_eq (by ring))))
  change stokesPatchWeightedNorm (patchArea T) c ≤ C * ‖b‖
  rw [← patchPressure_norm T]
  by_cases hz : ‖q‖ = 0
  · rw [hz]
    positivity
  · rw [pow_two] at hle
    exact le_of_mul_le_mul_right hle (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))

/-- The weighted graph whose edge work is measured by the exact physical
moment of the fitted seam and whose endpoints are its two patch owners. -/
def stokesQuadrilateralSeamGraph {D : Opens V} {I A E : Type*} [Finite I]
    {M : PoissonConvexQuadrilateralMesh D I} (S : E → StokesFittedQuadrilateralSeam M)
    (owner : I → A) : StokesWeightedPatchGraph A E where
  tail e := owner ((S e).embedding.fine 0)
  head e := owner ((S e).embedding.fine 1)
  weight e := (S e).flux

set_option maxHeartbeats 1650000 in
-- Supply the weighted physical defect for the zero base map.
open scoped Classical in
/-- A physical anchored graph bound, with the measured fitted seam
weights, supplies a conservative transfer for enclosed mapped Q₂
velocities on the actual coarse patches. -/
theorem stokesQuadrilateral_conservativeTransfer_of_anchoredGraph
    {D : Opens V} [IsFiniteMeasure m[D]] {I A E : Type*} [Finite I] [Fintype A] [Fintype E]
    (M : PoissonConvexQuadrilateralMesh D I) (S : E → StokesFittedQuadrilateralSeam M)
    {J : A → Type*} [∀ a, Finite (J a)] (T : StokesElementPartition D A)
    (P : ∀ a, PoissonConvexQuadrilateralMesh (T.cell a) (J a))
    (F : ∀ a, StokesQuadrilateralPatchEmbedding M (P a))
    (owner : I → A) (howner : ∀ i a, i ∈ range (F a).fine ↔ owner i = a)
    (N : ℕ) (hN : ∀ i, (Finset.univ.filter fun e => i ∈ range (S e).embedding.fine).card ≤ N)
    {B α C : ℝ} (hB₀ : 0 ≤ B) (hα : 0 < α) (hC : 0 ≤ C)
    (hB : ∀ e, stokesVelocityForm (S e).domain (S e).test (S e).test ≤ B)
    (hcoer : ∀ w : stokesQuadrilateralQ2VelocitySpace M,
      α * ‖w‖ ^ 2 ≤ stokesVelocityForm D w w)
    (root : A)
    (h : (stokesQuadrilateralSeamGraph S owner).AnchoredBound
      (fun a => (volume (T.cell a : Set V)).toReal) root C) :
    ∃ transfer : stokesZeroBoundaryVelocity D → stokesQuadrilateralQ2VelocitySpace M,
      (∀ u, ‖transfer u‖ ≤ (Real.sqrt ((N : ℝ) * B / α) * (2 * C)) * ‖u‖) ∧
      ∀ u a, (∫ x in (T.cell a : Set V), stokesDivergence D (transfer u) x) =
        ∫ x in (T.cell a : Set V), stokesDivergence D u x := by
  let base : stokesZeroBoundaryVelocity D → stokesQuadrilateralQ2VelocitySpace M := fun _ => 0
  have hbase (u : stokesZeroBoundaryVelocity D) : ‖base u‖ ≤ 0 * ‖u‖ := by
    simp only [base, norm_zero, zero_mul, le_refl]
  have hzero (a : A) :
      (∫ x in (T.cell a : Set V), stokesDivergence D (0 : StokesVelocity D) x) = 0 := by
    rw [← stokesIntegratedDivergenceL_apply (T.cell_le a), map_zero]
  have hdiv (u : StokesVelocity D) : ‖stokesDivergence D u‖ ≤ 2 * ‖u‖ := by
    rw [stokesDivergence_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 2, ‖u‖ := Finset.sum_le_sum fun a _ =>
        (norm_weakDeriv_single_le_gradNorm _ _).trans
          ((gradNorm_le_norm _).trans (PiLp.norm_apply_le u a))
      _ = _ := by rw [Fin.sum_univ_two, two_mul]
  obtain ⟨tr, hb, hm⟩ := stokesQuadrilateral_conservativeTransfer_of_graphEstimate
    M S T P F owner howner N hN (K₀ := 0) (K₁ := 2 * C) hB₀ hα
    (by positivity) hB hcoer base hbase (fun u z => by
      let p : stokesMeanZeroPressure D :=
        ⟨stokesDivergence D u, stokesDivergence_mem_meanZero_of_zeroBoundary (d := 0) u⟩
      have hd := stokesMacroelement_graphDefect_of_anchoredBound T _ root h p z
      simp only [base, Submodule.coe_zero, hzero, sub_zero]
      refine hd.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      change C * ‖stokesDivergence D (u : StokesVelocity D)‖ ≤ (2 * C) * ‖(u : StokesVelocity D)‖
      exact (mul_le_mul_of_nonneg_left (hdiv _) hC).trans_eq (by ring))
  exact ⟨tr, fun u => by simpa only [zero_add] using hb u, hm⟩

/-- The total squared weight of the edges attached at a given endpoint. -/
def stokesPatchEndpointWeight {U E : Type*} [Fintype E]
    (endpoint : E → U) (weight : E → ℝ) (v : U) : ℝ := by
  classical
  exact ∑ e ∈ Finset.univ.filter (fun e => endpoint e = v), weight e ^ 2

section Gateways

namespace StokesWeightedPatchGraph

variable {A E : Type*} {J F : A → Type*}
  (G : StokesWeightedPatchGraph A E) (Glocal : ∀ a, StokesWeightedPatchGraph (J a) (F a))
  (tailPatch : ∀ e, J (G.tail e)) (headPatch : ∀ e, J (G.head e))

/-- Glue the local graphs using the actual endpoints of each coarse edge.
Different edges may use different fine vertices in the same cluster. -/
def glueAt : StokesWeightedPatchGraph (Sigma J) (Sigma F ⊕ E) where
  tail := Sum.elim (fun e => ⟨e.1, (Glocal e.1).tail e.2⟩) (fun e => ⟨G.tail e, tailPatch e⟩)
  head := Sum.elim (fun e => ⟨e.1, (Glocal e.1).head e.2⟩) (fun e => ⟨G.head e, headPatch e⟩)
  weight := Sum.elim (fun e => (Glocal e.1).weight e.2) G.weight

variable [Fintype A] [Fintype E] [∀ a, Fintype (J a)] [∀ a, Fintype (F a)]

open scoped Classical in
private theorem weighted_pullback_le {U W : Type*} [Fintype U] [Fintype W]
    (mass : U → ℝ) (hm : ∀ v, 0 ≤ mass v) (endpoint : W → U) (weight : W → ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hbudget : ∀ v, stokesPatchEndpointWeight endpoint weight v ≤ K ^ 2 * mass v) (f : U → ℝ) :
    ‖(WithLp.toLp 2 fun e => weight e * f (endpoint e) : EuclideanSpace ℝ W)‖ ≤
      K * stokesPatchWeightedNorm mass f := by
  classical
  have hn : 0 ≤ stokesPatchWeightedNorm mass f := norm_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK hn)).mp
  change ‖(WithLp.toLp 2 fun e => weight e * f (endpoint e) : EuclideanSpace ℝ W)‖ ^ 2 ≤
    (K * stokesPatchWeightedNorm mass f) ^ 2
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, stokesPatchWeightedNorm_sq mass hm, Finset.mul_sum]
  simp only [Real.norm_eq_abs, sq_abs, mul_pow]
  calc
    _ = ∑ v : U, ∑ e ∈ Finset.univ.filter (fun e => endpoint e = v),
        weight e ^ 2 * f (endpoint e) ^ 2 := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)
        (fun e => weight e ^ 2 * f (endpoint e) ^ 2)
    _ = ∑ v : U, (∑ e ∈ Finset.univ.filter (fun e => endpoint e = v), weight e ^ 2) * f v ^ 2 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun v _ => ?_
      exact (mul_le_mul_of_nonneg_right (hbudget v) (sq_nonneg _)).trans_eq (mul_assoc _ _ _)

private def coarseOnly {L R : Type*} [Fintype L] [Fintype R] (f : R → ℝ) :
    EuclideanSpace ℝ (L ⊕ R) := WithLp.toLp 2 (Sum.elim (fun _ => 0) f)

private theorem norm_coarseOnly {L R : Type*} [Fintype L] [Fintype R] (f : R → ℝ) :
    ‖(coarseOnly f : EuclideanSpace ℝ (L ⊕ R))‖ = ‖(WithLp.toLp 2 f : EuclideanSpace ℝ R)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, coarseOnly,
    Sum.elim_inl, Sum.elim_inr, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero, zero_add]

set_option maxHeartbeats 2250000 in
-- Compare the edge vectors by controlling the endpoint-to-portal differences.
open scoped Classical in
/-- The graph estimate survives moving each coarse edge from its portals to
its actual fine endpoints. At each fine vertex, the sum of the squared
weights of coarse edges ending there is bounded by its mass times a fixed
budget constant squared. Tail and head budgets may differ. -/
theorem anchoredBound_glueAt
    (portal : ∀ a, J a) (mass : Sigma J → ℝ) (hm : ∀ v, 0 ≤ mass v)
    (root : A) {C₁ C₂ Kt Kh : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (hKt : 0 ≤ Kt) (hKh : 0 ≤ Kh)
    (hloc : ∀ a, (Glocal a).AnchoredBound (fun j => mass ⟨a, j⟩) (portal a) C₁)
    (hcoarse : G.AnchoredBound (fun a => ∑ j : J a, mass ⟨a, j⟩) root C₂)
    (ht : ∀ v : Sigma J, stokesPatchEndpointWeight (fun e => ⟨G.tail e, tailPatch e⟩)
      G.weight v ≤ Kt ^ 2 * mass v)
    (hh : ∀ v : Sigma J, stokesPatchEndpointWeight (fun e => ⟨G.head e, headPatch e⟩)
      G.weight v ≤ Kh ^ 2 * mass v) :
    (G.glueAt Glocal tailPatch headPatch).AnchoredBound mass ⟨root, portal root⟩
      (Real.sqrt (C₁ ^ 2 + C₂ ^ 2) * (1 + C₁ * (Kt + Kh))) := by
  classical
  intro z
  let actual := G.glueAt Glocal tailPatch headPatch
  let ideal := G.glue Glocal portal
  let f (v : Sigma J) := z v - z ⟨v.1, portal v.1⟩
  let P := Real.sqrt (∑ a, (Glocal a).edgeNorm (fun j => z ⟨a, j⟩) ^ 2)
  let H := actual.edgeNorm z
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hH : 0 ≤ H := norm_nonneg _
  have hP2 : P ^ 2 = ∑ a, (Glocal a).edgeNorm (fun j => z ⟨a, j⟩) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hPH : P ≤ H := by
    apply (sq_le_sq₀ hP hH).mp
    rw [hP2]
    change _ ≤ actual.edgeNorm z ^ 2
    simp only [edgeNorm_sq, Fintype.sum_sum_type, Fintype.sum_sigma, actual, glueAt,
      Sum.elim_inl, Sum.elim_inr]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hf : stokesPatchWeightedNorm mass f ≤ C₁ * H :=
    (localPortalDifference_le Glocal portal mass hm h₁ hloc z).trans
      (mul_le_mul_of_nonneg_left hPH h₁)
  let ed (Q : StokesWeightedPatchGraph (Sigma J) (Sigma F ⊕ E)) :
      EuclideanSpace ℝ (Sigma F ⊕ E) :=
    WithLp.toLp 2 fun e => Q.weight e * (z (Q.tail e) - z (Q.head e))
  let et : EuclideanSpace ℝ (Sigma F ⊕ E) :=
    coarseOnly fun e => G.weight e * f ⟨G.tail e, tailPatch e⟩
  let eh : EuclideanSpace ℝ (Sigma F ⊕ E) :=
    coarseOnly fun e => G.weight e * f ⟨G.head e, headPatch e⟩
  have hed : ed ideal = ed actual - et + eh := by
    apply PiLp.ext
    rintro (e | e)
    · change _ = _ - (0 : ℝ) + 0
      rw [sub_zero, add_zero]
      rfl
    · change G.weight e * (z ⟨G.tail e, portal (G.tail e)⟩ -
        z ⟨G.head e, portal (G.head e)⟩) =
        G.weight e * (z ⟨G.tail e, tailPatch e⟩ - z ⟨G.head e, headPatch e⟩) -
          G.weight e * f ⟨G.tail e, tailPatch e⟩ + G.weight e * f ⟨G.head e, headPatch e⟩
      dsimp only [f]
      ring
  have het : ‖et‖ ≤ Kt * stokesPatchWeightedNorm mass f := by
    dsimp only [et]
    rw [norm_coarseOnly]
    exact weighted_pullback_le mass hm (fun e => ⟨G.tail e, tailPatch e⟩) G.weight hKt ht f
  have heh : ‖eh‖ ≤ Kh * stokesPatchWeightedNorm mass f := by
    dsimp only [eh]
    rw [norm_coarseOnly]
    exact weighted_pullback_le mass hm (fun e => ⟨G.head e, headPatch e⟩) G.weight hKh hh f
  have hcompare : ideal.edgeNorm z ≤ (1 + C₁ * (Kt + Kh)) * H := by
    change ‖ed ideal‖ ≤ _
    rw [hed]
    calc
      _ ≤ ‖ed actual - et‖ + ‖eh‖ := norm_add_le _ _
      _ ≤ (H + ‖et‖) + ‖eh‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (H + Kt * (C₁ * H)) + Kh * (C₁ * H) :=
        add_le_add (add_le_add le_rfl (het.trans (mul_le_mul_of_nonneg_left hf hKt)))
          (heh.trans (mul_le_mul_of_nonneg_left hf hKh))
      _ = _ := by ring
  have hportal := G.anchoredBound_glue Glocal portal mass hm root h₁ h₂ hloc hcoarse z
  exact hportal.trans ((mul_le_mul_of_nonneg_left hcompare (Real.sqrt_nonneg _)).trans_eq
    (by ring))

end StokesWeightedPatchGraph
end Gateways

end
end ElmanSilvesterWathen.Chapter03
