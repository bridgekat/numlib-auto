/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.QuadrilateralSeamTransfer

/-! # Physical patch-moment bounds on weighted rooted trees -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace Filter Function MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "m[" D "]" => volume.restrict (D : Set V)

/-- A rooted patch tree indexed by its nonroot vertices. Each edge leads
from its own vertex to its parent, and the depth decreases by one at
every nonroot step. -/
structure StokesRootedPatchTree (E : Type*) where
  parent : E → Option E
  depth : Option E → ℕ
  root_depth : depth none = 0
  child_depth : ∀ e, depth (some e) = depth (parent e) + 1

namespace StokesRootedPatchTree

variable {E : Type*} (G : StokesRootedPatchTree E)

/-- Follow the edge towards the parent, fixing the root. -/
def step : Option E → Option E
  | none => none
  | some e => G.parent e

private theorem depth_step (v : Option E) : G.depth (G.step v) = G.depth v - 1 := by
  cases v with
  | none => simp [step, G.root_depth]
  | some e => rw [G.child_depth]; rfl

private theorem depth_iterate (k : ℕ) (v : Option E) :
    G.depth (G.step^[k] v) = G.depth v - k := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, G.depth_step]
    omega

private theorem iterate_root {L : ℕ} {v : Option E} (hL : G.depth v ≤ L) :
    G.step^[L] v = none := by
  have h := G.depth_iterate L v
  rw [Nat.sub_eq_zero_of_le hL] at h
  cases hr : G.step^[L] v with
  | none => rfl
  | some e => rw [hr, G.child_depth] at h; omega

private theorem visit_unique {v : Option E} {e : E} {j k : ℕ}
    (hj : G.step^[j] v = some e) (hk : G.step^[k] v = some e) : j = k := by
  have h₁ := G.depth_iterate j v
  have h₂ := G.depth_iterate k v
  rw [hj, G.child_depth] at h₁
  rw [hk, G.child_depth] at h₂
  omega

/-- A root with an arbitrary collection of branches and a collection of
leaves assigned to those branches. -/
def twoLevel {B L : Type*} (attach : L → B) : StokesRootedPatchTree (B ⊕ L) where
  parent := Sum.elim (fun _ => none) (fun l => some (Sum.inl (attach l)))
  depth
    | none => 0
    | some (.inl _) => 1
    | some (.inr _) => 2
  root_depth := rfl
  child_depth := fun e => by cases e <;> rfl

/-- The two-level constructor has depth bounded by two. -/
theorem twoLevel_depth_le {B L : Type*} (attach : L → B) (e : B ⊕ L) :
    (twoLevel attach).depth (some e) ≤ 2 := by
  cases e
  · change 1 ≤ 2; decide
  · exact le_rfl

variable [Fintype E]

/-- The descendants of the child of an edge, including the child itself.
The search length may be any upper bound for the tree depth. -/
def subtree (L : ℕ) (e : E) : Finset E := by
  classical
  exact Finset.univ.filter fun v => ∃ j < L, G.step^[j] (some v) = some e

/-- A vertex belongs to an edge's subtree exactly when its parent path
visits that edge's child before the prescribed depth bound. -/
theorem mem_subtree {L : ℕ} {e v : E} :
    v ∈ G.subtree L e ↔ ∃ j < L, G.step^[j] (some v) = some e := by
  classical
  simp [subtree]

/-- At depth two an edge contains its child and exactly the leaves
attached to that child if it is a branch. -/
theorem mem_twoLevel_subtree {B L : Type*} [Fintype B] [Fintype L]
    (attach : L → B) (v e : B ⊕ L) :
    v ∈ (twoLevel attach).subtree 2 e ↔
      v = e ∨ ∃ l : L, v = Sum.inr l ∧ e = Sum.inl (attach l) := by
  rw [mem_subtree]
  constructor
  · rintro ⟨j, hj, hv⟩
    have hk : j = 0 ∨ j = 1 := by omega
    rcases hk with rfl | rfl
    · exact Or.inl (Option.some.inj hv)
    · rw [Function.iterate_one] at hv
      cases v with
      | inl b =>
          change (none : Option (B ⊕ L)) = some e at hv
          cases hv
      | inr l => exact Or.inr ⟨l, rfl, (Option.some.inj hv).symm⟩
  · rintro (rfl | ⟨l, rfl, rfl⟩)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, by rw [Function.iterate_one]; rfl⟩

open scoped Classical in
private theorem path_sum {L : ℕ} (v : E) (hL : G.depth (some v) ≤ L) (z : Option E → ℝ) :
    (∑ e, if v ∈ G.subtree L e then z (some e) - z (G.parent e) else 0) =
      z (some v) - z none := by
  classical
  let a (k : ℕ) := G.step^[k] (some v)
  let d (e : E) := z (some e) - z (G.parent e)
  have hv (e : E) : (∑ k ∈ Finset.range L, if a k = some e then d e else 0) =
      if v ∈ G.subtree L e then d e else 0 := by
    by_cases h : v ∈ G.subtree L e
    · obtain ⟨j, hj, he⟩ := G.mem_subtree.mp h
      rw [ite_eq_left h, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
      · exact ite_eq_left he
      · intro k _ hne
        exact ite_eq_right fun hk => hne (G.visit_unique hk he)
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun k hk => ite_eq_right fun he =>
        h (G.mem_subtree.mpr ⟨k, Finset.mem_range.mp hk, he⟩)
  have he (k : ℕ) : (∑ e, if a k = some e then d e else 0) =
      z (a k) - z (a (k + 1)) := by
    have ha : a (k + 1) = G.step (a k) := Function.iterate_succ_apply' ..
    rw [ha]
    cases heq : a k with
    | none => simp [step]
    | some e =>
      rw [Finset.sum_eq_single e]
      · simp [d, step]
      · intro f _ hf
        simp [Ne.symm hf]
      · simp
  change (∑ e, if v ∈ G.subtree L e then d e else 0) = _
  simp_rw [← hv]
  rw [Finset.sum_comm]
  simp_rw [he]
  rw [Finset.sum_range_sub' (fun k => z (a k)), show a 0 = some v from rfl,
    show a L = none from G.iterate_root hL]

set_option maxHeartbeats 1250000 in
-- Exchange the finite edge and patch sums after telescoping the parent paths.
/-- Given a balanced vector of patch moments, the signed flow on an edge
is the sum of its subtree moments. Pairing this flow with parent
differences gives the original patch-moment pairing. -/
theorem sum_pairing_eq_subtree (L : ℕ) (hL : ∀ v, G.depth (some v) ≤ L)
    (r z : Option E → ℝ) (hr : ∑ a, r a = 0) :
    (∑ a, r a * z a) =
      ∑ e, (∑ v ∈ G.subtree L e, r (some v)) * (z (some e) - z (G.parent e)) := by
  classical
  let d (e : E) := z (some e) - z (G.parent e)
  change (∑ a, r a * z a) = ∑ e, (∑ v ∈ G.subtree L e, r (some v)) * d e
  calc
    _ = ∑ v : E, r (some v) * (z (some v) - z none) := by
      rw [Fintype.sum_option] at hr ⊢
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      linarith only [congrArg (fun t : ℝ => t * z none) hr]
    _ = ∑ v : E, ∑ e, if v ∈ G.subtree L e then r (some v) * d e else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← G.path_sum v (hL v) z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs
      · rfl
      · rw [mul_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul]
      simp only [subtree, Finset.sum_filter, Finset.mem_filter, Finset.mem_univ, true_and]

open scoped Classical in
/-- The sum of the signed incident subtree flows equals the prescribed
moment at every vertex, including the root. -/
theorem subtreeFlow_incidence (L : ℕ) (hL : ∀ v, G.depth (some v) ≤ L)
    (r : Option E → ℝ) (hr : ∑ a, r a = 0) (a : Option E) :
    let f (e : E) := ∑ v ∈ G.subtree L e, r (some v)
    (∑ e, ((if some e = a then f e else 0) -
      (if G.parent e = a then f e else 0))) = r a := by
  classical
  intro f
  let z (b : Option E) : ℝ := if b = a then 1 else 0
  have hpair := G.sum_pairing_eq_subtree L hL r z hr
  have hleft : (∑ b, r b * z b) = r a := by
    rw [Finset.sum_eq_single a]
    · simp [z]
    · intro b _ hba
      simp [z, hba]
    · simp
  rw [hleft] at hpair
  refine (Finset.sum_congr rfl fun e _ => ?_).trans hpair.symm
  change _ = f e * (z (some e) - z (G.parent e))
  dsimp only [z]
  split_ifs <;> ring

open scoped Classical in
/-- At most the prescribed path length many edges have subtrees containing
any one vertex. -/
theorem card_ancestors_le (L : ℕ) (v : E) :
    (Finset.univ.filter fun e => v ∈ G.subtree L e).card ≤ L := by
  classical
  let A := Finset.univ.filter fun e => v ∈ G.subtree L e
  let P := (Finset.range L).image fun j => G.step^[j] (some v)
  have h : A.image some ⊆ P := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, heq⟩ := G.mem_subtree.mp (Finset.mem_filter.mp he).2
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, heq⟩
  calc
    A.card = (A.image some).card :=
      (Finset.card_image_of_injective _ (Option.some_injective E)).symm
    _ ≤ P.card := Finset.card_le_card h
    _ ≤ (Finset.range L).card := Finset.card_image_le
    _ = L := Finset.card_range L

end StokesRootedPatchTree

section Physical

variable {D : Opens V} [IsFiniteMeasure m[D]] {E : Type*} [Fintype E]
  (T : StokesElementPartition D (Option E)) (G : StokesRootedPatchTree E)

omit [IsFiniteMeasure m[D]] in
private theorem partition_measure :
    m[D] = ∑ a, m[T.cell a] := by
  rw [← Measure.restrict_congr_set T.cover]
  exact (Measure.restrict_iUnion_ae T.disjoint (fun a =>
    (T.cell a).isOpen.measurableSet.nullMeasurableSet)).trans (Measure.sum_fintype _)

private def subtreeMeasure (L : ℕ) (e : E) : Measure V :=
  ∑ v ∈ G.subtree L e, m[T.cell (some v)]

omit [IsFiniteMeasure m[D]] in
private theorem subtreeMeasure_le (L : ℕ) (e : E) : subtreeMeasure T G L e ≤ m[D] := by
  rw [partition_measure T, Fintype.sum_option]
  intro s
  change subtreeMeasure T G L e s ≤ (m[T.cell none] + ∑ v, m[T.cell (some v)]) s
  rw [subtreeMeasure, Measure.add_apply, Measure.finsetSum_apply, Measure.finsetSum_apply]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => zero_le)).trans (le_add_of_nonneg_left zero_le)

/-- The physical area on the child side of an edge of the rooted tree. -/
def stokesMacroelement_treeSubtreeArea (L : ℕ) (e : E) : ℝ :=
  (subtreeMeasure T G L e univ).toReal

/-- The subtree area is the sum of the actual constituent open-patch areas. -/
theorem stokesMacroelement_treeSubtreeArea_eq_sum (L : ℕ) (e : E) :
    stokesMacroelement_treeSubtreeArea T G L e =
      ∑ v ∈ G.subtree L e, (volume (T.cell (some v) : Set V)).toReal := by
  rw [stokesMacroelement_treeSubtreeArea, subtreeMeasure, Measure.finsetSum_apply,
    ENNReal.toReal_sum]
  · simp only [Measure.restrict_apply_univ]
  · intro v _
    exact ((Measure.restrict_mono (T.cell_le (some v)) le_rfl : m[T.cell (some v)] ≤ m[D])
      univ |>.trans_lt (measure_lt_top _ _)).ne

/-- A bound on individual patch area and a bound on the sum of squared
seam weights in each subtree give the needed subtree area bound. -/
theorem stokesMacroelement_treeSubtreeArea_le_of_packing (L : ℕ) (weight : E → ℝ)
    {C H : ℝ}
    (hpatch : ∀ v, (volume (T.cell (some v) : Set V)).toReal ≤ C ^ 2 * weight v ^ 2)
    (hpack : ∀ e, (∑ v ∈ G.subtree L e, weight v ^ 2) ≤ H ^ 2 * weight e ^ 2)
    (e : E) :
    stokesMacroelement_treeSubtreeArea T G L e ≤ (C * H) ^ 2 * weight e ^ 2 := by
  rw [stokesMacroelement_treeSubtreeArea_eq_sum T G L e]
  calc
    _ ≤ ∑ v ∈ G.subtree L e, C ^ 2 * weight v ^ 2 :=
      Finset.sum_le_sum fun v _ => hpatch v
    _ ≤ C ^ 2 * (H ^ 2 * weight e ^ 2) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hpack e) (sq_nonneg _)
    _ = _ := by ring

/-- The signed patch-moment flow through an edge, directed from the child
subtree to its parent. -/
def stokesMacroelement_treeSubtreeFlow (L : ℕ) (p : StokesPressure D) (e : E) : ℝ :=
  ∑ v ∈ G.subtree L e, ∫ x in (T.cell (some v) : Set V), p x

private theorem moment_sq_le {μ : Measure V} (hμ : μ ≤ m[D]) (p : StokesPressure D) :
    (∫ x, p x ∂μ) ^ 2 ≤ (μ univ).toReal * ∫ x, p x ^ 2 ∂μ := by
  let _ : IsFiniteMeasure μ := isFiniteMeasure_of_le m[D] hμ
  let q := Lp.monoMeasureL hμ p
  let c : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp fun _ => 1
  have hc : (c : V → ℝ) =ᵐ[μ] fun _ => (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
  have hq : (q : V → ℝ) =ᵐ[μ] p := Lp.coeFn_monoMeasureL hμ p
  have hpair : ⟪c, q⟫_ℝ = ∫ x, p x ∂μ := by
    rw [L2.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [hc, hq] with x hx hy
    rw [hx, hy, one_mul]
  have hcn : ‖c‖ ^ 2 = (μ univ).toReal := by
    rw [L2.norm_sq_eq_integral_sq]
    have h : (fun x => c x ^ 2) =ᵐ[μ] fun _ => (1 : ℝ) := by
      filter_upwards [hc] with x hx
      rw [hx, one_pow]
    rw [integral_congr_ae h]
    simp [MeasureTheory.measureReal_def]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm c q) 2
  rw [hpair, sq_abs, mul_pow, hcn, L2.norm_sq_eq_integral_sq,
    integral_congr_ae (hq.mono fun _ hx => congrArg (fun r : ℝ => r ^ 2) hx)] at h
  exact h

omit [IsFiniteMeasure m[D]] in
private theorem integral_subtree (L : ℕ) (e : E) {f : V → ℝ} (hf : Integrable f m[D]) :
    (∫ x, f x ∂subtreeMeasure T G L e) = ∑ v ∈ G.subtree L e,
      ∫ x in (T.cell (some v) : Set V), f x :=
  integral_finsetSum_measure fun v _ =>
    hf.mono_measure (Measure.restrict_mono (T.cell_le (some v)) le_rfl)

omit [IsFiniteMeasure m[D]] in
private theorem integral_partition {f : V → ℝ} (hf : Integrable f m[D]) :
    (∫ x, f x ∂m[D]) = ∑ a, ∫ x, f x ∂m[T.cell a] := by
  exact (congrArg (fun μ : Measure V => ∫ x, f x ∂μ) (partition_measure T)).trans
    (integral_finsetSum_measure fun a _ =>
      hf.mono_measure (Measure.restrict_mono (T.cell_le a) le_rfl))

open scoped Classical in
private theorem sum_weighted_subtrees (L : ℕ) (w g : E → ℝ) :
    (∑ e, w e * ∑ v ∈ G.subtree L e, g v) =
      ∑ v, g v * ∑ e ∈ Finset.univ.filter (fun e => v ∈ G.subtree L e), w e := by
  classical
  have hr (e : E) : (∑ v ∈ G.subtree L e, g v) =
      ∑ v, if v ∈ G.subtree L e then g v else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_of_subset (Finset.subset_univ _)]
  simp_rw [hr, Finset.mul_sum, Finset.sum_filter]
  calc
    _ = ∑ e, ∑ v, if v ∈ G.subtree L e then w e * g v else 0 := by
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    _ = ∑ v, ∑ e, if v ∈ G.subtree L e then w e * g v else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> simp [mul_comm]

set_option maxHeartbeats 1400000 in
-- Use Cauchy–Schwarz on the physical subtree measure and sum by ancestry.
open scoped Classical in
/-- The squared normalized flow is bounded by the largest sum of area-to-flux
ratios along a parent path. The ratios use the entire physical subtree area
and the square of the actual edge moment. -/
theorem stokesMacroelement_treeSubtreeFlow_bound (L : ℕ) (weight : E → ℝ)
    (hweight : ∀ e, 0 < weight e) {C : ℝ}
    (hload : ∀ v, (∑ e ∈ Finset.univ.filter (fun e => v ∈ G.subtree L e),
      stokesMacroelement_treeSubtreeArea T G L e / weight e ^ 2) ≤ C ^ 2)
    (p : StokesPressure D) :
    (∑ e, (stokesMacroelement_treeSubtreeFlow T G L p e / weight e) ^ 2) ≤
      C ^ 2 * ‖p‖ ^ 2 := by
  classical
  let A (e : E) := stokesMacroelement_treeSubtreeArea T G L e / weight e ^ 2
  let g (v : E) := ∫ x in (T.cell (some v) : Set V), p x ^ 2
  have hg (v : E) : 0 ≤ g v := integral_nonneg fun _ => sq_nonneg _
  have hlocal (e : E) :
      (stokesMacroelement_treeSubtreeFlow T G L p e / weight e) ^ 2 ≤
        A e * ∑ v ∈ G.subtree L e, g v := by
    have h := moment_sq_le (subtreeMeasure_le T G L e) p
    rw [integral_subtree T G L e ((Lp.memLp p).integrable (by norm_num)),
      integral_subtree T G L e (Lp.memLp p).integrable_sq] at h
    dsimp only [stokesMacroelement_treeSubtreeFlow, A, stokesMacroelement_treeSubtreeArea, g]
    rw [div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (sq_pos_of_pos (hweight e))]
    exact h
  calc
    _ ≤ ∑ e, A e * ∑ v ∈ G.subtree L e, g v := Finset.sum_le_sum fun e _ => hlocal e
    _ = ∑ v, g v * ∑ e ∈ Finset.univ.filter (fun e => v ∈ G.subtree L e), A e :=
      sum_weighted_subtrees G L A g
    _ ≤ ∑ v, g v * C ^ 2 :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hload v) (hg v)
    _ ≤ _ := by
      rw [← Finset.sum_mul, L2.norm_sq_eq_integral_sq,
        integral_partition T (Lp.memLp p).integrable_sq, Fintype.sum_option, mul_comm (C ^ 2)]
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)) (sq_nonneg C)

set_option maxHeartbeats 1400000 in
-- Pair the explicit subtree flow with weighted edge differences in Euclidean space.
open scoped Classical in
/-- The physical dual graph estimate follows from a uniform bound on the
sum of area-to-squared-flux ratios along each parent path. The criterion
allows varying path lengths and independently scaled physical seams. -/
theorem stokesMacroelement_treeGraph_defect (L : ℕ) (hL : ∀ e, G.depth (some e) ≤ L)
    (weight : E → ℝ) (hweight : ∀ e, 0 < weight e) {C : ℝ} (hC : 0 ≤ C)
    (hload : ∀ v, (∑ e ∈ Finset.univ.filter (fun e => v ∈ G.subtree L e),
      stokesMacroelement_treeSubtreeArea T G L e / weight e ^ 2) ≤ C ^ 2)
    (p : stokesMeanZeroPressure D) (z : Option E → ℝ) :
    |∑ a, (∫ x in (T.cell a : Set V), (p : StokesPressure D) x) * z a| ≤
      C * ‖p‖ * ‖(WithLp.toLp 2 fun e => weight e * (z (some e) - z (G.parent e)) :
        EuclideanSpace ℝ E)‖ := by
  let ψ : StokesPressure D := p
  let r (a : Option E) := ∫ x in (T.cell a : Set V), ψ x
  let f := stokesMacroelement_treeSubtreeFlow T G L ψ
  let d : EuclideanSpace ℝ E := WithLp.toLp 2 fun e => f e / weight e
  let b : EuclideanSpace ℝ E := WithLp.toLp 2 fun e => weight e * (z (some e) - z (G.parent e))
  have hz : (∫ x in (D : Set V), ψ x) = 0 :=
    (mem_stokesMeanZeroPressure D ψ).mp p.property
  have hr : ∑ a, r a = 0 :=
    (integral_partition T ((Lp.memLp ψ).integrable (by norm_num))).symm.trans hz
  have hn : ‖d‖ ≤ C * ‖p‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    change ‖d‖ ^ 2 ≤ (C * ‖ψ‖) ^ 2
    rw [PiLp.norm_sq_eq_of_L2, mul_pow]
    simp only [Real.norm_eq_abs, sq_abs]
    exact stokesMacroelement_treeSubtreeFlow_bound T G L weight hweight hload ψ
  have hp : (∑ e, f e * (z (some e) - z (G.parent e))) = ⟪d, b⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Real.inner_apply]
    change _ = (f e / weight e) * (weight e * (z (some e) - z (G.parent e)))
    rw [← mul_assoc, div_mul_cancel₀ _ (hweight e).ne']
  change |∑ a, r a * z a| ≤ C * ‖p‖ * ‖b‖
  rw [G.sum_pairing_eq_subtree L hL r z hr]
  change |∑ e, f e * (z (some e) - z (G.parent e))| ≤ _
  rw [hp]
  exact (abs_real_inner_le_norm d b).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

omit [IsFiniteMeasure m[D]] in
open scoped Classical in
/-- A common subtree area bound gives an ancestor load bound by that
ratio times the maximum number of parent steps. -/
theorem stokesMacroelement_treeAncestorLoad_le_of_subtreeArea (L : ℕ) (weight : E → ℝ)
    (hweight : ∀ e, 0 < weight e) {C : ℝ}
    (harea : ∀ e, stokesMacroelement_treeSubtreeArea T G L e ≤ C ^ 2 * weight e ^ 2)
    (v : E) :
    (∑ e ∈ Finset.univ.filter (fun e => v ∈ G.subtree L e),
      stokesMacroelement_treeSubtreeArea T G L e / weight e ^ 2) ≤ (C * Real.sqrt L) ^ 2 := by
  let A := Finset.univ.filter fun e => v ∈ G.subtree L e
  have hrow (e : E) : stokesMacroelement_treeSubtreeArea T G L e / weight e ^ 2 ≤ C ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos (hweight e))).mpr (harea e)
  change (∑ e ∈ A, _) ≤ _
  calc
    _ ≤ ∑ _ ∈ A, C ^ 2 := Finset.sum_le_sum fun e _ => hrow e
    _ = (A.card : ℝ) * C ^ 2 := by simp
    _ ≤ (L : ℝ) * C ^ 2 := mul_le_mul_of_nonneg_right
      (by exact_mod_cast G.card_ancestors_le L v) (sq_nonneg C)
    _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]

open scoped Classical in
/-- For a tree of depth at most L, an individual subtree area bound by
C squared times its squared seam flux implies the physical graph defect
bound with constant C times the square root of L. -/
theorem stokesMacroelement_treeGraph_defect_of_subtreeArea (L : ℕ)
    (hL : ∀ e, G.depth (some e) ≤ L) (weight : E → ℝ)
    (hweight : ∀ e, 0 < weight e) {C : ℝ} (hC : 0 ≤ C)
    (harea : ∀ e, stokesMacroelement_treeSubtreeArea T G L e ≤ C ^ 2 * weight e ^ 2)
    (p : stokesMeanZeroPressure D) (z : Option E → ℝ) :
    |∑ a, (∫ x in (T.cell a : Set V), (p : StokesPressure D) x) * z a| ≤
      (C * Real.sqrt L) * ‖p‖ * ‖(WithLp.toLp 2 fun e =>
        weight e * (z (some e) - z (G.parent e)) : EuclideanSpace ℝ E)‖ := by
  refine stokesMacroelement_treeGraph_defect T G L hL weight hweight
    (mul_nonneg hC (Real.sqrt_nonneg _))
    (stokesMacroelement_treeAncestorLoad_le_of_subtreeArea T G L weight hweight harea) p z

end Physical

set_option maxHeartbeats 1700000 in
-- Specialize the physical graph estimate to the zero base map on the fitted mesh.
open scoped Classical in
/-- Fitted seams on a rooted patch tree give a mesh-uniform conservative
transfer from a common bound on the sums of physical subtree-area-to-
squared-flux ratios along parent paths. The root may have arbitrary area. -/
theorem stokesQuadrilateral_conservativeTransfer_of_treeLoad
    {D : Opens V} [IsFiniteMeasure m[D]] {I E : Type*} [Finite I] [Fintype E]
    (M : PoissonConvexQuadrilateralMesh D I) (S : E → StokesFittedQuadrilateralSeam M)
    (G : StokesRootedPatchTree E) (L : ℕ) (hL : ∀ e, G.depth (some e) ≤ L)
    {J : Option E → Type*} [∀ a, Finite (J a)]
    (T : StokesElementPartition D (Option E))
    (P : ∀ a, PoissonConvexQuadrilateralMesh (T.cell a) (J a))
    (F : ∀ a, StokesQuadrilateralPatchEmbedding M (P a))
    (owner : I → Option E) (howner : ∀ i a, i ∈ range (F a).fine ↔ owner i = a)
    (hchild : ∀ e, owner ((S e).embedding.fine 0) = some e)
    (hparent : ∀ e, owner ((S e).embedding.fine 1) = G.parent e)
    (N : ℕ) (hN : ∀ i, (Finset.univ.filter fun e => i ∈ range (S e).embedding.fine).card ≤ N)
    {B α C : ℝ} (hB₀ : 0 ≤ B) (hα : 0 < α) (hC : 0 ≤ C)
    (hB : ∀ e, stokesVelocityForm (S e).domain (S e).test (S e).test ≤ B)
    (hload : ∀ v, (∑ e ∈ Finset.univ.filter (fun e => v ∈ G.subtree L e),
      stokesMacroelement_treeSubtreeArea T G L e / (S e).flux ^ 2) ≤ C ^ 2)
    (hcoer : ∀ w : stokesQuadrilateralQ2VelocitySpace M,
      α * ‖w‖ ^ 2 ≤ stokesVelocityForm D w w) :
    ∃ transfer : stokesZeroBoundaryVelocity D → stokesQuadrilateralQ2VelocitySpace M,
      (∀ u, ‖transfer u‖ ≤ (Real.sqrt ((N : ℝ) * B / α) * (2 * C)) * ‖u‖) ∧
      ∀ u a, (∫ x in (T.cell a : Set V), stokesDivergence D (transfer u) x) =
        ∫ x in (T.cell a : Set V), stokesDivergence D u x := by
  let base : stokesZeroBoundaryVelocity D → stokesQuadrilateralQ2VelocitySpace M := fun _ => 0
  have hbase (u : stokesZeroBoundaryVelocity D) : ‖base u‖ ≤ 0 * ‖u‖ := by
    simp only [base, norm_zero, zero_mul, le_refl]
  have hzero (a : Option E) :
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
      have h := stokesMacroelement_treeGraph_defect T G L hL (fun e => (S e).flux)
        (fun e => (S e).flux_pos) hC hload p z
      simp only [base, Submodule.coe_zero, hzero, sub_zero, hchild, hparent]
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      change C * ‖stokesDivergence D (u : StokesVelocity D)‖ ≤
        (2 * C) * ‖(u : StokesVelocity D)‖
      exact (mul_le_mul_of_nonneg_left (hdiv _) (by positivity)).trans_eq (by ring))
  exact ⟨tr, fun u => by simpa only [zero_add] using hb u, hm⟩

open scoped Classical in
/-- Fitted seams on a rooted patch tree give a mesh-uniform conservative
transfer whenever depth and subtree-area-to-squared-flux ratios have
common upper bounds. The root may have arbitrary area. -/
theorem stokesQuadrilateral_conservativeTransfer_of_treeGeometry
    {D : Opens V} [IsFiniteMeasure m[D]] {I E : Type*} [Finite I] [Fintype E]
    (M : PoissonConvexQuadrilateralMesh D I) (S : E → StokesFittedQuadrilateralSeam M)
    (G : StokesRootedPatchTree E) (L : ℕ) (hL : ∀ e, G.depth (some e) ≤ L)
    {J : Option E → Type*} [∀ a, Finite (J a)]
    (T : StokesElementPartition D (Option E))
    (P : ∀ a, PoissonConvexQuadrilateralMesh (T.cell a) (J a))
    (F : ∀ a, StokesQuadrilateralPatchEmbedding M (P a))
    (owner : I → Option E) (howner : ∀ i a, i ∈ range (F a).fine ↔ owner i = a)
    (hchild : ∀ e, owner ((S e).embedding.fine 0) = some e)
    (hparent : ∀ e, owner ((S e).embedding.fine 1) = G.parent e)
    (N : ℕ) (hN : ∀ i, (Finset.univ.filter fun e => i ∈ range (S e).embedding.fine).card ≤ N)
    {B α C : ℝ} (hB₀ : 0 ≤ B) (hα : 0 < α) (hC : 0 ≤ C)
    (hB : ∀ e, stokesVelocityForm (S e).domain (S e).test (S e).test ≤ B)
    (harea : ∀ e, stokesMacroelement_treeSubtreeArea T G L e ≤ C ^ 2 * (S e).flux ^ 2)
    (hcoer : ∀ w : stokesQuadrilateralQ2VelocitySpace M,
      α * ‖w‖ ^ 2 ≤ stokesVelocityForm D w w) :
    ∃ transfer : stokesZeroBoundaryVelocity D → stokesQuadrilateralQ2VelocitySpace M,
      (∀ u, ‖transfer u‖ ≤ (Real.sqrt ((N : ℝ) * B / α) * (2 * (C * Real.sqrt L))) * ‖u‖) ∧
      ∀ u a, (∫ x in (T.cell a : Set V), stokesDivergence D (transfer u) x) =
        ∫ x in (T.cell a : Set V), stokesDivergence D u x := by
  exact stokesQuadrilateral_conservativeTransfer_of_treeLoad M S G L hL T P F owner howner
    hchild hparent N hN hB₀ hα (mul_nonneg hC (Real.sqrt_nonneg _)) hB
    (stokesMacroelement_treeAncestorLoad_le_of_subtreeArea T G L
      (fun e => (S e).flux) (fun e => (S e).flux_pos) harea) hcoer

end
end ElmanSilvesterWathen.Chapter03
