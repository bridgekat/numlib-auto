/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homotopy.Lifting

/-!
# Exactness of closed one-forms on simply connected open sets

Local primitives differ by locally constant translations on overlaps. These
translations are the coordinate changes of a bundle with discrete fiber.
A lift of the identity through the resulting covering glues the primitives.
-/

open Filter Set
open scoped Topology

private theorem eventually_eq_of_continuousAt_discrete {X D : Type*}
    [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]
    {f : X → D} {x : X} (h : ContinuousAt f x) :
    f =ᶠ[𝓝 x] fun _ => f x := by
  simpa only [EventuallyEq, ContinuousAt, nhds_discrete D, tendsto_pure] using h

/-- On a simply connected, locally path-connected space, local functions
whose differences are locally constant on overlaps glue up to additive
constants. The open neighborhood indexed by a point contains that point. -/
theorem exists_locally_eq_add_const_of_simplyConnected {X G : Type*}
    [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [AddCommGroup G]
    (U : X → TopologicalSpace.Opens X) (hU : ∀ x, x ∈ U x) (f : X → X → G)
    (hlocal : ∀ i j x, x ∈ U i → x ∈ U j →
      (fun y => f i y - f j y) =ᶠ[𝓝 x] fun _ => f i x - f j x) :
    ∃ g : X → G, ∀ x, ∃ c : G, g =ᶠ[𝓝 x] fun y => f x y + c := by
  let D := WithDiscreteTopology G
  let coord (i j x : X) (v : D) : D :=
    WithTopology.toTopology ⊥ (WithTopology.ofTopology v + (f i x - f j x))
  let Z : FiberBundleCore X X D :=
    { baseSet := fun i => U i
      isOpen_baseSet := fun i => (U i).isOpen
      indexAt := id
      mem_baseSet_at := hU
      coordChange := coord
      coordChange_self := by simp [coord]
      continuousOn_coordChange := by
        intro i j p hp
        have hh := hlocal i j p.1 hp.1.1 hp.1.2
        have hf : ContinuousAt (Prod.fst : X × D → X) p := continuous_fst.continuousAt
        have hs : ContinuousAt (Prod.snd : X × D → D) p := continuous_snd.continuousAt
        apply ContinuousAt.continuousWithinAt
        refine (continuousAt_const (y := coord i j p.1 p.2)).congr ?_
        filter_upwards [hf.eventually hh, eventually_eq_of_continuousAt_discrete hs] with q hq hq'
        change f i q.1 - f j q.1 = f i p.1 - f j p.1 at hq
        change q.2 = p.2 at hq'
        simp only [coord, hq, hq']
      coordChange_comp := by
        intro i j k x _ v
        dsimp only [coord]
        congr 1
        abel }
  have hcover : IsCoveringMap Z.proj :=
    IsCoveringMap.mk Z.proj (fun _ => D) Z.localTriv Z.mem_baseSet_at
  let x₀ : X := Classical.arbitrary X
  obtain ⟨σ, ⟨_, hσ⟩, _⟩ := hcover.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) x₀ (⟨x₀, WithTopology.toTopology ⊥ (0 : G)⟩ : Z.TotalSpace) rfl
  have hbase (x : X) : (σ x).proj = x := congrFun hσ x
  let g (x : X) : G := f x x + WithTopology.ofTopology (σ x).snd
  refine ⟨g, fun x => ?_⟩
  let e := Z.localTriv x
  have hm : σ x ∈ e.source := by
    change (σ x).proj ∈ U x
    rw [hbase]
    exact hU x
  have hc : ContinuousAt (fun y => (e (σ y)).2) x :=
    (continuous_snd.continuousAt.comp ((e.continuousOn_toFun.continuousAt
      (e.open_source.mem_nhds hm)).comp σ.continuous.continuousAt))
  refine ⟨WithTopology.ofTopology (e (σ x)).2, ?_⟩
  filter_upwards [eventually_eq_of_continuousAt_discrete hc] with y hy
  have he : WithTopology.ofTopology (e (σ y)).2 =
      WithTopology.ofTopology (σ y).snd + (f y y - f x y) := by
    change WithTopology.ofTopology (coord (σ y).proj x (σ y).proj (σ y).snd) = _
    simp [coord, hbase]
  rw [← hy, he]
  dsimp [g]
  abel

open Metric

/-- A differentiable closed one-form on a simply connected open subset of
a real normed space admits a global primitive. Closedness is symmetry of
the Fréchet derivative of the operator-valued form. The primitive is
differentiable on the open set and is extended arbitrarily outside it. -/
theorem IsOpen.exists_forall_hasFDerivAt_of_isSimplyConnected
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hs : IsOpen s) (hsc : IsSimplyConnected s)
    {ω : E → E →L[ℝ] F} (hω : DifferentiableOn ℝ ω s)
    (hsym : ∀ a ∈ s, ∀ v w, fderiv ℝ ω a v w = fderiv ℝ ω a w v) :
    ∃ g : E → F, ∀ x ∈ s, HasFDerivAt g (ω x) x := by
  classical
  let : SimplyConnectedSpace s := hsc.simplyConnectedSpace
  let : LocallyPathConnectedSpace s := hs.locallyPathConnectedSpace
  have hball (x : s) : ∃ r > 0, ball (x : E) r ⊆ s :=
    Metric.isOpen_iff.mp hs x x.property
  choose r hr hsub using hball
  have hprimitive (x : s) :
      ∃ f : E → F, ∀ y ∈ ball (x : E) (r x), HasFDerivAt f (ω y) y :=
    (convex_ball (x : E) (r x)).exists_forall_hasFDerivAt_of_fderiv_symmetric
      isOpen_ball (hω.mono (hsub x)) fun y hy => hsym y (hsub x hy)
  choose f hf using hprimitive
  let U (x : s) : TopologicalSpace.Opens s :=
    ⟨Subtype.val ⁻¹' ball (x : E) (r x), isOpen_ball.preimage continuous_subtype_val⟩
  have hU (x : s) : x ∈ U x := mem_ball_self (hr x)
  have hlocal (i j x : s) (hi : x ∈ U i) (hj : x ∈ U j) :
      (fun y : s => f i y - f j y) =ᶠ[𝓝 x] fun _ => f i x - f j x := by
    let t := ball (i : E) (r i) ∩ ball (j : E) (r j)
    have ht : IsOpen t := isOpen_ball.inter isOpen_ball
    have ht' : Convex ℝ t := (convex_ball _ _).inter (convex_ball _ _)
    have hderiv (y : E) (hy : y ∈ t) :
        HasFDerivAt (fun z => f i z - f j z) (0 : E →L[ℝ] F) y := by
      simpa only [sub_self] using (hf i y hy.1).fun_sub (hf j y hy.2)
    have hconst {y z : E} (hy : y ∈ t) (hz : z ∈ t) :
        f i y - f j y = f i z - f j z :=
      ht.is_const_of_fderiv_eq_zero ht'.isPreconnected
        (fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hderiv y hy).fderiv) hy hz
    have hx : (x : E) ∈ t := ⟨hi, hj⟩
    have htn : {y : s | (y : E) ∈ t} ∈ 𝓝 x :=
      (ht.preimage continuous_subtype_val).mem_nhds hx
    filter_upwards [htn] with y hy
    exact hconst hy hx
  obtain ⟨g, hg⟩ := exists_locally_eq_add_const_of_simplyConnected U hU
    (fun x (y : s) => f x y) hlocal
  let g₀ (x : E) : F := if hx : x ∈ s then g ⟨x, hx⟩ else 0
  refine ⟨g₀, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := hg ⟨x, hx⟩
  have hEq : g₀ =ᶠ[𝓝 x] fun y => f ⟨x, hx⟩ y + c := by
    rw [← hs.nhdsWithin_eq hx, ← map_nhds_subtype_val (⟨x, hx⟩ : s)]
    simpa only [EventuallyEq, Filter.Eventually, Filter.mem_map, Set.preimage_ofPred_eq,
      g₀, Subtype.coe_prop, dite_true] using hc
  exact ((hf ⟨x, hx⟩ x (mem_ball_self (hr ⟨x, hx⟩))).add_const c).congr_of_eventuallyEq hEq

section CurveIntegral

open MeasureTheory
open scoped Interval

private theorem integral_eq_sub_of_hasDerivAt_off_finset
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g g' : ℝ → F} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn g (Icc a b))
    (hi : IntervalIntegrable g' volume a b) (s : Finset ℝ)
    (hd : ∀ t ∈ Ioo a b, t ∉ s → HasDerivAt g (g' t) t) :
    (∫ t in a..b, g' t) = g b - g a := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
      (fun t ht => hd t ht (Finset.notMem_empty _)) hi
  | @insert c s _ ih =>
    by_cases h : c ∈ Ioo a b
    · have hleft : Icc a c ⊆ Icc a b := Icc_subset_Icc_right h.2.le
      have hright : Icc c b ⊆ Icc a b := Icc_subset_Icc_left h.1.le
      have hi₁ : IntervalIntegrable g' volume a c :=
        hi.mono_set (by rwa [uIcc_of_le h.1.le, uIcc_of_le hab])
      have hi₂ : IntervalIntegrable g' volume c b :=
        hi.mono_set (by rwa [uIcc_of_le h.2.le, uIcc_of_le hab])
      have h₁ := ih h.1.le (hc.mono hleft) hi₁ fun t ht hts =>
        hd t ⟨ht.1, ht.2.trans h.2⟩ (by simp [ht.2.ne, hts])
      have h₂ := ih h.2.le (hc.mono hright) hi₂ fun t ht hts =>
        hd t ⟨h.1.trans ht.1, ht.2⟩ (by simp [ht.1.ne', hts])
      rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, h₁, h₂]
      abel
    · exact ih hab hc hi fun t ht hts => hd t ht (by
        have htc : t ≠ c := fun htc => h (htc ▸ ht)
        simp [htc, hts])

/-- The curve integral of a primitive's derivative is its endpoint
difference, including along paths with finitely many nondifferentiable
interior parameter values. The line integrand is assumed integrable. -/
theorem curveIntegral_eq_sub_of_hasFDerivAt_off_finset
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} {ω : E → E →L[ℝ] F} {g : E → F}
    (hg : ∀ x ∈ s, HasFDerivAt g (ω x) x)
    {a b : E} (γ : Path a b) (hγ : MapsTo γ.extend (Icc 0 1) s)
    {T : Finset ℝ} (hd : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ T → DifferentiableAt ℝ γ.extend t)
    (hi : CurveIntegrable ω γ) :
    curveIntegral ω γ = g b - g a := by
  have hcont : ContinuousOn g s := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hc : ContinuousOn (g ∘ γ.extend) (Icc 0 1) :=
    hcont.comp γ.continuous_extend.continuousOn hγ
  have hh := integral_eq_sub_of_hasDerivAt_off_finset zero_le_one hc hi T
    (fun t ht htT => by
      rw [curveIntegralFun_def, derivWithin_of_mem_nhds
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)]
      exact (hg _ (hγ (Ioo_subset_Icc_self ht))).comp_hasDerivAt t (hd t ht htT).hasDerivAt)
  simpa only [curveIntegral_def, Function.comp_apply, γ.extend_zero, γ.extend_one] using hh

end CurveIntegral

section PolygonalPaths

open MeasureTheory
open scoped unitInterval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set E} {ω : E → E →L[ℝ] F}

private theorem segment_admissible (hω : ContinuousOn ω s) {a b : E}
    (hseg : segment ℝ a b ⊆ s) :
    MapsTo (Path.segment a b).extend (Icc 0 1) s ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (Path.segment a b).extend t) ∧
    CurveIntegrable ω (Path.segment a b) := by
  have hmap : MapsTo (AffineMap.lineMap a b) (Icc (0 : ℝ) 1) s := fun t ht =>
    hseg (lineMap_mem_segment ℝ a b ht)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [Path.eqOn_extend_segment a b ht]
    exact hmap ht
  · intro t ht
    have hd : DifferentiableAt ℝ (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] E) t :=
      (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] E).differentiableAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    exact Path.eqOn_extend_segment a b (Ioo_subset_Icc_self hy)
  · rw [curveIntegrable_segment]
    exact ((hω.comp AffineMap.lineMap_continuous.continuousOn hmap).clm_apply
      continuousOn_const).intervalIntegrable_of_Icc zero_le_one

private theorem trans_admissible {a b c : E} {γ : Path a b} {η : Path b c}
    {T₁ T₂ : Finset ℝ}
    (hγ : MapsTo γ.extend (Icc 0 1) s) (hη : MapsTo η.extend (Icc 0 1) s)
    (dγ : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ T₁ → DifferentiableAt ℝ γ.extend t)
    (dη : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ T₂ → DifferentiableAt ℝ η.extend t)
    (iγ : CurveIntegrable ω γ) (iη : CurveIntegrable ω η) :
    ∃ T : Finset ℝ, MapsTo (γ.trans η).extend (Icc 0 1) s ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, t ∉ T → DifferentiableAt ℝ (γ.trans η).extend t) ∧
      CurveIntegrable ω (γ.trans η) := by
  classical
  refine ⟨insert (1 / 2) ((T₁.image (fun t => t / 2)) ∪
    (T₂.image (fun t => (t + 1) / 2))), ?_, ?_, iγ.trans iη⟩
  · intro t ht
    by_cases h : t ≤ 1 / 2
    · rw [Path.extend_trans_of_le_half γ η h]
      exact hγ ⟨by linarith [ht.1], by linarith⟩
    · rw [Path.extend_trans_of_half_le γ η (le_of_not_ge h)]
      exact hη ⟨by linarith, by linarith [ht.2]⟩
  · intro t ht htT
    have ht₀ : t ≠ 1 / 2 := fun h => htT (h ▸ Finset.mem_insert_self _ _)
    rcases lt_or_gt_of_ne ht₀ with h | h
    · have hnot : 2 * t ∉ T₁ := fun hm => htT (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hm, by ring⟩)))
      have hdiff := dγ (2 * t) ⟨by linarith [ht.1], by linarith⟩ hnot
      have hcomp := hdiff.comp t (by fun_prop : DifferentiableAt ℝ (fun z : ℝ => 2 * z) t)
      apply hcomp.congr_of_eventuallyEq
      filter_upwards [eventually_le_nhds h] with z hz
      exact Path.extend_trans_of_le_half γ η hz
    · have hnot : 2 * t - 1 ∉ T₂ := fun hm => htT (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hm, by ring⟩)))
      have hdiff := dη (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩ hnot
      have hcomp := hdiff.comp t (by fun_prop : DifferentiableAt ℝ (fun z : ℝ => 2 * z - 1) t)
      apply hcomp.congr_of_eventuallyEq
      filter_upwards [eventually_ge_nhds h] with z hz
      exact Path.extend_trans_of_half_le γ η hz

/-- Any two points in an open path-connected set can be joined by a finite
concatenation of segments in that set. In particular, every continuous
one-form there admits an integrable path between them which is
differentiable off a finite set. -/
theorem IsOpen.exists_curveIntegrable_path_off_finset
    (hs : IsOpen s) (hsc : IsPathConnected s) (hω : ContinuousOn ω s)
    {a b : E} (ha : a ∈ s) (hb : b ∈ s) :
    ∃ (γ : Path a b) (T : Finset ℝ), MapsTo γ.extend (Icc 0 1) s ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, t ∉ T → DifferentiableAt ℝ γ.extend t) ∧ CurveIntegrable ω γ := by
  classical
  let : PathConnectedSpace s := isPathConnected_iff_pathConnectedSpace.mp hsc
  let p : Path (⟨a, ha⟩ : s) ⟨b, hb⟩ := PathConnectedSpace.somePath _ _
  have hr (x : s) : ∃ r > 0, ball (x : E) r ⊆ s := Metric.isOpen_iff.mp hs x x.property
  choose r hr₀ hsub using hr
  let U (x : s) : Set I := (fun t => (p t : E)) ⁻¹' ball (x : E) (r x)
  have hopen (x : s) : IsOpen (U x) :=
    isOpen_ball.preimage (continuous_subtype_val.comp p.continuous)
  have hcover : univ ⊆ ⋃ x, U x := fun t _ =>
    mem_iUnion.mpr ⟨p t, mem_ball_self (hr₀ (p t))⟩
  obtain ⟨t, ht₀, htmono, ⟨n, hn⟩, hsteps⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hopen hcover
  let v (i : ℕ) : E := p (t i)
  have hzero : v 0 = a := by
    dsimp [v]
    rw [ht₀]
    exact congrArg Subtype.val p.source
  have hlast : v n = b := by
    dsimp [v]
    rw [hn n le_rfl]
    exact congrArg Subtype.val p.target
  have hadm (i : ℕ) :
      ∃ (γ : Path a (v i)) (T : Finset ℝ), MapsTo γ.extend (Icc 0 1) s ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, t ∉ T → DifferentiableAt ℝ γ.extend t) ∧
        CurveIntegrable ω γ := by
    induction i with
    | zero =>
      rw [hzero]
      obtain ⟨hmap, hd, hi⟩ := segment_admissible hω (a := a) (b := a) (by simpa using ha)
      exact ⟨Path.segment a a, ∅, hmap, fun t ht _ => hd t ht, hi⟩
    | succ i ih =>
      obtain ⟨γ, T, hγ, hdγ, hiγ⟩ := ih
      obtain ⟨x, hx⟩ := hsteps i
      have hle := htmono (Nat.le_succ i)
      have hseg : segment ℝ (v i) (v (i + 1)) ⊆ s :=
        ((convex_ball (x : E) (r x)).segment_subset (hx ⟨le_rfl, hle⟩)
          (hx ⟨hle, le_rfl⟩)).trans (hsub x)
      obtain ⟨hmap, hd, hi⟩ := segment_admissible hω hseg
      obtain ⟨S, hS, hdS, hiS⟩ :=
        trans_admissible hγ hmap hdγ (T₂ := ∅) (fun t ht _ => hd t ht) hiγ hi
      exact ⟨γ.trans (Path.segment (v i) (v (i + 1))), S, hS, hdS, hiS⟩
  obtain ⟨γ, T, hγ, hd, hi⟩ := hadm n
  exact ⟨γ.cast rfl hlast.symm, T, hγ, hd, hi.cast rfl hlast.symm⟩

end PolygonalPaths
