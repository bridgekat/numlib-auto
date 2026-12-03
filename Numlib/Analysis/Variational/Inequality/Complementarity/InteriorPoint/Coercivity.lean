/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Generalized
import Numlib.Topology.LocalHomeomorphism.RestrictedProper
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Complementary coercivity and properness of the interior-point map
-/

open Set Filter Bornology Topology
open scoped Topology

namespace Complementarity.InteriorPoint

variable {ι Z W : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

/-- The implicit complementarity orthant, with an unconstrained last block. -/
def domain (ι Z : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × Z) :=
  nonnegOrthant ι ×ˢ nonnegOrthant ι ×ˢ univ

/-- The target for a nonnegative coordinate product and a free residual. -/
def target (ι W : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι × W) :=
  nonnegOrthant ι ×ˢ univ

/-- The vector of products in the paired coordinates. -/
def coordProduct (x y : V) : V :=
  WithLp.toLp 2 (fun i => x i * y i)

/-- The vector of minima in the paired coordinates. -/
def coordMin (x y : V) : V :=
  WithLp.toLp 2 (fun i => min (x i) (y i))

/-- The interior-point map for an implicit complementarity field. -/
def interiorMap (H : V × V × Z → W) (p : V × V × Z) : V × W :=
  (coordProduct p.1 p.2.1, H p)

/-- Boundedness of joint sublevels of the complementary minimum and the field. -/
def IsComplementarilyCoercive [NormedAddCommGroup Z] [NormedAddCommGroup W]
    (H : V × V × Z → W) : Prop :=
  ∀ r : ℝ, IsBounded {p ∈ domain ι Z | ‖coordMin p.1 p.2.1‖ ≤ r ∧ ‖H p‖ ≤ r}

/-- Select the first complementary coordinate on the given index set and
the second coordinate on its complement. -/
noncomputable def selectCoordinates (α : Finset ι) (x y : V) : V := by
  classical
  exact WithLp.toLp 2 (fun i => if i ∈ α then x i else y i)

omit [Fintype ι] in
/-- A coordinate of the selected vector is the corresponding entry of the chosen block. -/
@[simp]
theorem selectCoordinates_apply (α : Finset ι) (x y : V) (i : ι) [Decidable (i ∈ α)] :
    selectCoordinates α x y i = if i ∈ α then x i else y i := by
  by_cases h : i ∈ α <;> simp [selectCoordinates, h]

/-- Domination of coordinate absolute values implies domination of Euclidean norms. -/
theorem norm_le_of_coord_abs_le {x y : V} (h : ∀ i, |x i| ≤ |y i|) : ‖x‖ ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg x) (norm_nonneg y), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr (h i)

/-- The norm of the coordinatewise minimum of a nonnegative pair is bounded
by the norm of every representative selection. -/
theorem norm_coordMin_le_select (α : Finset ι) {x y : V}
    (hx : x ∈ nonnegOrthant ι) (hy : y ∈ nonnegOrthant ι) :
    ‖coordMin x y‖ ≤ ‖selectCoordinates α x y‖ := by
  classical
  apply norm_le_of_coord_abs_le
  intro i
  change |min (x i) (y i)| ≤ _
  rw [abs_of_nonneg (le_min (hx i) (hy i)), selectCoordinates_apply]
  split
  · exact (min_le_left _ _).trans (le_abs_self _)
  · exact (min_le_right _ _).trans (le_abs_self _)

/-- The sublevels in the definition can be taken separately on every
representative selection of the complementary coordinates. -/
theorem isComplementarilyCoercive_iff_bounded_selections
    [NormedAddCommGroup Z] [NormedAddCommGroup W] (H : V × V × Z → W) :
    IsComplementarilyCoercive H ↔ ∀ (α : Finset ι) (r : ℝ),
      IsBounded {p ∈ domain ι Z | ‖selectCoordinates α p.1 p.2.1‖ ≤ r ∧ ‖H p‖ ≤ r} := by
  classical
  constructor
  · intro h α r
    exact (h r).subset fun p hp => ⟨hp.1, (norm_coordMin_le_select α hp.1.1 hp.1.2.1).trans
      hp.2.1, hp.2.2⟩
  · intro h r
    apply (isBounded_iUnion.mpr (fun α => h α r)).subset
    intro p hp
    let α := Finset.univ.filter fun i => p.1 i ≤ p.2.1 i
    have he : selectCoordinates α p.1 p.2.1 = coordMin p.1 p.2.1 := by
      ext i
      simp only [selectCoordinates_apply, α, Finset.mem_filter, Finset.mem_univ, true_and]
      change (if p.1 i ≤ p.2.1 i then _ else _) = min (p.1 i) (p.2.1 i)
      split_ifs with hi
      · exact (min_eq_left hi).symm
      · exact (min_eq_right (le_of_not_ge hi)).symm
    exact mem_iUnion.mpr ⟨α, hp.1, he ▸ hp.2.1, hp.2.2⟩

private theorem norm_select_le_add (α : Finset ι) {x y : V}
    (hx : x ∈ nonnegOrthant ι) (hy : y ∈ nonnegOrthant ι) :
    ‖selectCoordinates α x y‖ ≤ ‖x‖ + ‖y‖ := by
  classical
  refine (norm_le_of_coord_abs_le (y := x + y) ?_).trans (norm_add_le _ _)
  intro i
  rw [selectCoordinates_apply, PiLp.add_apply, abs_of_nonneg (add_nonneg (hx i) (hy i))]
  split
  · rw [abs_of_nonneg (hx i)]
    exact le_add_of_nonneg_right (hy i)
  · rw [abs_of_nonneg (hy i)]
    exact le_add_of_nonneg_left (hx i)

private theorem norm_le_add_selections [NormedAddCommGroup Z] {p : V × V × Z}
    (hp : p ∈ domain ι Z) (α : Finset ι) [DecidableEq ι] :
    ‖p‖ ≤ ‖selectCoordinates α p.1 p.2.1‖ +
      ‖(selectCoordinates αᶜ p.1 p.2.1, p.2.2)‖ := by
  let a := selectCoordinates α p.1 p.2.1
  let b := selectCoordinates αᶜ p.1 p.2.1
  have he : a + b = p.1 + p.2.1 := by
    ext i
    simp only [a, b, PiLp.add_apply, selectCoordinates_apply, Finset.mem_compl]
    by_cases hi : i ∈ α <;> simp [hi, add_comm]
  have hx : ‖p.1‖ ≤ ‖a‖ + ‖b‖ := by
    refine (norm_le_of_coord_abs_le (y := a + b) ?_).trans (norm_add_le _ _)
    intro i
    rw [he, PiLp.add_apply, abs_of_nonneg (hp.1 i), abs_of_nonneg (add_nonneg (hp.1 i) (hp.2.1 i))]
    exact le_add_of_nonneg_right (hp.2.1 i)
  have hy : ‖p.2.1‖ ≤ ‖a‖ + ‖b‖ := by
    refine (norm_le_of_coord_abs_le (y := a + b) ?_).trans (norm_add_le _ _)
    intro i
    rw [he, PiLp.add_apply, abs_of_nonneg (hp.2.1 i),
      abs_of_nonneg (add_nonneg (hp.1 i) (hp.2.1 i))]
    exact le_add_of_nonneg_left (hp.1 i)
  change max ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖) ≤ ‖a‖ + max ‖b‖ ‖p.2.2‖
  exact max_le (hx.trans (add_le_add_right (le_max_left _ _) _))
    (max_le (hy.trans (add_le_add_right (le_max_left _ _) _))
      ((le_max_right _ _).trans (le_add_of_nonneg_left (norm_nonneg a))))

/-- The partitioned sequence criterion for complementary coercivity. The
selected coordinates stay bounded while the other coordinates and the free
block escape together. -/
theorem isComplementarilyCoercive_iff_sequences
    [NormedAddCommGroup Z] [NormedAddCommGroup W] (H : V × V × Z → W)
    [DecidableEq ι] :
    IsComplementarilyCoercive H ↔ ∀ (α : Finset ι) (p : ℕ → V × V × Z),
      (∀ k, p k ∈ domain ι Z) →
      IsBounded (range (fun k => selectCoordinates α (p k).1 (p k).2.1)) →
      Tendsto (fun k => ‖(selectCoordinates αᶜ (p k).1 (p k).2.1, (p k).2.2)‖)
        atTop atTop → Tendsto (fun k => ‖H (p k)‖) atTop atTop := by
  rw [isComplementarilyCoercive_iff_bounded_selections]
  constructor
  · intro h α p hp ha ht
    obtain ⟨R, hR⟩ := ha.exists_norm_le
    apply tendsto_atTop.mpr
    intro b
    obtain ⟨C, hC⟩ := (h α (max b R)).exists_norm_le
    filter_upwards [ht.eventually_ge_atTop (max (2 * C) C + 1)] with k hk
    by_contra! hb
    have hc : ‖p k‖ ≤ C := hC (p k) ⟨hp k, (hR _ (mem_range_self k)).trans (le_max_right _ _),
      hb.le.trans (le_max_left _ _)⟩
    have hx : ‖(p k).1‖ ≤ C := (le_max_left _ _).trans hc
    have hy : ‖(p k).2.1‖ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
    have hz : ‖(p k).2.2‖ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
    have hs := norm_select_le_add αᶜ (hp k).1 (hp k).2.1
    have haux : ‖(selectCoordinates αᶜ (p k).1 (p k).2.1, (p k).2.2)‖ ≤ max (2 * C) C :=
      max_le ((hs.trans (add_le_add hx hy)).trans (by linarith [le_max_left (2 * C) C]))
        (hz.trans (le_max_right _ _))
    linarith only [hk, haux]
  · intro h α r
    rw [isBounded_iff_forall_norm_le]
    by_contra! hn
    choose p hp hpn using fun k : ℕ => hn (k + r)
    have hsel : IsBounded (range (fun k => selectCoordinates α (p k).1 (p k).2.1)) :=
      isBounded_iff_forall_norm_le.mpr ⟨r, by rintro _ ⟨k, rfl⟩; exact (hp k).2.1⟩
    have ht : Tendsto (fun k => ‖(selectCoordinates αᶜ (p k).1 (p k).2.1, (p k).2.2)‖)
        atTop atTop := by
      refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
      have hbound := norm_le_add_selections (hp k).1 α
      linarith only [hpn k, hbound, (hp k).2.1]
    obtain ⟨k, hk⟩ := (h α p (fun k => (hp k).1) hsel ht).eventually_ge_atTop (r + 1) |>.exists
    linarith only [hk, (hp k).2.2]

/-- The nonnegative orthant is closed. -/
theorem isClosed_nonnegOrthant : IsClosed (nonnegOrthant ι) := by
  rw [show nonnegOrthant ι = ⋂ i, {x : V | 0 ≤ x i} by
    ext x; simp [mem_nonnegOrthant_iff]]
  exact isClosed_iInter fun i =>
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i)

/-- The complementarity domain is closed. -/
theorem isClosed_domain [TopologicalSpace Z] : IsClosed (domain ι Z) :=
  isClosed_nonnegOrthant.prod (isClosed_nonnegOrthant.prod isClosed_univ)

omit [Fintype ι] in
/-- The interior-point map is continuous wherever its field is continuous. -/
theorem continuousOn_interiorMap [TopologicalSpace Z] [TopologicalSpace W]
    {H : V × V × Z → W} {S : Set (V × V × Z)} (hH : ContinuousOn H S) :
    ContinuousOn (interiorMap H) S := by
  refine ContinuousOn.prodMk ?_ hH
  have hc : Continuous (fun p : V × V × Z => coordProduct p.1 p.2.1) := by
    unfold coordProduct
    fun_prop
  exact hc.continuousOn

private theorem isBounded_interiorMap_sublevel [NormedAddCommGroup Z] [NormedAddCommGroup W]
    {H : V × V × Z → W} (h : IsComplementarilyCoercive H) (r : ℝ) :
    IsBounded {p ∈ domain ι Z | ‖interiorMap H p‖ ≤ r} := by
  let B : ℝ := max 1 r
  let u : V := WithLp.toLp 2 (fun _ => B)
  apply (h (max ‖u‖ r)).subset
  intro p hp
  refine ⟨hp.1, ?_, (le_max_right ‖(interiorMap H p).1‖ ‖H p‖ |>.trans hp.2).trans
    (le_max_right _ _)⟩
  refine (norm_le_of_coord_abs_le (y := u) ?_).trans (le_max_left _ _)
  intro i
  have hx := hp.1.1 i
  have hy := hp.1.2.1 i
  have hprod : p.1 i * p.2.1 i ≤ r :=
    (le_abs_self _).trans ((PiLp.norm_apply_le (interiorMap H p).1 i).trans
      ((le_max_left _ _).trans hp.2))
  change |min (p.1 i) (p.2.1 i)| ≤ |B|
  rw [abs_of_nonneg (le_min hx hy)]
  refine le_trans ?_ (le_abs_self _)
  by_contra! hab
  rw [lt_min_iff] at hab
  have hB : 1 ≤ B := le_max_left _ _
  have hBr : r ≤ B := le_max_right _ _
  nlinarith only [mul_lt_mul_of_pos_right hab.1 (by linarith only [hB] : 0 < B),
    mul_lt_mul_of_pos_left hab.2 (by linarith only [hab.1, hB] : 0 < p.1 i),
    mul_nonneg (by linarith only [hB] : 0 ≤ B) (by linarith only [hB] : 0 ≤ B - 1),
    hprod, hBr]

/-- Complementary coercivity makes the interior-point map proper on the
nonnegative domain. -/
theorem IsComplementarilyCoercive.isProperOver
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [NormedAddCommGroup W]
    {H : V × V × Z → W} (h : IsComplementarilyCoercive H)
    (hH : ContinuousOn H (domain ι Z)) :
    IsProperOver ((domain ι Z).domRestrict (interiorMap H)) (target ι W) := by
  intro K _ hK
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  let U := ((domain ι Z).domRestrict (interiorMap H)) ⁻¹' K
  have hclosed : IsClosed (Subtype.val '' U) :=
    isClosed_domain.isClosedMap_subtype_val _
      (hK.isClosed.preimage (continuousOn_interiorMap hH).domRestrict)
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  refine Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hclosed, (isBounded_interiorMap_sublevel h r).subset ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p.2, hr _ hp⟩

end Complementarity.InteriorPoint
