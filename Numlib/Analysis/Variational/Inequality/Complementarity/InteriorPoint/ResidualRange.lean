import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Bounds
import Numlib.Topology.Degree.InvarianceOfDomainTransport
import Numlib.Topology.Degree.JacobianConservation

/-!
# Bounds on residual segments of monotone complementarity problems

Positive primal-slack pairs on a fixed residual segment are bounded uniformly when their
complementarity gaps are bounded above.
-/

open Set Bornology
open scoped RealInnerProductSpace

namespace Complementarity.InteriorPoint

variable {ι : Type*} [Fintype ι]

local notation "V" => EuclideanSpace ℝ ι

/-- For a map $f$ monotone on $U$, the residual difference paired with the primal
difference is at most the pairing of the primal and slack differences. Here $x,yin U$ and
the residuals of $(x, s)$ and $(y,t)$ are $s-f(x)$ and $t-f(y)$. -/
theorem inner_sub_residual_le {U : Set V} {f : V → V}
    (hf : ∀ x ∈ U, ∀ y ∈ U, 0 ≤ ⟪x - y, f x - f y⟫)
    {x y s t : V} (hx : x ∈ U) (hy : y ∈ U) :
    ⟪x - y, (s - f x) - (t - f y)⟫ ≤ ⟪x - y, s - t⟫ := by
  rw [show (s - f x) - (t - f y) = (s - t) - (f x - f y) by abel, inner_sub_right]
  exact sub_le_self _ (hf x hx y hy)

/-- Let $f$ be monotone on the positive orthant and suppose $u_0,u_1$ are the residuals of
two positive primal-slack pairs. For any real $delta$, all positive primal-slack pairs
whose residual belongs to $[u_0,u_1]$ and whose complementarity gap is at most $delta$
form a bounded set. -/
theorem isBounded_residualSegment_gap {f : V → V}
    (hf : ∀ x, (∀ i, 0 < x i) → ∀ y, (∀ i, 0 < y i) → 0 ≤ ⟪x - y, f x - f y⟫)
    {x₀ s₀ x₁ s₁ : V} (hx₀ : ∀ i, 0 < x₀ i) (hs₀ : ∀ i, 0 < s₀ i)
    (hx₁ : ∀ i, 0 < x₁ i) (hs₁ : ∀ i, 0 < s₁ i) (δ : ℝ) :
    IsBounded {p : V × V | (∀ i, 0 < p.1 i) ∧ (∀ i, 0 < p.2 i) ∧
      p.2 - f p.1 ∈ segment ℝ (s₀ - f x₀) (s₁ - f x₁) ∧ ⟪p.1, p.2⟫ ≤ δ} := by
  obtain ⟨ε₀, hε₀, hε₀coord⟩ := exists_pos_le_coordinates hx₀ hs₀
  obtain ⟨ε₁, hε₁, hε₁coord⟩ := exists_pos_le_coordinates hx₁ hs₁
  let ε := min ε₀ ε₁
  let u₀ := s₀ - f x₀
  let u₁ := s₁ - f x₁
  let R₀ := |⟪x₀, s₀⟫| + |⟪x₀, u₁ - u₀⟫|
  let R₁ := |⟪x₁, s₁⟫| + |⟪x₁, u₀ - u₁⟫|
  refine isBounded_iff_forall_norm_le.mpr
    ⟨‖(WithLp.toLp 2 (fun _ : ι => (δ + R₀ + R₁) / ε) : V)‖, ?_⟩
  rintro ⟨x,s⟩ ⟨hx, hs, hseg, hgap⟩
  obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
  change a • u₀ + b • u₁ = s - f x at he
  have hu₀ : s - f x - u₀ = b • (u₁ - u₀) := by
    have h := congrArg (fun c : ℝ => c • u₀) hab
    rw [add_smul, one_smul] at h
    calc
      s - f x - u₀ = (a • u₀ + b • u₁) - (a • u₀ + b • u₀) :=
        congrArg₂ (· - ·) he.symm h.symm
      _ = b • (u₁ - u₀) := by
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
  have hu₁ : s - f x - u₁ = a • (u₀ - u₁) := by
    have h := congrArg (fun c : ℝ => c • u₁) hab
    rw [add_smul, one_smul] at h
    calc
      s - f x - u₁ = (a • u₀ + b • u₁) - (a • u₁ + b • u₁) :=
        congrArg₂ (· - ·) he.symm h.symm
      _ = a • (u₀ - u₁) := by
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
  have hc₀ : ⟪x - x₀, s - f x - u₀⟫ ≤ ⟪x - x₀, s - s₀⟫ :=
    inner_sub_residual_le (U := {v | ∀ i, 0 < v i}) hf hx hx₀
  have hc₁ : ⟪x - x₁, s - f x - u₁⟫ ≤ ⟪x - x₁, s - s₁⟫ :=
    inner_sub_residual_le (U := {v | ∀ i, 0 < v i}) hf hx hx₁
  rw [hu₀, real_inner_smul_right] at hc₀
  rw [hu₁, real_inner_smul_right] at hc₁
  simp only [inner_sub_left] at hc₀ hc₁
  rw [show ⟪x, s - s₀⟫ = ⟪x,s⟫ - ⟪x, s₀⟫ by rw [inner_sub_right],
      show ⟪x₀, s - s₀⟫ = ⟪x₀, s⟫ - ⟪x₀, s₀⟫ by rw [inner_sub_right]] at hc₀
  rw [show ⟪x, s - s₁⟫ = ⟪x,s⟫ - ⟪x, s₁⟫ by rw [inner_sub_right],
      show ⟪x₁, s - s₁⟫ = ⟪x₁, s⟫ - ⟪x₁, s₁⟫ by rw [inner_sub_right]] at hc₁
  have hneg : ⟪x, u₀ - u₁⟫ = -⟪x, u₁ - u₀⟫ := by
    simp only [inner_sub_right]
    ring
  rw [hneg] at hc₁
  have hc₀' := mul_le_mul_of_nonneg_left hc₀ ha
  have hc₁' := mul_le_mul_of_nonneg_left hc₁ hb
  have hprod : a * b ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show a ≤ 1 by linarith only [hab, hb]) hb).trans
      (by simpa only [one_mul] using (show b ≤ 1 by linarith only [hab, ha]))
  have hweighted₀ : a * ⟪x₀, s₀⟫ + a * b * ⟪x₀,u₁ - u₀⟫ ≤ R₀ := by
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_left (le_abs_self _) ha).trans
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hab, hb]))
    · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg ha hb)).trans
        (mul_le_of_le_one_left (abs_nonneg _) hprod)
  have hweighted₁ : b * ⟪x₁, s₁⟫ + a * b * ⟪x₁,u₀ - u₁⟫ ≤ R₁ := by
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_left (le_abs_self _) hb).trans
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hab, ha]))
    · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg ha hb)).trans
        (mul_le_of_le_one_left (abs_nonneg _) hprod)
  refine norm_pair_le_of_nonneg_cross_bound (a := a • s₀ + b • s₁)
    (b := a • x₀ + b • x₁) (fun i => (hx i).le) (fun i => (hs i).le)
    (lt_min hε₀ hε₁) ?_ ?_ ?_
  · intro i
    change ε ≤ a * s₀ i + b * s₁ i
    have h0 := mul_le_mul_of_nonneg_left ((min_le_left ε₀ ε₁).trans (hε₀coord i).2) ha
    have h1 := mul_le_mul_of_nonneg_left ((min_le_right ε₀ ε₁).trans (hε₁coord i).2) hb
    nlinarith only [h0, h1, congrArg (fun t : ℝ => t * ε) hab]
  · intro i
    change ε ≤ a * x₀ i + b * x₁ i
    have h0 := mul_le_mul_of_nonneg_left ((min_le_left ε₀ ε₁).trans (hε₀coord i).1) ha
    have h1 := mul_le_mul_of_nonneg_left ((min_le_right ε₀ ε₁).trans (hε₁coord i).1) hb
    nlinarith only [h0, h1, congrArg (fun t : ℝ => t * ε) hab]
  · simp only [inner_add_right, real_inner_smul_right]
    rw [real_inner_comm x₀ s, real_inner_comm x₁ s]
    nlinarith only [hc₀', hc₁', hweighted₀, hweighted₁, hgap,
      congrArg (fun c : ℝ => c * ⟪x,s⟫) hab]

open Complementarity Topology

/-- The positive complementarity graph map records the coordinate product and residual. -/
def residualMap (f : V → V) (p : V × V) : V × V :=
  (coordProduct p.1 p.2, p.2 - f p.1)

omit [Fintype ι] in
private theorem continuous_coordProduct_pair :
    Continuous (fun p : V × V => coordProduct p.1 p.2) := by
  unfold coordProduct
  fun_prop

private theorem continuousOn_residualMap {f : V → V}
    (hf : ContinuousOn f (interior (nonnegOrthant ι))) :
    ContinuousOn (residualMap f) (positivePairs ι) :=
  continuous_coordProduct_pair.continuousOn.prodMk
    (continuous_snd.continuousOn.sub (hf.comp continuous_fst.continuousOn fun _ hp => hp.1))

/-- For a continuous monotone field on the positive orthant, the graph map restricted
to positive pairs is an open embedding. -/
theorem isOpenEmbedding_residualMap {f : V → V}
    (hc : ContinuousOn f (interior (nonnegOrthant ι)))
    (hf : ∀ x ∈ interior (nonnegOrthant ι), ∀ y ∈ interior (nonnegOrthant ι),
      0 ≤ ⟪x - y, f x - f y⟫) :
    IsOpenEmbedding ((positivePairs ι).domRestrict (residualMap f)) := by
  have hpos : IsOpen (positivePairs ι) := isOpen_interior.prod isOpen_interior
  have hG := continuousOn_residualMap hc
  have hI : InjOn (residualMap f) (positivePairs ι) := by
    intro p hp q hq he
    have hm := inner_sub_residual_le hf hp.1 hq.1 (s := p.2) (t := q.2)
    have hr := congrArg Prod.snd he
    change p.2 - f p.1 = q.2 - f q.1 at hr
    rw [hr, sub_self, inner_zero_right] at hm
    obtain ⟨hx, hs⟩ := eq_of_coordProduct_eq_of_nonneg_inner_sub hp hq
      (congrArg Prod.fst he) hm
    exact Prod.ext hx hs
  let I := ι ⊕ ι
  let E := EuclideanSpace ℝ I
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (V × V) := by
    simp [E, I, finrank_euclideanSpace, Module.finrank_prod]
  let e := (ContinuousLinearEquiv.ofFinrankEq hdim : E ≃L[ℝ] V × V).toHomeomorph
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap hG.domRestrict
    (fun p q he => Subtype.ext (hI p.2 q.2 he))
    (BrouwerDegree.isOpenMap_domRestrict_of_product_degree
      (BrouwerDegree.euclidean I) (BrouwerDegree.euclidean (I ⊕ I)) e e hpos hG hI)

/-- Along a segment of targets with positive products and feasible endpoint residuals,
if the left endpoint is in the positive graph image, then the whole segment is in it. -/
theorem segment_subset_image_residualMap {f : V → V}
    (hc : ContinuousOn f (interior (nonnegOrthant ι)))
    (hf : ∀ x ∈ interior (nonnegOrthant ι), ∀ y ∈ interior (nonnegOrthant ι),
      0 ≤ ⟪x - y, f x - f y⟫)
    {u v p₀ p₁ : V × V} (hu : u.1 ∈ interior (nonnegOrthant ι))
    (hv : v.1 ∈ interior (nonnegOrthant ι)) (hp₀ : p₀ ∈ positivePairs ι)
    (hp₁ : p₁ ∈ positivePairs ι) (hr₀ : u.2 = p₀.2 - f p₀.1)
    (hr₁ : v.2 = p₁.2 - f p₁.1) (hstart : u ∈ residualMap f '' positivePairs ι) :
    segment ℝ u v ⊆ residualMap f '' positivePairs ι := by
  let I := segment ℝ u v
  let G := residualMap f
  let P := positivePairs ι
  let A := P ∩ G ⁻¹' I
  have hI : IsCompact I := by
    dsimp [I]
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hPos : ∀ q ∈ I, q.1 ∈ interior (nonnegOrthant ι) := by
    rintro q ⟨a, b, ha, hb, hab, rfl⟩
    apply mem_interior_nonnegOrthant_iff.mpr
    intro i
    change 0 < a * u.1 i + b * v.1 i
    have hu' := mem_interior_nonnegOrthant_iff.mp hu i
    have hv' := mem_interior_nonnegOrthant_iff.mp hv i
    by_cases ha' : 0 < a
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu') (mul_nonneg hb hv'.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hu'.le) (mul_pos (by linarith) hv')
  obtain ⟨R, hR⟩ := hI.isBounded.exists_norm_le
  have hAB : IsBounded A := by
    apply (isBounded_residualSegment_gap (f := f)
      (fun x hx y hy => hf x (mem_interior_nonnegOrthant_iff.mpr hx)
        y (mem_interior_nonnegOrthant_iff.mpr hy))
      (mem_interior_nonnegOrthant_iff.mp hp₀.1) (mem_interior_nonnegOrthant_iff.mp hp₀.2)
      (mem_interior_nonnegOrthant_iff.mp hp₁.1) (mem_interior_nonnegOrthant_iff.mp hp₁.2)
      (Fintype.card ι * R)).subset
    intro p hp
    have hpI : G p ∈ I := hp.2
    refine ⟨mem_interior_nonnegOrthant_iff.mp hp.1.1,
      mem_interior_nonnegOrthant_iff.mp hp.1.2, ?_, ?_⟩
    · rw [← hr₀, ← hr₁]
      obtain ⟨a, b, ha, hb, hab, he⟩ := hpI
      exact ⟨a, b, ha, hb, hab, congrArg Prod.snd he⟩
    · apply inner_le_card_mul_of_coordProduct_le
      intro i
      exact (le_abs_self _).trans ((PiLp.norm_apply_le (G p).1 i).trans
        ((le_max_left _ _).trans (hR _ hpI)))
  have hAc : IsClosed A := by
    apply isClosed_of_closure_subset
    intro p hp
    have hnonneg : p ∈ (nonnegOrthant ι) ×ˢ (nonnegOrthant ι) := by
      apply (closure_minimal ?_ (isClosed_nonnegOrthant.prod isClosed_nonnegOrthant)) hp
      exact fun q hq => ⟨interior_subset hq.1.1, interior_subset hq.1.2⟩
    have hproj : coordProduct p.1 p.2 ∈ Prod.fst '' I := by
      have hh := continuous_coordProduct_pair.continuousAt.continuousWithinAt.mem_closure hp
        (show MapsTo (fun q : V × V => coordProduct q.1 q.2) A (Prod.fst '' I) from
          fun q hq => ⟨G q, hq.2, rfl⟩)
      simpa only [(hI.image continuous_fst).isClosed.closure_eq] using hh
    obtain ⟨q, hq, he⟩ := hproj
    have hq' := mem_interior_nonnegOrthant_iff.mp (hPos q hq)
    have hboth (i : ι) : 0 < p.1 i ∧ 0 < p.2 i := by
      have hei : q.1 i = p.1 i * p.2 i := congrArg (fun z : V => z i) he
      have hprod : 0 < p.1 i * p.2 i := hei ▸ hq' i
      exact ⟨pos_of_mul_pos_left hprod (hnonneg.2 i), pos_of_mul_pos_right hprod (hnonneg.1 i)⟩
    have hpP : p ∈ P := ⟨mem_interior_nonnegOrthant_iff.mpr (fun i => (hboth i).1),
      mem_interior_nonnegOrthant_iff.mpr (fun i => (hboth i).2)⟩
    have hr := ((continuousOn_residualMap hc p hpP).mono
      (show A ⊆ P from inter_subset_left)).mem_closure hp
      (show MapsTo G A I from fun q hq => hq.2)
    exact ⟨hpP, hI.isClosed.closure_eq ▸ hr⟩
  have hclosed : IsClosed (I ∩ G '' P) := by
    have he : G '' A = I ∩ G '' P := by
      ext q
      constructor
      · rintro ⟨p, ⟨hpP, hpI⟩, rfl⟩
        exact ⟨hpI, p, hpP, rfl⟩
      · rintro ⟨_, p, hpP, rfl⟩
        exact ⟨p, ⟨hpP, ‹G p ∈ I›⟩, rfl⟩
    rw [← he]
    exact ((Metric.isCompact_iff_isClosed_bounded.mpr ⟨hAc, hAB⟩).image_of_continuousOn
      ((continuousOn_residualMap hc).mono inter_subset_left)).isClosed
  have hopen : IsOpen (G '' P) := by
    rw [← range_domRestrict]
    exact (isOpenEmbedding_residualMap hc hf).isOpen_range
  let T : Set I := Subtype.val ⁻¹' (G '' P)
  have hT : IsClopen T := ⟨by
    have hh := hclosed.preimage (continuous_subtype_val : Continuous (Subtype.val : I → V × V))
    convert hh using 1
    ext q
    exact ⟨fun h => ⟨q.2, h⟩, fun h => h.2⟩,
    hopen.preimage continuous_subtype_val⟩
  let : PreconnectedSpace I :=
    isPreconnected_iff_preconnectedSpace.mp ((convex_segment u v).isPreconnected)
  have hall : T = univ :=
    hT.eq_univ ⟨⟨u, left_mem_segment ℝ u v⟩, hstart⟩
  intro q hq
  exact (show (⟨q, hq⟩ : I) ∈ T from hall.symm ▸ mem_univ _)

/-- Every strictly positive product is attainable at each residual realized by some
strictly positive pair for a continuous monotone field. -/
theorem image_residualMap_eq {f : V → V}
    (hc : ContinuousOn f (interior (nonnegOrthant ι)))
    (hf : ∀ x ∈ interior (nonnegOrthant ι), ∀ y ∈ interior (nonnegOrthant ι),
      0 ≤ ⟪x - y, f x - f y⟫) :
    residualMap f '' positivePairs ι = interior (nonnegOrthant ι) ×ˢ
      ((fun p : V × V => p.2 - f p.1) '' positivePairs ι) := by
  have hprod (p : V × V) (hp : p ∈ positivePairs ι) :
      (residualMap f p).1 ∈ interior (nonnegOrthant ι) :=
    mem_interior_nonnegOrthant_iff.mpr fun i =>
      mul_pos (mem_interior_nonnegOrthant_iff.mp hp.1 i)
        (mem_interior_nonnegOrthant_iff.mp hp.2 i)
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hprod p hp, p, hp, rfl⟩
  · rintro ⟨hq, p, hp, hr⟩
    exact segment_subset_image_residualMap hc hf (hprod p hp) hq hp hp rfl hr.symm
      ⟨p, hp, rfl⟩ (right_mem_segment ℝ _ _)

/-- The residuals of strictly positive pairs for a continuous monotone field form
an open convex set. -/
theorem isOpen_convex_image_residual {f : V → V}
    (hc : ContinuousOn f (interior (nonnegOrthant ι)))
    (hf : ∀ x ∈ interior (nonnegOrthant ι), ∀ y ∈ interior (nonnegOrthant ι),
      0 ≤ ⟪x - y, f x - f y⟫) :
    IsOpen ((fun p : V × V => p.2 - f p.1) '' positivePairs ι) ∧
    Convex ℝ ((fun p : V × V => p.2 - f p.1) '' positivePairs ι) := by
  let G := residualMap f
  let P := positivePairs ι
  have himage : (fun p : V × V => p.2 - f p.1) '' P = Prod.snd '' (G '' P) := by
    rw [image_image]
    rfl
  rw [himage]
  refine ⟨isOpenMap_snd _ ?_, ?_⟩
  · change IsOpen (residualMap f '' P)
    rw [← range_domRestrict]
    exact (isOpenEmbedding_residualMap hc hf).isOpen_range
  · let L : V × V →ₗ[ℝ] V := LinearMap.snd ℝ V V
    change Convex ℝ (L '' (G '' P))
    apply Convex.linear_image _ L
    apply convex_iff_segment_subset.mpr
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have hprod (p : V × V) (hp : p ∈ P) :
        (G p).1 ∈ interior (nonnegOrthant ι) :=
      mem_interior_nonnegOrthant_iff.mpr fun i =>
        mul_pos (mem_interior_nonnegOrthant_iff.mp hp.1 i)
          (mem_interior_nonnegOrthant_iff.mp hp.2 i)
    exact segment_subset_image_residualMap hc hf (hprod p hp) (hprod q hq)
      hp hq rfl rfl ⟨p, hp, rfl⟩

end Complementarity.InteriorPoint
