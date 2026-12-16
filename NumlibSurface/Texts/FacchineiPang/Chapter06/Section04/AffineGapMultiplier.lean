/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.NormalCone
import Numlib.Analysis.Variational.Inequality.Polyhedral.Multipliers
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section04.AffineGapBound
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section04.AffineKKTQuadratic

/-!
# Gap and multiplier errors for the affine VI quadratic program

The value difference of the lifted quadratic program splits into the
primal gap and the residual of the optimal dual multiplier fiber.
-/

open Set Metric ConvexAnalysis InnerProductSpace

namespace FacchineiPang.Chapter06

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

local notation "W" => EuclideanSpace ℝ ι
local notation "V" => WithLp 2 (E × W)

set_option linter.unusedFintypeInType false in
omit [FiniteDimensional ℝ E] in
private theorem polyhedral_rows (D : E →ₗ[ℝ] W) (b : W) :
    Polyhedral (polyhedralInequalitySet D b) := by
  have he : polyhedralInequalitySet D b =
      ⋂ i, {x | ((EuclideanSpace.projₗ (𝕜 := ℝ) i).comp D) x ≤ b i} := by
    ext x
    simp only [polyhedralInequalitySet, mem_ofPred_eq, mem_iInter, LinearMap.comp_apply,
      EuclideanSpace.projₗ, PiLp.projₗ_apply]
  rw [he]
  exact polyhedral_iInter fun i => polyhedral_halfSpace _ _

private theorem dual_slack_nonneg {D : E →ₗ[ℝ] W} {b : W} {w x : E} {l : W}
    (hx : x ∈ polyhedralInequalitySet D b) (hl : l ∈ linearVIDualFeasibleSet D w) :
    0 ≤ inner ℝ l (b - D x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (hx i)) ((mem_linearVIDualFeasibleSet.mp hl).2 i)

private theorem dual_optimum_of_linear_min (D : E →ₗ[ℝ] W) (b : W) {w x : E}
    (hx : x ∈ polyhedralInequalitySet D b)
    (hmin : IsMinOn (inner ℝ w) (polyhedralInequalitySet D b) x) :
    ∃ l ∈ linearVIDualOptimalSet D b w, inner ℝ b l + inner ℝ w x = 0 := by
  classical
  let _ := FiniteDimensional.completeSpace ℝ E
  let a (i : ι) := D.adjoint (EuclideanSpace.single i 1)
  have ha (y : E) (i : ι) : inner ℝ y (a i) = D y i := by
    dsimp only [a]
    rw [D.adjoint_inner_right, EuclideanSpace.inner_single_right]
    simp
  have hrows : polyhedralInequalitySet D b = {y | ∀ i, inner ℝ y (a i) ≤ b i} := by
    ext y
    simp only [polyhedralInequalitySet, mem_ofPred_eq, ha]
  have hi : IsCompatiblePairing (innerₗ E).flip := by rw [flip_innerₗ]; infer_instance
  have hn : -w ∈ normalCone (innerₗ E) (polyhedralInequalitySet D b) x := by
    rw [mem_normalCone]
    intro y hy
    rw [innerₗ_apply_apply, inner_neg_right, neg_nonpos, ← real_inner_comm (y - x) w,
      inner_sub_right]
    exact sub_nonneg.mpr (hmin hy)
  rw [hrows] at hn hx
  have hx' : ∀ i, innerₗ E x (a i) ≤ b i := hx
  obtain ⟨l, hl, hs, hslack⟩ :=
    (mem_normalCone_halfspaces_iff (v := -w) hx').mp hn
  let L : W := WithLp.toLp 2 l
  have hstat : D.adjoint L = -w := by
    apply ext_inner_left ℝ
    intro y
    rw [← hs, inner_sum, D.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, ha]
  have hL : L ∈ linearVIDualFeasibleSet D w :=
    mem_linearVIDualFeasibleSet.mpr ⟨by rw [hstat, add_neg_cancel], hl⟩
  have hQ : inner ℝ b L + inner ℝ w x = 0 := by
    rw [inner_dual_add_primal_eq_inner_slack hL, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct]
    exact Finset.sum_eq_zero fun i _ => by
      have hh := hslack i
      rw [innerₗ_apply_apply, ha] at hh
      simpa only [mul_comm, PiLp.sub_apply, L] using hh
  refine ⟨L, ⟨hL, ?_⟩, hQ⟩
  intro l' hl'
  have hh := inner_dual_add_primal_eq_inner_slack (b := b) hl' x
  have hsl := dual_slack_nonneg (hrows.symm ▸ hx) hl'
  change inner ℝ b L ≤ inner ℝ b l'
  linarith only [hh, hsl, hQ]

private theorem opt_dual_of_finite_gap (D : E →ₗ[ℝ] W) (b : W) {F : E → E} {x : E}
    (hx : x ∈ polyhedralInequalitySet D b)
    (hg : variationalInequalityGap (polyhedralInequalitySet D b) F x ≠ ⊤) :
    ∃ l ∈ linearVIDualOptimalSet D b (F x),
      (variationalInequalityGap (polyhedralInequalitySet D b) F x).toReal =
        inner ℝ b l + inner ℝ (F x) x := by
  let K := polyhedralInequalitySet D b
  let g := (variationalInequalityGap K F x).toReal
  have hgcoe : (g : EReal) = variationalInequalityGap K F x :=
    EReal.coe_toReal hg (ne_bot_of_le_ne_bot (by simp) (variationalInequalityGap_nonneg hx))
  have hg' (y : E) (hy : y ∈ K) : inner ℝ (F x) (x - y) ≤ g := by
    apply EReal.coe_le_coe_iff.mp
    rw [hgcoe, variationalInequalityGap_apply]
    exact le_iSup₂ (f := fun y _ => (inner ℝ (F x) (x - y) : EReal)) y hy
  have hB : BddBelow ((fun y => inner ℝ ((0 : E →ₗ[ℝ] E) y) y +
      (innerSL ℝ (F x)).toLinearMap y) '' K) := by
    refine ⟨inner ℝ (F x) x - g, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h := hg' y hy
    rw [inner_sub_right] at h
    simpa only [LinearMap.zero_apply, inner_zero_left, zero_add, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply] using sub_le_comm.mp h
  obtain ⟨y, hy, hmin⟩ := (polyhedral_rows D b).exists_isMinOn_inner_linearMap_add
    ⟨x, hx⟩ (0 : E →ₗ[ℝ] E) (by simp) (innerSL ℝ (F x)).toLinearMap hB
  have hmin' : IsMinOn (inner ℝ (F x)) K y := by
    simpa only [LinearMap.zero_apply, inner_zero_left, zero_add, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply] using hmin
  obtain ⟨l, hl, hgap⟩ := dual_optimum_of_linear_min D b hy hmin'
  refine ⟨l, hl, ?_⟩
  change g = _
  have he : g = inner ℝ (F x) (x - y) := by
    refine le_antisymm ?_ (hg' y hy)
    apply EReal.coe_le_coe_iff.mp
    rw [hgcoe, variationalInequalityGap_apply]
    refine iSup₂_le fun z hz => EReal.coe_le_coe_iff.mpr ?_
    simp only [inner_sub_right]
    exact sub_le_sub_left (hmin' hz) _
  rw [he, inner_sub_right]
  linarith only [hgap]

private theorem l2prod_norm_le {H J : Type*} [NormedAddCommGroup H] [NormedAddCommGroup J]
    (x : WithLp 2 (H × J)) : ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
  have h : x = WithLp.toLp 2 (x.fst, (0 : J)) + WithLp.toLp 2 ((0 : H), x.snd) := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  nth_rw 1 [h]
  simpa using norm_add_le (WithLp.toLp 2 (x.fst, (0 : J)))
    (WithLp.toLp 2 ((0 : H), x.snd))

private theorem optimal_dual_fiber_bound (D : E →ₗ[ℝ] W) (b : W) :
    ∃ C ≥ (0 : ℝ), ∃ L > (0 : ℝ), ∀ (w w' : E) (l l₀ l₀' : W),
      l ∈ linearVIDualFeasibleSet D w → l₀ ∈ linearVIDualOptimalSet D b w →
      l₀' ∈ linearVIDualOptimalSet D b w' →
      ∃ l' ∈ linearVIDualOptimalSet D b w',
        dist l l' ≤ L * ((1 + C) * ‖w - w'‖ + (inner ℝ b l - inner ℝ b l₀)) := by
  let Q : Set W := {l | ∀ i, 0 ≤ l i}
  have hQ : Polyhedral Q := by
    have he : Q = ⋂ i, {l | (-(EuclideanSpace.projₗ (𝕜 := ℝ) i)) l ≤ 0} := by
      ext l
      simp only [Q, mem_ofPred_eq, mem_iInter, LinearMap.neg_apply, EuclideanSpace.projₗ,
        PiLp.projₗ_apply,
        neg_nonpos]
    rw [he]
    exact polyhedral_iInter fun i => polyhedral_halfSpace _ _
  have hq (w : E) (l : W) : l ∈ linearVIDualFeasibleSet D w ↔ l ∈ Q ∧ D.adjoint l = -w := by
    change l ∈ D.adjoint ⁻¹' {-w} ∩ Q ↔ _
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, and_comm]
  obtain ⟨L₁, hL₁, h₁⟩ := hQ.exists_pos_exists_mem_fiber_dist_le D.adjoint.toContinuousLinearMap
  let H := WithLp 2 (E × ℝ)
  let B : W →L[ℝ] H := ((WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toLinearMap.comp
    (D.adjoint.prod (innerSL ℝ b).toLinearMap)).toContinuousLinearMap
  have hB (w : E) (s : ℝ) (l : W) :
      B l = WithLp.toLp 2 (-w, s) ↔ D.adjoint l = -w ∧ inner ℝ b l = s := by
    change WithLp.toLp 2 (D.adjoint l, inner ℝ b l) = WithLp.toLp 2 (-w, s) ↔ _
    rw [(WithLp.toLp_injective 2).eq_iff, Prod.mk.injEq]
  obtain ⟨L, hL, h₂⟩ := hQ.exists_pos_exists_mem_fiber_dist_le B
  let C := ‖b‖ * L₁
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) hL₁.le
  refine ⟨C, hC, L, hL, fun w w' l l₀ l₀' hl h₀ h₀' => ?_⟩
  have hcost (w w' : E) (k k' : W)
      (hk : k ∈ linearVIDualOptimalSet D b w) (hk' : k' ∈ linearVIDualOptimalSet D b w') :
      inner ℝ b k' - inner ℝ b k ≤ C * ‖w - w'‖ := by
    obtain ⟨v, hv, hv', hd⟩ := h₁ (-w')
      ⟨k', (hq w' k').mp hk'.1 |>.1, (hq w' k').mp hk'.1 |>.2⟩ k ((hq w k).mp hk.1).1
    have hn : ‖D.adjoint k - -w'‖ = ‖w - w'‖ := by
      rw [((hq w k).mp hk.1).2, show -w - -w' = -(w - w') by abel, norm_neg]
    change dist k v ≤ L₁ * ‖D.adjoint k - -w'‖ at hd
    rw [hn, dist_comm, dist_eq_norm] at hd
    have hi := real_inner_le_norm b (v - k)
    rw [inner_sub_right] at hi
    have hval : inner ℝ b k' ≤ inner ℝ b v := hk'.2 ((hq w' v).mpr ⟨hv, hv'⟩)
    dsimp only [C]
    nlinarith only [hval, hi, mul_le_mul_of_nonneg_left hd (norm_nonneg b)]
  have hval : |inner ℝ b l₀ - inner ℝ b l₀'| ≤ C * ‖w - w'‖ := by
    refine abs_le.mpr ⟨by linarith only [hcost w w' l₀ l₀' h₀ h₀'], ?_⟩
    have hh := hcost w' w l₀' l₀ h₀' h₀
    rwa [norm_sub_rev] at hh
  let t : H := WithLp.toLp 2 (-w', inner ℝ b l₀')
  have ht : ({v ∈ Q | B v = t} : Set W).Nonempty :=
    ⟨l₀', ((hq w' l₀').mp h₀'.1).1, (hB _ _ _).mpr ⟨((hq w' l₀').mp h₀'.1).2, rfl⟩⟩
  obtain ⟨l', hl', hlB, hd⟩ := h₂ t ht l ((hq w l).mp hl).1
  have ⟨hw', hcost'⟩ := (hB _ _ _).mp hlB
  have hopt : l' ∈ linearVIDualOptimalSet D b w' :=
    ⟨(hq w' l').mpr ⟨hl', hw'⟩, fun v hv => hcost'.trans_le (h₀'.2 hv)⟩
  refine ⟨l', hopt, hd.trans (mul_le_mul_of_nonneg_left ?_ hL.le)⟩
  have hn := l2prod_norm_le (B l - t)
  have hb : (B l - t).fst = -(w - w') := by
    change D.adjoint l - -w' = -(w - w')
    rw [((hq w l).mp hl).2]
    abel
  have hs : (B l - t).snd = inner ℝ b l - inner ℝ b l₀' := rfl
  rw [hb, hs, norm_neg, Real.norm_eq_abs] at hn
  have hsub : 0 ≤ inner ℝ b l - inner ℝ b l₀ := sub_nonneg.mpr (h₀.2 hl)
  have habs : |inner ℝ b l - inner ℝ b l₀'| ≤ (inner ℝ b l - inner ℝ b l₀) + C * ‖w - w'‖ := by
    have he : inner ℝ b l - inner ℝ b l₀' =
        (inner ℝ b l - inner ℝ b l₀) + (inner ℝ b l₀ - inner ℝ b l₀') := by ring
    rw [he]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hsub]; gcongr)
  linarith only [hn, habs]

set_option maxHeartbeats 4000000 in
-- Compare the distances in the primal space and the primal-multiplier product.
/-- **Lemma 6.4.5** of [facchinei2003finite]. For a solvable monotone
affine VI, the associated quadratic program has weak sharp minima
exactly when the primal gap gives a linear error bound. -/
theorem lemma_6_4_5 (A : E →ₗ[ℝ] E) (q : E) (D : E →ₗ[ℝ] W) (b : W)
    (hA : ∀ d, 0 ≤ inner ℝ (A d) d) {u : E}
    (hu : IsVariationalInequalitySolution (fun x => q + A x) 0 0
      (polyhedralInequalitySet D b) u) :
    IsWeakSharpMinima (affineKKTQuadraticObjective A q b) (affineKKTQuadraticFeasible A q D b) ↔
      IsLinearPrimalGapErrorBound (polyhedralInequalitySet D b) (fun x => q + A x) := by
  let K := polyhedralInequalitySet D b
  let F := fun x => q + A x
  let P := affineKKTQuadraticFeasible A q D b
  let f := affineKKTQuadraticObjective A q b
  let S := {x | IsVariationalInequalitySolution F 0 0 K x}
  let Z := {z ∈ P | IsMinOn f P z}
  let gap := variationalInequalityGap K F
  have hK := polyhedral_rows D b
  have hA' : ∀ d, 0 ≤ inner ℝ (A d) d := hA
  have hSclosed : IsClosed S :=
    (polyhedral_setOf_isVariationalInequalitySolution_affine hA' hK).isClosed
  have hSu : u ∈ S := hu
  have hfeas (z : V) : z ∈ P ↔ z.fst ∈ K ∧ z.snd ∈ linearVIDualFeasibleSet D (F z.fst) := by
    rw [mem_linearVIDualFeasibleSet]
    change (_ ∧ _ ∧ _) ↔ _ ∧ _ ∧ _
    tauto
  have hf (z : V) : f z = inner ℝ b z.snd + inner ℝ (F z.fst) z.fst := by
    dsimp only [f, affineKKTQuadraticObjective, F]
    rw [← real_inner_comm b z.snd, add_comm]
  have hfnonneg {z : V} (hz : z ∈ P) : 0 ≤ f z := by
    rw [hf, inner_dual_add_primal_eq_inner_slack ((hfeas z).mp hz).2]
    exact dual_slack_nonneg ((hfeas z).mp hz).1 ((hfeas z).mp hz).2
  have hgap_le {z : V} (hz : z ∈ P) : gap z.fst ≤ (f z : EReal) := by
    have hz' := (hfeas z).mp hz
    change variationalInequalityGap K F z.fst ≤ _
    rw [variationalInequalityGap_apply]
    refine iSup₂_le fun y hy => EReal.coe_le_coe_iff.mpr ?_
    rw [inner_sub_right, hf]
    have hsl := dual_slack_nonneg hy hz'.2
    have he := inner_dual_add_primal_eq_inner_slack (b := b) hz'.2 y
    linarith only [he, hsl]
  have hgap_solution {x : E} (hx : x ∈ S) : gap x = 0 := by
    have hmem := (isVariationalInequalitySolution_zero_zero_iff.mp hx).1
    exact (variationalInequalityGap_eq_zero_iff hmem).mpr hx
  have hpair_opt (x : E) (hx : x ∈ S) :
      ∃ l ∈ linearVIDualOptimalSet D b (F x), WithLp.toLp 2 (x, l) ∈ P ∧
        f (WithLp.toLp 2 (x, l)) = 0 := by
    have hx' := isVariationalInequalitySolution_zero_zero_iff.mp hx
    have hz := hgap_solution hx
    obtain ⟨l, hl, he⟩ := opt_dual_of_finite_gap D b hx'.1
      (F := F) (show gap x ≠ ⊤ by rw [hz]; exact EReal.zero_ne_top)
    refine ⟨l, hl, (hfeas _).mpr ⟨hx'.1, hl.1⟩, ?_⟩
    rw [hf]
    change inner ℝ b l + inner ℝ (F x) x = 0
    change (gap x).toReal = _ at he
    rw [hz, EReal.toReal_zero] at he
    exact he.symm
  obtain ⟨lref, -, href, hfref⟩ := hpair_opt u hSu
  let zref : V := WithLp.toLp 2 (u, lref)
  change zref ∈ P at href
  change f zref = 0 at hfref
  have hminref : IsMinOn f P zref := fun z hz => hfref.trans_le (hfnonneg hz)
  have hZ (z : V) : z ∈ Z ↔ z ∈ P ∧ f z = 0 := by
    refine ⟨fun h => ⟨h.1, le_antisymm ?_ (hfnonneg h.1)⟩, fun ⟨hp, hzero⟩ => ⟨hp, ?_⟩⟩
    · exact (h.2 href).trans_eq hfref
    · exact fun y hy => hzero.trans_le (hfnonneg hy)
  have hZfst {z : V} (hz : z ∈ Z) : z.fst ∈ S := by
    have hz' := (hZ z).mp hz
    have hx := ((hfeas z).mp hz'.1).1
    apply (variationalInequalityGap_eq_zero_iff hx).mp
    have hh := hgap_le hz'.1
    rw [hz'.2, EReal.coe_zero] at hh
    exact le_antisymm hh (variationalInequalityGap_nonneg hx)
  constructor
  · rintro ⟨v, hv, hvmin, L, hL, hbound⟩
    have hvzero := ((hZ v).mp ⟨hv, hvmin⟩).2
    refine ⟨L, hL, fun x hx => ?_⟩
    by_cases hg : gap x = ⊤
    · change (infDist x S : EReal) ≤ (L : EReal) * gap x
      rw [hg, EReal.coe_mul_top_of_pos hL]
      exact le_top
    · obtain ⟨l, hl, hgap⟩ := opt_dual_of_finite_gap D b (F := F) hx hg
      let z : V := WithLp.toLp 2 (x, l)
      have hzP : z ∈ P := (hfeas z).mpr ⟨hx, hl.1⟩
      have hz : f z = (gap x).toReal := (hf z).trans hgap.symm
      have hinf : infDist x S ≤ infDist z Z := by
        by_contra! hr
        obtain ⟨p, hp, hpd⟩ := (infDist_lt_iff (show Z.Nonempty from ⟨zref, href, hminref⟩)).mp hr
        have hd := WithLp.dist_fst_le (p := 2) z p
        exact (not_lt_of_ge (infDist_le_dist_of_mem (hZfst hp))) (hd.trans_lt hpd)
      have hd := hinf.trans (hbound z hzP)
      change infDist x S ≤ L * (f z - f v) at hd
      rw [hvzero, sub_zero, hz] at hd
      have hd' := EReal.coe_le_coe_iff.mpr hd
      rw [EReal.coe_mul, EReal.coe_toReal hg
        (ne_bot_of_le_ne_bot (by simp) (variationalInequalityGap_nonneg hx))] at hd'
      exact hd'
  · rintro ⟨G, hG, hbound⟩
    obtain ⟨C, hC, L, hL, hfib⟩ := optimal_dual_fiber_bound D b
    let N := ‖A.toContinuousLinearMap‖
    let B := 1 + L * ((1 + C) * N)
    have hB : 0 < B := by dsimp only [B, N]; positivity
    refine ⟨zref, href, hminref, B * G + L, by positivity, fun z hz => ?_⟩
    have ⟨hx, hl⟩ := (hfeas z).mp hz
    have hgt : gap z.fst ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hgap_le hz)
    obtain ⟨l₀, hl₀, hgcost⟩ := opt_dual_of_finite_gap D b (F := F) hx hgt
    let g := (gap z.fst).toReal
    let e := inner ℝ b z.snd - inner ℝ b l₀
    have hgn : 0 ≤ g := EReal.toReal_nonneg (variationalInequalityGap_nonneg hx)
    have hen : 0 ≤ e := sub_nonneg.mpr (hl₀.2 hl)
    have hval : f z = g + e := by
      rw [hf]
      change g = _ at hgcost
      dsimp only [e]
      linarith only [hgcost]
    obtain ⟨x', hxS, hdx⟩ := hSclosed.exists_infDist_eq_dist ⟨u, hSu⟩ z.fst
    obtain ⟨l₀', hl₀', -, -⟩ := hpair_opt x' hxS
    obtain ⟨l', hl', hdl⟩ := hfib _ _ _ _ _ hl hl₀ hl₀'
    let z' : V := WithLp.toLp 2 (x', l')
    have hz'P : z' ∈ P := (hfeas z').mpr
      ⟨(isVariationalInequalitySolution_zero_zero_iff.mp hxS).1, hl'.1⟩
    have hxgap := hgap_solution hxS
    obtain ⟨l₁, hl₁, hf₁⟩ := opt_dual_of_finite_gap D b (F := F)
      (isVariationalInequalitySolution_zero_zero_iff.mp hxS).1
      (show gap x' ≠ ⊤ by rw [hxgap]; exact EReal.zero_ne_top)
    have hcosteq : inner ℝ b l' = inner ℝ b l₁ :=
      le_antisymm (hl'.2 hl₁.1) (hl₁.2 hl'.1)
    have hz'zero : f z' = 0 := by
      rw [hf]
      change inner ℝ b l' + inner ℝ (F x') x' = 0
      rw [hcosteq]
      change (gap x').toReal = _ at hf₁
      rw [hxgap, EReal.toReal_zero] at hf₁
      exact hf₁.symm
    have hz'Z := (hZ z').mpr ⟨hz'P, hz'zero⟩
    have hfield : ‖F z.fst - F x'‖ ≤ N * dist z.fst x' := by
      simp only [F, add_sub_add_left_eq_sub, ← map_sub, dist_eq_norm]
      exact A.toContinuousLinearMap.le_opNorm _
    have hdist : dist z.fst x' ≤ G * g := by
      have hh := hbound z.fst hx
      change (infDist z.fst S : EReal) ≤ (G : EReal) * gap z.fst at hh
      have he : (g : EReal) = gap z.fst :=
        EReal.coe_toReal hgt (ne_bot_of_le_ne_bot (by simp) (variationalInequalityGap_nonneg hx))
      rw [← he, ← EReal.coe_mul, EReal.coe_le_coe_iff, hdx] at hh
      exact hh
    have hsum : dist z z' ≤ dist z.fst x' + dist z.snd l' := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      exact l2prod_norm_le (z - z')
    have h₁C : 0 ≤ 1 + C := by linarith only [hC]
    have hcmp := add_le_add (mul_le_mul_of_nonneg_left hfield h₁C) (le_refl e)
    have hdl' := hdl.trans (mul_le_mul_of_nonneg_left hcmp hL.le)
    have hD : dist z z' ≤ B * dist z.fst x' + L * e := by
      dsimp only [B]
      nlinarith only [hsum, hdl']
    have hh := (infDist_le_dist_of_mem hz'Z).trans hD
    change infDist z Z ≤ (B * G + L) * (f z - f zref)
    rw [hfref, sub_zero, hval]
    have hp := mul_le_mul_of_nonneg_left hdist hB.le
    nlinarith only [hh, hp, mul_nonneg (mul_nonneg hB.le hG.le) hen, mul_nonneg hL.le hgn]

/-- The gradient of the quadratic objective (6.4.4) of [facchinei2003finite]
has the symmetric part in the primal block and the fixed multiplier
coefficient in the dual block. -/
theorem affineKKTQuadraticObjective_gradient (A : E →ₗ[ℝ] E) (q : E) (b : W) (z : V) :
    gradient (affineKKTQuadraticObjective A q b) z =
      WithLp.toLp 2 (q + (A + A.adjoint) z.fst, b) := by
  let g := q + (A + A.adjoint) z.fst
  let P := (WithLp.fstₗ 2 ℝ E W).toContinuousLinearMap
  let Q := (WithLp.sndₗ 2 ℝ E W).toContinuousLinearMap
  have h : HasFDerivAt (fun x => inner ℝ (q + A x) x) (innerSL ℝ g) z.fst := by
    have he : (fun x => inner ℝ (q + A x) x) =
        fun x => inner ℝ (A x) x + inner ℝ q x := by
      funext x
      rw [inner_add_left, add_comm]
    rw [he]
    refine (((A.toContinuousLinearMap.hasFDerivAt (x := z.fst)).inner ℝ
      (hasFDerivAt_id _)).add (innerSL ℝ q).hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.coe_id', id_eq,
      LinearMap.coe_toContinuousLinearMap', innerSL_apply_apply, LinearMap.add_apply,
      inner_add_left, A.adjoint_inner_left, g, real_inner_comm z.fst (A v)]
    ring
  have hEq : affineKKTQuadraticObjective A q b =
      fun y => inner ℝ (q + A (P y)) (P y) + inner ℝ b (Q y) := by
    funext y
    exact congrArg (inner ℝ (q + A y.fst) y.fst + ·) (real_inner_comm b y.snd)
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt, hEq]
  refine ((h.comp z P.hasFDerivAt).add ((innerSL ℝ b).hasFDerivAt.comp z
    Q.hasFDerivAt)).congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    toDual_apply_apply, innerSL_apply_apply, WithLp.prod_inner_apply]
  rfl

/-! ## Strict complementarity from the linearized optimal face -/

private theorem innerConstraint_certificate {H I J : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype I] [Fintype J] (a : I → H) (b : I → ℝ) (c : J → H) (d : J → ℝ)
    {x r : H} (hx : ∀ i, inner ℝ x (a i) ≤ b i) (he : ∀ j, inner ℝ x (c j) = d j)
    (h : ∀ y, (∀ i, inner ℝ y (a i) ≤ b i) → (∀ j, inner ℝ y (c j) = d j) →
      inner ℝ y r ≤ inner ℝ x r) :
    ∃ (l : I → ℝ) (μ : J → ℝ), (∀ i, 0 ≤ l i) ∧
      (∑ j, μ j • c j) + ∑ i, l i • a i = r ∧
      (∑ j, μ j * d j) + ∑ i, l i * b i = inner ℝ x r := by
  let _ := FiniteDimensional.completeSpace ℝ H
  have hi : IsCompatiblePairing (innerₗ H).flip := by rw [flip_innerₗ]; infer_instance
  have hn : r ∈ normalCone (innerₗ H)
      {y | (∀ i, inner ℝ y (a i) ≤ b i) ∧ (∀ j, inner ℝ y (c j) = d j)} x := by
    intro y hy
    rw [innerₗ_apply_apply, inner_sub_left, sub_nonpos]
    exact h y hy.1 hy.2
  have hx' : ∀ i, innerₗ H x (a i) ≤ b i := hx
  have he' : ∀ j, innerₗ H x (c j) = d j := he
  obtain ⟨l, μ, hl, hsum, hslack⟩ := (mem_normalCone_linearConstraints_iff hx' he').mp hn
  refine ⟨l, μ, hl, hsum, ?_⟩
  rw [← hsum, inner_add_right, inner_sum, inner_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_right, he]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_smul_right]
      have hh := hslack i
      rw [innerₗ_apply_apply, mul_sub] at hh
      linarith only [hh]

private theorem sum_coordinate_basis (l : ι → ℝ) :
    (∑ i, l i • EuclideanSpace.basisFun ι ℝ i) = (WithLp.toLp 2 l : W) := by
  simpa only [EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun ι ℝ).sum_repr (WithLp.toLp 2 l : W)

set_option maxHeartbeats 5000000 in
-- The certificate algebra uses the primal block, multiplier block, and scalar bound.
private theorem exists_strict_pair_of_linearized_face (A : E →ₗ[ℝ] E) (q : E)
    (D : E →ₗ[ℝ] W) (b : W) (hA : ∀ d, 0 ≤ inner ℝ (A d) d) {z₀ : V}
    (hz₀ : z₀ ∈ affineKKTQuadraticFeasible A q D b) (hf₀ : affineKKTQuadraticObjective A q b z₀ = 0)
    (hlinear : ∀ z ∈ affineKKTQuadraticFeasible A q D b,
      inner ℝ (gradient (affineKKTQuadraticObjective A q b) z₀) (z - z₀) ≤ 0 →
      affineKKTQuadraticObjective A q b z = 0) :
    ∃ z ∈ affineKKTQuadraticFeasible A q D b, affineKKTQuadraticObjective A q b z = 0 ∧
      ∀ i, 0 < z.snd i + (b i - D z.fst i) := by
  classical
  let P := affineKKTQuadraticFeasible A q D b
  let f := affineKKTQuadraticObjective A q b
  let u := z₀.fst
  let G := q + (A + A.adjoint) u
  let σ := inner ℝ (A u) u
  let U (i : ι) := EuclideanSpace.basisFun ι ℝ i
  let B := stdOrthonormalBasis ℝ E
  let a : ι ⊕ (ι ⊕ Unit) → V := Sum.elim (fun i => WithLp.toLp 2 (D.adjoint (U i), 0))
    (Sum.elim (fun i => WithLp.toLp 2 (0, -U i)) fun _ => WithLp.toLp 2 (G, b))
  let p : ι ⊕ (ι ⊕ Unit) → ℝ := Sum.elim (fun i => b i) (Sum.elim (fun _ => 0) fun _ => σ)
  let c (j : Fin (Module.finrank ℝ E)) : V := WithLp.toLp 2 (A.adjoint (B j), D (B j))
  let d (j : Fin (Module.finrank ℝ E)) := -inner ℝ q (B j)
  let Z := {z | (∀ i, inner ℝ z (a i) ≤ p i) ∧ ∀ j, inner ℝ z (c j) = d j}
  have hσ : inner ℝ G u + inner ℝ b z₀.snd = σ := by
    have h := hf₀
    change inner ℝ (q + A u) u + inner ℝ z₀.snd b = 0 at h
    rw [real_inner_comm b z₀.snd] at h
    dsimp only [G, σ]
    simp only [LinearMap.add_apply, inner_add_left, A.adjoint_inner_left,
      ← real_inner_comm u (A u)] at h ⊢
    linarith only [h]
  have hZ (z : V) : z ∈ Z ↔ z ∈ P ∧
      inner ℝ G z.fst + inner ℝ b z.snd ≤ σ := by
    have hEq (j : Fin (Module.finrank ℝ E)) : inner ℝ z (c j) = d j ↔
        inner ℝ (q + A z.fst + D.adjoint z.snd) (B j) = 0 := by
      rw [WithLp.prod_inner_apply]
      change inner ℝ z.fst (A.adjoint (B j)) + inner ℝ z.snd (D (B j)) =
        -inner ℝ q (B j) ↔ _
      rw [A.adjoint_inner_right, ← D.adjoint_inner_left, inner_add_left, inner_add_left]
      constructor <;> intro h <;> linarith only [h]
    have heq :
        (∀ j, inner ℝ z (c j) = d j) ↔ q + A z.fst + D.adjoint z.snd = 0 := by
      simp only [hEq]
      constructor
      · intro h
        apply B.repr.injective
        apply WithLp.ofLp_injective 2
        funext j
        simpa only [B.repr_apply_apply, map_zero, PiLp.zero_apply, real_inner_comm (B j)] using h j
      · intro h j
        rw [h, inner_zero_left]
    have hi : (∀ i, inner ℝ z (a i) ≤ p i) ↔
        (∀ i, D z.fst i ≤ b i) ∧ (∀ i, 0 ≤ z.snd i) ∧
        inner ℝ G z.fst + inner ℝ b z.snd ≤ σ := by
      simp only [Sum.forall, a, p, Sum.elim_inl, Sum.elim_inr, forall_const,
        WithLp.prod_inner_apply]
      change ((∀ i, inner ℝ z.fst (D.adjoint (U i)) + inner ℝ z.snd 0 ≤ b i) ∧
        (∀ i, inner ℝ z.fst 0 + inner ℝ z.snd (-U i) ≤ 0) ∧
        inner ℝ z.fst G + inner ℝ z.snd b ≤ σ) ↔ _
      simp only [D.adjoint_inner_right, inner_zero_right, add_zero, zero_add, inner_neg_right,
        U, EuclideanSpace.inner_basisFun_real, neg_nonpos, ← real_inner_comm z.fst G,
        ← real_inner_comm z.snd b]
    change (∀ i, inner ℝ z (a i) ≤ p i) ∧ (∀ j, inner ℝ z (c j) = d j) ↔ _
    rw [hi, heq]
    change _ ↔
      (q + A z.fst + D.adjoint z.snd = 0 ∧ (∀ i, D z.fst i ≤ b i) ∧ ∀ i, 0 ≤ z.snd i) ∧
        (_ : Prop)
    tauto
  have hzZ : z₀ ∈ Z := (hZ z₀).mpr ⟨hz₀, hσ.le⟩
  have hzval (z : V) (hz : z ∈ Z) : f z = 0 := by
    have ⟨hzP, hlin⟩ := (hZ z).mp hz
    apply hlinear z hzP
    rw [affineKKTQuadraticObjective_gradient, WithLp.prod_inner_apply]
    change inner ℝ G (z.fst - u) + inner ℝ b (z.snd - z₀.snd) ≤ 0
    rw [inner_sub_right, inner_sub_right]
    linarith only [hlin, hσ]
  let slack (z : V) (i : ι) := z.snd i + (b i - D z.fst i)
  have hpos (z : V) (hz : z ∈ Z) (i : ι) : 0 ≤ slack z i := by
    have hp := ((hZ z).mp hz).1
    exact add_nonneg (hp.2.2 i) (sub_nonneg.mpr (hp.2.1 i))
  suffices he : ∃ z ∈ Z, ∀ i, 0 < slack z i by
    obtain ⟨z, hz, hp⟩ := he
    exact ⟨z, ((hZ z).mp hz).1, hzval z hz, hp⟩
  suffices heach : ∀ i, ∃ z ∈ Z, 0 < slack z i by
    have hcv : Convex ℝ Z := by
      have he : Z = (⋂ i, {z | (innerₗ V (a i)) z ≤ p i}) ∩
          (⋂ j, {z | (innerₗ V (c j)) z = d j}) := by
        ext z
        simp only [Z, mem_ofPred_eq, mem_inter_iff, mem_iInter, innerₗ_apply_apply]
        simp only [real_inner_comm z]
      rw [he]
      exact (convex_iInter fun i => convex_halfSpace_le (innerₗ V (a i)).isLinear _).inter
        (convex_iInter fun j => convex_hyperplane (innerₗ V (c j)).isLinear _)
    have hcombine (s : Finset ι) : ∃ z ∈ Z, ∀ i ∈ s, 0 < slack z i := by
      induction s using Finset.induction_on with
      | empty => exact ⟨z₀, hzZ, by simp⟩
      | insert i s hi ih =>
        obtain ⟨z, hz, hh⟩ := ih
        obtain ⟨w, hw, hw'⟩ := heach i
        let v := (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w
        have hv : v ∈ Z := hcv hz hw (by norm_num) (by norm_num) (by norm_num)
        refine ⟨v, hv, fun j hj => ?_⟩
        have heq : slack v j = (slack z j + slack w j) / 2 := by
          simp only [slack, v, WithLp.add_snd, WithLp.smul_snd, WithLp.add_fst, WithLp.smul_fst,
            map_smul, map_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [heq]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · linarith only [hw', hpos z hz j]
        · linarith only [hh j hj, hpos w hw j]
    obtain ⟨z, hz, h⟩ := hcombine Finset.univ
    exact ⟨z, hz, fun i => h i (Finset.mem_univ i)⟩
  intro i
  by_contra! hn
  have hzsl : slack z₀ i = 0 := le_antisymm (hn _ hzZ) (hpos _ hzZ i)
  let w := U i
  let r : V := WithLp.toLp 2 (-D.adjoint w, w)
  have htarget (z : V) : inner ℝ z r = slack z i - b i := by
    rw [WithLp.prod_inner_apply]
    change inner ℝ z.fst (-D.adjoint w) + inner ℝ z.snd w = _
    rw [inner_neg_right, D.adjoint_inner_right]
    simp only [w, U, EuclideanSpace.inner_basisFun_real, slack]
    ring
  have htarget₀ : inner ℝ z₀ r = -b i := by rw [htarget, hzsl, zero_sub]
  obtain ⟨l, μ, hl, hsum, hcost⟩ := innerConstraint_certificate a p c d hzZ.1 hzZ.2
    (x := z₀) (r := r) (fun y hy₁ hy₂ => by
      rw [htarget, htarget₀]
      linarith only [hn y ⟨hy₁, hy₂⟩])
  let α : W := WithLp.toLp 2 (fun j => l (Sum.inl j))
  let β : W := WithLp.toLp 2 (fun j => l (Sum.inr (Sum.inl j)))
  let ζ : ℝ := l (Sum.inr (Sum.inr ()))
  let v : E := -(∑ j, μ j • B j)
  have hα (j : ι) : 0 ≤ α j := hl _
  have hβ (j : ι) : 0 ≤ β j := hl _
  have hζ : 0 ≤ ζ := hl _
  have hleft : A.adjoint v = D.adjoint (α + w) + ζ • G := by
    have hh := congrArg (WithLp.fstₗ 2 ℝ E W) hsum
    simp only [map_add, map_sum, map_smul, Fintype.sum_sum_type, Fintype.sum_unique,
      a, c, r, Sum.elim_inl, Sum.elim_inr, WithLp.fstₗ_apply]
      at hh
    change (∑ j, μ j • A.adjoint (B j)) +
        ((∑ j, l (Sum.inl j) • D.adjoint (U j)) +
          ((∑ j : ι, l (Sum.inr (Sum.inl j)) • (0 : E)) + ζ • G)) = -D.adjoint w at hh
    simp only [smul_zero, Finset.sum_const_zero, zero_add, ← map_smul, ← map_sum,
      U, sum_coordinate_basis] at hh
    change A.adjoint (∑ j, μ j • B j) + (D.adjoint α + ζ • G) = -D.adjoint w at hh
    simp only [v, map_neg, map_add]
    linear_combination (norm := module) -hh
  have hright : D v - ζ • b + w = -β := by
    have hh := congrArg (WithLp.sndₗ 2 ℝ E W) hsum
    simp only [map_add, map_sum, map_smul, Fintype.sum_sum_type, Fintype.sum_unique,
      a, c, r, Sum.elim_inl, Sum.elim_inr, WithLp.sndₗ_apply] at hh
    change (∑ j, μ j • D (B j)) +
      ((∑ j : ι, l (Sum.inl j) • (0 : W)) +
        ((∑ j, l (Sum.inr (Sum.inl j)) • (-U j)) + ζ • b)) = w at hh
    simp only [smul_zero, Finset.sum_const_zero, zero_add, ← map_smul, ← map_sum,
      smul_neg, Finset.sum_neg_distrib, U, sum_coordinate_basis] at hh
    change D (∑ j, μ j • B j) + (-β + ζ • b) = w at hh
    simp only [v, map_neg]
    linear_combination (norm := module) -hh
  have hscalar : inner ℝ q v + inner ℝ (α + w) b + ζ * σ = 0 := by
    rw [htarget₀] at hcost
    simp only [p, d, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
      mul_zero, Finset.sum_const_zero, zero_add, mul_neg, Finset.sum_neg_distrib] at hcost
    have he₁ : inner ℝ q v = -(∑ j, μ j * inner ℝ q (B j)) := by
      simp only [v, inner_neg_right, inner_sum, real_inner_smul_right]
    have he₂ : inner ℝ α b = ∑ j, l (Sum.inl j) * b j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have he₃ : inner ℝ w b = b i := EuclideanSpace.basisFun_inner ι ℝ b i
    rw [he₁, inner_add_left, he₂, he₃]
    change -(∑ j, μ j * inner ℝ q (B j)) + ((∑ j, l (Sum.inl j) * b j) + b i) +
      ζ * σ = 0
    linarith only [hcost]
  have hw (j : ι) : 0 ≤ w j := by
    dsimp only [w, U]
    rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]
    split <;> positivity
  have hwn : 0 < inner ℝ (α + w) w := by
    have hh : 0 ≤ inner ℝ α w := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hα j)
    rw [inner_add_left]
    have he : inner ℝ w w = 1 := by
      rw [real_inner_self_eq_norm_sq]
      change ‖EuclideanSpace.basisFun ι ℝ i‖ ^ 2 = 1
      rw [(EuclideanSpace.basisFun ι ℝ).orthonormal.norm_eq_one, one_pow]
    linarith only [hh, he]
  have hnonneg : 0 ≤ inner ℝ (α + w) β := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hβ j) (add_nonneg (hα j) (hw j))
  have h₁ := congrArg (fun x => inner ℝ x v) hleft
  have h₂ := congrArg (inner ℝ (α + w)) hright
  simp only [A.adjoint_inner_left, D.adjoint_inner_left, inner_add_left, real_inner_smul_left]
    at h₁
  simp only [inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right] at h₂
  have he : inner ℝ (A (v - ζ • u)) (v - ζ • u) =
      inner ℝ (A v) v - ζ * inner ℝ ((A + A.adjoint) u) v + ζ ^ 2 * σ := by
    simp only [σ, map_sub, map_smul, LinearMap.add_apply, inner_sub_left, inner_sub_right,
      inner_add_left, real_inner_smul_left, real_inner_smul_right, A.adjoint_inner_left,
      ← real_inner_comm u (A v)]
    ring
  have hG : inner ℝ G v = inner ℝ q v + inner ℝ ((A + A.adjoint) u) v := inner_add_left ..
  have hq := hA (v - ζ • u)
  rw [← real_inner_comm v (A v)] at h₁
  simp only [inner_add_left] at h₂ hscalar hwn hnonneg
  nlinarith only [h₁, h₂, he,
    congrArg (ζ * ·) hscalar, congrArg (ζ * ·) hG, hq, hwn, hnonneg]

private theorem affineVI_nondegenerate_of_strict_pair (A : E →ₗ[ℝ] E) (q : E)
    (D : E →ₗ[ℝ] W) (b : W) {z : V} (hz : z ∈ affineKKTQuadraticFeasible A q D b)
    (hf : affineKKTQuadraticObjective A q b z = 0)
    (hs : ∀ i, 0 < z.snd i + (b i - D z.fst i)) :
    IsNondegenerateVISolution (polyhedralInequalitySet D b) (fun x => q + A x) z.fst := by
  classical
  let K := polyhedralInequalitySet D b
  let F := fun x => q + A x
  let x := z.fst
  let l := z.snd
  let U := EuclideanSpace.basisFun ι ℝ
  let a (i : ι) := D.adjoint (U i)
  have ha (v : E) (i : ι) : inner ℝ v (a i) = D v i := by
    dsimp only [a, U]
    rw [D.adjoint_inner_right, EuclideanSpace.inner_basisFun_real]
  have hrows : K = {v | ∀ i, inner ℝ v (a i) ≤ b i} := by
    ext v
    simp only [K, polyhedralInequalitySet, mem_ofPred_eq, ha]
  have hxK : x ∈ K := hz.2.1
  have hl : l ∈ linearVIDualFeasibleSet D (F x) :=
    mem_linearVIDualFeasibleSet.mpr ⟨hz.1, hz.2.2⟩
  have hval : inner ℝ b l + inner ℝ (F x) x = 0 := by
    rw [← real_inner_comm b l, add_comm]
    exact hf
  have hcomp (i : ι) : l i * (b i - D x i) = 0 := by
    have hh := inner_dual_add_primal_eq_inner_slack (b := b) hl x
    rw [hval, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hh
    have hn (j : ι) (_ : j ∈ Finset.univ) : 0 ≤ (b - D x) j * l j :=
      mul_nonneg (sub_nonneg.mpr (hxK j)) (hz.2.2 j)
    have h := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hh.symm i (Finset.mem_univ i)
    simpa only [PiLp.sub_apply, mul_comm] using h
  have hsol : IsVariationalInequalitySolution F 0 0 K x := by
    refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hxK, fun y hy => ?_⟩
    have hh := inner_dual_add_primal_eq_inner_slack (b := b) hl y
    have hsl := dual_slack_nonneg hy hl
    rw [inner_sub_right]
    linarith only [hval, hh, hsl]
  have hstat : ∑ i, l i • a i = -F x := by
    have heq : ∑ i, l i • U i = l := by
      simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun ι ℝ).sum_repr l
    have h := (mem_linearVIDualFeasibleSet.mp hl).1
    dsimp only [a]
    simp only [← map_smul, ← map_sum, heq]
    exact eq_neg_of_add_eq_zero_left ((add_comm (F x) (D.adjoint l)) ▸ h)
  have hsum (v : E) : inner ℝ v (-F x) = ∑ i, l i * inner ℝ v (a i) := by
    rw [← hstat, inner_sum]
    simp only [real_inner_smul_right]
  let L : Submodule ℝ E :=
    { carrier := {v | ∀ i, D x i = b i → inner ℝ v (a i) = 0}
      zero_mem' := by simp
      add_mem' := fun hv hw i hi => by rw [inner_add_left, hv i hi, hw i hi, add_zero]
      smul_mem' := fun t _ hv i hi => by rw [real_inner_smul_left, hv i hi, mul_zero] }
  apply (isNondegenerateVISolution_iff_criticalConeAt_submodule
    (polyhedral_rows D b).convex hsol).1.mpr
  refine ⟨L, ?_⟩
  ext v
  have ht :
      v ∈ posTangentConeAt K x ↔ ∀ i, D x i = b i → inner ℝ v (a i) ≤ 0 := by
    rw [hrows, posTangentConeAt_halfspaces (fun i => (ha x i).trans_le (hxK i))]
    simpa only [ha, SetLike.mem_coe] using
      (mem_activeHalfspaceCone (a := a) (b := fun i => b i) (x := x) (d := v))
  change (v ∈ posTangentConeAt K x ∧ inner ℝ v (-F x) = 0) ↔
    ∀ i, D x i = b i → inner ℝ v (a i) = 0
  rw [ht, hsum]
  have hzero (i : ι) (hi : D x i ≠ b i) : l i = 0 := by
    exact (mul_eq_zero.mp (hcomp i)).resolve_right (sub_ne_zero.mpr (Ne.symm hi))
  constructor
  · rintro ⟨hv, hq⟩ i hi
    have hnon (j : ι) (_ : j ∈ Finset.univ) : 0 ≤ -(l j * inner ℝ v (a j)) := by
      by_cases hj : D x j = b j
      · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hz.2.2 j) (hv j hj))
      · simp [hzero j hj]
    have hex : ∑ j, -(l j * inner ℝ v (a j)) = 0 := by rw [Finset.sum_neg_distrib, hq, neg_zero]
    have hi₀ := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hex i (Finset.mem_univ i)
    have hl₀ : 0 < l i := by
      have h := hs i
      change 0 < l i + (b i - D x i) at h
      simpa only [hi, sub_self, add_zero] using h
    exact (mul_eq_zero.mp (neg_eq_zero.mp hi₀)).resolve_left hl₀.ne'
  · intro hs
    refine ⟨fun i hi => (hs i hi).le, Finset.sum_eq_zero fun i _ => ?_⟩
    by_cases hi : D x i = b i
    · rw [hs i hi, mul_zero]
    · rw [hzero i hi, zero_mul]

set_option linter.unusedFintypeInType false in
private theorem affineVI_nondegenerate_of_linearGap_rows (A : E →ₗ[ℝ] E) (q : E)
    (D : E →ₗ[ℝ] W) (b : W) (hA : ∀ d, 0 ≤ inner ℝ (A d) d) {u : E}
    (hu : IsVariationalInequalitySolution (fun x => q + A x) 0 0 (polyhedralInequalitySet D b) u)
    (hgap : IsLinearPrimalGapErrorBound (polyhedralInequalitySet D b) (fun x => q + A x)) :
    ∃ x, IsNondegenerateVISolution (polyhedralInequalitySet D b) (fun x => q + A x) x := by
  let K := polyhedralInequalitySet D b
  let F := fun x => q + A x
  let P := affineKKTQuadraticFeasible A q D b
  let f := affineKKTQuadraticObjective A q b
  have ⟨huK, huVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hu
  have huMin : IsMinOn (inner ℝ (F u)) K u := by
    intro y hy
    have h := huVI y hy
    rw [inner_sub_right] at h
    exact sub_nonneg.mp h
  obtain ⟨l, hl, hcost⟩ := dual_optimum_of_linear_min D b huK huMin
  let z₀ : V := WithLp.toLp 2 (u, l)
  have hz₀ : z₀ ∈ P := by
    have hh := mem_linearVIDualFeasibleSet.mp hl.1
    exact ⟨hh.1, huK, hh.2⟩
  have hf₀ : f z₀ = 0 := by
    change inner ℝ (F u) u + inner ℝ l b = 0
    rw [← real_inner_comm l b, add_comm]
    exact hcost
  have hqp_nonneg (z : V) (hz : z ∈ P) : 0 ≤ f z := by
    have hdual : z.snd ∈ linearVIDualFeasibleSet D (F z.fst) :=
      mem_linearVIDualFeasibleSet.mpr ⟨hz.1, hz.2.2⟩
    change 0 ≤ inner ℝ (F z.fst) z.fst + inner ℝ z.snd b
    rw [← real_inner_comm z.snd b, add_comm, inner_dual_add_primal_eq_inner_slack hdual]
    exact dual_slack_nonneg hz.2.1 hdual
  have hzmin : IsMinOn f P z₀ := fun z hz => hf₀.trans_le (hqp_nonneg z hz)
  have hsharp := (lemma_6_4_5 A q D b hA hu).mpr hgap
  have hlin := (lemma_6_4_3 A q D b hA ⟨z₀, hz₀⟩).mp hsharp z₀ hz₀ hzmin
  have h₁ (z : V) (hz : z ∈ P) (hzg : inner ℝ (gradient f z₀) (z - z₀) ≤ 0) : f z = 0 := by
    have hm : z ∈ {z ∈ P | IsMinOn f P z} := hlin.symm ▸ ⟨hz, hzg⟩
    exact le_antisymm ((hm.2 hz₀).trans_eq hf₀) (hqp_nonneg z hz)
  obtain ⟨z, hz, hzf, hzs⟩ := exists_strict_pair_of_linearized_face A q D b hA hz₀ hf₀ h₁
  exact ⟨z.fst, affineVI_nondegenerate_of_strict_pair A q D b hz hzf hzs⟩


/-- **Theorem 6.4.6** of [facchinei2003finite]. For a solvable monotone affine
VI on a polyhedron, nondegeneracy, the frozen affine description of the
solution set, and the linear gap error bound are equivalent. -/
theorem theorem_6_4_6 (A : E →ₗ[ℝ] E) (q : E) {K : Set E}
    (hA : ∀ d, 0 ≤ inner ℝ (A d) d) (hK : Polyhedral K) {u : E}
    (hu : IsVariationalInequalitySolution (fun x => q + A x) 0 0 K u) :
    let F := fun x => q + A x
    let a := ∃ x, IsNondegenerateVISolution K F x
    let b := {x | IsVariationalInequalitySolution F 0 0 K x} = affineVIFrozenSet A q u K
    let c := IsLinearPrimalGapErrorBound K F
    (a ↔ b) ∧ (b ↔ c) := by
  let F := fun x => q + A x
  let a := ∃ x, IsNondegenerateVISolution K F x
  let b := {x | IsVariationalInequalitySolution F 0 0 K x} = affineVIFrozenSet A q u K
  let c := IsLinearPrimalGapErrorBound K F
  change (a ↔ b) ∧ (b ↔ c)
  have hab : a → b := by
    rintro ⟨v, hv⟩
    have ht := affine_solution_symm_eq hA hv.1 hu
    have hs := affine_quadratic_eq_of_symm_eq ht
    dsimp only [b]
    rw [affineVIFrozenSet_eq_of_nondegenerate A q hA hK.convex hv]
    simp only [affineVIFrozenSet, ht, hs]
  have hbc : b → c := isLinearPrimalGapErrorBound_of_affineVIFrozenSet_eq A q hA hK hu
  have hca : c → a := by
    intro hc
    obtain ⟨m, α, β, he⟩ := hK.exists_inner_halfspaces
    let D : E →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
        (LinearMap.pi fun i => innerₗ E (α i))
    let d : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 β
    have hk : K = polyhedralInequalitySet D d := by
      rw [he]
      ext x
      change (∀ i, inner ℝ x (α i) ≤ β i) ↔ ∀ i, inner ℝ (α i) x ≤ β i
      simp only [real_inner_comm x]
    dsimp only [a, c] at hc ⊢
    rw [hk] at hc hu ⊢
    exact affineVI_nondegenerate_of_linearGap_rows A q D d hA hu hc
  exact ⟨⟨hab, fun h => hca (hbc h)⟩, ⟨hbc, fun h => hab (hca h)⟩⟩

/-- **Corollary 6.4.7** of [facchinei2003finite]. If the symmetric part
vanishes on the finite-gap feasible region of a solvable affine VI,
there exists a nondegenerate solution. -/
theorem corollary_6_4_7 (A : E →ₗ[ℝ] E) (q : E) {K : Set E} (hK : Polyhedral K)
    (hA : ∀ d, 0 ≤ inner ℝ (A d) d) {u : E}
    (hu : IsVariationalInequalitySolution (fun x => q + A x) 0 0 K u)
    (hnull : ∀ x ∈ K, variationalInequalityGap K (fun y => q + A y) x ≠ ⊤ →
      (A + A.adjoint) x = 0) :
    ∃ x, IsNondegenerateVISolution K (fun x => q + A x) x := by
  let F := fun x => q + A x
  let T := A + A.adjoint
  have huK := (isVariationalInequalitySolution_zero_zero_iff.mp hu).1
  have hg₀ := (variationalInequalityGap_eq_zero_iff huK).mpr hu
  have hu₀ : T u = 0 := hnull u huK (by rw [hg₀]; exact EReal.zero_ne_top)
  have huq : inner ℝ (A u) u = 0 := by
    have h := affine_quadratic_eq_of_symm_eq (u := (0 : E))
      (hu₀.trans (map_zero T).symm)
    simpa only [map_zero, inner_zero_right] using h
  apply ((theorem_6_4_6 A q hA hK hu).1).mpr
  ext x
  change IsVariationalInequalitySolution F 0 0 K x ↔ x ∈ affineVIFrozenSet A q u K
  rw [isVariationalInequalitySolution_affine_iff hA hu]
  change (x ∈ K ∧ T x = T u ∧ (∀ y ∈ K, inner ℝ q x + inner ℝ (A u) u ≤ inner ℝ (F x) y)) ↔
    x ∈ K ∧ (∀ y ∈ K, inner ℝ (q + T u) x - inner ℝ (A u) u ≤ inner ℝ (F x) y)
  rw [hu₀, huq, add_zero, add_zero, sub_zero]
  refine and_congr_right fun hx => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  apply hnull x hx
  have hb : variationalInequalityGap K F x ≤ (inner ℝ (F x) x - inner ℝ q x : ℝ) := by
    rw [variationalInequalityGap_apply]
    refine iSup₂_le fun y hy => EReal.coe_le_coe_iff.mpr ?_
    rw [inner_sub_right]
    exact sub_le_sub_left (h y hy) _
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hb

end FacchineiPang.Chapter06
