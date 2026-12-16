/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Numlib.Analysis.Calculus.FiberCoordinates
import Numlib.Analysis.InnerProductSpace.Projection.MFCQMultipliers
import Numlib.Analysis.InnerProductSpace.Projection.MultiplierStability
import Numlib.Optimization.Constrained.FeasibleSlice
import Numlib.Optimization.Constrained.PersistentGradientBasis

/-!
# Nearby active sets under feasible-relative CRCQ

Under MFCQ, every nearby active set is represented by the tight
inequalities of a direction in the linearized cone at the base.
-/

open ContinuousLinearMap Filter InnerProductSpace Metric Set
open scoped RealInnerProductSpace Topology

namespace Constrained

variable {ι κ : Type*} [Fintype κ]
local notation "E" => EuclideanSpace ℝ κ

private theorem mem_closure_strict_inequalityFeasible {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {g : ι → X → ℝ}
    (hcv : ∀ i, ConvexOn ℝ univ (g i)) {p y : X} (hp : ∀ i, g i p < 0)
    (hy : y ∈ inequalityFeasible g) : y ∈ closure {w | ∀ i, g i w < 0} := by
  let γ (t : ℝ) := (1 - t) • y + t • p
  have hc : ContinuousAt γ 0 := by fun_prop
  have ht : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    simpa only [γ, sub_zero, one_smul, zero_smul, add_zero] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hpos, hlt] with t hpos hlt
  intro i
  have hle := (hcv i).2 (mem_univ y) (mem_univ p)
    (sub_nonneg.mpr hlt.le) hpos.le (sub_add_cancel 1 t)
  have hnegative : (1 - t) * g i y + t * g i p < 0 :=
    add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlt.le) (hy i))
      (mul_neg_of_pos_of_neg hpos (hp i))
  exact hle.trans_lt hnegative

private theorem constraintDerivative_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {g : ι → X → ℝ} {J : Finset ι} {x : X}
    (hg : ∀ i : J, DifferentiableAt ℝ (g i) x) (v : X) (i : J) :
    fderiv ℝ (fun y : X => (WithLp.toLp 2 (fun j : J => g j y) : EuclideanSpace ℝ J)) x v i =
      fderiv ℝ (g i) x v := by
  let G (y : X) : EuclideanSpace ℝ J := WithLp.toLp 2 (fun j : J => g j y)
  have hG : DifferentiableAt ℝ G x := (differentiableAt_piLp 2).mpr hg
  let P : EuclideanSpace ℝ J →L[ℝ] ℝ := EuclideanSpace.proj i
  have hPG : HasFDerivAt (g i) (P.comp (fderiv ℝ G x)) x :=
    P.hasFDerivAt.comp x hG.hasFDerivAt
  exact congrArg (fun L : X →L[ℝ] ℝ => L v) (hPG.unique (hg i).hasFDerivAt)

private theorem constraintDerivative_surjective {g : ι → E → ℝ} {J : Finset ι} {x : E}
    (hg : ∀ i : J, DifferentiableAt ℝ (g i) x)
    (hind : LinearIndependent ℝ (fun j : J => gradient (g j) x)) :
    Function.Surjective
      (fderiv ℝ (fun y : E => (WithLp.toLp 2 (fun j : J => g j y) : EuclideanSpace ℝ J)) x) := by
  classical
  let A := supportedGradientMap g J x
  have hD : fderiv ℝ (fun y : E => (WithLp.toLp 2 (fun j : J => g j y) : EuclideanSpace ℝ J)) x =
      A.adjoint := by
    refine ContinuousLinearMap.ext fun v => PiLp.ext fun j => ?_
    have hrow : A (EuclideanSpace.single j 1) = gradient (g j) x := by
      rw [supportedGradientMap_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        rw [EuclideanSpace.single, PiLp.single_eq_of_ne 2 hi, zero_smul]
      · simp
    rw [constraintDerivative_apply hg, ← inner_gradient_left, ← hrow, ← adjoint_inner_right,
      EuclideanSpace.inner_single_left]
    simp
  have hA : Function.Injective A := (supportedGradientMap_injective_iff g J x).mpr hind
  have hclosed : IsClosed (A.adjoint.range : Set (EuclideanSpace ℝ J)) :=
    A.adjoint.range.isClosed_of_finiteDimensional
  have he := A.orthogonal_ker.trans hclosed.submodule_topologicalClosure_eq
  have hker : A.ker = ⊥ := LinearMap.ker_eq_bot.mpr hA
  rw [hD]
  change Function.Surjective A.adjoint.toLinearMap
  rw [← LinearMap.range_eq_top, ← he, hker, Submodule.bot_orthogonal_eq_top]

set_option maxHeartbeats 2000000 in
-- Comparing the feasible fiber and gradient coordinates requires substantial elaboration.
private theorem eventually_eq_zero_of_forced_active_direction [Finite ι] {g : ι → E → ℝ} {x : E}
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x)
    (hCRC : IsInequalityCRCQPoint g x)
    {S : Set ι} (hS : S ⊆ activeSet g x) :
    let A := activeSet g x
    let a (i : ι) := fderiv ℝ (g i) x
    let C := {d : E | (∀ i ∈ S, a i d = 0) ∧ ∀ i ∈ A, a i d ≤ 0}
    let T := {i ∈ A | ∀ d ∈ C, a i d = 0}
    ∀ᶠ y in 𝓝[inequalityFeasible g] x, (∀ i ∈ S, g i y = 0) → ∀ i ∈ T, g i y = 0 := by
  classical
  dsimp only
  let A := activeSet g x
  let a (i : ι) := fderiv ℝ (g i) x
  let C := {d : E | (∀ i ∈ S, a i d = 0) ∧ ∀ i ∈ A, a i d ≤ 0}
  let T := {i ∈ A | ∀ d ∈ C, a i d = 0}
  -- Sum witnesses to make every unforced base inequality strict along the same direction.
  have hST : S ⊆ T := fun i hi => ⟨hS hi, fun d hd => hd.1 i hi⟩
  have hTA : T ⊆ A := fun i hi => hi.1
  have hwitness (i : ι) (hi : i ∈ A \ T) : ∃ d ∈ C, a i d < 0 := by
    by_contra! h
    exact hi.2 ⟨hi.1, fun d hd => le_antisymm (hd.2 i hi.1) (h d hd)⟩
  have hW (i : {i : ι // i ∈ A ∧ i ∉ T}) : ∃ d ∈ C, a i d < 0 := hwitness i i.2
  choose e heC heNeg using hW
  let _ : Fintype {i : ι // i ∈ A ∧ i ∉ T} := Fintype.ofFinite _
  let d := ∑ i, e i
  have hd : d ∈ C := by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simp only [d, map_sum]
      exact Finset.sum_eq_zero fun j _ => (heC j).1 i hi
    · simp only [d, map_sum]
      exact Finset.sum_nonpos fun j _ => (heC j).2 i hi
  have hstrict (i : ι) (hi : i ∈ A) (hit : i ∉ T) : a i d < 0 := by
    simp only [d, map_sum]
    exact Finset.sum_neg' (fun j _ => (heC j).2 i hi)
      ⟨⟨i, hi, hit⟩, Finset.mem_univ _, heNeg ⟨i, hi, hit⟩⟩
  have hGc (i : ι) : ContinuousAt (gradient (g i)) x :=
    (toDual ℝ E).symm.continuous.continuousAt.comp ((hg i).continuousAt_fderiv (by decide))
  have hRank : ∀ᶠ y in 𝓝[inequalityFeasible g] x,
      Module.finrank ℝ (Submodule.span ℝ (range fun i : T => gradient (g i) y)) =
      Module.finrank ℝ (Submodule.span ℝ (range fun i : T => gradient (g i) x)) := by
    let _ := (Set.toFinite T).fintype
    have hfin : (T.toFinset : Set ι) = T := Set.coe_toFinset _
    filter_upwards [hCRC.2] with y hy
    have h := hy T.toFinset (hfin.symm ▸ hTA)
    change Module.finrank ℝ (Submodule.span ℝ
      (range fun i : (T.toFinset : Set ι) => gradient (g i) y)) =
        Module.finrank ℝ (Submodule.span ℝ
          (range fun i : (T.toFinset : Set ι) => gradient (g i) x)) at h
    rwa [hfin] at h
  obtain ⟨J, hJT, hJind, hspan⟩ :=
    exists_persistentGradientBasis_of_eventually_finrank_eq nhdsWithin_le_nhds
      (fun i _ => hGc i) hRank
  let U := EuclideanSpace ℝ J
  let G (y : E) : U := WithLp.toLp 2 (fun j : J => g j y)
  let D := fderiv ℝ G x
  have hG : ContDiffAt ℝ 1 G x := (contDiffAt_piLp 2).mpr fun j =>
    (hg j).of_le (by decide)
  have hG₀ : G x = 0 := PiLp.ext fun j => mem_activeSet.mp (hTA (hJT j.2))
  have hgd (i : ι) : DifferentiableAt ℝ (g i) x := (hg i).differentiableAt (by decide)
  have hD (v : E) (j : J) : D v j = a j v := constraintDerivative_apply (fun j => hgd j) v j
  have hDs : Function.Surjective D := constraintDerivative_surjective (fun j => hgd j) hJind
  obtain ⟨R₀, hR₀⟩ := D.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hDs)
  let R := R₀.toContinuousLinearMap
  have hR : D.comp R = ContinuousLinearMap.id ℝ U := by
    apply ContinuousLinearMap.ext
    intro u
    exact LinearMap.congr_fun hR₀ u
  have hRu (u : U) : D (R u) = u := congrArg (fun L : U →L[ℝ] U => L u) hR
  let V := ContinuousLinearMap.id ℝ E - R.comp D
  obtain ⟨Φ, hΦc, hΦ₀, hΦD, hΦG, hΦinv, hΦlift⟩ :=
    hG.exists_fiber_coordinates_of_rightInverse hG₀ hR
  let f (i : ι) (w : U × E) := g i (Φ w)
  have hf (i : ι) : ContDiffAt ℝ 1 (f i) (0, 0) := by
    have hg' : ContDiffAt ℝ 1 (g i) (Φ (0, 0)) := hΦ₀.symm ▸ (hg i).of_le (by decide)
    exact hg'.comp (0, 0) hΦc
  have hfD (i : ι) (u : U) (v : E) :
      fderiv ℝ (f i) (0, 0) (u, v) = a i (R u + V v) := by
    have hh : HasFDerivAt (g i) (a i) (Φ (0, 0)) := hΦ₀.symm ▸ (hgd i).hasFDerivAt
    exact congrArg (fun L : U × E →L[ℝ] ℝ => L (u, v)) ((hh.comp (0, 0) hΦD).fderiv)
  have hΦT : Tendsto Φ (𝓝 (0, 0)) (𝓝 x) := hΦ₀ ▸ hΦc.continuousAt.tendsto
  obtain ⟨p, hp⟩ := exists_strictlyFeasible_of_isMFCQPoint hgd hM
  -- The coordinate map has local lifts, so strict feasible points remain dense in the chart.
  have hDense : ∀ᶠ w in 𝓝 ((0, 0) : U × E), (∀ i, f i w ≤ 0) →
      w ∈ closure {q | ∀ i, f i q < 0} := by
    filter_upwards [hΦlift] with w ⟨lift, hlc, hlw, hlid⟩
    intro hw
    have hmem : Φ w ∈ closure {y | ∀ i, g i y < 0} :=
      mem_closure_strict_inequalityFeasible hcv hp hw
    have : NeBot (𝓝[{y : E | ∀ i, g i y < 0}] (Φ w)) :=
      mem_closure_iff_nhdsWithin_neBot.mp hmem
    have hL : Tendsto lift (𝓝[{y : E | ∀ i, g i y < 0}] (Φ w)) (𝓝 w) := by
      have ht : Tendsto lift (𝓝[{y : E | ∀ i, g i y < 0}] (Φ w))
          (𝓝 (lift (Φ w))) := hlc.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [hlw] using ht
    apply mem_closure_of_tendsto hL
    have hmem : ∀ᶠ y in 𝓝[{y : E | ∀ i, g i y < 0}] (Φ w), ∀ i, g i y < 0 :=
      self_mem_nhdsWithin
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds hlid, hmem] with y hy hys
    intro i
    change g i (Φ (lift y)) < 0
    rw [hy]
    exact hys i
  -- The independent rows are chart coordinates and span every forced row on the feasible set.
  have hflat : ∀ᶠ w in 𝓝 ((0, 0) : U × E), (∀ i, f i w ≤ 0) →
      ∀ i ∈ T, ∀ v : E, fderiv ℝ (f i) w (0, v) = 0 := by
    have hgl : ∀ᶠ y in 𝓝 x, ∀ i, DifferentiableAt ℝ (g i) y :=
      eventually_all.mpr fun i =>
        ((hg i).eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)
    filter_upwards [hΦT.eventually (eventually_nhdsWithin_iff.mp hspan),
      (hΦc.eventually (by decide)), hΦT.eventually hgl,
      interior_mem_nhds.mpr (show {w | G (Φ w) = w.1} ∈ 𝓝 (0, 0) from hΦG)]
      with w hsp hΦw hgw hw
    intro hwK i hi v
    have hzero (j : J) : fderiv ℝ (g j) (Φ w) (fderiv ℝ Φ w (0, v)) = 0 := by
      have he : f j =ᶠ[𝓝 w] fun p : U × E => p.1 j := by
        filter_upwards [isOpen_interior.mem_nhds hw] with q hq
        exact congrArg (fun u : U => u j) (interior_subset hq : G (Φ q) = q.1)
      have hd := ((hgw j).hasFDerivAt.comp w (hΦw.differentiableAt one_ne_zero).hasFDerivAt).fderiv
      have hk := ((EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ U E)).hasFDerivAt (x := w)
      let P := (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ U E)
      calc
        _ = fderiv ℝ (f j) w (0, v) := (congrArg (fun L : U × E →L[ℝ] ℝ => L (0, v)) hd).symm
        _ = P (0, v) := by
          have heD : fderiv ℝ (f j) w = fderiv ℝ P w := he.fderiv_eq
          rw [heD, hk.fderiv]
        _ = 0 := (EuclideanSpace.proj j).map_zero
    let z := fderiv ℝ Φ w (0, v)
    have hsub : Submodule.span ℝ (range fun j : J => gradient (g j) (Φ w)) ≤ (innerSL ℝ z).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      change ⟪z, gradient (g j) (Φ w)⟫ = 0
      rw [real_inner_comm, inner_gradient_left]
      exact hzero j
    have hz := hsub (hsp hwK i hi)
    have he : ⟪z, gradient (g i) (Φ w)⟫ = 0 := hz
    rw [real_inner_comm, inner_gradient_left] at he
    have hd := ((hgw i).hasFDerivAt.comp w (hΦw.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    exact (congrArg (fun L : U × E →L[ℝ] ℝ => L (0, v)) hd).trans he
  have hdD : D d = 0 := PiLp.ext fun j => (hD d j).trans ((hJT j.2).2 d hd)
  have hdV : V d = d := by
    change d - R (D d) = d
    rw [hdD, map_zero, sub_zero]
  -- Adding the strict direction reduces the transverse linear test to the definition of T.
  have hzero (u : U) (huS : ∀ i ∈ S, fderiv ℝ (f i) (0, 0) (u, 0) = 0)
      (huT : ∀ i ∈ T, fderiv ℝ (f i) (0, 0) (u, 0) ≤ 0) : u = 0 := by
    have hε : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ A, i ∉ T → a i (d + t • R u) < 0 := by
      rw [eventually_all]
      intro i
      by_cases hi : i ∈ A ∧ i ∉ T
      · have hc : ContinuousAt (fun t : ℝ => a i (d + t • R u)) 0 := by
          exact (a i).continuous.continuousAt.comp (by fun_prop)
        have hlt : a i (d + (0 : ℝ) • R u) < 0 := by simpa only [zero_smul, add_zero] using
          (hstrict i hi.1 hi.2)
        exact ((hc.eventually_lt_const hlt).filter_mono nhdsWithin_le_nhds).mono fun _ h _ _ => h
      · exact Eventually.of_forall fun _ h₁ h₂ => (hi ⟨h₁, h₂⟩).elim
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, htpos, hts⟩ := (hpos.and hε).exists
    have hfder (i : ι) : fderiv ℝ (f i) (0, 0) (u, 0) = a i (R u) := by
      rw [hfD, map_zero, add_zero]
    have hcalc (i : ι) (hi : i ∈ T) : a i (d + t • R u) = t * a i (R u) := by
      rw [map_add, hi.2 d hd, zero_add, map_smul, smul_eq_mul]
    have hC : d + t • R u ∈ C := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [hcalc i (hST hi), ← hfder, huS i hi, mul_zero]
      · by_cases hit : i ∈ T
        · rw [hcalc i hit, ← hfder]
          exact mul_nonpos_of_nonneg_of_nonpos htpos.le (huT i hit)
        · exact (hts i hi hit).le
    have hz : D (R u) = 0 := by
      apply PiLp.ext
      intro j
      have he := (hJT j.2).2 _ hC
      rw [hcalc j (hJT j.2)] at he
      exact (hD (R u) j).trans ((mul_eq_zero.mp he).resolve_left htpos.ne')
    exact (hRu u).symm.trans hz
  have hn := eventually_eq_of_flat_feasible_slices f A S T hST hTA hf
    (fun i hi => by simpa only [f, hΦ₀] using
      lt_of_le_of_ne (hCRC.1 i) (show g i x ≠ 0 from hi))
    (fun i => by simpa only [f, hΦ₀] using hCRC.1 i) hDense hflat d
    (fun i hi hit => by rw [hfD, map_zero, zero_add, hdV]; exact hstrict i hi hit)
    hzero (fun i hi => by simpa only [f, hΦ₀] using mem_activeSet.mp hi.1)
  let ψ (y : E) : U × E := (G y, V (y - x))
  have hψ : Tendsto ψ (𝓝 x) (𝓝 (0, 0)) := by
    have hc : ContinuousAt ψ x :=
      hG.continuousAt.prodMk
        (V.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const))
    simpa only [ψ, hG₀, sub_self, map_zero] using hc.tendsto
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hψ.eventually hn, hΦinv] with y hny hy
  intro hyK hyS i hi
  have he (j : ι) : f j (ψ y) = g j y := congrArg (g j) hy
  rw [← he]
  exact hny (fun j => (he j).trans_le (hyK j)) (fun j hj => (he j).trans (hyS j hj)) i hi

variable [Finite ι]

/-- Under MFCQ and feasible-relative CRCQ, every sufficiently near feasible
point's active indices are exactly the tight indices of some direction in
the base linearized cone. -/
theorem IsInequalityCRCQPoint.eventually_exists_exact_active_direction
    {g : ι → E → ℝ} {x : E}
    (hCRC : IsInequalityCRCQPoint g x) (hgc : ∀ i, Continuous (g i))
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) (hcv : ∀ i, ConvexOn ℝ univ (g i))
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) g x) :
    ∀ᶠ y in 𝓝[inequalityFeasible g] x, activeSet g y ⊆ activeSet g x ∧
      ∃ d : E, (∀ i ∈ activeSet g y, fderiv ℝ (g i) x d = 0) ∧
        ∀ i ∈ activeSet g x, i ∉ activeSet g y → fderiv ℝ (g i) x d < 0 := by
  classical
  have hactive : ∀ᶠ y in 𝓝[inequalityFeasible g] x, activeSet g y ⊆ activeSet g x := by
    apply eventually_nhdsWithin_iff.mpr
    have hact : ∀ᶠ y in 𝓝 x, ∀ i, g i y = 0 → g i x = 0 := by
      rw [eventually_all]
      intro i
      by_cases hi : g i x = 0
      · exact Eventually.of_forall fun _ _ => hi
      · exact ((hgc i).continuousAt.eventually_ne hi).mono fun _ hyn hy => (hyn hy).elim
    exact hact.mono fun y hy _ _ hi => hy _ hi
  have hf : ∀ᶠ y in 𝓝[inequalityFeasible g] x, ∀ S : Finset ι, (S : Set ι) ⊆ activeSet g x →
      (∀ i ∈ S, g i y = 0) →
        ∀ i ∈ activeSet g x,
          (∀ d : E, (∀ j ∈ S, fderiv ℝ (g j) x d = 0) →
            (∀ j ∈ activeSet g x, fderiv ℝ (g j) x d ≤ 0) → fderiv ℝ (g i) x d = 0) →
          g i y = 0 := by
    rw [eventually_all]
    intro S
    by_cases hS : (S : Set ι) ⊆ activeSet g x
    · exact (eventually_eq_zero_of_forced_active_direction hg hcv hM hCRC hS).mono
        fun _ h _ hSy i hi hi' => h hSy i ⟨hi, fun d hd => hi' d hd.1 hd.2⟩
    · exact Eventually.of_forall fun _ h _ _ _ _ => (hS h).elim
  filter_upwards [hactive, hf] with y hactive hy
  refine ⟨hactive, ?_⟩
  let _ := (Set.toFinite (activeSet g y)).fintype
  let S := (activeSet g y).toFinset
  have hS : (S : Set ι) = activeSet g y := Set.coe_toFinset _
  let W := activeSet g x \ activeSet g y
  have hs (i : W) : ∃ d : E, (∀ j ∈ S, fderiv ℝ (g j) x d = 0) ∧
      (∀ j ∈ activeSet g x, fderiv ℝ (g j) x d ≤ 0) ∧ fderiv ℝ (g i) x d < 0 := by
    by_contra! hn
    apply i.2.2
    apply hy S (hS.symm ▸ hactive) (fun j hj => mem_activeSet.mp (hS ▸ hj)) i i.2.1
    exact fun d h₁ h₂ => le_antisymm (h₂ i i.2.1) (hn d h₁ h₂)
  choose e hz hle hlt using hs
  let _ := (Set.toFinite W).fintype
  refine ⟨∑ i : W, e i, fun i hi => ?_, fun i hi hiy => ?_⟩
  · rw [map_sum]
    have hii : i ∈ (S : Set ι) := by rw [hS]; exact hi
    exact Finset.sum_eq_zero fun j _ => hz j i hii
  · rw [map_sum]
    exact Finset.sum_neg' (fun j _ => hle j i hi)
      ⟨⟨i, hi, hiy⟩, Finset.mem_univ _, hlt ⟨i, hi, hiy⟩⟩

end Constrained
