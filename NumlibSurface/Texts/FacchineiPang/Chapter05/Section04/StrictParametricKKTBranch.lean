/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.DirectionalActiveEqualities
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.LICQParametricBranch
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.NondegenerateParametricKKT

/-!
# Smoothness of the full KKT branch under strict complementarity
-/

open Constrained ContinuousLinearMap Filter InnerProductSpace Matrix Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "M" => EuclideanSpace ℝ ι

set_option maxHeartbeats 800000 in
-- Pairing the derivative of stationarity with the active rows gives the signed bordered map.
private theorem activeKKT_primalDual_isInvertible
    (J : Finset ι) {F : E × P → E} {g : ι → E × P → ℝ} {x : E} {p₀ : P} {ell : M}
    (hF : ContDiffAt ℝ 1 F (x, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hsupp : ∀ i ∉ J, ell i = 0)
    (hdet : (signedKKTMatrix (J := J) (parametricLagrangianPrimalJacobian F g (x, p₀) ell)
      (fun i => partialGradient (g i) (x, p₀))).det ≠ 0) :
    let s := (p₀, x, (WithLp.toLp 2 fun i : J => ell i : EuclideanSpace ℝ J))
    ((fderiv ℝ (activeKKT J g F) s).comp
      (ContinuousLinearMap.inr ℝ P (E × EuclideanSpace ℝ J))).IsInvertible := by
  classical
  let M₀ := EuclideanSpace ℝ J
  let Y := E × M₀
  let l : M₀ := WithLp.toLp 2 fun i : J => ell i
  let s : P × Y := (p₀, x, l)
  let G := activeKKT J g F
  let T (q : P × Y) : E × P := (q.2.1, q.1)
  let C := (fderiv ℝ G s).comp (ContinuousLinearMap.inr ℝ P Y)
  let L (q : E × P) := F q + ∑ i, ell i • partialGradient (g i) q
  let A := parametricLagrangianPrimalJacobian F g (x, p₀) ell
  let a (i : ι) := partialGradient (g i) (x, p₀)
  have hT : ContDiff ℝ 2 T := by dsimp only [T, Y, M₀]; fun_prop
  have hG : DifferentiableAt ℝ G s := by
    have hF' : DifferentiableAt ℝ (F ∘ T) s :=
      (hF.differentiableAt one_ne_zero).comp s (hT.differentiable (by decide) s)
    have hstat := hF'.add (DifferentiableAt.fun_sum (u := Finset.univ) fun i _ => by
      have hmap : DifferentiableAt ℝ (fun q : P × Y => q.2.2 i) s := by
        dsimp only [Y, M₀]
        fun_prop
      exact hmap.smul ((contDiffAt_partialGradient_one (hg i)).differentiableAt one_ne_zero
        |>.comp s (hT.differentiable (by decide) s)))
    have hconstraint : DifferentiableAt ℝ
        (fun q : P × Y => (WithLp.toLp 2 fun i : J => g i (T q) : M₀)) s := by
      apply (differentiableAt_piLp 2).mpr
      intro i
      exact ((hg i).differentiableAt (by decide)).comp s (hT.differentiable (by decide) s)
    exact hstat.prodMk hconstraint
  have hsplit (w : Y) :
      C w = (A.toEuclideanLin w.1 + ∑ i : J, w.2 i • a i,
        WithLp.toLp 2 (fun i : J => ⟪a i, w.1⟫)) := by
    let t₀ : Y := (x, l)
    have hpart : HasFDerivAt (fun w : Y => G (p₀, w)) C t₀ :=
      hG.hasFDerivAt.comp t₀ (hasFDerivAt_prodMk_right p₀ t₀)
    let R : Y →L[ℝ] (E × P) := (ContinuousLinearMap.fst ℝ E M₀).prod 0
    have hR : HasFDerivAt (fun w : Y => (w.1, p₀)) R t₀ :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_const p₀ t₀)
    have hL : DifferentiableAt ℝ L (x, p₀) :=
      (hF.differentiableAt one_ne_zero).add (DifferentiableAt.fun_sum fun i _ =>
        ((contDiffAt_partialGradient_one (hg i)).differentiableAt one_ne_zero).const_smul (ell i))
    have hfull (y : Y) : L (y.1, p₀) + ∑ i : J, (y.2 i - ell i) •
          partialGradient (g i) (y.1, p₀) = (G (p₀, y)).1 := by
      change (F (y.1, p₀) + ∑ i, ell i • partialGradient (g i) (y.1, p₀)) + _ = _
      have hsum : ∑ i : J, ell i • partialGradient (g i) (y.1, p₀) =
          ∑ i, ell i • partialGradient (g i) (y.1, p₀) := by
        rw [Finset.sum_coe_sort J (fun i => ell i • partialGradient (g i) (y.1, p₀))]
        exact Finset.sum_subset (Finset.subset_univ J) fun i _ hi => by
          rw [hsupp i hi, zero_smul]
      rw [← hsum, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← add_smul]
      congr 1
      abel
    have ha (i : J) : HasFDerivAt (fun y : Y => (y.2 i - ell i) • partialGradient (g i) (y.1, p₀))
        (((EuclideanSpace.proj i : M₀ →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ E M₀)).smulRight (a i)) t₀ := by
      have hi : HasFDerivAt (fun y : Y => y.2 i - ell i)
          ((EuclideanSpace.proj i : M₀ →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ E M₀)) t₀ :=
        ((EuclideanSpace.proj i : M₀ →L[ℝ] ℝ).hasFDerivAt.comp t₀
          (hasFDerivAt_snd (p := t₀))).sub_const (ell i)
      have hq : HasFDerivAt (fun y : Y => partialGradient (g i) (y.1, p₀))
          ((fderiv ℝ (partialGradient (g i)) (x, p₀)).comp R) t₀ := by
        change HasFDerivAt (partialGradient (g i) ∘ fun y : Y => (y.1, p₀)) _ _
        exact ((contDiffAt_partialGradient_one (hg i)).differentiableAt
          one_ne_zero).hasFDerivAt.comp t₀ hR
      have hz : t₀.2 i - ell i = 0 := sub_self _
      change HasFDerivAt ((fun y : Y => y.2 i - ell i) •
        (fun y : Y => partialGradient (g i) (y.1, p₀))) _ _
      simpa only [hz, zero_smul, zero_add, a, t₀] using hi.smul hq
    have hstat := (hL.hasFDerivAt.comp t₀ hR).add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => ha i)
    have hstat' := hstat.congr_of_eventuallyEq (Eventually.of_forall fun y => (hfull y).symm)
    have hrow (i : J) : HasFDerivAt (fun y : Y => (G (p₀, y)).2 i)
        ((fderiv ℝ (g i) (x, p₀)).comp R) t₀ :=
      ((hg i).differentiableAt (by decide)).hasFDerivAt.comp t₀ hR
    have hAx : A.toEuclideanLin w.1 = fderiv ℝ L (x, p₀) (w.1, 0) :=
      LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply
        ((fderiv ℝ L (x, p₀)).comp (ContinuousLinearMap.inl ℝ E P)).toLinearMap) w.1
    refine Prod.ext ?_ (PiLp.ext fun i => ?_)
    · rw [hAx]
      have he := congrArg (fun Q : Y →L[ℝ] E => Q w) (hpart.fst.unique hstat')
      simp only [ContinuousLinearMap.comp_apply, add_apply, sum_apply, smulRight_apply] at he
      exact he
    · have hi := (EuclideanSpace.proj i : M₀ →L[ℝ] ℝ).hasFDerivAt.comp t₀ hpart.snd
      have he := hi.unique (hrow i)
      have hslice := ((hg i).differentiableAt (by decide)).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const p₀ x))
      have hEq : ⟪a i, w.1⟫ = fderiv ℝ (g i) (x, p₀) (w.1, 0) := by
        change ⟪partialGradient (g i) (x, p₀), w.1⟫ =
          fderiv ℝ (g i) (x, p₀) (w.1, 0)
        rw [partialGradient, inner_gradient_left]
        exact congrArg (fun Q : E →L[ℝ] ℝ => Q w.1) hslice.fderiv
      exact (congrArg (fun Q : Y →L[ℝ] ℝ => Q w) he).trans hEq.symm
  have hInj : Function.Injective C := by
    intro u v huv
    have hmap := equalityBorderedMap_injective_of_det_ne_zero hdet
    have hef : equalityBorderedMap A.toEuclideanLin (fun i : J => a i) (u.1, u.2.ofLp) =
        equalityBorderedMap A.toEuclideanLin (fun i : J => a i) (v.1, v.2.ofLp) := by
      rw [hsplit, hsplit] at huv
      refine Prod.ext (congrArg (fun w : Y => w.1) huv) (funext fun i => ?_)
      change -⟪u.1, a i⟫ = -⟪v.1, a i⟫
      rw [real_inner_comm (a i) u.1, real_inner_comm (a i) v.1]
      exact congrArg Neg.neg (congrArg (fun w : Y => w.2 i) huv)
    have he := hmap hef
    exact Prod.ext (congrArg (fun w : E × (J → ℝ) => w.1) he) (PiLp.ext fun i => congrArg
      (fun w : E × (J → ℝ) => w.2 i) he)
  have hb : Function.Bijective C := ⟨hInj, C.toLinearMap.injective_iff_surjective.mp hInj⟩
  exact ⟨(LinearEquiv.ofBijective C.toLinearMap hb).toContinuousLinearEquiv, rfl⟩

/-- **Theorem 5.4.15(c)** of [facchinei2003finite]. Strict complementarity
makes the full local KKT branch C¹ under LICQ and SCOC. -/
theorem theorem_5_4_15_c
    {F : E × P → E} {g : ι → E × P → ℝ} {x : E} {p₀ : P} {ell : M} {z : P → E × M}
    (hF : ContDiffAt ℝ 1 F (x, p₀)) (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hK : IsShiftedParametricKKT F g (0, p₀) (x, ell))
    (hind : LinearIndependent ℝ (fun i : {i // g i (x, p₀) = 0} =>
      partialGradient (g i) (x, p₀)))
    (hscoc : HasStrongCoherentOrientation {i | g i (x, p₀) = 0}
      (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀))
      (parametricLagrangianPrimalJacobian F g (x, p₀)))
    (hstrict : ∀ i, 0 < ell i - g i (x, p₀))
    (hz : z p₀ = (x, ell)) (hcont : ContinuousAt z p₀)
    (hzK : ∀ᶠ p in 𝓝 p₀, IsShiftedParametricKKT F g (0, p) (z p)) :
    ContDiffAt ℝ 1 z p₀ := by
  classical
  let J := Finset.univ.filter (fun i => g i (x, p₀) = 0)
  let l : EuclideanSpace ℝ J := WithLp.toLp 2 fun i : J => ell i
  have hJ : (J : Set ι) = {i | g i (x, p₀) = 0} := by ext i; simp [J]
  have hslack (i : ι) (hi : i ∉ J) : g i (x, p₀) < 0 :=
    lt_of_le_of_ne (hK.2 i).2.1 (fun he => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
  have hsupp (i : ι) (hi : i ∉ J) : ell i = 0 :=
    (mul_eq_zero.mp (hK.2 i).2.2).resolve_right (hslack i hi).ne
  have hpos (i : J) : 0 < l i := by
    simpa only [(Finset.mem_filter.mp i.2).2, sub_zero] using hstrict i
  have hE : LinearIndependent ℝ (fun i : J => partialGradient (g i) (x, p₀)) := by
    let f (i : J) : {i // g i (x, p₀) = 0} := ⟨i, (Finset.mem_filter.mp i.2).2⟩
    exact hind.comp f fun i j h => Subtype.ext
      (congrArg (fun i : {i // g i (x, p₀) = 0} => i.val) h)
  obtain ⟨σ, _, hσ⟩ := hscoc
  have hdet : (signedKKTMatrix (J := J) (parametricLagrangianPrimalJacobian F g (x, p₀) ell)
      (fun i => partialGradient (g i) (x, p₀))).det ≠ 0 := by
    have hb : isSCOCBlock {i | g i (x, p₀) = 0}
        (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀)) J ell := by
      rw [← hJ]
      exact ⟨Subset.rfl, hE, ⟨fun i => (hK.2 i).1, hsupp, hK.1⟩, hsupp⟩
    intro hzero
    simpa only [hzero, mul_zero, lt_irrefl] using hσ J ell hb
  have hInv := activeKKT_primalDual_isInvertible J hF hg hsupp hdet
  have hsum {y : E} {p : P} {μ : M} (hμ : ∀ i ∉ J, μ i = 0) :
      (∑ i : J, μ i • partialGradient (g i) (y, p)) =
        ∑ i, μ i • partialGradient (g i) (y, p) := by
    rw [Finset.sum_coe_sort J (fun i => μ i • partialGradient (g i) (y, p))]
    exact Finset.sum_subset (Finset.subset_univ J) fun i _ hi => by rw [hμ i hi, zero_smul]
  have hbase : activeKKT J g F (p₀, x, l) = 0 := by
    refine Prod.ext ?_ (PiLp.ext fun i => (Finset.mem_filter.mp i.2).2)
    change F (x, p₀) + ∑ i : J, ell i • partialGradient (g i) (x, p₀) = 0
    rw [hsum hsupp]
    exact hK.1
  obtain ⟨v, hv₀, hvSmooth, _, hvUniq⟩ := theorem_5_4_15_smooth_strictly_complementary
    hF (fun i => (hg i).of_le (by decide)) (fun i => contDiffAt_partialGradient_one (hg i))
    hpos hslack hbase hInv
  let w (p : P) : E × EuclideanSpace ℝ J :=
    ((z p).1, WithLp.toLp 2 fun i : J => (z p).2 i)
  have hw₀ : w p₀ = (x, l) := by simp [w, hz, l]
  have hw : ContinuousAt w p₀ := by
    refine hcont.fst.prodMk ?_
    apply (PiLp.continuous_toLp 2 (β := fun _ : J => ℝ)).continuousAt.comp
    exact continuousAt_pi.mpr fun i =>
      (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).continuousAt.comp hcont.snd
  have hwNear : Tendsto (fun p => (p, w p)) (𝓝 p₀) (𝓝 (p₀, x, l)) := by
    simpa only [id_eq, hw₀] using (continuousAt_id.prodMk hw).tendsto
  have hq : ContinuousAt (fun p => ((z p).1, p)) p₀ := hcont.fst.prodMk continuousAt_id
  have hneg : ∀ᶠ p in 𝓝 p₀, ∀ i ∉ J, g i ((z p).1, p) < 0 := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ J
    · exact Eventually.of_forall fun _ h => (h hi).elim
    have hc : ContinuousAt (fun p => g i ((z p).1, p)) p₀ :=
      (hg i).continuousAt.comp_of_eq hq (by simp [hz])
    exact (hc.eventually_lt continuousAt_const (by simpa [hz] using hslack i hi)).mono
      fun p hp _ => hp
  have hpositive : ∀ᶠ p in 𝓝 p₀, ∀ i : J, 0 < (z p).2 i := by
    rw [eventually_all]
    intro i
    have hc : ContinuousAt (fun p => (z p).2 i) p₀ :=
      (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).continuousAt.comp hcont.snd
    exact continuousAt_const.eventually_lt hc (by simpa only [hz] using hpos i)
  let extend (s : E × EuclideanSpace ℝ J) : E × M :=
    (s.1, WithLp.toLp 2 fun i => if hi : i ∈ J then s.2 ⟨i, hi⟩ else 0)
  have hExt : ContDiff ℝ 1 extend := by
    refine contDiff_fst.prodMk ((contDiff_piLp 2).mpr fun i => ?_)
    by_cases hi : i ∈ J
    · simp only [dite_eq_left hi]
      exact (contDiff_piLp_apply 2).comp contDiff_snd
    · simp only [dite_eq_right hi]
      exact contDiff_const
  have he : extend ∘ v =ᶠ[𝓝 p₀] z := by
    filter_upwards [hwNear.eventually hvUniq, hzK, hneg, hpositive] with p hv hKp hn hp
    have hzero (i : ι) (hi : i ∉ J) : (z p).2 i = 0 :=
      (mul_eq_zero.mp (hKp.2 i).2.2).resolve_right (hn i hi).ne
    have hroot : activeKKT J g F (p, w p) = 0 := by
      refine Prod.ext ?_ (PiLp.ext fun i => ?_)
      · change F ((z p).1, p) + ∑ i : J, (z p).2 i • partialGradient (g i) ((z p).1, p) = 0
        rw [hsum hzero]
        exact hKp.1
      · exact (mul_eq_zero.mp (hKp.2 i).2.2).resolve_left (hp i).ne'
    change extend (v p) = z p
    rw [show v p = w p from hv.mp hroot]
    refine Prod.ext rfl (PiLp.ext fun i => ?_)
    change (if hi : i ∈ J then (z p).2 i else 0) = (z p).2 i
    split_ifs with hi
    · rfl
    · exact (hzero i hi).symm
  exact (hExt.contDiffAt.comp p₀ hvSmooth).congr_of_eventuallyEq he.symm

end FacchineiPang.Chapter05
