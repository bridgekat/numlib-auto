/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.KKTBlocks
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.KKTBounds
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.MixedAlgorithm

/-!
# Potential reduction for nonlinear KKT systems
-/

open Set Bornology Filter InnerProductSpace Complementarity Complementarity.InteriorPoint
open scoped Topology

namespace FacchineiPang.Chapter11

variable {ι X U : Type*} [Fintype ι]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

local notation "V" => EuclideanSpace ℝ ι
local notation "Z" => WithLp 2 (X × U)
local notation "W" => WithLp 2 (V × Z)
local notation "E" => WithLp 2 (V × W)
local notation "P" => V × V × Z

/-- The vector whose entries are the individual inequality functions. -/
def kktInequalityVector (g : ι → X → ℝ) (x : X) : V :=
  WithLp.toLp 2 (fun i => g i x)

/-- The primal stationarity residual with nonlinear equality constraints. -/
noncomputable def nonlinearKKTStationarity (F : X → X) (g : ι → X → ℝ) (h : X → U)
    (l : V) (x : X) (μ : U) : X :=
  F x + (fderiv ℝ (kktInequalityVector g) x).adjoint l + (fderiv ℝ h x).adjoint μ

/-- The implicit KKT field for nonlinear inequalities and equalities. -/
noncomputable def nonlinearKKTField (F : X → X) (g : ι → X → ℝ) (h : X → U) (p : P) : W :=
  WithLp.toLp 2 (p.2.1 + kktInequalityVector g p.2.2.fst,
    WithLp.toLp 2 (nonlinearKKTStationarity F g h p.1 p.2.2.fst p.2.2.snd, h p.2.2.fst))

omit [FiniteDimensional ℝ X] in
private theorem contDiff_two_kktInequalityVector {g : ι → X → ℝ}
    (hd : ∀ i, ContDiff ℝ 2 (g i)) : ContDiff ℝ 2 (kktInequalityVector g) := by
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.contDiff.comp (contDiff_pi.mpr hd)

private theorem contDiff_adjoint_fderiv {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {f : X → Y} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun x => (fderiv ℝ f x).adjoint) := by
  let A : (X →L[ℝ] Y) ≃ₗᵢ[ℝ] (Y →L[ℝ] X) := ContinuousLinearMap.adjoint
  exact A.toContinuousLinearEquiv.contDiff.comp (hf.fderiv_right (by norm_num))

/-- Smooth data give a continuously differentiable nonlinear KKT map. -/
theorem nonlinearKKTField_contDiff {F : X → X} {g : ι → X → ℝ} {h : X → U}
    (hF : ContDiff ℝ 1 F) (hg : ∀ i, ContDiff ℝ 2 (g i)) (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 1 (nonlinearKKTField F g h) := by
  let x (p : P) := p.2.2.fst
  let μ (p : P) := p.2.2.snd
  have hx : ContDiff ℝ 1 x := (WithLp.fstL 2 ℝ X U).contDiff.comp
    (contDiff_snd.comp contDiff_snd)
  have hμ : ContDiff ℝ 1 μ := (WithLp.sndL 2 ℝ X U).contDiff.comp
    (contDiff_snd.comp contDiff_snd)
  have hg' := contDiff_two_kktInequalityVector hg
  have hstat : ContDiff ℝ 1 (fun p : P => nonlinearKKTStationarity F g h p.1 (x p) (μ p)) := by
    unfold nonlinearKKTStationarity
    exact ((hF.comp hx).add (((contDiff_adjoint_fderiv hg').comp hx).clm_apply contDiff_fst)).add
      (((contDiff_adjoint_fderiv hh).comp hx).clm_apply hμ)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ V Z).symm.contDiff.comp
    (((contDiff_fst.comp contDiff_snd).add ((hg'.of_le (by norm_num)).comp hx)).prodMk
      ((WithLp.prodContinuousLinearEquiv 2 ℝ X U).symm.contDiff.comp
        (hstat.prodMk ((hh.of_le (by norm_num)).comp hx))))

private theorem fderiv_along_kktSlice {T A B : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {K : A → B} {p : A} (hK : DifferentiableAt ℝ K p)
    {e : T → A} {D : T →L[ℝ] A} {r : T} (he : HasFDerivAt e D r) (hr : e r = p)
    {J : T →L[ℝ] B} (hJ : HasFDerivAt (K ∘ e) J r) (v : T) :
    fderiv ℝ K p (D v) = J v := by
  have hK' : HasFDerivAt K (fderiv ℝ K p) (e r) := hr ▸ hK.hasFDerivAt
  have hcomp := (hK'.comp r he).fderiv.symm.trans hJ.fderiv
  exact congrArg (fun A' : T →L[ℝ] B => A' v) hcomp

set_option maxHeartbeats 950000 in
-- The block formulas differentiate nested Hilbert products and evaluation maps.
/-- The actual mixed P₀ derivative assertion of Lemma 11.5.10 of
[facchinei2003finite], for a nonlinear KKT map. -/
theorem isMixedPZero_fderiv_nonlinearKKTField {F : X → X} {g : ι → X → ℝ} {h : X → U}
    (hF : ContDiff ℝ 1 F) (hg : ∀ i, ContDiff ℝ 2 (g i)) (hh : ContDiff ℝ 2 h) (p : P)
    (hLI : Function.Injective (fderiv ℝ h p.2.2.fst).toLinearMap.adjoint)
    (hPD : KKTPositiveDefiniteness (fderiv ℝ (kktInequalityVector g) p.2.2.fst).toLinearMap
      (fderiv ℝ (fun x => nonlinearKKTStationarity F g h p.1 x p.2.2.snd) p.2.2.fst).toLinearMap
      (fderiv ℝ h p.2.2.fst).toLinearMap) :
    IsMixedPZero (firstBlock (fderiv ℝ (nonlinearKKTField F g h) p).toLinearMap)
      (secondBlock (fderiv ℝ (nonlinearKKTField F g h) p).toLinearMap)
      (freeBlock (fderiv ℝ (nonlinearKKTField F g h) p).toLinearMap) := by
  let K := nonlinearKKTField F g h
  let x := p.2.2.fst
  let μ := p.2.2.snd
  let G := fderiv ℝ (kktInequalityVector g) x
  let H := fderiv ℝ h x
  let L (y : X) := nonlinearKKTStationarity F g h p.1 y μ
  let J := fderiv ℝ L x
  let e : Z ≃L[ℝ] X × U := WithLp.prodContinuousLinearEquiv 2 ℝ X U
  let ψ : (V × X × U) ≃L[ℝ] W :=
    ((ContinuousLinearEquiv.refl ℝ V).prodCongr e.symm).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ V Z).symm
  have hK : DifferentiableAt ℝ K p := (nonlinearKKTField_contDiff hF hg hh).differentiable_one p
  have hcv := contDiff_two_kktInequalityVector hg
  have hHdiff : HasFDerivAt h H x := ((hh.differentiable (by norm_num)) x).hasFDerivAt
  have hGdiff : HasFDerivAt (kktInequalityVector g) G x :=
    ((hcv.differentiable (by norm_num)) x).hasFDerivAt
  have hLdiff : HasFDerivAt L J x := by
    have hG' := (contDiff_adjoint_fderiv hcv).differentiable_one
    have hH' := (contDiff_adjoint_fderiv hh).differentiable_one
    exact ((hF.differentiable_one.add (hG'.clm_apply (differentiable_const p.1))).add
      (hH'.clm_apply (differentiable_const μ)) x).hasFDerivAt
  have hmult (v : ι → ℝ) :
      firstBlock (fderiv ℝ K p).toLinearMap v =
        ψ (kktMultiplierBlock (U := U) G.toLinearMap v) := by
    let ev : V → P := fun l => (l, p.2)
    let ev' := (ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] V × Z)
    have hev : HasFDerivAt ev ev' p.1 := (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    let Kv : V →L[ℝ] V × X × U :=
      (0 : V →L[ℝ] V).prod (G.adjoint.prod 0)
    have h₀ : HasFDerivAt (fun l : V => (p.2.1 + kktInequalityVector g x,
        (F x + G.adjoint l + H.adjoint μ, h x))) Kv p.1 :=
      (hasFDerivAt_const _ _).prodMk
        (((G.adjoint.hasFDerivAt.const_add (F x)).add_const (H.adjoint μ)).prodMk
          (hasFDerivAt_const _ _))
    have h₁ : HasFDerivAt (K ∘ ev) (ψ.toContinuousLinearMap.comp Kv) p.1 :=
      ψ.hasFDerivAt.comp p.1 h₀
    have heq := fderiv_along_kktSlice hK hev (Prod.eta p) h₁ (WithLp.toLp 2 v)
    change fderiv ℝ K p (WithLp.toLp 2 v, 0, 0) =
      ψ (0, G.adjoint (WithLp.toLp 2 v), 0) at heq
    change fderiv ℝ K p (WithLp.toLp 2 v, 0, 0) =
      ψ (0, G.toLinearMap.adjoint (WithLp.toLp 2 v), 0)
    rw [LinearMap.adjoint_eq_toCLM_adjoint]
    exact heq
  have hslack (v : ι → ℝ) :
      secondBlock (fderiv ℝ K p).toLinearMap v =
        ψ (kktSlackBlock (ι := ι) (X := X) (U := U) v) := by
    let ew : V → P := fun w => (p.1, w, p.2.2)
    let ew' := (0 : V →L[ℝ] V).prod ((ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] Z))
    have hew : HasFDerivAt ew ew' p.2.1 :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
    let Kw : V →L[ℝ] V × X × U := (ContinuousLinearMap.id ℝ V).prod 0
    have h₀ : HasFDerivAt (fun w : V => (w + kktInequalityVector g x, (L x, h x))) Kw p.2.1 :=
      ((hasFDerivAt_id _).add_const _).prodMk (hasFDerivAt_const _ _)
    have h₁ : HasFDerivAt (K ∘ ew) (ψ.toContinuousLinearMap.comp Kw) p.2.1 :=
      ψ.hasFDerivAt.comp p.2.1 h₀
    have heq := fderiv_along_kktSlice hK hew rfl h₁ (WithLp.toLp 2 v)
    exact heq
  have hz (v : Z) :
      freeBlock (fderiv ℝ K p).toLinearMap v = ψ (kktFreeBlock G.toLinearMap J.toLinearMap
        H.toLinearMap (e v)) := by
    let ez : Z → P := fun z => (p.1, p.2.1, z)
    let ez' := (0 : Z →L[ℝ] V).prod ((0 : Z →L[ℝ] V).prod (ContinuousLinearMap.id ℝ Z))
    have hez : HasFDerivAt ez ez' p.2.2 :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
    let S := WithLp.fstL 2 ℝ X U
    let T := WithLp.sndL 2 ℝ X U
    have hsx : HasFDerivAt (fun z : Z => nonlinearKKTStationarity F g h p.1 z.fst μ)
        (J.comp S) p.2.2 := by
      change HasFDerivAt (L ∘ S) (J.comp S) p.2.2
      exact hLdiff.comp p.2.2 S.hasFDerivAt
    have haux : DifferentiableAt ℝ (fun z : Z => (fderiv ℝ h z.fst).adjoint) p.2.2 := by
      change DifferentiableAt ℝ ((fun y => (fderiv ℝ h y).adjoint) ∘ S) p.2.2
      exact ((contDiff_adjoint_fderiv hh).differentiable_one x).comp p.2.2 S.differentiableAt
    have hauxD := haux.hasFDerivAt.clm_apply (T.hasFDerivAt.sub_const μ)
    have hμ : HasFDerivAt (fun z : Z => (fderiv ℝ h z.fst).adjoint (z.snd - μ))
        (H.adjoint.comp T) p.2.2 := by
      apply hauxD.congr_fderiv
      apply ContinuousLinearMap.ext
      intro w
      have hz₀ : T p.2.2 - μ = 0 := sub_self _
      simp only [ContinuousLinearMap.comp_apply,
        hz₀, map_zero, add_zero]
      rfl
    have hstat : HasFDerivAt (fun z : Z => nonlinearKKTStationarity F g h p.1 z.fst z.snd)
        (J.comp S + H.adjoint.comp T) p.2.2 := by
      have he : (fun z : Z => nonlinearKKTStationarity F g h p.1 z.fst μ) +
          (fun z : Z => (fderiv ℝ h z.fst).adjoint (z.snd - μ)) =
          (fun z : Z => nonlinearKKTStationarity F g h p.1 z.fst z.snd) := by
        funext z
        simp only [Pi.add_apply, nonlinearKKTStationarity, map_sub]
        abel
      rw [← he]
      exact hsx.add hμ
    let Kz : Z →L[ℝ] V × X × U :=
      (G.comp S).prod ((J.comp S + H.adjoint.comp T).prod (H.comp S))
    have h₀ : HasFDerivAt (fun z : Z => (p.2.1 + kktInequalityVector g z.fst,
        (nonlinearKKTStationarity F g h p.1 z.fst z.snd, h z.fst))) Kz p.2.2 :=
      ((hGdiff.comp _ S.hasFDerivAt).const_add _).prodMk
        (hstat.prodMk (hHdiff.comp _ S.hasFDerivAt))
    have h₁ : HasFDerivAt (K ∘ ez) (ψ.toContinuousLinearMap.comp Kz) p.2.2 :=
      ψ.hasFDerivAt.comp p.2.2 h₀
    have heq := fderiv_along_kktSlice hK hez rfl h₁ v
    change fderiv ℝ K p (0, 0, v) = ψ (G v.fst, J v.fst + H.adjoint v.snd, H v.fst) at heq
    change fderiv ℝ K p (0, 0, v) =
      ψ (G v.fst, J v.fst + H.toLinearMap.adjoint v.snd, H v.fst)
    rw [LinearMap.adjoint_eq_toCLM_adjoint]
    exact heq
  change IsMixedPZero (firstBlock (fderiv ℝ K p).toLinearMap)
    (secondBlock (fderiv ℝ K p).toLinearMap) (freeBlock (fderiv ℝ K p).toLinearMap)
  rw [isMixedPZero_iff_positive_augmentation]
  intro r s hr hs u v w huv hsys
  rw [hmult, hslack, hz, ← map_add, ← map_add] at hsys
  obtain ⟨hu, hv, hz⟩ := isMixedPZero_iff_positive_augmentation.mp
    (isMixedPZero_kktBlocks G.toLinearMap J.toLinearMap H.toLinearMap hPD hLI) r s hr hs u v (e w)
    huv (ψ.injective (hsys.trans ψ.map_zero.symm))
  exact ⟨hu, hv, e.injective (hz.trans e.map_zero.symm)⟩

set_option maxHeartbeats 650000 in
-- Unpacking the KKT output involves the norm projections of nested Hilbert products.
/-- Theorem 11.5.11 of [facchinei2003finite]. The KKT trajectory has
bounded residuals, every accumulation point is a KKT tuple, and (BD)
bounds the primal and slack iterates. The equality constraints may be
nonlinear. -/
theorem theorem_11_5_11 [Nonempty ι] {F : X → X} {g : ι → X → ℝ} {h : X → U}
    (hF : ContDiff ℝ 1 F) (hg : ∀ i, ContDiff ℝ 2 (g i)) (hh : ContDiff ℝ 2 h)
    (hLI : ∀ x, Function.Injective (fderiv ℝ h x).toLinearMap.adjoint)
    (hPD : ∀ (x : X) (l : V) (μ : U), (∀ i, 0 < l i) →
      KKTPositiveDefiniteness (fderiv ℝ (kktInequalityVector g) x).toLinearMap
        (fderiv ℝ (fun y => nonlinearKKTStationarity F g h l y μ) x).toLinearMap
        (fderiv ℝ h x).toLinearMap)
    {ζ γ : ℝ} {σ : ℕ → ℝ} {x d : ℕ → E} {i : ℕ → ℕ}
    (hAlg : algorithm_11_5_1 (nonlinearKKTField F g h) ζ γ σ x d i)
    (hσ : limsup (fun k => (σ k : EReal)) atTop < (1 : EReal)) :
    let p := mixedIPCoordinates ∘ x
    let K := nonlinearKKTField F g h
    (IsBounded (range (fun k => coordProduct (p k).1 (p k).2.1)) ∧
      IsBounded (range (K ∘ p))) ∧
    (∀ (b : P) (φ : ℕ → ℕ), StrictMono φ → Tendsto (p ∘ φ) atTop (𝓝 b) →
      b ∈ domain ι Z ∧ coordProduct b.1 b.2.1 = 0 ∧
        b.2.1 + kktInequalityVector g b.2.2.fst = 0 ∧
        nonlinearKKTStationarity F g h b.1 b.2.2.fst b.2.2.snd = 0 ∧ h b.2.2.fst = 0) ∧
    ((∀ (u : ι → ℝ) (η : ℝ), IsBounded {x | (∀ i, g i x ≤ u i) ∧ ‖h x‖ ≤ η}) →
      IsBounded (range (fun k => ((p k).2.2.fst, (p k).2.1)))) := by
  let p : ℕ → P := mixedIPCoordinates ∘ x
  let K := nonlinearKKTField F g h
  let : FiniteDimensional ℝ Z := FiniteDimensional.of_injective
    (WithLp.linearEquiv 2 ℝ (X × U)).toLinearMap (WithLp.linearEquiv 2 ℝ (X × U)).injective
  have hK := nonlinearKKTField_contDiff hF hg hh
  have hP (b : P) (hb : b ∈ interior (domain ι Z)) :
      IsMixedPZero (firstBlock (fderiv ℝ K b).toLinearMap)
        (secondBlock (fderiv ℝ K b).toLinearMap) (freeBlock (fderiv ℝ K b).toLinearMap) :=
    isMixedPZero_fderiv_nonlinearKKTField hF hg hh b (hLI b.2.2.fst)
      (hPD b.2.2.fst b.1 b.2.2.snd (mem_interior_domain_iff.mp hb).1)
  obtain ⟨hbounded, hacc, _, _⟩ :=
    theorem_11_5_2 hK.continuous.continuousOn hK.contDiffOn hP hAlg hσ
  refine ⟨hbounded, ?_, ?_⟩
  · intro b φ hφ ht
    obtain ⟨hb, hprod, hz⟩ := hacc b φ hφ ht
    have hs := congrArg (fun u : W => u.fst) hz
    have hl := congrArg (fun u : W => u.snd.fst) hz
    have he := congrArg (fun u : W => u.snd.snd) hz
    exact ⟨hb, hprod, hs, hl, he⟩
  · intro hBD
    obtain ⟨M, hM⟩ := hbounded.2.exists_norm_le
    apply theorem_11_5_11_c_of_bounded_residual (fun j => (hg j).continuous) hBD
      (fun k => (interior_subset ((hAlg.2.2 k).1 : p k ∈ interior (domain ι Z))).2.1)
    · refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (WithLp.norm_fst_le _ (K (p k))).trans (hM _ (mem_range_self k))
    · refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (WithLp.norm_snd_le _ (K (p k)).snd).trans
        ((WithLp.norm_snd_le _ (K (p k))).trans (hM _ (mem_range_self k)))

end FacchineiPang.Chapter11
