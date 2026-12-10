/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Numlib.Optimization.InteriorPoint.LogBarrier
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Centering
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section03.PotentialLimits
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section05.AffineLimits

/-!
# Potential reduction for mixed complementarity problems
-/

open Set Bornology Filter InteriorPoint Complementarity Complementarity.InteriorPoint
open scoped Topology RealInnerProductSpace

namespace FacchineiPang.Chapter11

variable {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

local notation "V" => EuclideanSpace ℝ ι
local notation "W" => WithLp 2 (V × Z)
local notation "E" => WithLp 2 (V × W)
local notation "D" => domain ι Z

/-- The Hilbert product coordinates as an ordinary complementary triple. -/
noncomputable def mixedIPCoordinates : E ≃L[ℝ] V × V × Z :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V W).trans
    ((ContinuousLinearEquiv.refl ℝ V).prodCongr (WithLp.prodContinuousLinearEquiv 2 ℝ V Z))

/-- The interior-point map in Hilbert product coordinates. -/
noncomputable def mixedIPMap (H : V × V × Z → W) (p : E) : E :=
  WithLp.toLp 2 (interiorMap H (mixedIPCoordinates p))

/-- Equation (11.5.1) of [facchinei2003finite]. -/
noncomputable abbrev equation_11_5_1 (ζ : ℝ) : E → ℝ := orthantLogPotential ζ

local notation "X" => mixedIPCoordinates ⁻¹' (domain ι Z)
local notation "U" => mixedIPCoordinates ⁻¹' (interior (domain ι Z))
local notation "S" => orthantLogTarget ι W

/-- Algorithm 11.5.1 of [facchinei2003finite], in centered Newton form.
The directions solve the full block system before elimination of the
second complementary direction. -/
def algorithm_11_5_1 (H : V × V × Z → W) (ζ γ : ℝ)
    (σ : ℕ → ℝ) (x d : ℕ → E) (i : ℕ → ℕ) : Prop :=
  (Fintype.card ι : ℝ) < 2 * ζ ∧
    algorithm_11_3_2 U (mixedIPMap H) (equation_11_5_1 ζ) (orthantCenter ι W) γ 1 σ x d i

private theorem mixedIP_contDiffOn {H : V × V × Z → W}
    (hH : ContDiffOn ℝ 1 H (interior D)) :
    ContDiffOn ℝ 1 (mixedIPMap H) U := by
  have hp : ContDiff ℝ 1 (fun p : V × V × Z => coordProduct p.1 p.2.1) := by
    unfold coordProduct
    fun_prop
  let e : E ≃L[ℝ] V × V × Z := mixedIPCoordinates
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.contDiff.comp_contDiffOn
    ((hp.contDiffOn.prodMk hH).comp e.contDiff.contDiffOn (mapsTo_preimage _ _))

variable [FiniteDimensional ℝ Z] [Nonempty ι]

/-- The mixed P₀ condition and the logarithmic potential in (11.5.1)
supply the hypotheses of the potential-reduction convergence theorem. -/
theorem mixedIP_hasPotentialReductionHypotheses {H : V × V × Z → W} {ζ : ℝ}
    (hζ : (Fintype.card ι : ℝ) < 2 * ζ)
    (hH : ContinuousOn H D) (hHd : ContDiffOn ℝ 1 H (interior D))
    (hP : ∀ p ∈ interior D,
      IsMixedPZero (firstBlock (fderiv ℝ H p).toLinearMap)
        (secondBlock (fderiv ℝ H p).toLinearMap) (freeBlock (fderiv ℝ H p).toLinearMap)) :
    PotentialReductionHypotheses X U S (mixedIPMap H) (equation_11_5_1 ζ)
      (orthantCenter ι W) 1 := by
  let e : E ≃L[ℝ] V × V × Z := mixedIPCoordinates
  let f := (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm
  let : FiniteDimensional ℝ W := FiniteDimensional.of_injective
    (WithLp.linearEquiv 2 ℝ (V × Z)).toLinearMap (WithLp.linearEquiv 2 ℝ (V × Z)).injective
  have hcon : ContinuousOn (mixedIPMap H) X :=
    f.continuous.comp_continuousOn
      ((continuousOn_interiorMap hH).comp e.continuous.continuousOn (mapsTo_preimage _ _))
  have hpred (p : E) (hp : e p ∈ D) : mixedIPMap H p ∈ interior S ↔ e p ∈ interior D := by
    rw [mem_interior_orthantLogTarget_iff,
      ← interiorMap_mem_interior_target_iff (H := H) hp, mem_interior_target_iff]
    rfl
  refine ⟨isClosed_domain.preimage e.continuous, isClosed_orthantLogTarget,
    isOpen_interior.preimage e.continuous, preimage_mono interior_subset,
    (fun p hp => (hpred p (interior_subset hp)).mpr hp), (fun p hp => (hpred p hp).mp),
    hcon, mixedIP_contDiffOn hHd, ?_, contDiffOn_orthantLogPotential ζ,
    potentialCoerciveAwayFromZero_orthantLogPotential hζ, ?_, ?_, le_rfl⟩
  · intro p hp
    have hp' : e p ∈ interior D := hp
    have hD := ((hHd.contDiffAt (isOpen_interior.mem_nhds hp')).differentiableAt_one).hasFDerivAt
    let J := f.toContinuousLinearMap.comp
      (((productDerivative (e p)).prod (fderiv ℝ H (e p))).comp e.toContinuousLinearMap)
    have hj : HasFDerivAt (mixedIPMap H) J p :=
      f.hasFDerivAt.comp p ((hasFDerivAt_interiorMap hD).comp p e.hasFDerivAt)
    have hinj := (injective_productDerivative_prod_of_isMixedPZero hp' (hP _ hp'))
    let A := (LinearEquiv.ofInjectiveEndo J.toLinearMap
      (f.injective.comp (hinj.comp e.injective))).toContinuousLinearEquiv
    exact ⟨A, hj.fderiv⟩
  · intro p hp _
    rw [fderiv_orthantLogPotential_radial ζ hp]
    exact sub_pos.mpr hζ
  · intro p hp
    rw [one_mul]
    exact orthantLogPotential_centering_bound (by
      have hn : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
      linarith only [hζ, hn]) hp

omit [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [Nonempty ι] in
private theorem norm_toLp_prod_le (u : V) (w : W) :
    ‖(WithLp.toLp 2 (u, w) : E)‖ ≤ ‖u‖ + ‖w‖ := by
  have he : (WithLp.toLp 2 (u, w) : E) = WithLp.toLp 2 (u, 0) + WithLp.toLp 2 (0, w) := by
    apply WithLp.ofLp_injective 2
    simp
  rw [he]
  simpa using norm_add_le (WithLp.toLp 2 (u, (0 : W))) (WithLp.toLp 2 ((0 : V), w))

omit [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [Nonempty ι] in
private theorem norm_bounds_mixedResidual (H : V × V × Z → W) {p : V × V × Z} (hp : p ∈ D) :
    let u : E := WithLp.toLp 2 (interiorMap H p)
    let R := ‖H p‖ + ∑ i, p.1 i * p.2.1 i
    let J := max 1 ‖(WithLp.toLp 2 (fun _ : ι => 1) : V)‖
    ‖u‖ ≤ J * R ∧ R ≤ (1 + (Fintype.card ι : ℝ)) * ‖u‖ := by
  let u : E := WithLp.toLp 2 (interiorMap H p)
  let s := ∑ i, p.1 i * p.2.1 i
  let w : V := WithLp.toLp 2 (fun _ : ι => 1)
  let J := max 1 ‖w‖
  have hnon (i : ι) : 0 ≤ p.1 i * p.2.1 i := mul_nonneg (hp.1 i) (hp.2.1 i)
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => hnon i
  have hcoord (i : ι) : p.1 i * p.2.1 i ≤ ‖u‖ := (le_abs_self _).trans
    ((PiLp.norm_apply_le u.fst i).trans (WithLp.norm_fst_le _ u))
  have hcoord' : ‖u.fst‖ ≤ s * ‖w‖ := by
    rw [← abs_of_nonneg hs, ← Real.norm_eq_abs, ← norm_smul]
    apply norm_le_of_coord_abs_le
    intro i
    change |p.1 i * p.2.1 i| ≤ |s * 1|
    rw [abs_of_nonneg (hnon i), mul_one, abs_of_nonneg hs]
    exact Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ i)
  have hsum : s ≤ Fintype.card ι * ‖u‖ := by
    simpa only [s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
  change ‖u‖ ≤ J * (‖H p‖ + s) ∧ ‖H p‖ + s ≤ (1 + (Fintype.card ι : ℝ)) * ‖u‖
  constructor
  · have hfst : ‖u.fst‖ ≤ s * J := hcoord'.trans
      (mul_le_mul_of_nonneg_left (le_max_right 1 ‖w‖) hs)
    have hsnd : ‖H p‖ ≤ J * ‖H p‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (le_max_left (1 : ℝ) ‖w‖) (norm_nonneg (H p))
    have h := (norm_toLp_prod_le u.fst u.snd).trans (add_le_add hfst hsnd)
    change ‖u‖ ≤ s * J + J * ‖H p‖ at h
    linarith only [h]
  · have hh : ‖H p‖ ≤ ‖u‖ := WithLp.norm_snd_le _ u
    linarith only [hh, hsum]

omit [Fintype ι] [FiniteDimensional ℝ Z] [Nonempty ι] in
private theorem mixedIPMap_eq_zero_iff {H : V × V × Z → W} {p : E} :
    mixedIPMap H p = 0 ↔
      coordProduct (mixedIPCoordinates p).1 (mixedIPCoordinates p).2.1 = 0 ∧
        H (mixedIPCoordinates p) = 0 := by
  rw [mixedIPMap, WithLp.toLp_eq_zero, Prod.ext_iff]
  rfl

set_option maxHeartbeats 800000 in
-- The transfer between Hilbert and triple coordinates elaborates nested product norms.
/-- Theorem 11.5.2 of [facchinei2003finite]. Bounded residual levels give
the stated residual or trajectory bounds for the mixed-complementarity
potential-reduction algorithm. The affine existence conclusion uses the
closedness of the finite union of polyhedral images. -/
theorem theorem_11_5_2 {H : V × V × Z → W} {ζ γ : ℝ}
    (hH : ContinuousOn H D) (hHd : ContDiffOn ℝ 1 H (interior D))
    (hP : ∀ p ∈ interior D,
      IsMixedPZero (firstBlock (fderiv ℝ H p).toLinearMap)
        (secondBlock (fderiv ℝ H p).toLinearMap) (freeBlock (fderiv ℝ H p).toLinearMap))
    {σ : ℕ → ℝ} {x d : ℕ → E} {i : ℕ → ℕ}
    (hAlg : algorithm_11_5_1 H ζ γ σ x d i)
    (hσ : limsup (fun k => (σ k : EReal)) atTop < (1 : EReal)) :
    let p (k : ℕ) := mixedIPCoordinates (x k)
    let P (k : ℕ) := coordProduct (p k).1 (p k).2.1
    (IsBounded (range P) ∧ IsBounded (range (H ∘ p))) ∧
    (∀ (b : V × V × Z) (φ : ℕ → ℕ), StrictMono φ → Tendsto (p ∘ φ) atTop (𝓝 b) →
      b ∈ D ∧ coordProduct b.1 b.2.1 = 0 ∧ H b = 0) ∧
    ((∀ δ η : ℝ, 0 < δ → 0 < η → IsBounded {b ∈ interior D |
        δ ≤ ‖H b‖ + ∑ j, b.1 j * b.2.1 j ∧ ‖H b‖ + ∑ j, b.1 j * b.2.1 j ≤ η}) →
      Tendsto P atTop (𝓝 0) ∧ Tendsto (H ∘ p) atTop (𝓝 0) ∧
        ((∃ q A B C, H = affineField q A B C) →
          ∃ b ∈ D, coordProduct b.1 b.2.1 = 0 ∧ H b = 0)) ∧
    ((∀ η > (0 : ℝ), IsBounded {b ∈ interior D | ‖H b‖ ≤ η ∧
        ∀ j, b.1 j * b.2.1 j ≤ η}) → IsBounded (range p)) := by
  dsimp only
  let e : E ≃L[ℝ] V × V × Z := mixedIPCoordinates
  let G := mixedIPMap H
  let p := e ∘ x
  let : FiniteDimensional ℝ W := FiniteDimensional.of_injective
    (WithLp.linearEquiv 2 ℝ (V × Z)).toLinearMap (WithLp.linearEquiv 2 ℝ (V × Z)).injective
  let : FiniteDimensional ℝ E := FiniteDimensional.of_injective e.toLinearMap e.injective
  have h := mixedIP_hasPotentialReductionHypotheses hAlg.1 hH hHd hP
  obtain ⟨hbo, ⟨hacc, _⟩, _⟩ := theorem_11_3_4 h hAlg.2 hσ
  obtain ⟨htwo, hone⟩ := corollary_11_3_5 h hAlg.2 hσ
  let P (k : ℕ) := coordProduct (p k).1 (p k).2.1
  have hpb (k : ℕ) : p k ∈ D := interior_subset (hAlg.2.2 k).1
  obtain ⟨M, hM⟩ := hbo.exists_norm_le
  have hMP (k : ℕ) : ‖P k‖ ≤ M := (WithLp.norm_fst_le _ (G (x k))).trans
    (hM _ (mem_range_self k))
  have hMH (k : ℕ) : ‖H (p k)‖ ≤ M := (WithLp.norm_snd_le _ (G (x k))).trans
    (hM _ (mem_range_self k))
  refine ⟨⟨isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨k, rfl⟩; exact hMP k⟩,
      isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨k, rfl⟩; exact hMH k⟩⟩, ?_, ?_, ?_⟩
  · intro b φ hφ ht
    have hb := hacc (e.symm b) φ hφ ((e.symm.continuous.tendsto b).comp ht |>.congr
      fun k => e.symm_apply_apply (x (φ k)))
    have h₀ := mixedIPMap_eq_zero_iff.mp hb.2
    have hb' : e (e.symm b) ∈ D := hb.1
    exact ⟨by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hb',
      by simpa only [show (mixedIPCoordinates : E ≃L[ℝ] V × V × Z) = e from rfl,
        ContinuousLinearEquiv.apply_symm_apply] using h₀⟩
  · intro hlevels
    have hlim : Tendsto (G ∘ x) atTop (𝓝 0) := htwo fun δ η hδ hη => by
      let J := max 1 ‖(WithLp.toLp 2 (fun _ : ι => 1) : V)‖
      have hJ : 0 < J := zero_lt_one.trans_le (le_max_left _ _)
      have hN : 0 < 1 + (Fintype.card ι : ℝ) := by positivity
      have hb := hlevels (δ / J) ((1 + (Fintype.card ι : ℝ)) * η)
        (div_pos hδ hJ) (mul_pos hN hη)
      apply (e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hb).subset
      intro b hb'
      have hcomp := norm_bounds_mixedResidual H (interior_subset hb'.1)
      refine ⟨e b, ⟨hb'.1, (div_le_iff₀ hJ).mpr (hb'.2.1.trans ?_),
        hcomp.2.trans (mul_le_mul_of_nonneg_left hb'.2.2 hN.le)⟩, e.symm_apply_apply b⟩
      have hh : ‖G b‖ ≤ J * (‖H (e b)‖ + ∑ j, (e b).1 j * (e b).2.1 j) := hcomp.1
      exact hh.trans_eq (mul_comm J _)
    have hPlim : Tendsto P atTop (𝓝 0) := by
      exact ((WithLp.continuous_fst 2 V W).tendsto (0 : E)).comp hlim
    have hHlim : Tendsto (H ∘ p) atTop (𝓝 0) := by
      exact ((WithLp.continuous_snd 2 V W).tendsto (0 : E)).comp hlim
    refine ⟨hPlim, hHlim, ?_⟩
    rintro ⟨q, A, B, C, rfl⟩
    exact theorem_11_5_2_c_exists_of_affine_of_tendsto q A B C hpb hPlim hHlim
  · intro hlevels
    have hb := hone fun η hη => by
      apply (e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image (hlevels η hη)).subset
      intro b hb'
      refine ⟨e b, ⟨hb'.1, (WithLp.norm_snd_le _ (G b)).trans hb'.2, fun j => ?_⟩,
        e.symm_apply_apply b⟩
      exact (le_abs_self _).trans ((PiLp.norm_apply_le (G b).fst j).trans
        ((WithLp.norm_fst_le _ (G b)).trans hb'.2))
    change IsBounded (range (e ∘ x))
    rw [Set.range_comp]
    exact e.toContinuousLinearMap.lipschitzWith.isBounded_image hb

end FacchineiPang.Chapter11
