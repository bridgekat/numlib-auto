/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TrapezoidPairConservativeTransfer
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Conservative corrections on a fitted quadrilateral seam graph -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "m[" D "]" => volume.restrict (D : Set V)

private def velocityPartial {D : Opens V} (a b : Fin 2) :
    StokesVelocity D →L[ℝ] StokesPressure D :=
  (weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 D volume (MultiIndexLE.single b)).comp
    (PiLp.proj 2 (fun _ : Fin 2 => H[D]) a)

private theorem energy_eq_sum_partial_sq {D : Opens V} (v : StokesVelocity D) :
    stokesVelocityForm D v v = ∑ a : Fin 2, ∑ b : Fin 2, ‖velocityPartial a b v‖ ^ 2 := by
  rw [stokesVelocityForm_apply]
  simp only [Elliptic.dirichletForm_self_eq]
  rfl

set_option maxHeartbeats 1500000 in
-- Apply the finite overlap inequality under each physical cell measure.
private theorem energy_sum_le {D : Opens V} {I E : Type*} [Finite I] [Fintype E]
    (M : PoissonConvexQuadrilateralMesh D I) (S : I → Finset E) (N : ℕ)
    (hN : ∀ i, (S i).card ≤ N) (v : E → StokesVelocity D)
    (hoff : ∀ i e, e ∉ S i → ∀ a b,
      (velocityPartial a b (v e) : V → ℝ) =ᵐ[m[M.partition.cell i]] 0) :
    stokesVelocityForm D (∑ e, v e) (∑ e, v e) ≤
      (N : ℝ) * ∑ e, stokesVelocityForm D (v e) (v e) := by
  classical
  let _ := Fintype.ofFinite I
  have hpartial (a b : Fin 2) : ‖velocityPartial a b (∑ e, v e)‖ ^ 2 ≤
      (N : ℝ) * ∑ e, ‖velocityPartial a b (v e)‖ ^ 2 := by
    let W := velocityPartial a b (∑ e, v e)
    let w (e : E) := velocityPartial a b (v e)
    have he : W = ∑ e, w e := map_sum (velocityPartial a b) v _
    have hlocal (i : I) : ∀ᵐ x ∂m[M.partition.cell i],
        W x ^ 2 ≤ (N : ℝ) * ∑ e, w e x ^ 2 := by
      have hm : m[M.partition.cell i] ≤ m[D] :=
        Measure.restrict_mono (M.partition.cell_le i) le_rfl
      have hz (e : E) : ∀ᵐ x ∂m[M.partition.cell i], e ∉ S i → w e x = 0 := by
        by_cases hs : e ∈ S i
        · exact Eventually.of_forall fun _ h => (h hs).elim
        · exact (hoff i e hs a b).mono fun _ h _ => h
      rw [he]
      filter_upwards [ae_mono hm (Lp.coeFn_fun_finsetSum Finset.univ w), ae_all_iff.2 hz]
        with x hx hxz
      rw [hx]
      change (∑ e, w e x) ^ 2 ≤ (N : ℝ) * ∑ e, w e x ^ 2
      rw [← Finset.sum_subset (Finset.subset_univ (S i)) (fun e _ hn => hxz e hn)]
      calc
        _ ≤ ((S i).card : ℝ) * ∑ e ∈ S i, w e x ^ 2 := sq_sum_le_card_mul_sum_sq
        _ ≤ (N : ℝ) * ∑ e ∈ S i, w e x ^ 2 := mul_le_mul_of_nonneg_right
          (by exact_mod_cast hN i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
            sq_nonneg _)) (Nat.cast_nonneg _)
    have hglobal : ∀ᵐ x ∂m[D], W x ^ 2 ≤ (N : ℝ) * ∑ e, w e x ^ 2 := by
      let Q (x : V) : Prop := W x ^ 2 ≤ (N : ℝ) * ∑ e, w e x ^ 2
      change ∀ᵐ x ∂m[D], Q x
      rw [M.partition.volume_restrict_eq_sum, ae_finsetSum_measure_iff]
      exact fun i _ => hlocal i
    simp only [L2.norm_sq_eq_integral_sq]
    change (∫ x, W x ^ 2 ∂m[D]) ≤ (N : ℝ) * ∑ e, ∫ x, w e x ^ 2 ∂m[D]
    have hi (e : E) : Integrable (fun x => w e x ^ 2) m[D] := (Lp.memLp (w e)).integrable_sq
    rw [← integral_finsetSum Finset.univ (fun e _ => hi e), ← integral_const_mul]
    exact integral_mono_ae (Lp.memLp W).integrable_sq
      ((integrable_finsetSum Finset.univ fun e _ => hi e).const_mul (N : ℝ)) hglobal
  simp only [energy_eq_sum_partial_sq]
  calc
    _ ≤ ∑ a : Fin 2, ∑ b : Fin 2, (N : ℝ) * ∑ e, ‖velocityPartial a b (v e)‖ ^ 2 :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpartial a b
    _ = _ := by
      simp only [← Finset.mul_sum]
      congr 1
      calc
        _ = ∑ a : Fin 2, ∑ e, ∑ b : Fin 2, ‖velocityPartial a b (v e)‖ ^ 2 :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = _ := Finset.sum_comm

/-- A two-cell fitted seam carrying a homogeneous mapped Q₂ test with
opposite signed integrated divergences. Its positive flux is the actual
physical first-cell moment, which may vary from seam to seam. -/
structure StokesFittedQuadrilateralSeam {D : Opens V} {I : Type*} [Finite I]
    (M : PoissonConvexQuadrilateralMesh D I) where
  domain : Opens V
  mesh : PoissonConvexQuadrilateralMesh domain (Fin 2)
  embedding : StokesQuadrilateralPatchEmbedding M mesh
  test : stokesQuadrilateralQ2VelocitySpace mesh
  flux : ℝ
  flux_pos : 0 < flux
  cellMoment : ∀ j, (∫ x in (mesh.partition.cell j : Set V),
    stokesDivergence domain test x) = if j = 0 then flux else -flux

namespace StokesFittedQuadrilateralSeam

variable {D : Opens V} {I : Type*} [Finite I] {M : PoissonConvexQuadrilateralMesh D I}
  (S : StokesFittedQuadrilateralSeam M)

private def localTest : stokesZeroBoundaryVelocity S.domain :=
  ⟨S.test, fun a => by
    obtain ⟨z, _, hz⟩ := S.test.property a
    change z.val = (S.test : StokesVelocity S.domain) a at hz
    exact hz ▸ z.property⟩

/-- The actual homogeneous global Q₂ test obtained by matching the seam
charts and extending the local test by zero. -/
def ambientTest : stokesQuadrilateralQ2VelocitySpace M :=
  ⟨stokesZeroExtension S.embedding.domain_le (localTest S),
    S.embedding.stokesZeroExtension_mem (localTest S) S.test.property⟩

private theorem off_cell (i : I) (hi : i ∉ range S.embedding.fine) :
    Disjoint (M.partition.cell i : Set V) (S.domain : Set V) := by
  refine Set.disjoint_left.mpr fun x hx hS => ?_
  have hc := subset_closure hS
  rw [S.mesh.partition.closure_eq] at hc
  obtain ⟨j, hj⟩ := mem_iUnion.mp hc
  have hne : i ≠ S.embedding.fine j := fun he => hi ⟨j, he.symm⟩
  have hd := (M.partition.cell_disjoint hne).closure_right (M.partition.cell i).isOpen
  have heq : M.partition.cell (S.embedding.fine j) = S.mesh.partition.cell j := by
    change quadrilateralOpenCell (M.vertex (S.embedding.fine j)) =
      quadrilateralOpenCell (S.mesh.vertex j)
    rw [S.embedding.vertex_eq]
  rw [heq] at hd
  exact Set.disjoint_left.mp hd hx hj

private theorem derivative_indicator (a b : Fin 2) :
    (velocityPartial a b (S.ambientTest : StokesVelocity D) : V → ℝ) =ᵐ[m[D]]
      (S.domain : Set V).indicator (velocityPartial a b (S.test : StokesVelocity S.domain)) :=
  SobolevEuclideanZero.weakDeriv_extendZeroWithin_single ENNReal.ofNat_ne_top
    S.embedding.domain_le ⟨(S.test : StokesVelocity S.domain) a, (localTest S).property a⟩ b

private theorem derivative_off_cell (i : I) (hi : i ∉ range S.embedding.fine) (a b : Fin 2) :
    (velocityPartial a b (S.ambientTest : StokesVelocity D) : V → ℝ)
      =ᵐ[m[M.partition.cell i]] 0 := by
  have hμ : m[M.partition.cell i] ≤ m[D] := Measure.restrict_mono (M.partition.cell_le i) le_rfl
  filter_upwards [(derivative_indicator S a b).filter_mono (ae_mono hμ),
    ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx hm
  exact hx.trans (indicator_of_notMem (fun hn => Set.disjoint_left.mp (off_cell S i hi) hm hn) _)

private theorem ambient_energy :
    stokesVelocityForm D S.ambientTest S.ambientTest =
      stokesVelocityForm S.domain S.test S.test := by
  rw [energy_eq_sum_partial_sq, energy_eq_sum_partial_sq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [L2.norm_sq_eq_integral_sq]
  let f : V → ℝ := velocityPartial a b (S.test : StokesVelocity S.domain)
  have he : (fun x => ((S.domain : Set V).indicator f x) ^ 2) =
      (S.domain : Set V).indicator (fun x => f x ^ 2) := by
    funext x
    by_cases hx : x ∈ (S.domain : Set V) <;> simp [hx]
  rw [integral_congr_ae ((derivative_indicator S a b).mono fun _ h =>
    congrArg (fun r : ℝ => r ^ 2) h), he, integral_indicator S.domain.isOpen.measurableSet,
    Measure.restrict_restrict_of_subset S.embedding.domain_le]

open scoped Classical in
private theorem fineMoment (i : I) :
    (∫ x in (M.partition.cell i : Set V), stokesDivergence D S.ambientTest x) =
      (if i = S.embedding.fine 0 then S.flux else 0) -
        (if i = S.embedding.fine 1 then S.flux else 0) := by
  classical
  have hm := S.embedding.zeroExtension_cellDivergence (localTest S)
  by_cases hi : i ∈ range S.embedding.fine
  · obtain ⟨j, rfl⟩ := hi
    change (∫ x in (M.partition.cell (S.embedding.fine j) : Set V),
      stokesDivergence D (stokesZeroExtension S.embedding.domain_le (localTest S)) x) = _
    rw [hm.1 j]
    change (∫ x in (S.mesh.partition.cell j : Set V), stokesDivergence S.domain S.test x) = _
    rw [S.cellMoment j]
    fin_cases j <;> simp [S.embedding.fine.injective.eq_iff]
  · change (∫ x in (M.partition.cell i : Set V),
      stokesDivergence D (stokesZeroExtension S.embedding.domain_le (localTest S)) x) = _
    rw [hm.2 i hi, ite_eq_right (fun h => hi ⟨0, h.symm⟩),
      ite_eq_right (fun h => hi ⟨1, h.symm⟩), sub_zero]

end StokesFittedQuadrilateralSeam

variable {D : Opens V} {I E : Type*} [Finite I] [Fintype E]
  (M : PoissonConvexQuadrilateralMesh D I)
  (S : E → StokesFittedQuadrilateralSeam M)

private def seamsOn (i : I) : Finset E := by
  classical
  exact Finset.univ.filter fun e => i ∈ range (S e).embedding.fine

private theorem mem_seamsOn (i : I) (e : E) :
    e ∈ seamsOn M S i ↔ i ∈ range (S e).embedding.fine := by
  classical
  simp [seamsOn]

open scoped Classical in
/-- Cellwise bounded overlap controls the correction energy by the sum of
the local energies weighted by squared coefficients. Each seam can have
its own physical scale. -/
theorem stokesQuadrilateral_weightedSeamEnergy (N : ℕ)
    (hN : ∀ i, (Finset.univ.filter fun e => i ∈ range (S e).embedding.fine).card ≤ N)
    (c : E → ℝ) :
    stokesVelocityForm D (∑ e, c e • ((S e).ambientTest : StokesVelocity D))
        (∑ e, c e • ((S e).ambientTest : StokesVelocity D)) ≤
      (N : ℝ) * ∑ e, c e ^ 2 * stokesVelocityForm (S e).domain (S e).test (S e).test := by
  classical
  have h := energy_sum_le M (seamsOn M S) N hN
    (fun e => c e • ((S e).ambientTest : StokesVelocity D)) (fun i e hi a b => by
      rw [map_smul]
      refine (Lp.coeFn_smul _ _).filter_mono (ae_mono
        (Measure.restrict_mono (M.partition.cell_le i) le_rfl)) |>.trans ?_
      exact ((S e).derivative_off_cell i (mt (mem_seamsOn M S i e).mpr hi) a b).mono
        (fun _ hx => by simp only [Pi.smul_apply, smul_eq_mul, hx, Pi.zero_apply, mul_zero]))
  refine h.trans_eq (congrArg (fun r : ℝ => (N : ℝ) * r) ?_)
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [(S e).ambient_energy]
  ring

section CoarsePartition

variable [IsFiniteMeasure m[D]]
  {A : Type*} {J : A → Type*} [∀ a, Finite (J a)]
  (T : StokesElementPartition D A) (P : ∀ a, PoissonConvexQuadrilateralMesh (T.cell a) (J a))
  (F : ∀ a, StokesQuadrilateralPatchEmbedding M (P a))
  (owner : I → A) (howner : ∀ i a, i ∈ range (F a).fine ↔ owner i = a)

include howner in
open scoped Classical in
private theorem macroMoment (s : StokesFittedQuadrilateralSeam M) (a : A) :
    (∫ x in (T.cell a : Set V), stokesDivergence D s.ambientTest x) =
      (if owner (s.embedding.fine 0) = a then s.flux else 0) -
        (if owner (s.embedding.fine 1) = a then s.flux else 0) := by
  classical
  let _ := Fintype.ofFinite (J a)
  have row (i : I) : (∑ j : J a, if (F a).fine j = i then s.flux else 0) =
      if owner i = a then s.flux else 0 := by
    by_cases hi : owner i = a
    · rw [ite_eq_left hi]
      obtain ⟨j, hj⟩ := (howner i a).mpr hi
      rw [← hj, Finset.sum_eq_single j]
      · exact ite_eq_left rfl
      · intro k _ hk
        exact ite_eq_right ((F a).fine.injective.ne hk)
      · simp
    · rw [ite_eq_right hi]
      refine Finset.sum_eq_zero fun j _ => ite_eq_right fun hj => hi ((howner i a).mp ⟨j, hj⟩)
  rw [(F a).integral_eq_sum_fine ((Lp.memLp _).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))]
  simp_rw [s.fineMoment, Finset.sum_sub_distrib]
  rw [row, row]

include howner in
open scoped Classical in
/-- A prescribed signed edge flow gives a physical homogeneous Q₂
correction with exactly its graph divergence on the fitted coarse patches.
The energy uses the squared flow divided by the squared physical seam moment
on each edge, with the actual fine-cell overlap factor. -/
theorem stokesQuadrilateral_seamCorrection (N : ℕ)
    (hN : ∀ i, (Finset.univ.filter fun e => i ∈ range (S e).embedding.fine).card ≤ N)
    {B : ℝ} (hB : ∀ e, stokesVelocityForm (S e).domain (S e).test (S e).test ≤ B) (f : E → ℝ) :
    ∃ w : stokesQuadrilateralQ2VelocitySpace M,
      stokesVelocityForm D w w ≤ (N : ℝ) * B * ∑ e, (f e / (S e).flux) ^ 2 ∧
      ∀ a, (∫ x in (T.cell a : Set V), stokesDivergence D w x) =
        ∑ e, ((if owner ((S e).embedding.fine 0) = a then f e else 0) -
          (if owner ((S e).embedding.fine 1) = a then f e else 0)) := by
  classical
  let X := stokesQuadrilateralQ2VelocitySpace M
  let c (e : E) := f e / (S e).flux
  let w : X := ∑ e, c e • (S e).ambientTest
  have hw : (w : StokesVelocity D) = ∑ e, c e • ((S e).ambientTest : StokesVelocity D) := by
    change X.subtypeL (∑ e, c e • (S e).ambientTest) = _
    rw [map_sum]
    simp only [map_smul, Submodule.subtypeL_apply]
  refine ⟨w, ?_, fun a => ?_⟩
  · rw [hw]
    refine (stokesQuadrilateral_weightedSeamEnergy M S N hN c).trans ?_
    calc
      (N : ℝ) * ∑ e, c e ^ 2 * stokesVelocityForm (S e).domain (S e).test (S e).test ≤
          (N : ℝ) * ∑ e, c e ^ 2 * B :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hB e) (sq_nonneg _))
          (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  · rw [← stokesIntegratedDivergenceL_apply (T.cell_le a), hw, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, smul_eq_mul, stokesIntegratedDivergenceL_apply (T.cell_le a),
      macroMoment M T P F owner howner]
    have hflux : c e * (S e).flux = f e :=
      div_mul_cancel₀ _ (S e).flux_pos.ne'
    by_cases hl : owner ((S e).embedding.fine 0) = a <;>
      by_cases hr : owner ((S e).embedding.fine 1) = a <;> simp [hl, hr, hflux]

set_option maxHeartbeats 1400000 in
-- Compare the assembled physical moments and apply the coercivity bound.
include howner in
open scoped Classical in
/-- A bounded base map and an energy-bounded routing of its exact physical
patch-moment defects give the conservative transfer required by the
macroelement inf–sup theorem. The flow bound uses each seam's own flux. -/
theorem stokesQuadrilateral_conservativeTransfer_of_seamFlows (N : ℕ)
    (hN : ∀ i, (Finset.univ.filter fun e => i ∈ range (S e).embedding.fine).card ≤ N)
    {B α K₀ K₁ : ℝ} (hBn : 0 ≤ B) (hα : 0 < α) (h₁ : 0 ≤ K₁)
    (hB : ∀ e, stokesVelocityForm (S e).domain (S e).test (S e).test ≤ B)
    (hcoer : ∀ w : stokesQuadrilateralQ2VelocitySpace M,
      α * ‖w‖ ^ 2 ≤ stokesVelocityForm D w w)
    (base : stokesZeroBoundaryVelocity D → stokesQuadrilateralQ2VelocitySpace M)
    (hbase : ∀ u, ‖base u‖ ≤ K₀ * ‖u‖)
    (hflow : ∀ u : stokesZeroBoundaryVelocity D, ∃ f : E → ℝ,
      (∑ e, (f e / (S e).flux) ^ 2) ≤ (K₁ * ‖u‖) ^ 2 ∧
      ∀ a, (∑ e, ((if owner ((S e).embedding.fine 0) = a then f e else 0) -
          (if owner ((S e).embedding.fine 1) = a then f e else 0))) =
        (∫ x in (T.cell a : Set V), stokesDivergence D u x) -
          ∫ x in (T.cell a : Set V), stokesDivergence D (base u) x) :
    ∃ transfer : stokesZeroBoundaryVelocity D → stokesQuadrilateralQ2VelocitySpace M,
      (∀ u, ‖transfer u‖ ≤ (K₀ + Real.sqrt ((N : ℝ) * B / α) * K₁) * ‖u‖) ∧
      ∀ u a, (∫ x in (T.cell a : Set V), stokesDivergence D (transfer u) x) =
        ∫ x in (T.cell a : Set V), stokesDivergence D u x := by
  classical
  have hc (u : stokesZeroBoundaryVelocity D) :
      ∃ v : stokesQuadrilateralQ2VelocitySpace M,
        ‖v‖ ≤ (K₀ + Real.sqrt ((N : ℝ) * B / α) * K₁) * ‖u‖ ∧
        ∀ a, (∫ x in (T.cell a : Set V), stokesDivergence D v x) =
          ∫ x in (T.cell a : Set V), stokesDivergence D u x := by
    obtain ⟨f, hf, hm⟩ := hflow u
    obtain ⟨w, hw, hwm⟩ := stokesQuadrilateral_seamCorrection M S T P F owner howner N hN hB f
    have hn : 0 ≤ (N : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hBn
    have hsq := (hcoer w).trans (hw.trans (mul_le_mul_of_nonneg_left hf hn))
    have hnorm : ‖w‖ ≤ Real.sqrt ((N : ℝ) * B / α) * (K₁ * ‖u‖) := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (div_nonneg hn hα.le), div_mul_eq_mul_div, le_div_iff₀ hα,
        mul_comm (‖w‖ ^ 2)]
      exact hsq
    refine ⟨base u + w, ?_, fun a => ?_⟩
    · calc
        _ ≤ ‖base u‖ + ‖w‖ := norm_add_le _ _
        _ ≤ _ := (add_le_add (hbase u) hnorm).trans_eq (by ring)
    · rw [← stokesIntegratedDivergenceL_apply (T.cell_le a),
        ← stokesIntegratedDivergenceL_apply (T.cell_le a) (u : StokesVelocity D)]
      change stokesIntegratedDivergenceL (T.cell a)
        ((base u : StokesVelocity D) + (w : StokesVelocity D)) = _
      rw [map_add, stokesIntegratedDivergenceL_apply (T.cell_le a),
        stokesIntegratedDivergenceL_apply (T.cell_le a),
        stokesIntegratedDivergenceL_apply (T.cell_le a), hwm, hm]
      ring
  choose tr htr hmom using hc
  exact ⟨tr, htr, hmom⟩

end CoarsePartition
section WeightedGraph

variable {E A : Type*} [Fintype E] [Fintype A]

private def graphDifference (tail head : E → A) (weight : E → ℝ) :
    (A → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E where
  toFun z := WithLp.toLp 2 fun e => weight e * (z (tail e) - z (head e))
  map_add' z w := by
    apply PiLp.ext
    intro e
    change weight e * ((z (tail e) + w (tail e)) - (z (head e) + w (head e))) =
      weight e * (z (tail e) - z (head e)) + weight e * (w (tail e) - w (head e))
    ring
  map_smul' t z := by
    apply PiLp.ext
    intro e
    change weight e * (t * z (tail e) - t * z (head e)) =
      t * (weight e * (z (tail e) - z (head e)))
    ring

private def graphPairing (r : A → ℝ) : (A → ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ a, r a * z a
  map_add' z w := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' t z := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 1400000 in
-- Represent the residual functional on the finite-dimensional range of weighted differences.
open scoped Classical in
/-- The dual estimate against weighted edge differences gives a signed
edge flow with the prescribed vertex defects. The normalized squared
flow cost is bounded by the square of the dual constant. -/
theorem stokesSeamGraph_exists_bounded_flow (tail head : E → A) (weight : E → ℝ)
    (hweight : ∀ e, 0 < weight e) (r : A → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hdual : ∀ z : A → ℝ, |∑ a, r a * z a| ≤ K *
      ‖(WithLp.toLp 2 fun e => weight e * (z (tail e) - z (head e)) : EuclideanSpace ℝ E)‖) :
    ∃ f : E → ℝ, (∑ e, (f e / weight e) ^ 2) ≤ K ^ 2 ∧
      ∀ a, (∑ e, ((if tail e = a then f e else 0) -
        (if head e = a then f e else 0))) = r a := by
  classical
  let G := graphDifference tail head weight
  let R := LinearMap.range G
  let L := graphPairing r
  have hsurj : Function.Surjective G.rangeRestrict := by
    rintro ⟨v, z, rfl⟩
    exact ⟨z, rfl⟩
  have hk : LinearMap.ker G.rangeRestrict ≤ LinearMap.ker L := by
    intro z hz
    have he : G z = 0 := congrArg (fun v : R => (v : EuclideanSpace ℝ E))
      (LinearMap.mem_ker.mp hz)
    have h := hdual z
    change |L z| ≤ K * ‖G z‖ at h
    rw [he, norm_zero, mul_zero, abs_le] at h
    exact LinearMap.mem_ker.mpr (by linarith [h.1, h.2])
  let l : R →ₗ[ℝ] ℝ := G.rangeRestrict.liftOfSurjective hsurj ⟨L, hk⟩
  have hl (z : A → ℝ) : l (G.rangeRestrict z) = L z :=
    LinearMap.equivOfSurjective_apply hsurj hk
  have hbound (v : R) : ‖l v‖ ≤ K * ‖v‖ := by
    obtain ⟨z, rfl⟩ := hsurj v
    rw [hl, Real.norm_eq_abs]
    exact hdual z
  let ℓ := l.mkContinuous K hbound
  let c := (InnerProductSpace.toDual ℝ R).symm ℓ
  have hc : ‖c‖ ≤ K :=
    ((InnerProductSpace.toDual ℝ R).symm.norm_map ℓ).trans_le
      (LinearMap.mkContinuous_norm_le _ hK hbound)
  let f (e : E) := weight e * (c.val e)
  refine ⟨f, ?_, fun a => ?_⟩
  · have hsq := pow_le_pow_left₀ (norm_nonneg c) hc 2
    change ‖c.val‖ ^ 2 ≤ K ^ 2 at hsq
    rw [PiLp.norm_sq_eq_of_L2] at hsq
    simpa only [f, mul_comm (weight _), mul_div_cancel_right₀ _ (ne_of_gt (hweight _)),
      Real.norm_eq_abs, sq_abs] using hsq
  · let z : A → ℝ := Pi.single a 1
    have he := InnerProductSpace.toDual_symm_apply
      (𝕜 := ℝ) (x := G.rangeRestrict z) (y := ℓ)
    change ⟪c.val, G z⟫_ℝ = l (G.rangeRestrict z) at he
    rw [hl, PiLp.inner_apply] at he
    have hL : L z = r a := by
      change (∑ b : A, r b * z b) = r a
      simp [z, Pi.single_apply]
    rw [hL] at he
    refine (Finset.sum_congr rfl fun e _ => ?_).trans he
    rw [Real.inner_apply]
    change _ = (c.val e) * (weight e * (z (tail e) - z (head e)))
    simp only [z, f, Pi.single_apply]
    split_ifs <;> ring

end WeightedGraph

section DualTransfer

variable [IsFiniteMeasure m[D]]
  {A : Type*} [Fintype A] {J : A → Type*} [∀ a, Finite (J a)]
  (T : StokesElementPartition D A) (P : ∀ a, PoissonConvexQuadrilateralMesh (T.cell a) (J a))
  (F : ∀ a, StokesQuadrilateralPatchEmbedding M (P a))
  (owner : I → A) (howner : ∀ i a, i ∈ range (F a).fine ↔ owner i = a)

include howner in
open scoped Classical in
/-- A weighted graph estimate for the residual of a bounded base map
suffices for a physical conservative transfer on the fitted quadrilateral
partition. Each edge is weighted by its measured seam flux. -/
theorem stokesQuadrilateral_conservativeTransfer_of_graphEstimate (N : ℕ)
    (hN : ∀ i, (Finset.univ.filter fun e => i ∈ range (S e).embedding.fine).card ≤ N)
    {B α K₀ K₁ : ℝ} (hBn : 0 ≤ B) (hα : 0 < α) (h₁ : 0 ≤ K₁)
    (hB : ∀ e, stokesVelocityForm (S e).domain (S e).test (S e).test ≤ B)
    (hcoer : ∀ w : stokesQuadrilateralQ2VelocitySpace M,
      α * ‖w‖ ^ 2 ≤ stokesVelocityForm D w w)
    (base : stokesZeroBoundaryVelocity D → stokesQuadrilateralQ2VelocitySpace M)
    (hbase : ∀ u, ‖base u‖ ≤ K₀ * ‖u‖)
    (hdual : ∀ (u : stokesZeroBoundaryVelocity D) (z : A → ℝ),
      |∑ a, ((∫ x in (T.cell a : Set V), stokesDivergence D u x) -
          (∫ x in (T.cell a : Set V), stokesDivergence D (base u) x)) * z a| ≤
        K₁ * ‖u‖ * ‖(WithLp.toLp 2 fun e => (S e).flux *
          (z (owner ((S e).embedding.fine 0)) - z (owner ((S e).embedding.fine 1))) :
            EuclideanSpace ℝ E)‖) :
    ∃ transfer : stokesZeroBoundaryVelocity D → stokesQuadrilateralQ2VelocitySpace M,
      (∀ u, ‖transfer u‖ ≤ (K₀ + Real.sqrt ((N : ℝ) * B / α) * K₁) * ‖u‖) ∧
      ∀ u a, (∫ x in (T.cell a : Set V), stokesDivergence D (transfer u) x) =
        ∫ x in (T.cell a : Set V), stokesDivergence D u x := by
  apply stokesQuadrilateral_conservativeTransfer_of_seamFlows
    M S T P F owner howner N hN hBn hα h₁ hB hcoer base hbase
  intro u
  exact stokesSeamGraph_exists_bounded_flow
    (fun e => owner ((S e).embedding.fine 0)) (fun e => owner ((S e).embedding.fine 1))
    (fun e => (S e).flux) (fun e => (S e).flux_pos) _
    (mul_nonneg h₁ (norm_nonneg u)) (hdual u)

end DualTransfer

end
end ElmanSilvesterWathen.Chapter03
