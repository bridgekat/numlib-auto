/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Numlib.Analysis.Fourier.Series.SineBasis
import Numlib.Analysis.Sobolev.Inequality.Poincare
import Numlib.Analysis.IntegralEquations.L2KernelBasis
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter07.Section02
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter11.Section01

/-!
# Elman, Silvester and Wathen, Chapter 7: Constant-wind Dirichlet spectrum on the square

The weighted sine products give the modes in Lemma 7.6. The adjoint weak form has opposite wind, so
completeness of its modes excludes all other real eigenvalues in the physical Sobolev problem. This
material accompanies Chapter 7 of [elman2014finite].
-/

open Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal Laplacian

namespace ElmanSilvesterWathen.Chapter07

open Chapter11

noncomputable section

local notation "V" => FlowSpace 2
local notation "G" => rectangularCavity 1 1

private def exponentialSine (a k s : ℝ) : ℝ := Real.exp (a * s) * Real.sin (k * s)

private def exponentialSineFirst (a k s : ℝ) : ℝ :=
  Real.exp (a * s) * (a * Real.sin (k * s) + k * Real.cos (k * s))

private def exponentialSineSecond (a k s : ℝ) : ℝ :=
  Real.exp (a * s) * ((a ^ 2 - k ^ 2) * Real.sin (k * s) +
    2 * a * k * Real.cos (k * s))

private theorem exponentialSine_hasDerivAt (a k s : ℝ) :
    HasDerivAt (exponentialSine a k) (exponentialSineFirst a k s) s := by
  have hA := ((hasDerivAt_id s).const_mul a).exp
  have hK := ((hasDerivAt_id s).const_mul k).sin
  convert hA.mul hK using 1
  · rfl
  · simp only [exponentialSineFirst, id_eq, mul_one]
    ring

private theorem exponentialSineFirst_hasDerivAt (a k s : ℝ) :
    HasDerivAt (exponentialSineFirst a k) (exponentialSineSecond a k s) s := by
  have hA := ((hasDerivAt_id s).const_mul a).exp
  have hK := (hasDerivAt_id s).const_mul k
  convert hA.mul ((hK.sin.const_mul a).add (hK.cos.const_mul k)) using 1
  · funext z
    simp only [exponentialSineFirst, Pi.add_apply, Pi.mul_apply, id_eq]
  · simp only [exponentialSineSecond, Pi.add_apply, id_eq, mul_one]
    ring

private theorem exponentialSine_ode {ε : ℝ} (hε : ε ≠ 0) (w k s : ℝ) :
    let a := w / (2 * ε);
    -(ε * exponentialSineSecond a k s) + w * exponentialSineFirst a k s =
      (ε * (k ^ 2 + a ^ 2)) * exponentialSine a k s := by
  dsimp [exponentialSine, exponentialSineFirst, exponentialSineSecond]
  field_simp [hε]
  ring

/-- The physical partial derivatives of a product of separate coordinate functions. -/
theorem square_product_coordinate_partials {f g : ℝ → ℝ} {f' g' : ℝ} {x : V}
    (hf : HasDerivAt f f' (x 0)) (hg : HasDerivAt g g' (x 1)) :
    fderiv ℝ (fun y : V => f (y 0) * g (y 1)) x (EuclideanSpace.single 0 1) = f' * g (x 1) ∧
    fderiv ℝ (fun y : V => f (y 0) * g (y 1)) x (EuclideanSpace.single 1 1) = f (x 0) * g' := by
  let X : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  let Y : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hU := (hf.hasFDerivAt.comp x X.hasFDerivAt).mul (hg.hasFDerivAt.comp x Y.hasFDerivAt)
  change HasFDerivAt (fun y : V => f (y 0) * g (y 1)) _ x at hU
  rw [hU.fderiv]
  constructor <;>
    norm_num [X, Y, ContinuousLinearMap.toSpanSingleton_apply, EuclideanSpace.coe_proj,
      PiLp.single_apply, Function.comp_apply, smul_eq_mul, mul_comm]

/-- Exponentially weighted sine products on the unit square. Natural indices
start at zero and give the positive frequencies $j+1$ and $m+1$. -/
def weightedSquareSine (ε : ℝ) (w : V) (j m : ℕ) (x : V) : ℝ :=
  exponentialSine (w 0 / (2 * ε)) (((j : ℝ) + 1) * Real.pi) (x 0) *
    exponentialSine (w 1 / (2 * ε)) (((m : ℝ) + 1) * Real.pi) (x 1)

/-- Each separated mode has the eigenvalue given in Lemma 7.6. -/
def weightedSquareSineEigenvalue (ε r : ℝ) (w : V) (j m : ℕ) : ℝ :=
  (ε / r) * (((j : ℝ) + 1) ^ 2 * Real.pi ^ 2 + ((m : ℝ) + 1) ^ 2 * Real.pi ^ 2 +
    (w 0 / (2 * ε)) ^ 2 + (w 1 / (2 * ε)) ^ 2)

private theorem exponentialSine_contDiff {q : ℕ∞} (a k : ℝ) :
    ContDiff ℝ q (exponentialSine a k) := by
  unfold exponentialSine
  fun_prop

/-- The modes are smooth also across the closed square. -/
theorem weightedSquareSine_contDiff {q : ℕ∞} (ε : ℝ) (w : V) (j m : ℕ) :
    ContDiff ℝ q (weightedSquareSine ε w j m) := by
  unfold weightedSquareSine
  exact ((exponentialSine_contDiff _ _).comp
    (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).contDiff).mul
    ((exponentialSine_contDiff _ _).comp (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).contDiff)

set_option maxHeartbeats 1100000 in
-- Separate the physical derivatives into the two weighted sine differential equations.
/-- **Lemma 7.6** of [elman2014finite]. Every weighted product satisfies the
constant-coefficient strong convection–diffusion eigenvalue equation. -/
theorem weightedSquareSine_strongEigenpair {ε r : ℝ} (hε : ε ≠ 0) (hr : r ≠ 0)
    (w : V) (j m : ℕ) (x : V) :
    let u := weightedSquareSine ε w j m;
    -ε * Δ u x + (∑ k : Fin 2, w k * fderiv ℝ u x (EuclideanSpace.single k 1)) =
      weightedSquareSineEigenvalue ε r w j m * r * u x := by
  intro u
  let a := w 0 / (2 * ε)
  let b := w 1 / (2 * ε)
  let k := ((j : ℝ) + 1) * Real.pi
  let l := ((m : ℝ) + 1) * Real.pi
  let f := exponentialSine a k
  let g := exponentialSine b l
  let f1 := exponentialSineFirst a k
  let g1 := exponentialSineFirst b l
  let f2 := exponentialSineSecond a k
  let g2 := exponentialSineSecond b l
  have hd (z : V) :
      fderiv ℝ u z (EuclideanSpace.single 0 1) = f1 (z 0) * g (z 1) ∧
      fderiv ℝ u z (EuclideanSpace.single 1 1) = f (z 0) * g1 (z 1) :=
    square_product_coordinate_partials (exponentialSine_hasDerivAt a k (z 0))
      (exponentialSine_hasDerivAt b l (z 1))
  have h00 := (square_product_coordinate_partials (exponentialSineFirst_hasDerivAt a k (x 0))
    (exponentialSine_hasDerivAt b l (x 1))).1
  have h11 := (square_product_coordinate_partials (exponentialSine_hasDerivAt a k (x 0))
    (exponentialSineFirst_hasDerivAt b l (x 1))).2
  have hL : Δ u x = f2 (x 0) * g (x 1) + f (x 0) * g2 (x 1) := by
    rw [Elliptic.laplacian_eq_sum_fderiv_fderiv
      (Ω := ⊤) (weightedSquareSine_contDiff ε w j m).contDiffOn (by simp),
      Fin.sum_univ_two]
    change fderiv ℝ (fun z => fderiv ℝ u z (EuclideanSpace.single 0 1)) x
        (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun z => fderiv ℝ u z (EuclideanSpace.single 1 1)) x
        (EuclideanSpace.single 1 1) = _
    rw [show (fun z => fderiv ℝ u z (EuclideanSpace.single 0 1)) =
      fun z => f1 (z 0) * g (z 1) from funext fun z => (hd z).1,
      show (fun z => fderiv ℝ u z (EuclideanSpace.single 1 1)) =
        fun z => f (z 0) * g1 (z 1) from funext fun z => (hd z).2]
    exact congrArg₂ (· + ·) h00 h11
  rw [hL, Fin.sum_univ_two, (hd x).1, (hd x).2]
  have hode₀ : -(ε * f2 (x 0)) + w 0 * f1 (x 0) = (ε * (k ^ 2 + a ^ 2)) * f (x 0) :=
    exponentialSine_ode hε (w 0) k (x 0)
  have hode₁ : -(ε * g2 (x 1)) + w 1 * g1 (x 1) = (ε * (l ^ 2 + b ^ 2)) * g (x 1) :=
    exponentialSine_ode hε (w 1) l (x 1)
  have hm : weightedSquareSineEigenvalue ε r w j m * r =
      ε * ((k ^ 2 + a ^ 2) + (l ^ 2 + b ^ 2)) := by
    simp only [weightedSquareSineEigenvalue, a, b, k, l]
    field_simp [hr]
    ring
  rw [hm]
  change _ = ε * ((k ^ 2 + a ^ 2) + (l ^ 2 + b ^ 2)) * (f (x 0) * g (x 1))
  linear_combination (g (x 1)) * hode₀ + (f (x 0)) * hode₁

private theorem exponentialSine_boundary (a : ℝ) (j : ℕ) :
    exponentialSine a (((j : ℝ) + 1) * Real.pi) 0 = 0 ∧
      exponentialSine a (((j : ℝ) + 1) * Real.pi) 1 = 0 := by
  constructor
  · simp [exponentialSine]
  · simp only [exponentialSine, mul_one]
    rw [← Nat.cast_succ, Real.sin_nat_mul_pi, mul_zero]

/-- Every weighted product vanishes on the physical four sides and corners
of the unit square. -/
theorem weightedSquareSine_zero_on_frontier (ε : ℝ) (w : V) (j m : ℕ) {x : V}
    (hx : x ∈ frontier (G : Set V)) : weightedSquareSine ε w j m x = 0 := by
  rw [frontier, (rectangularCavity 1 1).isOpen.interior_eq,
    closure_rectangularCavity zero_lt_one zero_lt_one] at hx
  have hc : (x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1) := hx.1
  have hi : ¬ (x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1) := hx.2
  have h : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 := by
    by_contra! hn
    exact hi ⟨⟨lt_of_le_of_ne hc.1.1 hn.1.symm, lt_of_le_of_ne hc.1.2 hn.2.1⟩,
      ⟨lt_of_le_of_ne hc.2.1 hn.2.2.1.symm, lt_of_le_of_ne hc.2.2 hn.2.2.2⟩⟩
  obtain h₀ | h₀ | h₁ | h₁ := h <;> unfold weightedSquareSine
  · rw [h₀, (exponentialSine_boundary _ j).1, zero_mul]
  · rw [h₀, (exponentialSine_boundary _ j).2, zero_mul]
  · rw [h₁, (exponentialSine_boundary _ m).1, mul_zero]
  · rw [h₁, (exponentialSine_boundary _ m).2, mul_zero]

local notation "μG" => volume.restrict (G : Set V)

private theorem weightedSquareSine_existsH2 (ε : ℝ) (w : V) (j m : ℕ) :
    ∃ U : SobolevEuclidean 2 2 2 G, fn U =ᵐ[μG] weightedSquareSine ε w j m := by
  have hs : ContDiffOnClosure ℝ 2 (weightedSquareSine ε w j m) (G : Set V) :=
    (weightedSquareSine_contDiff ε w j m).contDiffOn.contDiffOnClosure (G).isOpen
  exact (hs.memSobolevMultiIndex_of_isBounded_of_le G
    (rectangularCavityBoundaryData zero_lt_one zero_lt_one).isBounded 2
    (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 2)).exists_sobolevMultiIndex

/-- The weighted square mode as an element of the physical $H^2$ space. -/
def weightedSquareSineH2 (ε : ℝ) (w : V) (j m : ℕ) : SobolevEuclidean 2 2 2 G :=
  (weightedSquareSine_existsH2 ε w j m).choose

/-- The physical second-order Sobolev mode agrees almost everywhere with the sine formula. -/
theorem weightedSquareSineH2_ae_eq (ε : ℝ) (w : V) (j m : ℕ) :
    fn (weightedSquareSineH2 ε w j m) =ᵐ[μG] weightedSquareSine ε w j m :=
  (weightedSquareSine_existsH2 ε w j m).choose_spec

private def lowerSquareSine (ε : ℝ) (w : V) (j m : ℕ) : SobolevEuclidean 2 1 2 G :=
  toLowerOrderL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    2 G volume (by decide : 1 ≤ 2) (weightedSquareSineH2 ε w j m)

/-- The weighted square mode belongs to the homogeneous Dirichlet space. -/
def weightedSquareSineH10 (ε : ℝ) (w : V) (j m : ℕ) : SobolevEuclideanZero 2 1 2 G :=
  ⟨lowerSquareSine ε w j m, SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier
    (by norm_num) _ (weightedSquareSineH2_ae_eq ε w j m)
    (weightedSquareSine_contDiff (q := 1) ε w j m).continuous.continuousOn
    (fun _ hx => weightedSquareSine_zero_on_frontier ε w j m hx)⟩

/-- The homogeneous first-order Sobolev mode agrees almost everywhere with the sine formula. -/
theorem weightedSquareSineH10_ae_eq (ε : ℝ) (w : V) (j m : ℕ) :
    fn (weightedSquareSineH10 ε w j m : SobolevEuclidean 2 1 2 G)
      =ᵐ[μG] weightedSquareSine ε w j m :=
  weightedSquareSineH2_ae_eq ε w j m

/-- The physical arclength trace of the weighted square mode vanishes. -/
theorem weightedSquareSine_trace_eq_zero (ε : ℝ) (w : V) (j m : ℕ) :
    (rectangularCavity_traceFamily zero_lt_one zero_lt_one).traceL 2 (by norm_num)
      (weightedSquareSineH10 ε w j m : SobolevEuclidean 2 1 2 G) = 0 :=
  (rectangularCavity_traceFamily zero_lt_one zero_lt_one).traceL_eq_zero_of_mem_zero
    (by norm_num) (weightedSquareSineH10 ε w j m).property

/-- Each homogeneous mode is a nonzero Sobolev class. -/
theorem weightedSquareSineH10_ne_zero (ε : ℝ) (w : V) (j m : ℕ) :
    weightedSquareSineH10 ε w j m ≠ 0 := by
  intro h
  have hz : (weightedSquareSineH10 ε w j m : SobolevEuclidean 2 1 2 G) = 0 :=
    congrArg Subtype.val h
  have hf : weightedSquareSine ε w j m =ᵐ[μG] 0 := by
    have hrep := (weightedSquareSineH10_ae_eq ε w j m).symm
    rw [hz] at hrep
    exact hrep.trans (by simp [fn_zero])
  have hp := MeasureTheory.Measure.eqOn_open_of_ae_eq hf (G).isOpen
    (weightedSquareSine_contDiff (q := 1) ε w j m).continuous.continuousOn
    continuousOn_const
  let z : V := WithLp.toLp 2 ![1 / (2 * ((j : ℝ) + 1)), 1 / (2 * ((m : ℝ) + 1))]
  have hs (k : ℕ) : 1 / (2 * ((k : ℝ) + 1)) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hzG : z ∈ (G : Set V) := ⟨hs j, hs m⟩
  have harg (k : ℕ) : (((k : ℝ) + 1) * Real.pi) * (1 / (2 * ((k : ℝ) + 1))) =
      Real.pi / 2 := by
    field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
  have hv : 0 < weightedSquareSine ε w j m z := by
    dsimp only [weightedSquareSine, z, exponentialSine, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
    rw [harg j, harg m, Real.sin_pi_div_two, mul_one, mul_one]
    positivity
  exact hv.ne' (hp hzG)

local notation "μI" => volume.restrict (Ioo (0 : ℝ) 1)

set_option maxHeartbeats 1800000 in
-- Transfer the Sobolev square's volume measure to the two copies of the interval.
/-- A physical square $L^2$ function orthogonal to all weighted sine products
vanishes almost everywhere. -/
theorem weightedSquareSine_separatesL2 (ε : ℝ) (w : V)
    {f : V → ℝ} (hf : MemLp f 2 μG)
    (hortho : ∀ j m, (∫ x, f x * weightedSquareSine ε w j m x ∂μG) = 0) :
    f =ᵐ[μG] 0 := by
  let e : V ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    (MeasurableEquiv.finTwoArrow (α := ℝ))
  have hp₀ : MeasurePreserving e (volume : Measure V) (volume : Measure (ℝ × ℝ)) :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hp : MeasurePreserving e μG ((μI).prod μI) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hp₀.restrict_preimage (measurableSet_Ioo.prod measurableSet_Ioo)
  let a := w 0 / (2 * ε)
  let b := w 1 / (2 * ε)
  let E (x : V) := Real.exp (a * x 0 + b * x 1)
  have hE : MemLp E ⊤ μG := by
    let : IsFiniteMeasure μG :=
      (rectangularCavityBoundaryData zero_lt_one zero_lt_one).isFiniteMeasure_volume_restrict
    have hc : Continuous E := by
      dsimp only [E]
      exact Real.continuous_exp.comp
        ((continuous_const.mul (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).continuous).add
          (continuous_const.mul (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).continuous))
    apply MemLp.of_bound hc.aestronglyMeasurable (Real.exp (|a| + |b|))
    filter_upwards [ae_restrict_mem (G).isOpen.measurableSet] with x hx
    have h0 : x 0 ∈ Ioo (0 : ℝ) 1 := hx.1
    have h1 : x 1 ∈ Ioo (0 : ℝ) 1 := hx.2
    have hbnd (c s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : c * s ≤ |c| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_nonneg hs.1.le]
      exact mul_le_of_le_one_right (abs_nonneg _) hs.2.le
    dsimp only [E]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact add_le_add (hbnd a _ h0) (hbnd b _ h1)
  let k : ℝ × ℝ → ℝ := (fun x => E x * f x) ∘ e.symm
  have hk : MemLp k 2 ((μI).prod μI) := (hE.fun_mul hf).comp_measurePreserving (hp.symm e)
  have hc (i j : ℕ) :
      ∫ p, k p * (sinBasisUnit j p.2 * sinBasisUnit i p.1) ∂((μI).prod μI) = 0 := by
    have hi := (Measure.quasiMeasurePreserving_fst (μ := μI) (ν := μI)).ae_eq_comp
      (coeFn_sinBasisUnit i)
    have hj := (Measure.quasiMeasurePreserving_snd (μ := μI) (ν := μI)).ae_eq_comp
      (coeFn_sinBasisUnit j)
    let F (p : ℝ × ℝ) := k p * (sinUnitFun j p.2 * sinUnitFun i p.1)
    calc
      _ = ∫ p, F p ∂((μI).prod μI) := by
        apply integral_congr_ae
        filter_upwards [hi, hj] with p hpi hpj
        change sinBasisUnit i p.1 = sinUnitFun i p.1 at hpi
        change sinBasisUnit j p.2 = sinUnitFun j p.2 at hpj
        simp only [F, hpi, hpj]
      _ = ∫ x, F (e x) ∂μG := (hp.integral_comp' F).symm
      _ = 2 * (∫ x, f x * weightedSquareSine ε w i j x ∂μG) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          have hx : (e x).1 = x 0 := rfl
          have hy : (e x).2 = x 1 := rfl
          simp only [F, k, Function.comp_apply, MeasurableEquiv.symm_apply_apply,
            hx, hy, E, Real.exp_add, sinUnitFun, weightedSquareSine, exponentialSine, a, b]
          have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          linear_combination
            (Real.exp (w 0 / (2 * ε) * x 0) * Real.exp (w 1 / (2 * ε) * x 1) *
              f x * Real.sin ((((i : ℝ) + 1) * Real.pi) * x 0) *
              Real.sin ((((j : ℝ) + 1) * Real.pi) * x 1)) * hs
      _ = 0 := by rw [hortho i j, mul_zero]
  have hz := hp.quasiMeasurePreserving.ae_eq_comp
    (IntegralOperator.ae_eq_zero_of_integral_mul_basis_products hk sinBasisUnit hc)
  filter_upwards [hz] with x hx
  change k (e x) = 0 at hx
  simp only [k, Function.comp_apply, MeasurableEquiv.symm_apply_apply] at hx
  exact (mul_eq_zero.mp hx).resolve_left (Real.exp_pos _).ne'

/-- The least frequency pair in Lemma 7.6 is the first mode in both coordinate directions. -/
theorem weightedSquareSineEigenvalue_first_le {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (w : V) (j m : ℕ) :
    weightedSquareSineEigenvalue ε r w 0 0 ≤ weightedSquareSineEigenvalue ε r w j m := by
  unfold weightedSquareSineEigenvalue
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hε.le hr.le)
  have hj : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) j, sq_nonneg (j : ℝ)]
  have hm : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m : ℝ)]
  norm_num only [Nat.cast_zero, zero_add, one_pow, one_mul]
  linarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg Real.pi),
    mul_le_mul_of_nonneg_right hm (sq_nonneg Real.pi)]

open Chapter01 Chapter06
open scoped InnerProductSpace RealInnerProductSpace

local notation "H" => SobolevEuclidean 2 1 2 G
local notation "H₀" => SobolevEuclideanZero 2 1 2 G

private def unitSquareConstantWind (w : V) : Lp V ⊤ μG :=
  closureWindLp (rectangularCavityBoundaryData zero_lt_one zero_lt_one)
    (continuousOn_const (c := w))

private theorem unitSquareConstantWind_ae (w : V) :
    (unitSquareConstantWind w : V → V) =ᵐ[μG] fun _ => w :=
  coeFn_closureWindLp _ _

/-- The continuous constant-wind form on the physical homogeneous square space. -/
def squareConvectionDiffusionDirichletSesqForm (ε : ℝ) (w : V) : SesqForm ℝ H₀ :=
  (convectionDiffusionForm G ε (unitSquareConstantWind w)).restrict H₀

/-- The physical weak form for a constant wind on the homogeneous square space. -/
def squareConvectionDiffusionDirichletForm (ε : ℝ) (w : V) :
    H₀ →ₗ[ℝ] H₀ →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).comp
    (squareConvectionDiffusionDirichletSesqForm ε w).toLinearMap

private theorem squareWeakMultiplicationPairing_const (r : ℝ) (u v : H) :
    weakMultiplicationPairing G (fun _ => r) u v =
      r * inner ℝ (poissonVolumeValue u) (poissonVolumeValue v) := by
  rw [weakMultiplicationPairing, L2.inner_eq_integral_mul]
  simp only [mul_assoc, integral_const_mul]
  rfl

set_option maxHeartbeats 2100000 in
-- Extend the separated strong equation from compactly supported smooth tests to H¹₀.
/-- **Lemma 7.6** of [elman2014finite]. Each weighted sine mode is a nonzero
weak eigenfunction for the physical constant-wind Dirichlet form. -/
theorem weightedSquareSine_weakEigenpair {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (w : V) (j m : ℕ) :
    IsWeakConvectionDiffusionEigenpair (squareConvectionDiffusionDirichletForm ε w)
      (fun _ => r) (weightedSquareSineEigenvalue ε r w j m) (weightedSquareSineH10 ε w j m) := by
  refine ⟨weightedSquareSineH10_ne_zero ε w j m, ?_⟩
  intro v
  let f := weightedSquareSine ε w j m
  let u : H := weightedSquareSineH10 ε w j m
  let lam := weightedSquareSineEigenvalue ε r w j m
  let A := convectionDiffusionForm G ε (unitSquareConstantWind w)
  have hf : ContDiffOn ℝ 2 f (G : Set V) := (weightedSquareSine_contDiff ε w j m).contDiffOn
  have hf' : ContDiffOn ℝ 1 f (G : Set V) := hf.of_le (by norm_num)
  have hu : fn u =ᵐ[μG] f := weightedSquareSineH10_ae_eq ε w j m
  have he : EqOn (fun v : H => A u v)
      (fun v => lam * (r * inner ℝ (poissonVolumeValue u) (poissonVolumeValue v))) H₀ := by
    apply SobolevMultiIndexZero.eqOn_of_eqOn_testFunctions (A u).continuous
    · exact (continuous_const.inner poissonVolumeValue.continuous).const_mul r |>.const_mul lam
    rintro z ⟨φ, hz⟩
    let D (x : V) := -Δ f x
    let C (x : V) := ∑ i : Fin 2, w i * fderiv ℝ f x (EuclideanSpace.single i 1)
    have hDir : Elliptic.dirichletForm G u z = ∫ x, D x * φ x ∂μG :=
      Elliptic.dirichletForm_eq_integral_neg_laplacian_mul G hf hu hz
    have hgrad (i : Fin 2) : (weakDeriv u (MultiIndexLE.single i) : V → ℝ) =ᵐ[μG]
        fun x => fderiv ℝ f x (EuclideanSpace.single i 1) :=
      Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn G hf' hu i
    have hConv : convectionForm G (unitSquareConstantWind w) u z = ∫ x, C x * φ x ∂μG := by
      rw [convectionForm_apply]
      apply integral_congr_ae
      filter_upwards [unitSquareConstantWind_ae w, ae_all_iff.mpr hgrad, hz] with x hw hG hZ
      simp only [hw, hZ, C, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        gradFn_apply, hG, mul_comm]
    have hD : Integrable (fun x => D x * φ x) μG :=
      integrable_mul_testFunction (Elliptic.continuousOn_laplacian G hf).neg φ
    have hc : ContinuousOn C (G : Set V) := by
      apply continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
      exact (hf.continuousOn_fderiv_of_isOpen (G).isOpen (by norm_num)).clm_apply
        continuousOn_const
    have hC : Integrable (fun x => C x * φ x) μG := integrable_mul_testFunction hc φ
    change A u z = lam * (r * inner ℝ (poissonVolumeValue u) (poissonVolumeValue z))
    rw [show A u z = _ from convectionDiffusionForm_apply G ε (unitSquareConstantWind w) u z,
      hDir, hConv, ← integral_const_mul, ← integral_add (hD.const_mul ε) hC,
      L2.inner_eq_integral_mul, ← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hu, hz] with x hx₁ hx₂
    change ε * (D x * φ x) + C x * φ x = lam * (r * (fn u x * fn z x))
    rw [hx₁, hx₂]
    have h := weightedSquareSine_strongEigenpair hε.ne' hr.ne' w j m x
    change -ε * Δ f x + C x = lam * r * f x at h
    dsimp only [D]
    linear_combination (φ x) * h
  change A u v.val = lam * weakMultiplicationPairing G (fun _ => r) u v.val
  rw [squareWeakMultiplicationPairing_const]
  exact he v.property

private theorem unitSquareConstantWind_convection_neg (w : V) (u v : H) :
    convectionForm G (unitSquareConstantWind (-w)) u v =
      -convectionForm G (unitSquareConstantWind w) u v := by
  rw [convectionForm_apply, convectionForm_apply, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [unitSquareConstantWind_ae w, unitSquareConstantWind_ae (-w)] with x hx hy
  rw [hx, hy, inner_neg_left, neg_mul]

private theorem unitSquare_hasSmoothDensity : SobolevEuclidean.HasSmoothDensity 2 2 G := by
  have hc : Convex ℝ (G : Set V) :=
    ((convex_Ioo (0 : ℝ) 1).linear_preimage
      (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).toLinearMap).inter
      ((convex_Ioo (0 : ℝ) 1).linear_preimage
        (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).toLinearMap)
  have hn : (G : Set V).Nonempty := by
    refine ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), (1 / 2 : ℝ)], ?_⟩
    change (1 / 2 : ℝ) ∈ Ioo 0 1 ∧ (1 / 2 : ℝ) ∈ Ioo 0 1
    norm_num
  exact Convex.hasSmoothDensity
    (rectangularCavityBoundaryData zero_lt_one zero_lt_one).isBounded hc hn (by norm_num)

set_option maxHeartbeats 1300000 in
-- The Green formula pairs the constant wind with the homogeneous physical trace.
private theorem squareConvectionDiffusionDirichletForm_adjoint (ε : ℝ) (w : V) (u v : H₀) :
    squareConvectionDiffusionDirichletForm ε w u v =
      squareConvectionDiffusionDirichletForm ε (-w) v u := by
  let T := rectangularCavity_traceFamily zero_lt_one zero_lt_one
  have ht : poissonBoundaryTrace T (frontier (G : Set V)) v.val = 0 := by
    have hv := T.traceL_eq_zero_of_mem_zero (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) v.property
    change (Lp.monoMeasureL Measure.restrict_le_self) (T.traceL 2 (by norm_num) v.val) = 0
    rw [hv, map_zero]
  have hC : ContDiffOnClosure ℝ 1 (fun _ : V => w) (G : Set V) :=
    contDiff_const.contDiffOn.contDiffOnClosure (G).isOpen
  have hW : EuclideanSpace.div (fun _ : V => w) =ᵐ[μG] 0 :=
    Eventually.of_forall fun x => by simp [EuclideanSpace.div]
  have hs : convectionForm G (unitSquareConstantWind w) u.val v.val =
      -convectionForm G (unitSquareConstantWind w) v.val u.val :=
    convectionForm_skew T unitSquare_hasSmoothDensity continuousOn_const hC hW u.val v.val ht
  have hd : Elliptic.dirichletForm G u.val v.val = Elliptic.dirichletForm G v.val u.val := by
    simpa only [starRingEnd_apply, star_trivial] using
      Elliptic.dirichletForm_isHermitian G u.val v.val
  change convectionDiffusionForm G ε (unitSquareConstantWind w) u.val v.val =
    convectionDiffusionForm G ε (unitSquareConstantWind (-w)) v.val u.val
  rw [convectionDiffusionForm_apply, convectionDiffusionForm_apply,
    unitSquareConstantWind_convection_neg, hs, hd]

private theorem weightedSquareSineEigenvalue_neg_wind (ε r : ℝ) (w : V) (j m : ℕ) :
    weightedSquareSineEigenvalue ε r (-w) j m = weightedSquareSineEigenvalue ε r w j m := by
  simp only [weightedSquareSineEigenvalue, PiLp.neg_apply, neg_div, neg_sq]

private theorem weightedSquareSine_pairing_eq_zero_of_eigenvalue_ne {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (w : V) {μ : ℝ} (u : H₀)
    (hA : ∀ v : H₀, squareConvectionDiffusionDirichletForm ε w u v =
      μ * weakMultiplicationPairing G (fun _ => r) u.val v.val)
    (j m : ℕ) (hne : μ ≠ weightedSquareSineEigenvalue ε r w j m) :
    weakMultiplicationPairing G (fun _ => r) u.val (weightedSquareSineH10 ε (-w) j m).val = 0 := by
  let v : H₀ := weightedSquareSineH10 ε (-w) j m
  let P := weakMultiplicationPairing G (fun _ => r) u.val v.val
  have hP : weakMultiplicationPairing G (fun _ => r) v.val u.val = P := by
    dsimp only [P]
    rw [squareWeakMultiplicationPairing_const, squareWeakMultiplicationPairing_const,
      real_inner_comm]
  have hAv := (weightedSquareSine_weakEigenpair hε hr (-w) j m).2 u
  change squareConvectionDiffusionDirichletForm ε (-w) v u =
    weightedSquareSineEigenvalue ε r (-w) j m *
      weakMultiplicationPairing G (fun _ => r) v.val u.val at hAv
  rw [weightedSquareSineEigenvalue_neg_wind, hP] at hAv
  have hEq := (hA v).symm.trans
    ((squareConvectionDiffusionDirichletForm_adjoint ε w u v).trans hAv)
  have hzero : (μ - weightedSquareSineEigenvalue ε r w j m) * P = 0 := by
    rw [sub_mul, sub_eq_zero]
    exact hEq
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

private theorem weightedSquareSine_pairing_separates {r : ℝ} (hr : 0 < r) (ε : ℝ) (w : V) (u : H₀)
    (hu : ∀ j m, weakMultiplicationPairing G (fun _ => r) u.val
      (weightedSquareSineH10 ε w j m).val = 0) : u = 0 := by
  have hperp (j m : ℕ) : ∫ x, fn u.val x * weightedSquareSine ε w j m x ∂μG = 0 := by
    have h := hu j m
    rw [weakMultiplicationPairing] at h
    simp only [mul_assoc, integral_const_mul] at h
    have h' := (mul_eq_zero.mp h).resolve_left hr.ne'
    rw [← h']
    apply integral_congr_ae
    exact (weightedSquareSineH10_ae_eq ε w j m).mono fun x hx => by
      change fn u.val x * weightedSquareSine ε w j m x =
        fn u.val x * fn (weightedSquareSineH10 ε w j m).val x
      rw [hx]
  have hz := weightedSquareSine_separatesL2 ε w (SobolevMultiIndex.memLp u.val) hperp
  have hv : poissonVolumeValue u.val = 0 := Lp.eq_zero_iff_ae_eq_zero.2 hz
  have hz' : u.val = 0 := fnL_injective (by simpa using hv)
  exact Subtype.ext hz'

set_option maxHeartbeats 2300000 in
-- Test against the complete family for the adjoint problem to exclude any other eigenvalue.
/-- **Lemma 7.6** of [elman2014finite]. The full physical Dirichlet
eigenvalue set in the constant-wind square problem consists of the
weighted sine values. -/
theorem weightedSquareSine_weakEigenvalue_iff {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (w : V) (μ : ℝ) :
    (∃ u : H₀, IsWeakConvectionDiffusionEigenpair (squareConvectionDiffusionDirichletForm ε w)
      (fun _ => r) μ u) ↔ ∃ j m, μ = weightedSquareSineEigenvalue ε r w j m := by
  constructor
  · rintro ⟨u, hu, hA⟩
    by_contra hne
    apply hu (weightedSquareSine_pairing_separates hr ε (-w) u ?_)
    intro j m
    exact weightedSquareSine_pairing_eq_zero_of_eigenvalue_ne hε hr w u hA j m
      (fun he => hne ⟨j, m, he⟩)
  · rintro ⟨j, m, rfl⟩
    exact ⟨weightedSquareSineH10 ε w j m, weightedSquareSine_weakEigenpair hε hr w j m⟩

/-- **Lemma 7.6** of [elman2014finite]. The physical constant-wind Dirichlet
problem on the unit square has the weighted sine modes and exactly their
eigenvalues. The first frequency in both directions gives the minimum. -/
theorem lemma_7_6 {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (w : FlowSpace 2) :
    let A := squareConvectionDiffusionDirichletForm ε w
    (∀ j m, IsWeakConvectionDiffusionEigenpair A (fun _ => r)
      (weightedSquareSineEigenvalue ε r w j m) (weightedSquareSineH10 ε w j m)) ∧
    (∀ μ, (∃ u : H₀, IsWeakConvectionDiffusionEigenpair A (fun _ => r) μ u) ↔
      ∃ j m, μ = weightedSquareSineEigenvalue ε r w j m) ∧
    (∀ μ u, IsWeakConvectionDiffusionEigenpair A (fun _ => r) μ u →
      weightedSquareSineEigenvalue ε r w 0 0 ≤ μ) := by
  intro A
  refine ⟨weightedSquareSine_weakEigenpair hε hr w,
    weightedSquareSine_weakEigenvalue_iff hε hr w, ?_⟩
  intro μ u hu
  obtain ⟨j, m, rfl⟩ := (weightedSquareSine_weakEigenvalue_iff hε hr w μ).1 ⟨u, hu⟩
  exact weightedSquareSineEigenvalue_first_le hε hr w j m

/-- The principal weighted sine eigenvalue is positive. -/
theorem weightedSquareSineEigenvalue_first_pos {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (w : V) :
    0 < weightedSquareSineEigenvalue ε r w 0 0 := by
  unfold weightedSquareSineEigenvalue
  norm_num only [Nat.cast_zero, zero_add, one_pow, one_mul]
  positivity

/-- Every other frequency pair gives a strictly larger eigenvalue than the first mode. -/
theorem weightedSquareSineEigenvalue_first_lt {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (w : V) {j m : ℕ} (hne : (j, m) ≠ (0, 0)) :
    weightedSquareSineEigenvalue ε r w 0 0 < weightedSquareSineEigenvalue ε r w j m := by
  have hs (n : ℕ) : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]
  have hp (n : ℕ) (hn : n ≠ 0) : (1 : ℝ) < ((n : ℝ) + 1) ^ 2 := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    nlinarith only [hn', sq_nonneg (n : ℝ)]
  unfold weightedSquareSineEigenvalue
  apply mul_lt_mul_of_pos_left _ (div_pos hε hr)
  norm_num only [Nat.cast_zero, zero_add, one_pow, one_mul]
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  by_cases hj : j = 0
  · have hm : m ≠ 0 := fun hm => hne (Prod.ext hj hm)
    linarith only [mul_le_mul_of_nonneg_right (hs j) hpi.le, mul_lt_mul_of_pos_right (hp m hm) hpi]
  · linarith only [mul_lt_mul_of_pos_right (hp j hj) hpi, mul_le_mul_of_nonneg_right (hs m) hpi.le]

private theorem weightedSquareSine_first_pos (ε : ℝ) (w : V) {x : V} (hx : x ∈ (G : Set V)) :
    0 < weightedSquareSine ε w 0 0 x := by
  have hx₀ : x 0 ∈ Ioo (0 : ℝ) 1 := hx.1
  have hx₁ : x 1 ∈ Ioo (0 : ℝ) 1 := hx.2
  have hsin {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 Real.pi_pos)
  simp only [weightedSquareSine, exponentialSine, Nat.cast_zero, zero_add, one_mul]
  exact mul_pos (mul_pos (Real.exp_pos _) (hsin hx₀)) (mul_pos (Real.exp_pos _) (hsin hx₁))

/-- The left and right principal modes have a positive physical mass pairing. -/
theorem weightedSquareSine_first_pairing_pos (ε : ℝ) {r : ℝ} (hr : 0 < r) (w : V) :
    0 < weakMultiplicationPairing G (fun _ => r) (weightedSquareSineH10 ε w 0 0).val
      (weightedSquareSineH10 ε (-w) 0 0).val := by
  let f (x : V) := r * weightedSquareSine ε w 0 0 x * weightedSquareSine ε (-w) 0 0 x
  have hfPos (x : V) (hx : x ∈ (G : Set V)) : 0 < f x :=
    mul_pos (mul_pos hr (weightedSquareSine_first_pos ε w hx))
      (weightedSquareSine_first_pos ε (-w) hx)
  have hf₁ : MemLp (weightedSquareSine ε w 0 0) 2 μG :=
    MemLp.ae_eq (weightedSquareSineH10_ae_eq ε w 0 0)
      (SobolevMultiIndex.memLp (weightedSquareSineH10 ε w 0 0).val)
  have hf₂ : MemLp (weightedSquareSine ε (-w) 0 0) 2 μG :=
    MemLp.ae_eq (weightedSquareSineH10_ae_eq ε (-w) 0 0)
      (SobolevMultiIndex.memLp (weightedSquareSineH10 ε (-w) 0 0).val)
  have hfi : Integrable f μG := memLp_one_iff_integrable.1 ((hf₁.const_mul r).fun_mul hf₂)
  have he : weakMultiplicationPairing G (fun _ => r) (weightedSquareSineH10 ε w 0 0).val
      (weightedSquareSineH10 ε (-w) 0 0).val = ∫ x, f x ∂μG := by
    apply integral_congr_ae
    filter_upwards [weightedSquareSineH10_ae_eq ε w 0 0,
      weightedSquareSineH10_ae_eq ε (-w) 0 0] with x hx hy
    change r * fn (weightedSquareSineH10 ε w 0 0).val x *
      fn (weightedSquareSineH10 ε (-w) 0 0).val x = f x
    rw [hx, hy]
  rw [he, integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem (G).isOpen.measurableSet).mono fun x hx => (hfPos x hx).le) hfi]
  have hG : 0 < μG (G : Set V) := by
    rw [Measure.restrict_apply (G).isOpen.measurableSet, inter_self]
    refine IsOpen.measure_pos volume (G).isOpen ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), (1 / 2 : ℝ)], ?_⟩
    change (1 / 2 : ℝ) ∈ Ioo 0 1 ∧ (1 / 2 : ℝ) ∈ Ioo 0 1
    norm_num
  exact hG.trans_le (measure_mono fun x hx => (hfPos x hx).ne')

/-- Reversing the wind gives the left principal mode of the physical weak form. -/
theorem weightedSquareSine_first_leftEigenpair {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (w : V)
    (u : H₀) :
    squareConvectionDiffusionDirichletForm ε w u (weightedSquareSineH10 ε (-w) 0 0) =
      weightedSquareSineEigenvalue ε r w 0 0 *
        weakMultiplicationPairing G (fun _ => r) u.val (weightedSquareSineH10 ε (-w) 0 0).val := by
  rw [squareConvectionDiffusionDirichletForm_adjoint]
  have h := (weightedSquareSine_weakEigenpair hε hr (-w) 0 0).2 u
  rw [weightedSquareSineEigenvalue_neg_wind, squareWeakMultiplicationPairing_const,
    real_inner_comm] at h
  simpa only [squareWeakMultiplicationPairing_const] using h

set_option maxHeartbeats 1300000 in
-- Test the difference of two principal modes against the complete adjoint family.
/-- The first eigenvalue in Lemma 7.6 is simple in the physical weak problem. -/
theorem weightedSquareSine_first_simple {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (w : V) (u : H₀)
    (hu : ∀ v : H₀, squareConvectionDiffusionDirichletForm ε w u v =
      weightedSquareSineEigenvalue ε r w 0 0 *
        weakMultiplicationPairing G (fun _ => r) u.val v.val) :
    ∃ k : ℝ, u = k • weightedSquareSineH10 ε w 0 0 := by
  let u₀ := weightedSquareSineH10 ε w 0 0
  let v₀ := weightedSquareSineH10 ε (-w) 0 0
  let P (u v : H₀) := weakMultiplicationPairing G (fun _ => r) u.val v.val
  let k := P u v₀ / P u₀ v₀
  have hpair : 0 < P u₀ v₀ := weightedSquareSine_first_pairing_pos ε hr w
  refine ⟨k, sub_eq_zero.mp (weightedSquareSine_pairing_separates hr ε (-w) (u - k • u₀) ?_)⟩
  intro j m
  let v := weightedSquareSineH10 ε (-w) j m
  have he : P (u - k • u₀) v = P u v - k * P u₀ v := by
    dsimp only [P]
    simp only [squareWeakMultiplicationPairing_const, Submodule.coe_sub, Submodule.coe_smul,
      map_sub, map_smul, inner_sub_left, real_inner_smul_left]
    ring
  change P (u - k • u₀) v = 0
  rw [he]
  by_cases heq : (j, m) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    change P u v₀ - (P u v₀ / P u₀ v₀) * P u₀ v₀ = 0
    rw [div_mul_cancel₀ _ hpair.ne', sub_self]
  · have hne := (weightedSquareSineEigenvalue_first_lt hε hr w heq).ne
    have hP : P u v = 0 := weightedSquareSine_pairing_eq_zero_of_eigenvalue_ne hε hr w u hu j m hne
    have hP₀ : P u₀ v = 0 := weightedSquareSine_pairing_eq_zero_of_eigenvalue_ne hε hr w u₀
      (weightedSquareSine_weakEigenpair hε hr w 0 0).2 j m hne
    rw [hP, hP₀, mul_zero, sub_zero]

/-- On the homogeneous square space the energy of the constant-wind form
is exactly its diffusion energy. -/
theorem squareConvectionDiffusionDirichletSesqForm_self (ε : ℝ) (w : V) (u : H₀) :
    squareConvectionDiffusionDirichletSesqForm ε w u u = ε * gradNorm u.val ^ 2 := by
  have he := squareConvectionDiffusionDirichletForm_adjoint ε w u u
  change convectionDiffusionForm G ε (unitSquareConstantWind w) u.val u.val =
      convectionDiffusionForm G ε (unitSquareConstantWind (-w)) u.val u.val at he
  rw [convectionDiffusionForm_apply, convectionDiffusionForm_apply,
    unitSquareConstantWind_convection_neg] at he
  change convectionDiffusionForm G ε (unitSquareConstantWind w) u.val u.val = _
  rw [convectionDiffusionForm_apply, Elliptic.dirichletForm_self_eq_gradNorm_sq]
  linarith only [he]

/-- For positive diffusivity the physical constant-wind Dirichlet form is
coercive in the full Sobolev norm. -/
theorem squareConvectionDiffusionDirichletSesqForm_isCoercive {ε : ℝ} (hε : 0 < ε) (w : V) :
    (squareConvectionDiffusionDirichletSesqForm ε w).IsCoercive := by
  obtain ⟨R, hR⟩ := (rectangularCavityBoundaryData zero_lt_one zero_lt_one).isBounded.subset_ball
    (0 : V)
  let Q := max R 1
  have hQ : 0 ≤ Q := zero_le_one.trans (le_max_right R 1)
  have hΩ : (G : Set V) ⊆ Metric.ball 0 Q := hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  let C := 1 + (2 * Q) ^ 2
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨ε / C, div_pos hε hC, fun u => ?_⟩
  have hP := SobolevEuclideanZero.norm_sq_le_sum_norm_weakDeriv_single_sq hQ hΩ u
  have hgrad : gradNorm u.val ^ 2 =
      ∑ j : Fin 2, ‖weakDeriv u.val (MultiIndexLE.single j)‖ ^ 2 := by
    rw [Elliptic.gradNorm_eq_sqrt, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  change ε / C * ‖u.val‖ ^ 2 ≤ squareConvectionDiffusionDirichletSesqForm ε w u u
  rw [squareConvectionDiffusionDirichletSesqForm_self]
  change ‖u.val‖ ^ 2 ≤ C * _ at hP
  rw [← hgrad] at hP
  calc
    ε / C * ‖u.val‖ ^ 2 ≤ (ε / C) * (C * gradNorm u.val ^ 2) :=
      mul_le_mul_of_nonneg_left hP (div_nonneg hε.le hC.le)
    _ = ε * gradNorm u.val ^ 2 := by field_simp

end
end ElmanSilvesterWathen.Chapter07
