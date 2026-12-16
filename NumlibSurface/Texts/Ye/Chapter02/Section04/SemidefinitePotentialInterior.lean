/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Vec
import NumlibSurface.Texts.Ye.Chapter02.Section04.LCPPotentialInterior
import NumlibSurface.Texts.Ye.Chapter02.Section04.SemidefinitePotentialClosure
import NumlibSurface.Texts.Ye.Chapter08.Section03.Newton

/-!
# Ye, Section 2.4: Relative interior of semidefinite potential levels

Corollary 2.15(ii) of [ye1997interior] characterizes the relative interior
as the strict potential sublevel on positive definite feasible pairs.
The feasible semidefinite Newton direction with centering parameter zero
has nonzero first derivative of the potential.
-/

open Matrix Set Filter Topology
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise InnerProductSpace

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem scaledGram_isUnit_of_independent [DecidableEq m] [DecidableEq n]
    {P : SemidefiniteProgram m n} (hA : LinearIndependent ℝ P.A)
    {D : Matrix n n ℝ} (hD : D.PosDef) :
    IsUnit (semidefiniteScaledGram P D) := by
  let U := CFC.sqrt D
  have hU2 : U * U = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hU : IsUnit U := isUnit_mul_self_iff.mp (hU2.symm ▸ hD.isUnit)
  let L : Matrix n n ℝ →ₗ[ℝ] EuclideanSpace ℝ (n × n) :=
    { toFun := fun A ↦ WithLp.toLp 2 (Matrix.vec (U * A * U))
      map_add' := fun A B ↦ by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.vec_add, WithLp.toLp_add]
      map_smul' := fun t A ↦ by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.vec_smul, WithLp.toLp_smul]
        rfl }
  have hinj : Function.Injective L := by
    intro A B he
    have hv : (U * A * U).vec = (U * B * U).vec := congrArg WithLp.ofLp he
    exact hU.mul_right_inj.mp (hU.mul_left_inj.mp (Matrix.vec_inj.mp hv))
  have hgram := Matrix.posDef_gram_of_linearIndependent
    (hA.map' L (LinearMap.ker_eq_bot.mpr hinj))
  have he : Matrix.gram ℝ (L ∘ P.A) = semidefiniteScaledGram P D := by
    ext i j
    rw [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (U * P.A j * U).vec ⬝ᵥ (U * P.A i * U).vec = _
    rw [dotProduct_comm, Matrix.vec_dotProduct_vec]
    rfl
  rw [← he]
  exact hgram.isUnit

variable [DecidableEq n]

private def pspAffineFeasibleSpace (P : SemidefiniteProgram m n) :
    AffineSubspace ℝ (Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ)) where
  carrier := {p | p.1.IsHermitian ∧ p.2.2.IsHermitian ∧
    (∀ i, matrixInner (P.A i) p.1 = P.b i) ∧ (∑ i, p.2.1 i • P.A i) + p.2.2 = P.C}
  smul_vsub_vadd_mem' := by
    intro t a b c ha hb hc
    change a.1.IsHermitian ∧ a.2.2.IsHermitian ∧
      (∀ i, matrixInner (P.A i) a.1 = P.b i) ∧ (∑ i, a.2.1 i • P.A i) + a.2.2 = P.C at ha
    change b.1.IsHermitian ∧ b.2.2.IsHermitian ∧
      (∀ i, matrixInner (P.A i) b.1 = P.b i) ∧ (∑ i, b.2.1 i • P.A i) + b.2.2 = P.C at hb
    change c.1.IsHermitian ∧ c.2.2.IsHermitian ∧
      (∀ i, matrixInner (P.A i) c.1 = P.b i) ∧ (∑ i, c.2.1 i • P.A i) + c.2.2 = P.C at hc
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr
        ((ha.1.isSymm.sub hb.1.isSymm).smul t |>.add hc.1.isSymm),
      Matrix.isHermitian_iff_isSymm.mpr
        ((ha.2.1.isSymm.sub hb.2.1.isSymm).smul t |>.add hc.2.1.isSymm), ?_, ?_⟩
    · intro i
      change matrixInner (P.A i) (t • (a.1 - b.1) + c.1) = P.b i
      have he : matrixInner (P.A i) (t • (a.1 - b.1) + c.1) =
          t * (matrixInner (P.A i) a.1 - matrixInner (P.A i) b.1) + matrixInner (P.A i) c.1 := by
        simp only [matrixInner, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
          trace_add, trace_sub, trace_smul, smul_eq_mul]
      rw [he, ha.2.2.1 i, hb.2.2.1 i, hc.2.2.1 i, sub_self, mul_zero, zero_add]
    · let L : (m → ℝ) →ₗ[ℝ] Matrix n n ℝ := Fintype.linearCombination ℝ P.A
      have hL (p : Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ)) :
          L p.2.1 = ∑ i, p.2.1 i • P.A i := Fintype.linearCombination_apply _ _ _
      change L (t • (a.2.1 - b.2.1) + c.2.1) +
        (t • (a.2.2 - b.2.2) + c.2.2) = P.C
      have he : L a.2.1 + a.2.2 = L b.2.1 + b.2.2 := by
        rw [hL, hL, ha.2.2.2, hb.2.2.2]
      have hf : L c.2.1 + c.2.2 = P.C := (hL c ▸ hc.2.2.2)
      rw [map_add, map_smul, map_sub]
      calc
        _ = t • ((L a.2.1 + a.2.2) - (L b.2.1 + b.2.2)) + (L c.2.1 + c.2.2) := by module
        _ = _ := by rw [he, sub_self, smul_zero, zero_add, hf]

omit [DecidableEq n] in
private theorem posDef_ball_relative_to_hermitian {X : Matrix n n ℝ} (hX : X.PosDef) :
    ∃ r > 0, ∀ Y : Matrix n n ℝ, Y.IsHermitian → dist Y X < r → Y.PosDef := by
  classical
  let P := {Y : Matrix n n ℝ | Y.PosSemidef}
  have hspan (Y : Matrix n n ℝ) (hY : Y.IsHermitian) : Y ∈ affineSpan ℝ P := by
    obtain ⟨t, ht, hstep⟩ := hX.exists_pos_smul_add_posDef (hY.sub hX.isHermitian)
    let Z := X + t • (Y - X)
    have hZ : Z ∈ affineSpan ℝ P := subset_affineSpan ℝ P hstep.posSemidef
    have hX' : X ∈ affineSpan ℝ P := subset_affineSpan ℝ P hX.posSemidef
    have he : AffineMap.lineMap X Z t⁻¹ = Y := by
      change AffineMap.lineMap X (X + t • (Y - X)) t⁻¹ = Y
      rw [show X + t • (Y - X) = AffineMap.lineMap X Y t by
        rw [AffineMap.lineMap_apply_module', add_comm],
        AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ ht.ne', AffineMap.lineMap_apply_one]
    rw [← he]
    exact AffineMap.lineMap_mem _ hX' hZ
  obtain ⟨_, r₁, hr₁, hPSD⟩ :=
    ConvexAnalysis.mem_intrinsicInterior_iff.mp hX.mem_intrinsicInterior_posSemidef
  have hdetOpen : IsOpen {Y : Matrix n n ℝ | 0 < Y.det} :=
    isOpen_lt continuous_const continuous_id.matrix_det
  obtain ⟨r₂, hr₂, hdet⟩ := Metric.mem_nhds_iff.mp (hdetOpen.mem_nhds hX.det_pos)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun Y hY hdist ↦ ?_⟩
  have hpsd := hPSD Y (hspan Y hY) ((lt_min_iff.mp hdist).1)
  have hdet' : 0 < Y.det := hdet ((lt_min_iff.mp hdist).2)
  exact hpsd.posDef_iff_det_ne_zero.mpr hdet'.ne'

omit [Fintype m] in
private theorem continuousAt_pspPrimalDualPotential [Nonempty n] (ρ : ℝ)
    {p : Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ)} (hX : p.1.PosDef) (hS : p.2.2.PosDef) :
    ContinuousAt (fun z : Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ) ↦
      pspPrimalDualPotential ρ z.1 z.2.2) p := by
  let g : Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ) → ℝ := fun z ↦ (z.1 * z.2.2).trace
  let d : Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ) → ℝ := fun z ↦ z.1.det * z.2.2.det
  have hg : Continuous g := by
    simp only [g, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    fun_prop
  have hd : Continuous d := continuous_fst.matrix_det.mul continuous_snd.snd.matrix_det
  have hgp : 0 < g p := hX.posSemidef.trace_mul_pos_of_posDef hX.isUnit.ne_zero hS
  have hdp : 0 < d p := mul_pos hX.det_pos hS.det_pos
  have hlg := ContinuousAt.comp' (f := g) (Real.continuousAt_log hgp.ne') hg.continuousAt
  have hld := ContinuousAt.comp' (f := d) (Real.continuousAt_log hdp.ne') hd.continuousAt
  exact (continuousAt_const.mul hlg).sub hld

private theorem pspStrictSublevel_nhds [Nonempty n] {P : SemidefiniteProgram m n}
    {ρ δ : ℝ} {p : Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ)}
    (hX : p.1.PosDef) (hS : p.2.2.PosDef) (hp : pspPrimalDualPotential ρ p.1 p.2.2 < δ) :
    ∃ ε > 0, ∀ z ∈ pspAffineFeasibleSpace P, dist z p < ε → z ∈ pspPotentialLevelSet P ρ δ := by
  obtain ⟨rX, hrX, hBX⟩ := posDef_ball_relative_to_hermitian hX
  obtain ⟨rS, hrS, hBS⟩ := posDef_ball_relative_to_hermitian hS
  let U : Set (Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ)) :=
    {z | pspPrimalDualPotential ρ z.1 z.2.2 < δ}
  have hU : U ∈ 𝓝 p := (continuousAt_pspPrimalDualPotential ρ hX hS).eventually_lt
    continuousAt_const hp
  obtain ⟨rU, hrU, hBU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨min rX (min rS rU), lt_min hrX (lt_min hrS hrU), fun z hz hdist ↦ ?_⟩
  have hdistX : dist z.1 p.1 < rX := by
    have h : dist z.1 p.1 ≤ dist z p := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    exact h.trans_lt (lt_min_iff.mp hdist).1
  have hdistS : dist z.2.2 p.2.2 < rS := by
    have h1 : dist z.2.2 p.2.2 ≤ dist z.2 p.2 := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    have h2 : dist z.2 p.2 ≤ dist z p := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    exact (h1.trans h2).trans_lt (lt_min_iff.mp (lt_min_iff.mp hdist).2).1
  change z.1.IsHermitian ∧ z.2.2.IsHermitian ∧
    (∀ i, matrixInner (P.A i) z.1 = P.b i) ∧ (∑ i, z.2.1 i • P.A i) + z.2.2 = P.C at hz
  have hpot := hBU (Metric.mem_ball.mpr (lt_min_iff.mp (lt_min_iff.mp hdist).2).2)
  exact ⟨⟨hBX _ hz.1 hdistX, hz.2.2.1⟩, ⟨hBS _ hz.2.1 hdistS, hz.2.2.2⟩, hpot.le⟩

variable [Nonempty n]

private theorem pspPotential_deriv_feasibleLine {P : SemidefiniteProgram m n}
    (hA : LinearIndependent ℝ P.A)
    {p : Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ)}
    (hx : p.1 ∈ P.primalInterior) (hy : p.2 ∈ P.dualInterior) (ρ : ℝ) :
    ∃ d : SemidefiniteNewtonDirection m n,
      (∀ t : ℝ, (p.1 + t • d.primal, p.2.1 + t • d.multiplier, p.2.2 + t • d.slack) ∈
        pspAffineFeasibleSpace P) ∧
      HasDerivAt (fun t : ℝ ↦ pspPrimalDualPotential ρ (p.1 + t • d.primal)
        (p.2.2 + t • d.slack)) (-ρ) 0 := by
  classical
  let X := p.1
  let S := p.2.2
  let D := semidefiniteScaling X S
  have hX : X.PosDef := hx.1
  have hS : S.PosDef := hy.1
  obtain ⟨hD, hDSD⟩ := semidefiniteScaling_posDef_and_congruence hX hS
  change D * S * D = X at hDSD
  let d := semidefiniteNewtonDirection P X S 0
  have h := semidefiniteNewtonDirection_solves P hX hS 0 (scaledGram_isUnit_of_independent hA hD)
  change semidefiniteNewtonSystem P X S 0 d at h
  refine ⟨d, fun t ↦ semidefiniteNewtonSystem_affine_step hx hy h t, ?_⟩
  have hE : D⁻¹ * d.primal * D⁻¹ + d.slack = -S := by
    have h0 := h.2.2.1
    change D⁻¹ * d.primal * D⁻¹ + d.slack = semidefiniteNewtonResidual X S 0 at h0
    simpa only [semidefiniteNewtonResidual, zero_mul, zero_smul, zero_sub] using h0
  have hDdet := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
  have hD₁ := Matrix.mul_nonsing_inv D hDdet
  have hD₂ := Matrix.nonsing_inv_mul D hDdet
  have hcancel : D * (D⁻¹ * d.primal * D⁻¹) * D = d.primal := by
    calc
      _ = (D * D⁻¹) * d.primal * (D⁻¹ * D) := by noncomm_ring
      _ = _ := by rw [hD₁, hD₂, Matrix.one_mul, Matrix.mul_one]
  have hd : d.primal + D * d.slack * D = -X := by
    have he := congrArg (fun Z : Matrix n n ℝ ↦ D * Z * D) hE
    rwa [Matrix.mul_add, Matrix.add_mul, hcancel, Matrix.mul_neg, Matrix.neg_mul, hDSD] at he
  have hInv : D * X⁻¹ * D = S⁻¹ := by
    rw [← hDSD, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc
      _ = (D * D⁻¹) * S⁻¹ * (D⁻¹ * D) := by noncomm_ring
      _ = _ := by rw [hD₁, hD₂, Matrix.one_mul, Matrix.mul_one]
  let Q := (X * S).trace
  have hQ : 0 < Q := hX.posSemidef.trace_mul_pos_of_posDef hX.isUnit.ne_zero hS
  have htrSand (A : Matrix n n ℝ) :
      (A * (D * d.slack * D)).trace = ((D * A * D) * d.slack).trace := by
    calc
      _ = ((A * D * d.slack) * D).trace := by congr 1; noncomm_ring
      _ = _ := by rw [trace_mul_comm]; congr 1; noncomm_ring
  have hgLinear : (d.primal * S).trace + (X * d.slack).trace = -Q := by
    have h0 := congrArg (fun Z : Matrix n n ℝ ↦ (S * Z).trace) hd
    simp only [Matrix.mul_add, trace_add, Matrix.mul_neg, trace_neg] at h0
    rw [htrSand S, hDSD, trace_mul_comm S d.primal, trace_mul_comm S X] at h0
    exact h0
  have hlogLinear : (X⁻¹ * d.primal).trace + (S⁻¹ * d.slack).trace = -(Fintype.card n : ℝ) := by
    have h0 := congrArg (fun Z : Matrix n n ℝ ↦ (X⁻¹ * Z).trace) hd
    simp only [Matrix.mul_add, trace_add, Matrix.mul_neg, trace_neg] at h0
    rw [htrSand X⁻¹, hInv,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit), trace_one] at h0
    exact h0
  let X' (t : ℝ) := X + t • d.primal
  let S' (t : ℝ) := S + t • d.slack
  let gap (t : ℝ) := (X' t * S' t).trace
  let dets (t : ℝ) := (X' t).det * (S' t).det
  have hgap (t : ℝ) : gap t = Q - t * Q + t ^ 2 * (d.primal * d.slack).trace := by
    have he : gap t = Q + t * ((d.primal * S).trace + (X * d.slack).trace) +
        t ^ 2 * (d.primal * d.slack).trace := by
      simp only [gap, X', S', Q, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
      ring
    rw [he, hgLinear]
    ring
  have hQ' : HasDerivAt gap (-Q) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Q - t * Q) (-Q) 0 := by
      have h1 := (hasDerivAt_const 0 Q).sub ((hasDerivAt_id 0).mul_const Q)
      change HasDerivAt (fun t : ℝ ↦ Q - t * Q) (0 - 1 * Q) 0 at h1
      simpa only [one_mul, zero_sub] using h1
    have hquad : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (d.primal * d.slack).trace) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (d.primal * d.slack).trace
    rw [show gap = _ from funext hgap]
    have hl := hlin.add hquad
    rwa [add_zero] at hl
  have hloggap : HasDerivAt (Real.log ∘ gap) (-1) 0 := by
    have h0 : gap 0 = Q := by simp [gap, X', S', Q]
    have hder := hQ'.log (h0.trans_ne hQ.ne')
    rw [h0, neg_div, div_self hQ.ne'] at hder
    exact hder
  have hdX := hasDerivAt_det_smul_add (E := d.primal) hX.isUnit
  have hdS := hasDerivAt_det_smul_add (E := d.slack) hS.isUnit
  have hdd := hdX.mul hdS
  change HasDerivAt dets ((X.det * (X⁻¹ * d.primal).trace) * (S' 0).det +
    (X' 0).det * (S.det * (S⁻¹ * d.slack).trace)) 0 at hdd
  have hdet0 : dets 0 = X.det * S.det := by simp [dets, X', S']
  have hdet := hdd.log (hdet0.trans_ne (mul_ne_zero hX.det_pos.ne' hS.det_pos.ne'))
  have hcancel' : ((X.det * (X⁻¹ * d.primal).trace) * (S' 0).det +
      (X' 0).det * (S.det * (S⁻¹ * d.slack).trace)) / dets 0 = -(Fintype.card n : ℝ) := by
    rw [hdet0, show S' 0 = S by simp [S'], show X' 0 = X by simp [X']]
    calc
      _ = (X⁻¹ * d.primal).trace + (S⁻¹ * d.slack).trace := by
        field_simp [hX.det_pos.ne', hS.det_pos.ne']
      _ = _ := hlogLinear
  have hlogdet : HasDerivAt (Real.log ∘ dets) (-(Fintype.card n : ℝ)) 0 :=
    hcancel' ▸ hdet
  have hpot := (hloggap.const_mul ((Fintype.card n : ℝ) + ρ)).sub hlogdet
  have he : ((Fintype.card n : ℝ) + ρ) * (-1) - -(Fintype.card n : ℝ) = -ρ := by ring
  rwa [he] at hpot

/-- **Corollary 2.15(ii)** of [ye1997interior]. The relative interior of an
SDP potential level is its strict sublevel in the positive definite
feasible domain. -/
theorem corollary_2_15_ii {P : SemidefiniteProgram m n}
    (hA : LinearIndependent ℝ P.A) (hp : P.primalInterior.Nonempty) (hd : P.dualInterior.Nonempty)
    {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) :
    intrinsicInterior ℝ (pspPotentialLevelSet P ρ δ) =
      {p | p.1 ∈ P.primalInterior ∧ p.2 ∈ P.dualInterior ∧
        pspPrimalDualPotential ρ p.1 p.2.2 < δ} := by
  let S := pspPotentialLevelSet P ρ δ
  let A := pspAffineFeasibleSpace P
  have hsub : S ⊆ A :=
    fun _ h ↦ ⟨h.1.1.isHermitian, h.2.1.1.isHermitian, h.1.2, h.2.1.2⟩
  have hne : (pspPotentialLevelSet P ρ (δ - 1)).Nonempty := by
    obtain ⟨p, hp, _⟩ := corollary_2_15_iii_closure hA hp hd hρ (δ - 1)
    exact closure_nonempty_iff.mp ⟨p, hp⟩
  obtain ⟨p, hXp, hSp, hpot⟩ := hne
  have hpS : p ∈ S := ⟨hXp, hSp, hpot.trans (by linarith)⟩
  obtain ⟨r, hr, hball⟩ := pspStrictSublevel_nhds (P := P) hXp.1 hSp.1
    (hpot.trans_lt (by linarith) : pspPrimalDualPotential ρ p.1 p.2.2 < δ)
  have hspan : affineSpan ℝ S = A := affineSpan_eq_of_local_ball hsub hpS hr hball
  ext z
  constructor
  · intro hz
    have hS := intrinsicInterior_subset hz
    refine ⟨hS.1, hS.2.1, lt_of_le_of_ne hS.2.2 ?_⟩
    intro he
    obtain ⟨_, ε, hε, hnear⟩ := ConvexAnalysis.mem_intrinsicInterior_iff.mp hz
    rw [hspan] at hnear
    obtain ⟨d, hd, hderiv⟩ := pspPotential_deriv_feasibleLine hA hS.1 hS.2.1 ρ
    let f (t : ℝ) := pspPrimalDualPotential ρ (z.1 + t • d.primal) (z.2.2 + t • d.slack)
    let line (t : ℝ) := (z.1 + t • d.primal, z.2.1 + t • d.multiplier, z.2.2 + t • d.slack)
    have hline : Continuous line := by unfold line; fun_prop
    have hb : line 0 ∈ Metric.ball z ε := by
      simpa [line] using Metric.mem_ball_self (x := z) hε
    have hlocal : IsLocalMax f 0 := by
      change ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0
      filter_upwards [hline.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hb)] with t ht
      have h := (hnear (line t) (hd t) ht).2.2
      simpa only [f, line, zero_smul, add_zero, he] using h
    exact (ne_of_lt (neg_lt_zero.mpr hρ)) (hlocal.hasDerivAt_eq_zero hderiv)
  · rintro ⟨hX, hS, hpot⟩
    apply ConvexAnalysis.mem_intrinsicInterior_iff.mpr
    rw [hspan]
    exact ⟨⟨hX.1.isHermitian, hS.1.isHermitian, hX.2, hS.2⟩,
      pspStrictSublevel_nhds hX.1 hS.1 hpot⟩

end Ye
