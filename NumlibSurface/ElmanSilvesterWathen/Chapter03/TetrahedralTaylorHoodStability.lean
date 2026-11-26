/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodEnergy

/-!
# A shape-uniform estimate for the physical tetrahedral Taylor–Hood pair

The unenriched pair uses a connected free-midpoint graph on each cell.
The quadratic chord test controls a chart-weighted pressure gradient.
The volume error of the homogeneous affine averaging operator and the
continuous divergence lift then give the full pressure inf–sup bound.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Approximation.SimplexLagrange Chapter01 EuclideanSpace Filter MeasureTheory
  MvPolynomial Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 3
local notation "H" => SobolevEuclidean 3 1 2
variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)
local notation "U₀" => stokesZeroBoundaryVelocity Ω
local notation "N₁" => M.freeNodes (p1Node (d := 3))
local notation "N₂" => M.freeNodes (p2Node (d := 3))
local notation "v(" i ", " r ")" => poissonTetrahedronVertex (M.linear i) (M.origin i) r
local notation "K(" i ")" => (M.partition.cell i : Set V)
local notation "Kₒ(" i ")" => M.partition.cell i
local notation "node(" i ", " a ")" => stokesTetrahedronP2Node M i a
local notation "E(" p ")" => stokesTetrahedronChordEnergy M p
local notation "h(" i ")" => stokesTetrahedronChartScale M i
local notation "inv(" i ")" => ‖ContinuousLinearEquiv.toContinuousLinearMap
  (ContinuousLinearEquiv.symm (M.linear i))‖
local notation "Dp(" p ", " i ")" => stokesTetrahedronP1Derivative M p i
local notation "dual(" q ")" =>
  ‖ContinuousLinearMap.comp (stokesPressureForm Ω q)
    (Submodule.subtypeL (stokesTetrahedronP2Velocity M))‖

private theorem p1_cell_eval (g : V → ℝ) (i : I) (y : Fin 3 → ℝ) :
    poissonTetrahedronP1Interpolate (M.linear i) (M.origin i) g
        (M.linear i (WithLp.toLp 2 y) + M.origin i) =
      eval y ((p1Evaluation 3).symm (fun r => g (v(i, r)))).val := by
  let c (r : Fin 4) := g (v(i, r))
  let p := (p1Evaluation 3).symm c
  have he (r : Fin 4) : eval (p1Node r) p.val = c r :=
    congrFun ((p1Evaluation 3).apply_symm_apply c) r
  change (∑ r : Fin 4, eval (fun k => (M.linear i).symm
    (M.linear i (WithLp.toLp 2 y) + M.origin i - M.origin i) k) (bary r) • c r) =
      eval y p.val
  simp only [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply, WithLp.ofLp_toLp]
  rw [p1_eval_eq_nodalInterp]
  simp only [nodalInterp_apply, he]

private theorem p2_cell_exact_p1 (g : V → ℝ) (i : I) (x : V) :
    poissonTetrahedronP2Interpolate (M.linear i) (M.origin i)
      (poissonTetrahedronP1Interpolate (M.linear i) (M.origin i) g) x =
      poissonTetrahedronP1Interpolate (M.linear i) (M.origin i) g x := by
  let p := (p1Evaluation 3).symm (fun r => g (v(i, r)))
  let q : space 3 2 := ⟨p.val, (mem_restrictTotalDegree _ _ _).2
    (((mem_restrictTotalDegree _ _ _).1 p.property).trans (by decide))⟩
  let y := fun k => (M.linear i).symm (x - M.origin i) k
  have hx : M.linear i (WithLp.toLp 2 y) + M.origin i = x := by
    change M.linear i ((M.linear i).symm (x - M.origin i)) + M.origin i = x
    simp
  change (∑ a : P2Index 3, eval y (p2Shape a) •
    poissonTetrahedronP1Interpolate (M.linear i) (M.origin i) g
      (M.linear i (WithLp.toLp 2 (p2Node a)) + M.origin i)) =
    poissonTetrahedronP1Interpolate (M.linear i) (M.origin i) g x
  rw [← hx, p1_cell_eval M g i y]
  simp_rw [p1_cell_eval M g i]
  exact (p2_eval_eq_nodalInterp q y).symm

section

variable [Finite I]

/-- The exact homogeneous affine nodal space is contained in the exact
homogeneous quadratic nodal space on the same fitted mesh. -/
theorem stokesTetrahedronP1NodalSpace_le_p2NodalSpace : M.p1NodalSpace ≤ M.p2NodalSpace := by
  classical
  intro u hu
  obtain ⟨a, rfl⟩ := hu
  let g := PoissonTetrahedralMesh.tetraNodalDataL N₁ a
  let f := M.p1Interpolate g
  let a₂ (x : N₂) := f x.val
  let g₂ := PoissonTetrahedralMesh.tetraNodalDataL N₂ a₂
  refine ⟨a₂, ?_⟩
  apply Subtype.ext
  apply SobolevMultiIndex.ext_of_fn_ae_eq
  have hdisj : Disjoint N₁ (frontier (Ω : Set V)) :=
    Set.disjoint_left.2 fun _ hfree hfront => hfree.2 hfront
  have hfr : EqOn f 0 (frontier (Ω : Set V)) :=
    M.p1Interpolate_eqOn_frontier g (PoissonTetrahedralMesh.tetraNodalDataL_eqOn_zero hdisj a)
  have hnode (i : I) (e : P2Index 3) :
      g₂ (node(i, e)) =
        poissonTetrahedronP1Interpolate (M.linear i) (M.origin i) g (node(i, e)) := by
    have hc : node(i, e) ∈ closure K(i) := by
      apply (mem_poissonAffineTetrahedron_closure (M.linear i) (M.origin i) _).2
      rw [stokesTetrahedronP2Node, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
      exact poissonTetrahedronReferencePoint_mem_closure (p2Node_mem e)
    rw [← M.p1Interpolate_eqOn g i hc]
    change g₂ (node(i, e)) = f (node(i, e))
    by_cases h : node(i, e) ∈ N₂
    · exact PoissonTetrahedralMesh.tetraNodalDataL_at N₂ a₂ ⟨_, h⟩
    · have hm : node(i, e) ∈ M.nodes (p2Node (d := 3)) := ⟨(i, e), rfl⟩
      have hf : node(i, e) ∈ frontier (Ω : Set V) := by
        by_contra hn
        exact h ⟨hm, hn⟩
      rw [hfr hf]
      simp [g₂, PoissonTetrahedralMesh.tetraNodalDataL, h]
  have he : M.p2Interpolate g₂ =ᵐ[volume.restrict (Ω : Set V)] f := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hh := subset_closure hx
    rw [M.partition.closure_eq] at hh
    obtain ⟨i, hi⟩ := mem_iUnion.1 hh
    change M.p2Interpolate g₂ x = M.p1Interpolate g x
    rw [M.p2Interpolate_eqOn g₂ i hi, M.p1Interpolate_eqOn g i hi]
    refine Eq.trans ?_ (p2_cell_exact_p1 M g i x)
    unfold poissonTetrahedronP2Interpolate poissonTetrahedronNodalInterpolate
    apply Finset.sum_congr rfl
    intro e _
    let φ := eval (fun k => (M.linear i).symm (x - M.origin i) k) (p2Shape e)
    change φ • g₂ (node(i, e)) = φ •
      poissonTetrahedronP1Interpolate (M.linear i) (M.origin i) g (node(i, e))
    rw [hnode i e]
  exact (M.p2FreeExpansion_ae_eq a₂).trans (he.trans (M.p1FreeExpansion_ae_eq a).symm)

/-- The physical affine averaging map takes its values in the unenriched
conforming quadratic velocity space. -/
theorem stokesTetrahedronP1VelocityAveragingL_mem_P2 (u : U₀) :
    (stokesTetrahedronP1VelocityAveragingL M u).val ∈ stokesTetrahedronP2Velocity M := by
  have hc (k : Fin 3) := stokesTetrahedronP1NodalSpace_le_p2NodalSpace M
    (stokesTetrahedronP1VelocityAveragingL_nodal M u k)
  choose a ha using hc
  exact (mem_stokesTetrahedronP2Velocity_iff M _).2
    ⟨a, fun k => (congrArg Subtype.val (ha k)).symm⟩

end

/-- The physical chart-weighted squared broken gradient of the affine pressure. -/
def stokesTetrahedronWeightedPressureGradientSq [Fintype I] (p : V → ℝ) : ℝ :=
  ∑ i, volume.real K(i) * (h(i) ^ 2 * ‖Dp(p, i)‖ ^ 2)

local notation "W(" p ")" => stokesTetrahedronWeightedPressureGradientSq M p

variable [Fintype I]

private theorem weighted_sq_le_chord (p : V → ℝ) {σ : ℝ}
    (hs : ∀ i, h(i) * inv(i) ≤ σ) (hc : StokesTetrahedronFreeEdgeConnected M) :
    W(p) ≤ 1296 * σ ^ 2 * E(p) := by
  unfold stokesTetrahedronWeightedPressureGradientSq stokesTetrahedronChordEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_left
    (stokesTetrahedronP1Derivative_sq_le_chordEnergy M p i (hc i) (hs i))
    (show 0 ≤ volume.real K(i) from ENNReal.toReal_nonneg)).trans_eq (by
      change _ = 1296 * σ ^ 2 * (volume.real K(i) * stokesTetrahedronCellChordEnergy M p i)
      ring)

private theorem sqrt_energy_le {E D A : ℝ} (hE : 0 ≤ E) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (h : E / 5 ≤ D * (A * Real.sqrt E)) : Real.sqrt E ≤ 5 * A * D := by
  by_cases hz : E = 0
  · simp only [hz, Real.sqrt_zero]
    positivity
  have hpos := Real.sqrt_pos.2 (lt_of_le_of_ne hE (Ne.symm hz))
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = E := by rw [← pow_two, Real.sq_sqrt hE]
    _ ≤ 5 * (D * (A * Real.sqrt E)) := by linarith only [h]
    _ = _ := by ring

/-- The actual no-slip quadratic velocity dual bounds the square root of
the assembled chord energy using only the chart shape bound and coercivity. -/
theorem stokesTetrahedronChordEnergy_sqrt_le_dual {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hco : ∀ v ∈ stokesZeroBoundaryVelocity Ω,
      α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (hshape : ∀ i, h(i) * inv(i) ≤ σ)
    (p : V → ℝ) (w : H Ω)
    (hw : fn w =ᵐ[volume.restrict (Ω : Set V)] M.p1Interpolate p) :
    Real.sqrt E(p) ≤ 5 * Real.sqrt (9 * 288 ^ (2 : ℕ) * σ ^ 2 / α) * dual(weakDeriv w 0) := by
  let v := stokesTetrahedronChordTest M p
  let A := 9 * 288 ^ (2 : ℕ) * σ ^ 2 / α
  let D := (stokesPressureForm Ω (weakDeriv w 0)).comp (stokesTetrahedronP2Velocity M).subtypeL
  have hE := stokesTetrahedronChordEnergy_nonneg M p
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have ht : ‖v‖ ≤ Real.sqrt A * Real.sqrt E(p) := by
    have hh := (hco v.val (stokesTetrahedronP2Velocity_le_zeroBoundary M v.property)).trans
      (stokesTetrahedronChordTest_energy_le M p hσ hshape)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).1
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hE]
    calc
      ‖v‖ ^ 2 ≤ (9 * 288 ^ (2 : ℕ) * σ ^ 2 * E(p)) / α := (le_div_iff₀' hα).2 hh
      _ = _ := by dsimp [A]; ring
  have hd : E(p) / 5 ≤ ‖D‖ * ‖v‖ := by
    have heq : D v = -(E(p) / 5) :=
      (stokesTetrahedronChordTest_pressureForm M p w hw).trans (neg_div _ _)
    have hh := D.le_opNorm v
    change |D v| ≤ ‖D‖ * ‖v‖ at hh
    rwa [heq, abs_neg, abs_of_nonneg (div_nonneg hE (by norm_num : 0 ≤ (5 : ℝ)))] at hh
  have hp : E(p) / 5 ≤ ‖D‖ * (Real.sqrt A * Real.sqrt E(p)) :=
    hd.trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  exact sqrt_energy_le hE (norm_nonneg D) (Real.sqrt_nonneg A) hp

/-- On a fixed bounded domain, the actual no-slip quadratic velocity dual
controls the physical chart-weighted pressure gradient uniformly over the
finite shape-regular meshes with connected free edges in every cell. -/
theorem exists_stokesTetrahedronTaylorHood_weightedPressureGradient_le
    (hb : Bornology.IsBounded (Ω : Set V)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ {I' : Type*} [Fintype I'] (N : PoissonTetrahedralMesh Ω I'),
      (∀ i, stokesTetrahedronChartScale N i * ‖(N.linear i).symm.toContinuousLinearMap‖ ≤ σ) →
      StokesTetrahedronFreeEdgeConnected N →
      ∀ (p : V → ℝ) (w : H Ω),
        fn w =ᵐ[volume.restrict (Ω : Set V)] N.p1Interpolate p →
        Real.sqrt (stokesTetrahedronWeightedPressureGradientSq N p) ≤
          C * ‖(stokesPressureForm Ω (weakDeriv w 0)).comp
            (stokesTetrahedronP2Velocity N).subtypeL‖ := by
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hco⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr.le hball
  let A := 9 * 288 ^ (2 : ℕ) * σ ^ 2 / α
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨36 * σ * (5 * Real.sqrt A), by
    exact mul_pos (mul_pos (by norm_num) hσ) (mul_pos (by norm_num) (Real.sqrt_pos.2 hA)), ?_⟩
  intro I' _ N hs hc p w hw
  have hρ : (1296 : ℝ) * σ ^ 2 = (36 * σ) ^ 2 := by ring
  have he := Real.sqrt_le_sqrt (weighted_sq_le_chord N p hs hc)
  rw [hρ, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 36 * σ)] at he
  exact he.trans ((mul_le_mul_of_nonneg_left
    (stokesTetrahedronChordEnergy_sqrt_le_dual N hα hσ hco hs p w hw)
    (by positivity)).trans_eq (by ring))

local notation "z(" i ", " k ", " u ")" =>
  SobolevMultiIndex.fnL ℝ (OrthonormalBasis.toBasis (basisFun (Fin 3) ℝ)) 1 2 Kₒ(i) volume
    (stokesTetrahedronRestrictVelocityComponentL M i k u)

omit [Fintype I] in
private theorem cell_moment_abs_le (u : U₀) (p : V → ℝ) (i : I) (k : Fin 3) :
    |∫ x in K(i), Dp(p, i) (single k 1) * fn (u.val k) x| ≤
      ‖Dp(p, i)‖ * Real.sqrt (volume.real K(i)) * ‖z(i, k, u)‖ := by
  let μ := volume.restrict K(i)
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.2 ((M.bounded.subset (M.cell_le i)).measure_lt_top.ne)
  let d := Dp(p, i) (single k 1)
  let c := Lp.const (2 : ℝ≥0∞) μ d
  have hrep : (∫ x in K(i), Dp(p, i) (single k 1) * fn (u.val k) x) = ⟪c, z(i, k, u)⟫_ℝ := by
    rw [L2.inner_eq_integral_mul]
    apply integral_congr_ae
    have hz := SobolevMultiIndex.fn_restrictL (M.cell_le i) (u.val k)
    filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) d, hz] with x hx hx'
    change c x = d at hx
    change z(i, k, u) x = fn (u.val k) x at hx'
    rw [hx, hx']
  have hc : ‖c‖ ≤ ‖Dp(p, i)‖ * Real.sqrt (volume.real K(i)) := by
    have h := Lp.norm_const_le (2 : ℝ≥0∞) μ d
    have hμ : μ.real univ = volume.real K(i) := by
      rw [Measure.real, show μ univ = volume K(i) by simp [μ], ← Measure.real]
    simp only [hμ, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((Dp(p, i)).le_opNorm (single k 1) |>.trans_eq (by simp)) (Real.sqrt_nonneg _))
  rw [hrep]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

/-- The physical weak pressure row is bounded by the weighted derivative
and the dual chart-weighted cell mass norm of the velocity. -/
theorem stokesTetrahedronP1PressureForm_weighted_le (p : V → ℝ) (w : H Ω)
    (hw : fn w =ᵐ[volume.restrict (Ω : Set V)] M.p1Interpolate p)
    (u : U₀) (η : I → ℝ) (hη : ∀ i, 0 ≤ η i) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ i, stokesTetrahedronCellVelocityL2Sq M i u ≤ C * h(i) ^ 2 * η i) :
    |stokesPressureForm Ω (weakDeriv w 0) u.val| ≤
      (3 * Real.sqrt C) * Real.sqrt W(p) * Real.sqrt (∑ i, η i) := by
  let a (i : I) := Real.sqrt (volume.real K(i)) * h(i) * ‖Dp(p, i)‖
  let b (i : I) := Real.sqrt (η i)
  have hm (i : I) (k : Fin 3) : ‖z(i, k, u)‖ ≤ Real.sqrt C * h(i) * b i := by
    have hsum : ‖z(i, k, u)‖ ^ 2 ≤ stokesTetrahedronCellVelocityL2Sq M i u :=
      Finset.single_le_sum (f := fun k => ‖z(i, k, u)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (stokesTetrahedronChartScale_pos M i).le)
      (Real.sqrt_nonneg _))).1
    rw [mul_pow, mul_pow, Real.sq_sqrt hC, show (b i) ^ 2 = η i from Real.sq_sqrt (hη i)]
    exact hsum.trans (hM i)
  rw [stokesTetrahedronP1PressureForm_cell_integrals M p w hw u, abs_neg]
  calc
    _ ≤ ∑ i, |∑ k : Fin 3, ∫ x in K(i), Dp(p, i) (single k 1) * fn (u.val k) x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (3 * Real.sqrt C) * (a i * b i) := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _k : Fin 3, Real.sqrt C * (a i * b i) := by
          apply Finset.sum_le_sum
          intro k _
          exact (cell_moment_abs_le M u p i k).trans ((mul_le_mul_of_nonneg_left
            (hm i k) (by positivity)).trans_eq (by dsimp [a]; ring))
        _ = _ := by simp [nsmul_eq_mul]; ring
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc (3 * Real.sqrt C)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ha : (∑ i, a i ^ 2) = W(p) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [a, mul_pow, Real.sq_sqrt (show 0 ≤ volume.real K(i) from ENNReal.toReal_nonneg)]
        ring
      have hb : (∑ i, b i ^ 2) = ∑ i, η i :=
        Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hη i)
      simpa only [ha, hb] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b

end
end ElmanSilvesterWathen.Chapter03
