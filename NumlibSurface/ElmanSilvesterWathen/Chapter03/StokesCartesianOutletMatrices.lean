/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesCartesianOutletEnvelope

/-! # Physical $Q_1$–$P_0$ matrices with one Cartesian outlet -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Matrix Module SobolevMultiIndex TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2
private abbrev OutletCellIndex (n : ℕ) := Fin (n + 1) × Fin (n + 1)
private abbrev OutletFreeNode (n : ℕ) := Fin (n + 1) × Fin n
private abbrev OutletVelocityIndex (n : ℕ) := Fin 2 × OutletFreeNode n

private def outletNode {n : ℕ} (i : OutletFreeNode n) : Fin (n + 2) × Fin (n + 2) :=
  (i.1.succ, i.2.succ.castSucc)

private theorem outletNode_injective (n : ℕ) : Function.Injective (@outletNode n) := by
  intro i j h
  apply Prod.ext
  · exact Fin.succ_injective _ (congrArg Prod.fst h)
  · exact Fin.succ_injective _ (Fin.castSucc_injective _ (congrArg Prod.snd h))

private def outletData {n : ℕ} (P : Fin (n + 2) → Fin (n + 2) → V)
    (x : OutletVelocityIndex n → ℝ) (a : Fin 2) (y : V) : ℝ := by
  classical
  exact ∑ i : OutletFreeNode n, if y = P (outletNode i).1 (outletNode i).2 then x (a, i) else 0

private theorem outletData_free {n : ℕ} (P : Fin (n + 2) → Fin (n + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (n + 2) => P z.1 z.2))
    (x : OutletVelocityIndex n → ℝ) (a : Fin 2) (i : OutletFreeNode n) :
    outletData P x a (P (outletNode i).1 (outletNode i).2) = x (a, i) := by
  classical
  unfold outletData
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right (fun h => hj ((outletNode_injective n (hP h)).symm))
  · simp

private theorem outletData_zero {n : ℕ} (P : Fin (n + 2) → Fin (n + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (n + 2) => P z.1 z.2))
    (x : OutletVelocityIndex n → ℝ) (a : Fin 2) (j : Fin (n + 2) × Fin (n + 2))
    (hj : j.1 = 0 ∨ j.2 = 0 ∨ j.2 = Fin.last (n + 1)) :
    outletData P x a (P j.1 j.2) = 0 := by
  unfold outletData
  refine Finset.sum_eq_zero fun i _ => ite_eq_right fun he => ?_
  have h := hP (a₁ := j) (a₂ := outletNode i) he
  rcases hj with hleft | hbottom | htop
  · have q := congrArg (fun p => p.1.val) h
    rw [hleft] at q
    simp [outletNode] at q
  · have q := congrArg (fun p => p.2.val) h
    rw [hbottom] at q
    simp [outletNode] at q
  · have q := congrArg (fun p => p.2.val) h
    rw [htop] at q
    simp only [outletNode, Fin.val_last, Fin.val_castSucc, Fin.val_succ] at q
    omega

/-- Interpolate the physical velocity with zero coefficients on the three
essential sides and arbitrary coefficients at the remaining nodes. -/
def stokesQ1CartesianOutletVelocityMap {D : Opens V} {n : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletCellIndex n)) (P : Fin (n + 2) → Fin (n + 2) → V) :
    (OutletVelocityIndex n → ℝ) →ₗ[ℝ] StokesVelocity D where
  toFun x := WithLp.toLp 2 (fun a => M.q1Interp (outletData P x a))
  map_add' x y := by
    apply PiLp.ext
    intro a
    change M.q1InterpLinear (outletData P (x + y) a) =
      M.q1InterpLinear (outletData P x a) + M.q1InterpLinear (outletData P y a)
    rw [← map_add]
    congr 1
    funext z
    unfold outletData
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  map_smul' c x := by
    apply PiLp.ext
    intro a
    change M.q1InterpLinear (outletData P (c • x) a) = c • M.q1InterpLinear (outletData P x a)
    rw [← map_smul]
    congr 1
    funext z
    unfold outletData
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp


/-- The mixed nodal velocity has zero physical trace on the fitted
essential sides when their endpoints belong to the three essential grid lines. -/
theorem stokesQ1CartesianOutletVelocityMap_mem_q1TestSpace
    {D : Opens V} {n : ℕ} (M : PoissonRectangleQ1Mesh D (OutletCellIndex n))
    (P : Fin (n + 2) → Fin (n + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (n + 2) => P z.1 z.2))
    {B : BoundaryData D} (T : B.TraceFamily) (sides : Finset (OutletCellIndex n × Fin 4))
    (hsides : ∀ e ∈ sides, ∀ a : Fin 4,
      a = PoissonRectangle.edgeStart e.2 ∨ a = PoissonRectangle.edgeEnd e.2 →
      ∃ j : Fin (n + 2) × Fin (n + 2), (M.cells e.1).vertex a = P j.1 j.2 ∧
        (j.1 = 0 ∨ j.2 = 0 ∨ j.2 = Fin.last (n + 1)))
    (x : OutletVelocityIndex n → ℝ) (b : Fin 2) :
    (stokesQ1CartesianOutletVelocityMap M P x) b ∈ M.q1TestSpace T sides := by
  let g := outletData P x b
  change M.q1Interp g ∈ M.q1TestSpace T sides
  refine ⟨M.q1Interp_mem g, ?_⟩
  change poissonBoundaryTrace T (M.essentialSides sides) (M.q1Interp g) = 0
  have hdata : M.AgreeOnSideVertices sides g 0 := by
    intro e he
    obtain ⟨j₁, eq₁, hj₁⟩ := hsides e he _ (Or.inl rfl)
    obtain ⟨j₂, eq₂, hj₂⟩ := hsides e he _ (Or.inr rfl)
    rw [eq₁, eq₂]
    exact ⟨outletData_zero P hP x b j₁ hj₁, outletData_zero P hP x b j₂ hj₂⟩
  rw [M.q1Interp_trace_eq_of_agree T sides hdata]
  change poissonBoundaryTrace T (M.essentialSides sides) (M.q1InterpLinear 0) = 0
  rw [map_zero, map_zero]

private def outletVelocityHat {D : Opens V} {n : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletCellIndex n)) (P : Fin (n + 2) → Fin (n + 2) → V)
    (a : OutletVelocityIndex n) : StokesVelocity D :=
  stokesQ1CartesianOutletVelocityMap M P (Pi.single a 1)

private theorem outletVelocityHat_sum {D : Opens V} {n : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletCellIndex n)) (P : Fin (n + 2) → Fin (n + 2) → V)
    (x : OutletVelocityIndex n → ℝ) :
    (∑ a, x a • outletVelocityHat M P a) = stokesQ1CartesianOutletVelocityMap M P x := by
  simp only [outletVelocityHat, ← map_smul, ← map_sum]
  congr 1
  funext a
  simp [Finset.sum_apply, Pi.single_apply]

/-- The actual physical mixed velocity stiffness matrix. -/
def stokesQ1P0CartesianOutletVelocity {D : Opens V} {n : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletCellIndex n)) (P : Fin (n + 2) → Fin (n + 2) → V) :
    Matrix (OutletVelocityIndex n) (OutletVelocityIndex n) ℝ :=
  SesqForm.gramMatrix (stokesVelocityForm D) (outletVelocityHat M P)

/-- The rectangular cell pressure rows paired with the actual mixed nodal velocity hats. -/
def stokesQ1P0CartesianOutletDivergence {D : Opens V} {n : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletCellIndex n)) (P : Fin (n + 2) → Fin (n + 2) → V) :
    Matrix (OutletCellIndex n) (OutletVelocityIndex n) ℝ :=
  Matrix.of fun i a =>
    stokesPressureForm D (stokesRectanglePressureBasis M i) (outletVelocityHat M P a)

/-- The physical stiffness quadratic is the sum of squared velocity gradient seminorms. -/
theorem stokesQ1P0CartesianOutletVelocity_quadratic {D : Opens V} {n : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletCellIndex n)) (P : Fin (n + 2) → Fin (n + 2) → V)
    (x : OutletVelocityIndex n → ℝ) :
    x ⬝ᵥ (stokesQ1P0CartesianOutletVelocity M P *ᵥ x) =
      ∑ a : Fin 2, gradNorm (M.q1Interp (outletData P x a)) ^ 2 := by
  rw [stokesQ1P0CartesianOutletVelocity, SesqForm.dotProduct_gramMatrix_mulVec_real,
    outletVelocityHat_sum, stokesVelocityForm_apply]
  exact Finset.sum_congr rfl fun a _ => Elliptic.dirichletForm_self_eq_gradNorm_sq D _

/-- The physical divergence matrix gives the pressure work against the mixed nodal velocity. -/
theorem stokesQ1P0CartesianOutletDivergence_work {D : Opens V} {n : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletCellIndex n)) (P : Fin (n + 2) → Fin (n + 2) → V)
    (p : OutletCellIndex n → ℝ) (x : OutletVelocityIndex n → ℝ) :
    p ⬝ᵥ (stokesQ1P0CartesianOutletDivergence M P *ᵥ x) =
      stokesPressureForm D (stokesRectanglePZeroExpansion M p)
        (stokesQ1CartesianOutletVelocityMap M P x) := by
  rw [← outletVelocityHat_sum, stokesRectanglePZeroExpansion_apply]
  simp only [stokesQ1P0CartesianOutletDivergence, dotProduct, mulVec, of_apply,
    map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun a _ => by ring


set_option maxHeartbeats 1100000 in
-- A zero-energy component is constant along each free column and has zero bottom values.
/-- The velocity stiffness is positive definite with the three essential sides
and the full free right-side velocity coordinates. -/
theorem stokesQ1P0CartesianOutletVelocity_posDef {D : Opens V} {n : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletCellIndex n))
    (P : Fin (n + 2) → Fin (n + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (n + 2) => P z.1 z.2))
    (hw : ∀ i, (M.cells i).width = (M.cells i).height)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k) :
    (stokesQ1P0CartesianOutletVelocity M P).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) ?_
  · change (stokesQ1P0CartesianOutletVelocity M P)ᵀ = stokesQ1P0CartesianOutletVelocity M P
    ext i j
    simp only [stokesQ1P0CartesianOutletVelocity, transpose_apply, SesqForm.gramMatrix_apply]
    exact stokesVelocityForm_symmetric D _ _
  · intro x hx
    rw [star_trivial, stokesQ1P0CartesianOutletVelocity_quadratic]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    intro hzero
    apply hx
    funext ai
    rcases ai with ⟨a, i, j⟩
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hzero.symm
      a (Finset.mem_univ a)
    have hcol := stokesQ1Cartesian_eastColumn_eq_of_zeroEnergy M P hw hcorner
      (outletData P x a) hz i j.succ.castSucc
    have hbot := outletData_zero P hP x a (i.succ, 0) (Or.inr (Or.inl rfl))
    rw [hbot] at hcol
    simpa only [← show (outletNode (i, j)).1 = i.succ from rfl,
      ← show (outletNode (i, j)).2 = j.succ.castSucc from rfl,
      outletData_free P hP, Pi.zero_apply] using hcol


private theorem outletData_single_away {n : ℕ} (P : Fin (n + 2) → Fin (n + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (n + 2) => P z.1 z.2))
    (ai : OutletVelocityIndex n) (b : Fin 2) (j : Fin (n + 2) × Fin (n + 2))
    (hj : j ≠ outletNode ai.2) :
    outletData P (Pi.single ai 1) b (P j.1 j.2) = 0 := by
  classical
  unfold outletData
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases he : k = ai.2
  · subst k
    exact ite_eq_right (fun h => hj (hP h))
  · have hne : (b, k) ≠ ai := fun h => he (congrArg Prod.snd h)
    rw [Pi.single_eq_of_ne hne, ite_self]

set_option maxHeartbeats 2100000 in
-- Each interior hat is also a mixed-space test and vanishes on the outlet nodes.
/-- A pressure invisible to the full right-outlet velocity space is
invisible to the physical enclosed Cartesian stencil. -/
theorem stokesQ1P0CartesianOutletDivergence_kernel_subset_enclosed
    {D : Opens V} {n : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletCellIndex n))
    (R : PoissonRectangleSideRefinement M)
    (P : Fin (n + 2) → Fin (n + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (n + 2) => P z.1 z.2))
    {h : ℝ} (hw : ∀ i, (M.cells i).width = h) (hh : ∀ i, (M.cells i).height = h)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)
    (p : OutletCellIndex n → ℝ)
    (hp : (stokesQ1P0CartesianOutletDivergence M P)ᵀ *ᵥ p = 0) :
    (stokesQ1P0SquareDivergence n h)ᵀ *ᵥ p = 0 := by
  classical
  let B := stokesQ1P0CartesianOutletDivergence M P
  rw [stokesQ1P0SquareDivergence, transpose_transpose, LinearMap.toMatrix'_mulVec]
  funext ai
  rcases ai with ⟨a, i, j⟩
  change -q1p0CartesianPressureTranspose h h p (i, j) a = 0
  let x : OutletVelocityIndex n → ℝ := Pi.single (a, (i.castSucc, j)) 1
  let g := outletData P x
  have hl (b : Fin 2) (l : Fin (n + 2)) : g b (P 0 l) = 0 :=
    outletData_zero P hP x b (0, l) (Or.inl rfl)
  have hr (b : Fin 2) (l : Fin (n + 2)) : g b (P (Fin.last (n + 1)) l) = 0 := by
    refine outletData_single_away P hP (a, (i.castSucc, j)) b (Fin.last (n + 1), l) ?_
    intro h'
    have ht := congrArg (fun q => q.1.val) h'
    simp only [outletNode, Fin.val_last, Fin.val_castSucc, Fin.val_succ] at ht
    omega
  have hy (b : Fin 2) (k : Fin (n + 2)) :
      g b (P k 0) = 0 ∧ g b (P k (Fin.last (n + 1))) = 0 :=
    ⟨outletData_zero P hP x b (k, 0) (Or.inr (Or.inl rfl)),
      outletData_zero P hP x b (k, Fin.last (n + 1)) (Or.inr (Or.inr rfl))⟩
  have hf (b : Fin 2) (k l : Fin n) :
      g b (P k.succ.castSucc l.succ.castSucc) = x (b, (k.castSucc, l)) :=
    outletData_free P hP x b (k.castSucc, l)
  have hwork : p ⬝ᵥ (B *ᵥ x) = 0 := by
    rw [← transpose_transpose B, dotProduct_transpose_mulVec, hp, dotProduct_zero]
  rw [stokesQ1P0CartesianOutletDivergence_work M P] at hwork
  change stokesPressureForm D (stokesRectanglePZeroExpansion M p)
    (WithLp.toLp 2 fun b => M.q1Interp (g b)) = 0 at hwork
  rw [stokesQ1P0CartesianPressureForm_eq_stencil M R P hw hh hcorner p g
    (fun b l => ⟨hl b l, hr b l⟩) hy] at hwork
  change (∑ k : Fin n, ∑ l : Fin n, ∑ b : Fin 2,
    q1p0CartesianPressureTranspose h h p (k, l) b *
      g b (P k.succ.castSucc l.succ.castSucc)) = 0 at hwork
  simp only [hf] at hwork
  have hsel (b : Fin 2) (k l : Fin n) :
      x (b, (k.castSucc, l)) = if b = a ∧ k = i ∧ l = j then 1 else 0 := by
    simp [x, Pi.single_apply, Prod.mk.injEq, Fin.castSucc_inj]
  have hsingle :
      (∑ k : Fin n, ∑ l : Fin n, ∑ b : Fin 2,
        q1p0CartesianPressureTranspose h h p (k, l) b * x (b, (k.castSucc, l))) =
          q1p0CartesianPressureTranspose h h p (i, j) a := by
    simp only [hsel, mul_ite, mul_zero, mul_one]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl'
        simp [hl']
      · simp
    · intro k _ hk
      simp [hk]
    · simp
  rw [hsingle] at hwork
  rw [hwork, neg_zero]


set_option maxHeartbeats 2000000 in
-- The mixed Schur Rayleigh trial is orthogonal to its exact kernel by the enclosed test inclusion.
/-- **Remark 3.31** with a whole right outlet. On the physical mixed square
grid with four equally wide column blocks, the least positive Schur
pressure eigenvalue is at most $24h$. -/
theorem remark_3_31_squareOutlet_smallestPositive
    {D : Opens V} {n m : ℕ} (hgrid : n + 1 = 4 * m) (hm : 0 < m)
    (M : PoissonRectangleQ1Mesh D (OutletCellIndex n))
    (R : PoissonRectangleSideRefinement M) (P : Fin (n + 2) → Fin (n + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (n + 2) => P z.1 z.2))
    (hw : ∀ i, (M.cells i).width = 1 / ((n : ℝ) + 1))
    (hh : ∀ i, (M.cells i).height = 1 / ((n : ℝ) + 1))
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    let A := stokesQ1P0CartesianOutletVelocity M P
    let B := stokesQ1P0CartesianOutletDivergence M P
    let S := stokesPressureSchur A B
    let Q := stokesQ1P0SquareMass n h
    ∃ μ : ℝ, IsLeast {t : ℝ | t ∈ pencilSpectrum S Q ∧ 0 < t} μ ∧ μ ≤ 24 * h := by
  let h : ℝ := 1 / ((n : ℝ) + 1)
  let A := stokesQ1P0CartesianOutletVelocity M P
  let B := stokesQ1P0CartesianOutletDivergence M P
  let S := stokesPressureSchur A B
  let Q := stokesQ1P0SquareMass n h
  have hpos : 0 < h := by positivity
  have hA : A.PosDef := stokesQ1P0CartesianOutletVelocity_posDef M P hP
    (fun i => (hw i).trans (hh i).symm) hcorner
  have hQ : Q.PosDef := Matrix.PosDef.one.smul (pow_pos hpos 2)
  have hS : S.PosSemidef := stokesPressureSchur_posSemidef hA B
  obtain ⟨p, hp, hmnorm, _, hwork⟩ :=
    stokesQ1P0CartesianOutlet_smallPressureWork hgrid hm M R P hP hw hh hcorner
  have hmass : p ⬝ᵥ (Q *ᵥ p) = 1 / 2 :=
    (stokesQ1P0SquareMass_physical M hw hh p).trans hmnorm
  have hp₀ : p ≠ 0 := by
    intro h
    rw [h, zero_dotProduct] at hmass
    norm_num at hmass
  have hg : p ∈ stokesSchurGauge S Q := by
    apply (mem_stokesSchurGauge S Q p).mpr
    intro q hq
    have ht := stokesQ1P0CartesianOutletDivergence_kernel_subset_enclosed M R P hP hw hh
      hcorner q ((stokesPressureSchur_mulVec_eq_zero_iff hA B q).mp hq)
    exact (mem_stokesSchurGauge _ Q p).mp hp q
      (by simp only [stokesPressureSchur, ← mulVec_mulVec, ht, mulVec_zero])
  let C := 24 * h * (p ⬝ᵥ (Q *ᵥ p))
  have hC : 0 ≤ C := by rw [show C = 24 * h * (1 / 2) from congrArg _ hmass]; positivity
  have hB (x : OutletVelocityIndex n → ℝ) :
      (p ⬝ᵥ (B *ᵥ x)) ^ 2 ≤ C * (x ⬝ᵥ (A *ᵥ x)) := by
    rw [stokesQ1P0CartesianOutletDivergence_work]
    change (stokesPressureForm D (stokesRectanglePZeroExpansion M p)
      (WithLp.toLp 2 fun a => M.q1Interp (outletData P x a))) ^ 2 ≤ _
    have hwork' := hwork (outletData P x)
      (fun a j => outletData_zero P hP x a (0, j) (Or.inl rfl))
      (fun a i => ⟨outletData_zero P hP x a (i, 0) (Or.inr (Or.inl rfl)),
        outletData_zero P hP x a (i, Fin.last (n + 1)) (Or.inr (Or.inr rfl))⟩)
    rw [← stokesQ1P0SquareMass_physical M hw hh p] at hwork'
    refine hwork'.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [stokesQ1P0CartesianOutletVelocity_quadratic, Fin.sum_univ_two]
    exact le_add_of_nonneg_left (sq_nonneg _)
  let g := Bᵀ *ᵥ p
  let x := A⁻¹ *ᵥ g
  have hg₀ : g ≠ 0 := by
    intro h
    have hsp : S *ᵥ p = 0 := (stokesPressureSchur_mulVec_eq_zero_iff hA B p).mpr h
    have hz := (mem_stokesSchurGauge S Q p).mp hg p hsp
    rw [hmass] at hz
    norm_num at hz
  have hnum : 0 < p ⬝ᵥ (S *ᵥ p) := by
    rw [stokesPressureSchur_quadratic A B p]
    change 0 < g ⬝ᵥ (A⁻¹ *ᵥ g)
    simpa only [star_trivial] using hA.inv.dotProduct_mulVec_pos hg₀
  have hx : A *ᵥ x = g := by
    dsimp [x]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA.isUnit), one_mulVec]
  have hratio : (p ⬝ᵥ (S *ᵥ p)) / (p ⬝ᵥ (Q *ᵥ p)) ≤ 24 * h := by
    have hb := hB x
    rw [← transpose_transpose B, dotProduct_transpose_mulVec, hx, dotProduct_comm x g] at hb
    change (g ⬝ᵥ x) ^ 2 ≤ C * (g ⬝ᵥ x) at hb
    have hquad : p ⬝ᵥ (S *ᵥ p) = g ⬝ᵥ x := stokesPressureSchur_quadratic A B p
    rw [hquad] at hnum
    rw [div_le_iff₀ (by rw [hmass]; norm_num), hquad]
    change g ⬝ᵥ x ≤ C
    apply (mul_le_mul_iff_right₀ hnum).mp
    simpa only [pow_two, mul_comm (g ⬝ᵥ x) C] using hb
  let idx : Fin (Fintype.card (OutletCellIndex n)) := ⟨0, Fintype.card_pos⟩
  let L := pencilEigenvalues hS.1 hQ idx
  have hL : L ∈ pencilSpectrum S Q := by
    rw [pencilSpectrum_eq_range_pencilEigenvalues hS.1 hQ]
    exact ⟨idx, rfl⟩
  have hmax : (p ⬝ᵥ (S *ᵥ p)) / (p ⬝ᵥ (Q *ᵥ p)) ≤ L := by
    apply (isGreatest_pencilEigenvalues hS.1 hQ idx).2
    refine ⟨ℝ ∙ p, by simpa only [idx, Nat.zero_add] using finrank_span_singleton hp₀, ?_⟩
    intro q hq hq₀
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hq
    have ht : t ≠ 0 := by rintro rfl; simp at hq₀
    simp only [star_trivial, RCLike.re_to_real, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ (mul_ne_zero ht ht)]
  obtain ⟨μ, hμ, hmin⟩ := stokesSchurGauge_leastPositive hS hQ
    ⟨L, hL, (div_pos hnum (by rw [hmass]; norm_num)).trans_le hmax⟩
  exact ⟨μ, hμ, (hmin.2 ⟨p, hg, hp₀, rfl⟩).trans hratio⟩

end

end ElmanSilvesterWathen.Chapter03
