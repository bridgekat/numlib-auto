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
private abbrev OutletRectCellIndex (n ny : ℕ) := Fin (n + 1) × Fin (ny + 1)
/-- The pressure cell indices of the physical Cartesian outlet grid. -/
abbrev CartesianOutletCellIndex (n ny : ℕ) := OutletRectCellIndex n ny

private abbrev OutletRectFreeNode (n ny : ℕ) := Fin (n + 1) × Fin ny
private abbrev OutletRectVelocityIndex (n ny : ℕ) := Fin 2 × OutletRectFreeNode n ny
private abbrev OutletCellIndex (n : ℕ) := OutletRectCellIndex n n
private abbrev OutletVelocityIndex (n : ℕ) := OutletRectVelocityIndex n n

private def outletNode {n ny : ℕ} (i : OutletRectFreeNode n ny) : Fin (n + 2) × Fin (ny + 2) :=
  (i.1.succ, i.2.succ.castSucc)

private theorem outletNode_injective (n ny : ℕ) : Function.Injective (@outletNode n ny) := by
  intro i j h
  apply Prod.ext
  · exact Fin.succ_injective _ (congrArg Prod.fst h)
  · exact Fin.succ_injective _ (Fin.castSucc_injective _ (congrArg Prod.snd h))

private def outletData {n ny : ℕ} (P : Fin (n + 2) → Fin (ny + 2) → V)
    (x : OutletRectVelocityIndex n ny → ℝ) (a : Fin 2) (y : V) : ℝ := by
  classical
  exact ∑ i : OutletRectFreeNode n ny,
    if y = P (outletNode i).1 (outletNode i).2 then x (a, i) else 0

private theorem outletData_free {n ny : ℕ} (P : Fin (n + 2) → Fin (ny + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (ny + 2) => P z.1 z.2))
    (x : OutletRectVelocityIndex n ny → ℝ) (a : Fin 2) (i : OutletRectFreeNode n ny) :
    outletData P x a (P (outletNode i).1 (outletNode i).2) = x (a, i) := by
  classical
  unfold outletData
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right (fun h => hj ((outletNode_injective n ny (hP h)).symm))
  · simp

private theorem outletData_zero {n ny : ℕ} (P : Fin (n + 2) → Fin (ny + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (ny + 2) => P z.1 z.2))
    (x : OutletRectVelocityIndex n ny → ℝ) (a : Fin 2) (j : Fin (n + 2) × Fin (ny + 2))
    (hj : j.1 = 0 ∨ j.2 = 0 ∨ j.2 = Fin.last (ny + 1)) :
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
def stokesQ1CartesianOutletVelocityMap {D : Opens V} {n ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletRectCellIndex n ny)) (P : Fin (n + 2) → Fin (ny + 2) → V) :
    (OutletRectVelocityIndex n ny → ℝ) →ₗ[ℝ] StokesVelocity D where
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
    {D : Opens V} {n ny : ℕ} (M : PoissonRectangleQ1Mesh D (OutletRectCellIndex n ny))
    (P : Fin (n + 2) → Fin (ny + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (ny + 2) => P z.1 z.2))
    {B : BoundaryData D} (T : B.TraceFamily) (sides : Finset (OutletRectCellIndex n ny × Fin 4))
    (hsides : ∀ e ∈ sides, ∀ a : Fin 4,
      a = PoissonRectangle.edgeStart e.2 ∨ a = PoissonRectangle.edgeEnd e.2 →
      ∃ j : Fin (n + 2) × Fin (ny + 2), (M.cells e.1).vertex a = P j.1 j.2 ∧
        (j.1 = 0 ∨ j.2 = 0 ∨ j.2 = Fin.last (ny + 1)))
    (x : OutletRectVelocityIndex n ny → ℝ) (b : Fin 2) :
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

private def outletVelocityHat {D : Opens V} {n ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletRectCellIndex n ny)) (P : Fin (n + 2) → Fin (ny + 2) → V)
    (a : OutletRectVelocityIndex n ny) : StokesVelocity D :=
  stokesQ1CartesianOutletVelocityMap M P (Pi.single a 1)

private theorem outletVelocityHat_sum {D : Opens V} {n ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletRectCellIndex n ny)) (P : Fin (n + 2) → Fin (ny + 2) → V)
    (x : OutletRectVelocityIndex n ny → ℝ) :
    (∑ a, x a • outletVelocityHat M P a) = stokesQ1CartesianOutletVelocityMap M P x := by
  simp only [outletVelocityHat, ← map_smul, ← map_sum]
  congr 1
  funext a
  simp [Finset.sum_apply, Pi.single_apply]

/-- The actual physical mixed velocity stiffness matrix. -/
def stokesQ1P0CartesianOutletVelocity {D : Opens V} {n ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletRectCellIndex n ny)) (P : Fin (n + 2) → Fin (ny + 2) → V) :
    Matrix (OutletRectVelocityIndex n ny) (OutletRectVelocityIndex n ny) ℝ :=
  SesqForm.gramMatrix (stokesVelocityForm D) (outletVelocityHat M P)

/-- The rectangular cell pressure rows paired with the actual mixed nodal velocity hats. -/
def stokesQ1P0CartesianOutletDivergence {D : Opens V} {n ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletRectCellIndex n ny)) (P : Fin (n + 2) → Fin (ny + 2) → V) :
    Matrix (OutletRectCellIndex n ny) (OutletRectVelocityIndex n ny) ℝ :=
  Matrix.of fun i a =>
    stokesPressureForm D (stokesRectanglePressureBasis M i) (outletVelocityHat M P a)

/-- The physical stiffness quadratic is the sum of squared velocity gradient seminorms. -/
theorem stokesQ1P0CartesianOutletVelocity_quadratic {D : Opens V} {n ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletRectCellIndex n ny)) (P : Fin (n + 2) → Fin (ny + 2) → V)
    (x : OutletRectVelocityIndex n ny → ℝ) :
    x ⬝ᵥ (stokesQ1P0CartesianOutletVelocity M P *ᵥ x) =
      ∑ a : Fin 2, gradNorm (M.q1Interp (outletData P x a)) ^ 2 := by
  rw [stokesQ1P0CartesianOutletVelocity, SesqForm.dotProduct_gramMatrix_mulVec_real,
    outletVelocityHat_sum, stokesVelocityForm_apply]
  exact Finset.sum_congr rfl fun a _ => Elliptic.dirichletForm_self_eq_gradNorm_sq D _

/-- The exact local rectangle energy is bounded by its aspect factor times
the sum of squared nodal coefficients. -/
theorem rectangleQ1_cellEnergy_le_aspect_sum_sq (T : PoissonRectangle) (z : Fin 4 → ℝ) :
    z ⬝ᵥ (rectangleQ1Stiffness T *ᵥ z) ≤
      max (T.height / T.width) (T.width / T.height) * ∑ a, z a ^ 2 := by
  let x := ((z 1 - z 0) ^ 2 + (z 2 - z 3) ^ 2 + ((z 1 - z 0) + (z 2 - z 3)) ^ 2) / 6
  let y := ((z 3 - z 0) ^ 2 + (z 2 - z 1) ^ 2 + ((z 3 - z 0) + (z 2 - z 1)) ^ 2) / 6
  let ρ := max (T.height / T.width) (T.width / T.height)
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hy : 0 ≤ y := by dsimp only [y]; positivity
  have hρ : 0 ≤ ρ := (div_nonneg T.height_pos.le T.width_pos.le).trans (le_max_left _ _)
  have h := show z ⬝ᵥ (rectangleQ1Stiffness T *ᵥ z) =
      (T.height / T.width) * x + (T.width / T.height) * y by
    norm_num [x, y, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
      Chapter02.rectangleQ1Stiffness_tensor,
      Matrix.kroneckerMap_apply, Chapter02.poissonSquareCorner, symmTridiagonalToeplitz_apply',
      quadrilateralVertexIndex]
    ring
  have hxy : x + y ≤ ∑ a, z a ^ 2 := by
    dsimp only [x, y]
    simp only [Fin.sum_univ_four]
    nlinarith only [sq_nonneg (z 0 + z 1 + z 2 + z 3), sq_nonneg (z 0 - z 1 + z 2 - z 3)]
  calc
    _ = _ := h
    _ ≤ ρ * x + ρ * y :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hy)
    _ = ρ * (x + y) := (mul_add _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hxy hρ

private def outletCorner {n ny : ℕ} (c : OutletRectCellIndex n ny) (a : Fin 4) :
    Fin (n + 2) × Fin (ny + 2) :=
  ![(c.1.castSucc, c.2.castSucc), (c.1.succ, c.2.castSucc),
    (c.1.succ, c.2.succ), (c.1.castSucc, c.2.succ)] a

private theorem outletCorner_injective {n ny : ℕ} (a : Fin 4) :
    Function.Injective (fun c : OutletRectCellIndex n ny => outletCorner c a) := by
  intro c d h
  fin_cases a
  · exact Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst h))
      (Fin.castSucc_injective _ (congrArg Prod.snd h))
  · exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst h))
      (Fin.castSucc_injective _ (congrArg Prod.snd h))
  · exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst h))
      (Fin.succ_injective _ (congrArg Prod.snd h))
  · exact Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst h))
      (Fin.succ_injective _ (congrArg Prod.snd h))

private theorem outletData_vertex_sq {n ny : ℕ} (P : Fin (n + 2) → Fin (ny + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (ny + 2) => P z.1 z.2))
    (v : OutletRectVelocityIndex n ny → ℝ) (a : Fin 2) (c : Fin (n + 2) × Fin (ny + 2)) :
    outletData P v a (P c.1 c.2) ^ 2 =
      ∑ j : OutletRectFreeNode n ny, if c = outletNode j then v (a, j) ^ 2 else 0 := by
  classical
  have hn (j : OutletRectFreeNode n ny) :
      P c.1 c.2 = P (outletNode j).1 (outletNode j).2 ↔ c = outletNode j := hP.eq_iff
  simp only [outletData, hn]
  by_cases hc : ∃ j, c = outletNode j
  · obtain ⟨j, hj⟩ := hc
    have he (k : OutletRectFreeNode n ny) (hk : k ≠ j) : c ≠ outletNode k :=
      fun h => hk (outletNode_injective n ny (h.symm.trans hj))
    rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
    · simp only [hj, ite_true]
    · intro k _ hk
      rw [ite_eq_right (he k hk)]
    · simp
    · intro k _ hk
      rw [ite_eq_right (he k hk)]
    · simp
  · have hz (j : OutletRectFreeNode n ny) : c ≠ outletNode j := fun h => hc ⟨j, h⟩
    simp [hz]

set_option maxHeartbeats 1500000 in
-- Sum cell energies through the actual nodal coefficient scatter.
/-- The physical mixed Q₁ stiffness is bounded by four times the common
rectangle aspect factor in coefficient norm. -/
theorem stokesQ1P0CartesianOutletVelocity_coeffBound_rectangular {D : Opens V} {n ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletRectCellIndex n ny))
    (P : Fin (n + 2) → Fin (ny + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (ny + 2) => P z.1 z.2))
    {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy)
    (hw : ∀ i, (M.cells i).width = hx) (hh : ∀ i, (M.cells i).height = hy)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)
    (v : OutletRectVelocityIndex n ny → ℝ) :
    let ρ := max (hy / hx) (hx / hy)
    v ⬝ᵥ (stokesQ1P0CartesianOutletVelocity M P *ᵥ v) ≤ 4 * ρ * (v ⬝ᵥ v) := by
  intro ρ
  have hρ : 0 ≤ ρ := (div_nonneg hypos.le hxpos.le).trans (le_max_left _ _)
  let f (a : Fin 2) (c : OutletRectCellIndex n ny) (k : Fin 4) :=
    outletData P v a ((M.cells c).vertex k)
  have hv (c : OutletRectCellIndex n ny) (k : Fin 4) :
      (M.cells c).vertex k = P (outletCorner c k).1 (outletCorner c k).2 := by
    have h := hcorner c.1 c.2 k
    fin_cases k <;> exact h
  have hscatter (a : Fin 2) (k : Fin 4) :
      (∑ c, f a c k ^ 2) ≤ ∑ j : OutletRectFreeNode n ny, v (a, j) ^ 2 := by
    classical
    simp only [f, hv, outletData_vertex_sq P hP]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : ∃ c : OutletRectCellIndex n ny, outletCorner c k = outletNode j
    · obtain ⟨c, hc⟩ := hj
      rw [Finset.sum_eq_single c]
      · simp only [hc, ite_true, le_rfl]
      · intro d _ hd
        exact ite_eq_right (fun he => hd (outletCorner_injective k (he.trans hc.symm)))
      · simp
    · have hz (c : OutletRectCellIndex n ny) : outletCorner c k ≠ outletNode j := fun h => hj ⟨c, h⟩
      simpa only [hz, ite_false, Finset.sum_const_zero] using (sq_nonneg (v (a, j)))
  rw [stokesQ1P0CartesianOutletVelocity_quadratic]
  simp only [stokesRectangleQ1_gradNorm_sq_eq_cellEnergy_sum]
  change (∑ a : Fin 2, ∑ c, (f a c) ⬝ᵥ (rectangleQ1Stiffness (M.cells c) *ᵥ f a c)) ≤ _
  calc
    _ ≤ ∑ a : Fin 2, ∑ c, ρ * ∑ k, f a c k ^ 2 := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => ?_
      simpa only [hw c, hh c] using rectangleQ1_cellEnergy_le_aspect_sum_sq (M.cells c) (f a c)
    _ = ρ * ∑ a : Fin 2, ∑ k : Fin 4, ∑ c, f a c k ^ 2 := by
      simp only [← Finset.mul_sum]
      exact congrArg (ρ * ·) (Finset.sum_congr rfl fun a _ => Finset.sum_comm)
    _ ≤ ρ * ∑ a : Fin 2, ∑ _ : Fin 4, ∑ j : OutletRectFreeNode n ny, v (a, j) ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun k _ => hscatter a k) hρ
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
        ← Finset.mul_sum, dotProduct, Fintype.sum_prod_type, ← pow_two]
      ring

/-- The physical divergence matrix gives the pressure work against the mixed nodal velocity. -/
theorem stokesQ1P0CartesianOutletDivergence_work {D : Opens V} {n ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletRectCellIndex n ny)) (P : Fin (n + 2) → Fin (ny + 2) → V)
    (p : OutletRectCellIndex n ny → ℝ) (x : OutletRectVelocityIndex n ny → ℝ) :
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
theorem stokesQ1P0CartesianOutletVelocity_posDef_rectangular {D : Opens V} {n ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletRectCellIndex n ny))
    (P : Fin (n + 2) → Fin (ny + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (ny + 2) => P z.1 z.2))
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
    have hcol := stokesQ1Cartesian_eastColumn_eq_of_zeroEnergy_rectangular M P hcorner
      (outletData P x a) hz i j.succ.castSucc
    have hbot := outletData_zero P hP x a (i.succ, 0) (Or.inr (Or.inl rfl))
    rw [hbot] at hcol
    simpa only [← show (outletNode (i, j)).1 = i.succ from rfl,
      ← show (outletNode (i, j)).2 = j.succ.castSucc from rfl,
      outletData_free P hP, Pi.zero_apply] using hcol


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


private theorem outletData_single_away {n ny : ℕ} (P : Fin (n + 2) → Fin (ny + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (ny + 2) => P z.1 z.2))
    (ai : OutletRectVelocityIndex n ny) (b : Fin 2) (j : Fin (n + 2) × Fin (ny + 2))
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
/-- At every interior free velocity node the actual right-outlet
transpose divergence equals the physical Cartesian stencil. -/
theorem stokesQ1P0CartesianOutletDivergence_interiorRows
    {D : Opens V} {n ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletRectCellIndex n ny))
    (R : PoissonRectangleSideRefinement M)
    (P : Fin (n + 2) → Fin (ny + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (ny + 2) => P z.1 z.2))
    {hx hy : ℝ} (hw : ∀ i, (M.cells i).width = hx) (hh : ∀ i, (M.cells i).height = hy)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)
    (p : OutletRectCellIndex n ny → ℝ)
    (a : Fin 2) (i : Fin n) (j : Fin ny) :
    ((stokesQ1P0CartesianOutletDivergence M P)ᵀ *ᵥ p) (a, (i.castSucc, j)) =
      q1p0CartesianPressureTranspose hx hy p (i, j) a := by
  classical
  let B := stokesQ1P0CartesianOutletDivergence M P
  let x : OutletRectVelocityIndex n ny → ℝ := Pi.single (a, (i.castSucc, j)) 1
  let g := outletData P x
  have hl (b : Fin 2) (l : Fin (ny + 2)) : g b (P 0 l) = 0 :=
    outletData_zero P hP x b (0, l) (Or.inl rfl)
  have hr (b : Fin 2) (l : Fin (ny + 2)) : g b (P (Fin.last (n + 1)) l) = 0 := by
    refine outletData_single_away P hP (a, (i.castSucc, j)) b (Fin.last (n + 1), l) ?_
    intro h'
    have ht := congrArg (fun q => q.1.val) h'
    simp only [outletNode, Fin.val_last, Fin.val_castSucc, Fin.val_succ] at ht
    omega
  have hwall (b : Fin 2) (k : Fin (n + 2)) :
      g b (P k 0) = 0 ∧ g b (P k (Fin.last (ny + 1))) = 0 :=
    ⟨outletData_zero P hP x b (k, 0) (Or.inr (Or.inl rfl)),
      outletData_zero P hP x b (k, Fin.last (ny + 1)) (Or.inr (Or.inr rfl))⟩
  have hf (b : Fin 2) (k : Fin n) (l : Fin ny) :
      g b (P k.succ.castSucc l.succ.castSucc) = x (b, (k.castSucc, l)) :=
    outletData_free P hP x b (k.castSucc, l)
  have hwork : p ⬝ᵥ (B *ᵥ x) = (Bᵀ *ᵥ p) (a, (i.castSucc, j)) := by
    rw [← transpose_transpose B, dotProduct_transpose_mulVec]
    simp [x]
  rw [stokesQ1P0CartesianOutletDivergence_work M P] at hwork
  change stokesPressureForm D (stokesRectanglePZeroExpansion M p)
    (WithLp.toLp 2 fun b => M.q1Interp (g b)) = _ at hwork
  rw [stokesQ1P0CartesianPressureForm_eq_stencil M R P hw hh hcorner p g
    (fun b l => ⟨hl b l, hr b l⟩) hwall] at hwork
  change (∑ k : Fin n, ∑ l : Fin ny, ∑ b : Fin 2,
    q1p0CartesianPressureTranspose hx hy p (k, l) b *
      g b (P k.succ.castSucc l.succ.castSucc)) = _ at hwork
  simp only [hf] at hwork
  have hsel (b : Fin 2) (k : Fin n) (l : Fin ny) :
      x (b, (k.castSucc, l)) = if b = a ∧ k = i ∧ l = j then 1 else 0 := by
    simp [x, Pi.single_apply, Prod.mk.injEq, Fin.castSucc_inj]
  have hsingle :
      (∑ k : Fin n, ∑ l : Fin ny, ∑ b : Fin 2,
        q1p0CartesianPressureTranspose hx hy p (k, l) b * x (b, (k.castSucc, l))) =
          q1p0CartesianPressureTranspose hx hy p (i, j) a := by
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
  exact hwork.symm


/-- A pressure invisible to the full right-outlet velocity space is
invisible to the physical enclosed Cartesian stencil. -/
theorem stokesQ1P0CartesianOutletDivergence_interiorRows_eq_zero
    {D : Opens V} {n ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletRectCellIndex n ny))
    (R : PoissonRectangleSideRefinement M)
    (P : Fin (n + 2) → Fin (ny + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (ny + 2) => P z.1 z.2))
    {hx hy : ℝ} (hw : ∀ i, (M.cells i).width = hx) (hh : ∀ i, (M.cells i).height = hy)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)
    (p : OutletRectCellIndex n ny → ℝ)
    (hp : (stokesQ1P0CartesianOutletDivergence M P)ᵀ *ᵥ p = 0) :
    q1p0CartesianPressureTranspose hx hy p = 0 := by
  funext ij a
  obtain ⟨i, j⟩ := ij
  rw [← stokesQ1P0CartesianOutletDivergence_interiorRows M R P hP hw hh hcorner p a i j, hp]
  rfl


/-- A pressure invisible to the square mixed velocity is invisible
to the enclosed square stencil. -/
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
  have he := stokesQ1P0CartesianOutletDivergence_interiorRows_eq_zero
    M R P hP hw hh hcorner p hp
  rw [stokesQ1P0SquareDivergence, transpose_transpose, LinearMap.toMatrix'_mulVec]
  funext ai
  rcases ai with ⟨a, i, j⟩
  change -q1p0CartesianPressureTranspose h h p (i, j) a = 0
  rw [he, Pi.zero_apply, Pi.zero_apply, neg_zero]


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


set_option maxHeartbeats 1200000 in
-- Collect the four signed physical Q₁ side fluxes before summing cell pressure work.
private theorem rectangularMixedPressureWork_eq_corners {D : Opens V} {n ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletRectCellIndex n ny)) (R : PoissonRectangleSideRefinement M)
    (P : Fin (n + 2) → Fin (ny + 2) → V) {hx hy : ℝ}
    (hw : ∀ ij, (M.cells ij).width = hx) (hh : ∀ ij, (M.cells ij).height = hy)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)
    (p : OutletRectCellIndex n ny → ℝ) (g : Fin 2 → V → ℝ) :
    let u (a : Fin 2) (i : Fin (n + 2)) (j : Fin (ny + 2)) := g a (P i j)
    stokesPressureForm D (stokesRectanglePZeroExpansion M p)
      (WithLp.toLp 2 fun a => M.q1Interp (g a)) =
      ∑ i : Fin (n + 1), ∑ j : Fin (ny + 1), p (i, j) *
        (hy / 2 * (u 0 i.succ j.castSucc - u 0 i.castSucc j.castSucc +
          u 0 i.succ j.succ - u 0 i.castSucc j.succ) +
        hx / 2 * (u 1 i.castSucc j.succ - u 1 i.castSucc j.castSucc +
          u 1 i.succ j.succ - u 1 i.succ j.castSucc)) := by
  intro u
  let U : StokesVelocity D := WithLp.toLp 2 fun a => M.q1Interp (g a)
  have hlen (i : OutletRectCellIndex n ny) (a : Fin 4) :
      ‖(M.cells i).vertex (PoissonRectangle.edgeEnd a) -
        (M.cells i).vertex (PoissonRectangle.edgeStart a)‖ =
        poissonRectangleSideLength (M.cells i) a := by
    rw [poissonRectangle_side_chord_eq_tangent, norm_smul, Real.norm_eq_abs,
      abs_of_pos (poissonRectangleSideLength_pos _ _)]
    simp [EuclideanSpace.single]
  change stokesPressureForm D (stokesRectanglePZeroExpansion M p) U = _
  rw [stokesRectanglePZeroExpansion_apply]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    stokesRectanglePressureBasis_pressureForm_eq_cellIntegral, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  apply congrArg (fun z : ℝ => p (i, j) * z)
  unfold U
  rw [stokesRectangleQ1_integral_divergence_eq_nodalFlux M R (i, j) g]
  simp only [hlen]
  norm_num [Fin.sum_univ_succ, poissonRectangleSideNormalSign, poissonRectangleSideLength,
    poissonRectangleSideTangent, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
    hcorner, hw, hh, u, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  ring

private theorem outletData_rightHat {n ny : ℕ} (P : Fin (n + 2) → Fin (ny + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (ny + 2) => P z.1 z.2))
    (a b : Fin 2) (t : Fin ny) (i : Fin (n + 2)) (j : Fin (ny + 2)) :
    outletData P (Pi.single (a, (Fin.last n, t)) 1) b (P i j) =
      if b = a ∧ i = Fin.last (n + 1) ∧ j = t.succ.castSucc then 1 else 0 := by
  classical
  unfold outletData
  rw [Finset.sum_eq_single (Fin.last n, t)]
  · have hcoord : P i j = P (outletNode (Fin.last n, t)).1 (outletNode (Fin.last n, t)).2 ↔
        i = Fin.last (n + 1) ∧ j = t.succ.castSucc := by
      change P i j = P (Fin.last n).succ t.succ.castSucc ↔ _
      rw [Fin.succ_last]
      exact (hP.eq_iff (a := (i, j)) (b := (Fin.last (n + 1), t.succ.castSucc))).trans
        (Prod.mk.injEq _ _ _ _).to_iff
    simp only [hcoord, Pi.single_apply, Prod.mk.injEq, and_true]
    by_cases hb : b = a <;> simp [hb]
  · intro k _ hk
    simp [Pi.single_eq_of_ne (fun h : (b, k) = (a, (Fin.last n, t)) => hk (congrArg Prod.snd h))]
  · simp


set_option maxHeartbeats 2100000 in
-- The physical right hat receives contributions only from the two cells sharing that node.
/-- The two pressure transpose rows at each free right-outlet vertex are
the average of the two adjacent pressures in the normal component and
their signed jump in the tangential component. -/
theorem stokesQ1P0CartesianOutletDivergence_rightRows
    {D : Opens V} {n ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletRectCellIndex n ny)) (R : PoissonRectangleSideRefinement M)
    (P : Fin (n + 2) → Fin (ny + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (ny + 2) => P z.1 z.2))
    {hx hy : ℝ} (hw : ∀ i, (M.cells i).width = hx) (hh : ∀ i, (M.cells i).height = hy)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)
    (p : OutletRectCellIndex n ny → ℝ) (a : Fin 2) (t : Fin ny) :
    ((stokesQ1P0CartesianOutletDivergence M P)ᵀ *ᵥ p) (a, (Fin.last n, t)) =
      if a = 0 then hy / 2 * (p (Fin.last n, t.castSucc) + p (Fin.last n, t.succ))
        else hx / 2 * (p (Fin.last n, t.castSucc) - p (Fin.last n, t.succ)) := by
  classical
  let B := stokesQ1P0CartesianOutletDivergence M P
  let x : OutletRectVelocityIndex n ny → ℝ := Pi.single (a, (Fin.last n, t)) 1
  have hwork : p ⬝ᵥ (B *ᵥ x) = (Bᵀ *ᵥ p) (a, (Fin.last n, t)) := by
    rw [← transpose_transpose B, dotProduct_transpose_mulVec]
    simp [x]
  rw [← hwork, stokesQ1P0CartesianOutletDivergence_work]
  change stokesPressureForm D (stokesRectanglePZeroExpansion M p)
    (WithLp.toLp 2 fun b => M.q1Interp (outletData P x b)) = _
  rw [rectangularMixedPressureWork_eq_corners M R P hw hh hcorner]
  dsimp only [x]
  have hl (i : Fin (n + 1)) : i.castSucc ≠ Fin.last (n + 1) := by
    intro h
    have ha := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_last] at ha
    omega
  have hr (i : Fin (n + 1)) : i.succ = Fin.last (n + 1) ↔ i = Fin.last n := by
    rw [← Fin.succ_last, Fin.succ_inj]
  have hb (j : Fin (ny + 1)) : j.castSucc = t.succ.castSucc ↔ j = t.succ := Fin.castSucc_inj
  have ht (j : Fin (ny + 1)) : j.succ = t.succ.castSucc ↔ j = t.castSucc := by
    rw [← show t.castSucc.succ = t.succ.castSucc from Fin.ext rfl, Fin.succ_inj]
  simp only [outletData_rightHat P hP, hl, hr, hb, ht, false_and, and_false, ite_false,
    sub_zero, zero_add]
  rw [Finset.sum_eq_single (Fin.last n)]
  · fin_cases a
    · simp [Finset.sum_add_distrib, mul_add, mul_ite]
      ring
    · simp [Finset.sum_sub_distrib, mul_sub, mul_ite]
      ring
  · intro i _ hi
    simp [hi]
  · simp


set_option maxHeartbeats 1700000 in
-- Use the two outlet components to eliminate the two enclosed null modes separately.
/-- A free whole right side eliminates both the constant and checkerboard
kernel modes, so the physical pressure transpose is injective. -/
theorem stokesQ1P0CartesianOutletDivergence_transpose_injective_rectangular
    {D : Opens V} {n ny : ℕ} (hn : n ≠ 0) (hny : ny ≠ 0)
    (M : PoissonRectangleQ1Mesh D (OutletRectCellIndex n ny)) (R : PoissonRectangleSideRefinement M)
    (P : Fin (n + 2) → Fin (ny + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (ny + 2) => P z.1 z.2))
    {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy)
    (hw : ∀ i, (M.cells i).width = hx) (hh : ∀ i, (M.cells i).height = hy)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k) :
    Function.Injective (stokesQ1P0CartesianOutletDivergence M P)ᵀ.mulVec := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hny
  let n := r + 1
  let ny := s + 1
  let B := stokesQ1P0CartesianOutletDivergence M P
  change Function.Injective Bᵀ.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro p hp
  change Bᵀ *ᵥ p = 0 at hp
  have ht := stokesQ1P0CartesianOutletDivergence_interiorRows_eq_zero M R P hP hw hh hcorner p hp
  let c := q1p0CartesianCheckerboard n ny
  let α := (p (0, 0) + p (1, 0)) / 2
  let β := (p (0, 0) - p (1, 0)) / 2
  have hkernel (i : Fin (n + 1)) (j : Fin (ny + 1)) : p (i, j) = α + β * c (i, j) :=
    (q1p0CartesianPressureTranspose_kernel (nx := r) (ny := s) hxpos.ne' hypos.ne' p).mp ht i j
  have h0 := stokesQ1P0CartesianOutletDivergence_rightRows M R P hP hw hh hcorner p 0 0
  have h1 := stokesQ1P0CartesianOutletDivergence_rightRows M R P hP hw hh hcorner p 1 0
  change (Bᵀ *ᵥ p) (0, (Fin.last n, 0)) = _ at h0
  change (Bᵀ *ᵥ p) (1, (Fin.last n, 0)) = _ at h1
  rw [hp, Pi.zero_apply] at h0 h1
  rw [ite_eq_left rfl] at h0
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at h1
  have ha : (0 : Fin ny).castSucc = (0 : Fin (ny + 1)) := rfl
  have hb : (0 : Fin ny).succ = (1 : Fin (ny + 1)) := Fin.ext rfl
  rw [ha, hb, hkernel (Fin.last n) 0, hkernel (Fin.last n) 1] at h0 h1
  have hc : c (Fin.last n, 1) = -c (Fin.last n, 0) := by
    have hlt : 1 < ny + 1 := by dsimp [ny]; omega
    simp [c, q1p0CartesianCheckerboard, n, Fin.val_last, Nat.mod_eq_of_lt hlt, pow_succ]
  rw [hc] at h0 h1
  have hz0 := (mul_eq_zero.mp h0.symm).resolve_left (show hy / 2 ≠ 0 by positivity)
  have hz1 := (mul_eq_zero.mp h1.symm).resolve_left (show hx / 2 ≠ 0 by positivity)
  have ha0 : α = 0 := by linarith only [hz0]
  have hb0 : β = 0 := by
    have hh' : β * c (Fin.last n, 0) = 0 := by linarith only [hz1]
    exact (mul_eq_zero.mp hh').resolve_right (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))
  funext ij
  rw [hkernel ij.1 ij.2, ha0, hb0, zero_mul, add_zero, Pi.zero_apply]

/-- The square specialization of full pressure rank at the fitted right outlet. -/
theorem stokesQ1P0CartesianOutletDivergence_transpose_injective
    {D : Opens V} {n : ℕ} (hn : n ≠ 0)
    (M : PoissonRectangleQ1Mesh D (OutletCellIndex n)) (R : PoissonRectangleSideRefinement M)
    (P : Fin (n + 2) → Fin (n + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (n + 2) => P z.1 z.2))
    {h : ℝ} (hpos : 0 < h) (hw : ∀ i, (M.cells i).width = h)
    (hh : ∀ i, (M.cells i).height = h)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k) :
    Function.Injective (stokesQ1P0CartesianOutletDivergence M P)ᵀ.mulVec := by
  exact stokesQ1P0CartesianOutletDivergence_transpose_injective_rectangular
    hn hn M R P hP hpos hpos hw hh hcorner

/-- The fully assembled pressure Schur factor is positive definite on
all physical cell coordinates on a fitted congruent rectangular grid with a free right side. -/
theorem stokesQ1P0CartesianOutletSchur_posDef_rectangular
    {D : Opens V} {n ny : ℕ} (hn : n ≠ 0) (hny : ny ≠ 0)
    (M : PoissonRectangleQ1Mesh D (OutletRectCellIndex n ny)) (R : PoissonRectangleSideRefinement M)
    (P : Fin (n + 2) → Fin (ny + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (ny + 2) => P z.1 z.2))
    {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy)
    (hw : ∀ i, (M.cells i).width = hx) (hh : ∀ i, (M.cells i).height = hy)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k) :
    (stokesPressureSchur (stokesQ1P0CartesianOutletVelocity M P)
      (stokesQ1P0CartesianOutletDivergence M P)).PosDef := by
  have hA := stokesQ1P0CartesianOutletVelocity_posDef_rectangular M P hP hcorner
  have hB := stokesQ1P0CartesianOutletDivergence_transpose_injective_rectangular
    hn hny M R P hP hxpos hypos hw hh hcorner
  simpa only [stokesPressureSchur, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    using hA.inv.conjTranspose_mul_mul_same hB


/-- The square specialization of pressure Schur positivity at the fitted right outlet. -/
theorem stokesQ1P0CartesianOutletSchur_posDef
    {D : Opens V} {n : ℕ} (hn : n ≠ 0)
    (M : PoissonRectangleQ1Mesh D (OutletCellIndex n)) (R : PoissonRectangleSideRefinement M)
    (P : Fin (n + 2) → Fin (n + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (n + 2) => P z.1 z.2))
    {h : ℝ} (hpos : 0 < h) (hw : ∀ i, (M.cells i).width = h)
    (hh : ∀ i, (M.cells i).height = h)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k) :
    (stokesPressureSchur (stokesQ1P0CartesianOutletVelocity M P)
      (stokesQ1P0CartesianOutletDivergence M P)).PosDef := by
  exact stokesQ1P0CartesianOutletSchur_posDef_rectangular
    hn hn M R P hP hpos hpos hw hh hcorner


set_option maxHeartbeats 1600000 in
-- Test the physical mixed work bound with the inverse-stiffness Schur velocity.
/-- The mixed Schur quadratic of an outlet-supported checkerboard envelope
is controlled by the squared column jumps times the area of a grid column. -/
theorem stokesQ1P0CartesianOutletEnvelope_schur_le_rectangular
    {D : Opens V} {n ny : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletRectCellIndex n ny)) (R : PoissonRectangleSideRefinement M)
    (P : Fin (n + 2) → Fin (ny + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (ny + 2) => P z.1 z.2))
    {hx hy : ℝ} (hxpos : 0 < hx) (hypos : 0 < hy)
    (hw : ∀ i, (M.cells i).width = hx) (hh : ∀ i, (M.cells i).height = hy)
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)
    (f : Fin (n + 1) → ℝ) (hf : f (Fin.last n) = 0) :
    let p := q1p0CartesianColumnEnvelopePressure (ny := ny) f
    let S := stokesPressureSchur (stokesQ1P0CartesianOutletVelocity M P)
      (stokesQ1P0CartesianOutletDivergence M P)
    p ⬝ᵥ (S *ᵥ p) ≤ ((3 / 2 : ℝ) * (hx * hy * ((ny : ℝ) + 1))) *
      ∑ i : Fin n, (f i.castSucc - f i.succ) ^ 2 := by
  let A := stokesQ1P0CartesianOutletVelocity M P
  let B := stokesQ1P0CartesianOutletDivergence M P
  let S := stokesPressureSchur A B
  let p := q1p0CartesianColumnEnvelopePressure (ny := ny) f
  let C := ((3 / 2 : ℝ) * (hx * hy * ((ny : ℝ) + 1))) *
    ∑ i : Fin n, (f i.castSucc - f i.succ) ^ 2
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hA : A.PosDef := stokesQ1P0CartesianOutletVelocity_posDef_rectangular M P hP hcorner
  have hB (x : OutletRectVelocityIndex n ny → ℝ) :
      (p ⬝ᵥ (B *ᵥ x)) ^ 2 ≤ C * (x ⬝ᵥ (A *ᵥ x)) := by
    rw [stokesQ1P0CartesianOutletDivergence_work]
    change (stokesPressureForm D (stokesRectanglePZeroExpansion M p)
      (WithLp.toLp 2 fun a => M.q1Interp (outletData P x a))) ^ 2 ≤ _
    have hw' := stokesQ1P0CartesianOutletEnvelope_work_sq_le_rectangular M R P hP
      hxpos hypos hw hh hcorner f hf
      (outletData P x)
      (fun a j => outletData_zero P hP x a (0, j) (Or.inl rfl))
      (fun a i => ⟨outletData_zero P hP x a (i, 0) (Or.inr (Or.inl rfl)),
        outletData_zero P hP x a (i, Fin.last (ny + 1)) (Or.inr (Or.inr rfl))⟩)
    refine hw'.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [stokesQ1P0CartesianOutletVelocity_quadratic, Fin.sum_univ_two]
    exact le_add_of_nonneg_left (sq_nonneg _)
  let g := Bᵀ *ᵥ p
  let x := A⁻¹ *ᵥ g
  have hquad : p ⬝ᵥ (S *ᵥ p) = g ⬝ᵥ x := stokesPressureSchur_quadratic A B p
  change p ⬝ᵥ (S *ᵥ p) ≤ C
  rw [hquad]
  by_cases hg : g = 0
  · rw [hg, zero_dotProduct]
    exact hC
  have hpos : 0 < g ⬝ᵥ x := by simpa only [star_trivial] using hA.inv.dotProduct_mulVec_pos hg
  have hx : A *ᵥ x = g := by
    dsimp [x]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA.isUnit), one_mulVec]
  have hb := hB x
  rw [← transpose_transpose B, dotProduct_transpose_mulVec, hx, dotProduct_comm x g] at hb
  change (g ⬝ᵥ x) ^ 2 ≤ C * (g ⬝ᵥ x) at hb
  apply (mul_le_mul_iff_right₀ hpos).mp
  simpa only [pow_two, mul_comm (g ⬝ᵥ x) C] using hb

/-- The physical Schur energy uses the common mesh width on the unit square. -/
theorem stokesQ1P0CartesianOutletEnvelope_schur_le
    {D : Opens V} {n : ℕ}
    (M : PoissonRectangleQ1Mesh D (OutletCellIndex n)) (R : PoissonRectangleSideRefinement M)
    (P : Fin (n + 2) → Fin (n + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (n + 2) => P z.1 z.2))
    (hw : ∀ i, (M.cells i).width = 1 / ((n : ℝ) + 1))
    (hh : ∀ i, (M.cells i).height = 1 / ((n : ℝ) + 1))
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)
    (f : Fin (n + 1) → ℝ) (hf : f (Fin.last n) = 0) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    let p := q1p0SquareEnvelopePressure f
    let S := stokesPressureSchur (stokesQ1P0CartesianOutletVelocity M P)
      (stokesQ1P0CartesianOutletDivergence M P)
    p ⬝ᵥ (S *ᵥ p) ≤ ((3 / 2 : ℝ) * h) * ∑ i : Fin n, (f i.castSucc - f i.succ) ^ 2 := by
  let h : ℝ := 1 / ((n : ℝ) + 1)
  have hpos : 0 < h := by positivity
  have hwidth : h * ((n : ℝ) + 1) = 1 := div_mul_cancel₀ 1 (by positivity)
  have hcoef : h * h * ((n : ℝ) + 1) = h := by rw [mul_assoc, hwidth, mul_one]
  have hrect := stokesQ1P0CartesianOutletEnvelope_schur_le_rectangular
    M R P hP hpos hpos hw hh hcorner f hf
  rw [hcoef] at hrect
  exact hrect

set_option maxHeartbeats 2500000 in
-- Map the mean-zero envelope space into the full-rank physical mixed pencil.
/-- The lowest eigenvalues of the physical whole-right-outlet pressure pencil
are bounded by the squared jump-to-mass ratio of a trial envelope subspace. -/
theorem q1p0SquareOutlet_envelope_minmax
    {D : Opens V} {n : ℕ} (he : Even (n + 1))
    (M : PoissonRectangleQ1Mesh D (OutletCellIndex n)) (R : PoissonRectangleSideRefinement M)
    (P : Fin (n + 2) → Fin (n + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (n + 2) => P z.1 z.2))
    (hw : ∀ i, (M.cells i).width = 1 / ((n : ℝ) + 1))
    (hh : ∀ i, (M.cells i).height = 1 / ((n : ℝ) + 1))
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k)
    (E : Submodule ℝ (Fin (n + 1) → ℝ)) (hdim₀ : 0 < Module.finrank ℝ E) {J : ℝ}
    (henv : ∀ f ∈ E, f (Fin.last n) = 0 ∧ (∑ i, f i) = 0 ∧
      (∑ i : Fin n, (f i.castSucc - f i.succ) ^ 2) ≤ J * ∑ i, (f i) ^ 2) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    have hs := stokesQ1P0CartesianOutletSchur_posDef
      (by obtain ⟨m, h⟩ := he; omega : n ≠ 0) M R P hP (by positivity : 0 < h) hw hh hcorner
    have hq : (stokesQ1P0SquareMass n h).PosDef := Matrix.PosDef.one.smul (by positivity)
    ∃ i : Fin (Fintype.card (OutletCellIndex n)),
      i.val + Module.finrank ℝ E = Fintype.card (OutletCellIndex n) ∧
      0 < pencilEigenvalues hs.1 hq i ∧ pencilEigenvalues hs.1 hq i ≤ (3 / 2 : ℝ) * J := by
  intro h hS hQ
  let A := stokesQ1P0CartesianOutletVelocity M P
  let B := stokesQ1P0CartesianOutletDivergence M P
  let S := stokesPressureSchur A B
  let Q := stokesQ1P0SquareMass n h
  have hpos : 0 < h := by positivity
  let L := q1p0SquareEnvelopeLinear n
  let U := E.map L
  let e := Submodule.equivMapOfInjective L (q1p0SquareEnvelopeLinear_injective n) E
  have hdim : Module.finrank ℝ U = Module.finrank ℝ E := e.finrank_eq.symm
  have hcard : Module.finrank ℝ E ≤ Fintype.card (OutletCellIndex n) := by
    have hle := Submodule.finrank_le U
    rw [hdim] at hle
    simpa [Module.finrank_pi_fintype] using hle
  let i : Fin (Fintype.card (OutletCellIndex n)) :=
    ⟨Fintype.card (OutletCellIndex n) - Module.finrank ℝ E, by omega⟩
  refine ⟨i, by dsimp [i]; omega, ?_, (isLeast_pencilEigenvalues hS.1 hQ i).2 ?_⟩
  · have hs : pencilEigenvalues hS.1 hQ i ∈ pencilSpectrum S Q := by
      rw [pencilSpectrum_eq_range_pencilEigenvalues hS.1 hQ]
      exact ⟨i, rfl⟩
    obtain ⟨v, hv⟩ := (mem_pencilSpectrum_iff_exists S Q _).mp hs
    have ha : 0 < v ⬝ᵥ (S *ᵥ v) := by simpa only [star_trivial] using hS.dotProduct_mulVec_pos hv.1
    have hb : 0 < v ⬝ᵥ (Q *ᵥ v) := by simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hv.1
    rw [hv.2, dotProduct_smul, smul_eq_mul] at ha
    exact pos_of_mul_pos_left ha hb.le
  · refine ⟨U, ?_, ?_⟩
    · change Module.finrank ℝ U = Fintype.card (OutletCellIndex n) - i.val
      rw [hdim]
      dsimp [i]
      omega
    intro p hp hp₀
    obtain ⟨f, hf, rfl⟩ : ∃ f ∈ E, L f = p := hp
    let p := q1p0SquareEnvelopePressure f
    obtain ⟨hf₀, hmean, hjump⟩ := henv f hf
    obtain ⟨_, hm'⟩ := q1p0SquareEnvelopePressure_gauge he f hmean
    change p ⬝ᵥ (Q *ᵥ p) = h * ∑ i, (f i) ^ 2 at hm'
    have hpQ : 0 < p ⬝ᵥ (Q *ᵥ p) := by
      change p ≠ 0 at hp₀
      have hQ' : Q.PosDef := hQ
      simpa only [star_trivial] using hQ'.dotProduct_mulVec_pos hp₀
    change (p ⬝ᵥ (S *ᵥ p)) / (p ⬝ᵥ (Q *ᵥ p)) ≤ (3 / 2 : ℝ) * J
    rw [div_le_iff₀ hpQ, hm']
    calc
      _ ≤ ((3 / 2 : ℝ) * h) * ∑ i : Fin n, (f i.castSucc - f i.succ) ^ 2 :=
        stokesQ1P0CartesianOutletEnvelope_schur_le M R P hP hw hh hcorner f hf₀
      _ ≤ ((3 / 2 : ℝ) * h) * (J * ∑ i, (f i) ^ 2) :=
        mul_le_mul_of_nonneg_left hjump (by positivity)
      _ = _ := by ring

/-- **Remark 3.31** on a mixed square grid with equal-width column blocks.
On $k+1$ blocks with $m$ columns each, the bottom $k-1$ positive pressure
Schur eigenvalues are bounded by $6/m$. -/
theorem remark_3_31_squareOutlet_blockEnvelope_lowEigenvalue
    {D : Opens V} {n k m : ℕ} (he : Even (n + 1))
    (hgrid : n + 1 = (k + 1) * m) (hk : 2 ≤ k) (hm : 0 < m)
    (M : PoissonRectangleQ1Mesh D (OutletCellIndex n)) (R : PoissonRectangleSideRefinement M)
    (P : Fin (n + 2) → Fin (n + 2) → V)
    (hP : Function.Injective (fun z : Fin (n + 2) × Fin (n + 2) => P z.1 z.2))
    (hw : ∀ i, (M.cells i).width = 1 / ((n : ℝ) + 1))
    (hh : ∀ i, (M.cells i).height = 1 / ((n : ℝ) + 1))
    (hcorner : ∀ i j k, (M.cells (i, j)).vertex k =
      ![P i.castSucc j.castSucc, P i.succ j.castSucc, P i.succ j.succ, P i.castSucc j.succ] k) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    have hs := stokesQ1P0CartesianOutletSchur_posDef
      (by obtain ⟨m, h⟩ := he; omega : n ≠ 0) M R P hP (by positivity : 0 < h) hw hh hcorner
    have hq : (stokesQ1P0SquareMass n h).PosDef := Matrix.PosDef.one.smul (by positivity)
    ∃ i : Fin (Fintype.card (OutletCellIndex n)),
      i.val + (k - 1) = Fintype.card (OutletCellIndex n) ∧
      0 < pencilEigenvalues hs.1 hq i ∧ pencilEigenvalues hs.1 hq i ≤ 6 / (m : ℝ) := by
  obtain ⟨E, hE, henv⟩ := exists_q1p0SquareOutletEnvelopeSubspace hgrid (by omega : 0 < k) hm
  have hdim : 0 < Module.finrank ℝ E := by omega
  obtain ⟨i, hi, hp, hbound⟩ :=
    q1p0SquareOutlet_envelope_minmax he M R P hP hw hh hcorner E hdim henv
  rw [hE] at hi
  exact ⟨i, hi, hp, hbound.trans_eq (by ring)⟩

end

end ElmanSilvesterWathen.Chapter03
