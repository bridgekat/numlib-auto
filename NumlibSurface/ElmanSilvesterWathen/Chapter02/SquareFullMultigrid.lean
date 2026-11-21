/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.SquareGeometricApproximation

/-! # Full multigrid on the physical square hierarchy -/

open MeasureTheory
open scoped Matrix

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Chapter07 Chapter11 SobolevMultiIndex Multigrid

noncomputable section

private theorem fmg_energy_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Module.End ℝ E} (hA : A.IsSymmetricCoercive) (x y : E) :
    energyNorm A (x + y) ≤ energyNorm A x + energyNorm A y := by
  simpa only [← (WithEnergy.equiv A hA).map_add, WithEnergy.norm_equiv] using
    norm_add_le (WithEnergy.equiv A hA x) (WithEnergy.equiv A hA y)

/-- With a first-order coarse-to-fine defect and an energy contraction of
at most one quarter, one cycle per level suffices for first-order accuracy. -/
theorem poissonFullMultigrid_energy_bound {Grid : ℕ → Type*} [∀ l, NormedAddCommGroup (Grid l)]
    [∀ l, InnerProductSpace ℝ (Grid l)] (A cycle : ∀ l, Module.End ℝ (Grid l))
    (P : ∀ l, TransferPair ℝ (Grid (l + 1)) (Grid l)) (b u : ∀ l, Grid l)
    (h : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hh : ∀ l, 0 < h l)
    (hhalf : ∀ l, h (l + 1) = h l / 2)
    (hA : ∀ l, (A l).IsSymmetricCoercive) (hu : ∀ l, A l (u l) = b l)
    (hP : ∀ l x, energyNorm (A (l + 1)) ((P l).prolong x) = energyNorm (A l) x)
    (happrox : ∀ l,
      energyNorm (A (l + 1)) (u (l + 1) - (P l).prolong (u l)) ≤ C * h (l + 1))
    (hcycle : ∀ l x, energyNorm (A l) (residualError (A l) (cycle l) x) ≤
      energyNorm (A l) x / 4)
    (l : ℕ) :
    energyNorm (A l) (u l - poissonFullMultigrid A cycle P b (fun _ => 1) (u 0) l) ≤
      C * h l / 2 := by
  let g := poissonFullMultigrid A cycle P b (fun _ => 1) (u 0)
  change energyNorm (A l) (u l - g l) ≤ _
  induction l with
  | zero =>
    change energyNorm (A 0) (u 0 - u 0) ≤ _
    rw [sub_self]
    simpa [energyNorm] using div_nonneg (mul_nonneg hC (hh 0).le) (by norm_num : (0 : ℝ) ≤ 2)
  | succ l ih =>
    have herr : u (l + 1) - g (l + 1) =
        residualError (A (l + 1)) (cycle (l + 1)) (u (l + 1) - (P l).prolong (g l)) := by
      simpa only [pow_one, g] using
        poissonFullMultigrid_error A cycle P b (fun _ => 1) (u 0) l (hu (l + 1))
    have he : u (l + 1) - (P l).prolong (g l) =
        (u (l + 1) - (P l).prolong (u l)) + (P l).prolong (u l - g l) := by
      rw [map_sub]
      abel
    have htri : energyNorm (A (l + 1)) (u (l + 1) - (P l).prolong (g l)) ≤
        C * h (l + 1) + C * h l / 2 := by
      rw [he]
      apply (fmg_energy_add_le (hA (l + 1)) _ _).trans
      rw [hP]
      exact add_le_add (happrox l) ih
    rw [herr]
    refine (hcycle (l + 1) _).trans ?_
    rw [hhalf l] at htri ⊢
    linarith only [htri]

/-- The arithmetic work of one V-cycle when the coarse solve and the
nonrecursive work on each level are given. -/
def poissonVWork (base : ℕ) (levelWork : ℕ → ℕ) : ℕ → ℕ
  | 0 => base
  | l + 1 => levelWork (l + 1) + poissonVWork base levelWork l

/-- The total arithmetic work of nested iteration using one V-cycle per
finer level, counting prolongation and other outer work separately. -/
def poissonFullVWork (base : ℕ) (levelWork advance : ℕ → ℕ) : ℕ → ℕ
  | 0 => base
  | l + 1 =>
    advance (l + 1) + poissonVWork base levelWork (l + 1) +
      poissonFullVWork base levelWork advance l

/-- For geometrically coarsened grids, full multigrid performs at most
$4(\alpha+\beta)$ operations per finest-level unknown, when the per-level
cycle work is bounded by $\alpha$ operations and the outer work by $\beta$
operations per unknown. The coarsest solve is charged to the same budget. -/
theorem poissonFullVWork_le (base : ℕ) (levelWork advance N : ℕ → ℕ) (α β : ℕ)
    (hbase : base ≤ α * N 0) (hlevel : ∀ l, levelWork (l + 1) ≤ α * N (l + 1))
    (hadvance : ∀ l, advance (l + 1) ≤ β * N (l + 1))
    (hN : ∀ l, 2 * N l ≤ N (l + 1)) (l : ℕ) :
    poissonFullVWork base levelWork advance l ≤ 4 * (α + β) * N l := by
  have hv (j : ℕ) : poissonVWork base levelWork j ≤ 2 * α * N j := by
    induction j with
    | zero =>
      rw [poissonVWork]
      nlinarith only [hbase, Nat.zero_le (α * N 0)]
    | succ j ih =>
      rw [poissonVWork]
      have hc := Nat.mul_le_mul_left α (hN j)
      nlinarith only [hlevel j, ih, hc]
  induction l with
  | zero =>
    rw [poissonFullVWork]
    nlinarith only [hbase, Nat.zero_le (α * N 0), Nat.zero_le (β * N 0)]
  | succ l ih =>
    rw [poissonFullVWork]
    have hc := Nat.mul_le_mul_left (2 * (α + β)) (hN l)
    nlinarith only [hadvance l, hv (l + 1), ih, hc, Nat.zero_le (β * N (l + 1))]

local notation "V" => FlowSpace 2
local notation "D" => rectangularCavity 1 1
local notation "H" => SobolevEuclidean 2 1 2 D
local notation "L" => Matrix.toEuclideanLin
local notation "A" => poissonSquareLevelMatrix
local notation "B" => poissonSquareLevelBasis
local notation "tr" => (fun m l => poissonEuclideanTransfer (poissonSquareLevelProlong m l))

/-- The physical load entries on each square level, all assembled from the
same square-integrable source. -/
def poissonSquareFMGLoad (m : ℕ) (f : poissonL2 D) (l : ℕ) :
    EuclideanSpace ℝ (poissonSquareLevel m l) :=
  WithLp.toLp 2 (fun i => Elliptic.load D f ((B m l i).val))

/-- The exact coefficient solution on a square grid level. -/
def poissonSquareFMGExact (m : ℕ) (f : poissonL2 D) (l : ℕ) :
    EuclideanSpace ℝ (poissonSquareLevel m l) :=
  L (A m l)⁻¹ (poissonSquareFMGLoad m f l)

/-- Nested iteration on the physical bilinear square grids, with one
symmetric Jacobi V-cycle per finer level. -/
def poissonSquareFullMultigrid (m k : ℕ) (f : poissonL2 D) (l : ℕ) :
    EuclideanSpace ℝ (poissonSquareLevel m l) :=
  poissonFullMultigrid (fun j => L (A m j)) (poissonSquareQ1VCycle m k)
    (tr m) (poissonSquareFMGLoad m f) (fun _ => 1) (poissonSquareFMGExact m f 0) l

private theorem fmgSquareStiffness_posDef (m l : ℕ) : (A m l).PosDef := by
  rw [poissonSquareLevelMatrix, poissonSquareQ1AssembledStiffness_eq]
  exact poissonSquareQ1Stencil_posDef _

private theorem fmgSquareExact_solve (m : ℕ) (f : poissonL2 D) (l : ℕ) :
    L (A m l) (poissonSquareFMGExact m f l) = poissonSquareFMGLoad m f l :=
  Matrix.toEuclideanLin_mul_nonsing_inv_apply (fmgSquareStiffness_posDef m l).isUnit _

private theorem fmgSquareExact_isGalerkin {σN : Measure V}
    (traceN : H →L[ℝ] Lp ℝ 2 σN) (m : ℕ) (f : poissonL2 D) (l : ℕ) :
    isPoissonGalerkinSolution (poissonSquareLevelSpace m l) 0 (poissonLoad traceN f 0)
      (poissonBasisExpansion (B m l) (WithLp.ofLp (poissonSquareFMGExact m f l))) := by
  have he : poissonBasisExpansion (B m l) (WithLp.ofLp (poissonSquareFMGExact m f l)) =
      poissonGalerkinFromLoad (B m l) (fun i => Elliptic.load D f (B m l i).val) := by
    rw [poissonGalerkinFromLoad, poissonSquareLevelBasis_stiffness]
    simp only [poissonSquareFMGExact, poissonSquareFMGLoad, Matrix.toEuclideanLin_toLp,
      WithLp.ofLp_toLp]
  have hload : poissonLoad traceN f 0 = Elliptic.load D f := by
    ext v
    simp [poissonLoad]
  rw [he, hload]
  apply poissonGalerkinFromLoad_isSolution
  rw [poissonSquareLevelBasis_stiffness]
  exact fmgSquareStiffness_posDef m l

private theorem fmgSquare_coarse_defect :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (f : poissonL2 D) (l : ℕ),
      energyNorm (L (A m (l + 1)))
        (poissonSquareFMGExact m f (l + 1) - (tr m l).prolong (poissonSquareFMGExact m f l)) ≤
        (C * ‖f‖) * poissonSquareLevelWidth m (l + 1) 1 := by
  let traceN := (0 : H →L[ℝ] Lp ℝ 2 (0 : Measure V))
  let CΩ := Real.sqrt (Fintype.card (MultiIndexLE (Fin 2) 2))
  obtain ⟨C, hC, hg⟩ := poissonSquareGalerkinGradientEstimate_uniform
  refine ⟨3 * C * CΩ, by positivity, fun m f l => ?_⟩
  let a (j : ℕ) := WithLp.ofLp (poissonSquareFMGExact m f j)
  let w (j : ℕ) := poissonBasisExpansion (B m j) (a j)
  let h (j : ℕ) := poissonSquareLevelWidth m j 1
  have he : (poissonSquareFMGExact m f (l + 1) - (tr m l).prolong (poissonSquareFMGExact m f l)) =
      WithLp.toLp 2 (a (l + 1) - poissonSquareLevelProlong m l *ᵥ a l) := by
    change WithLp.toLp 2 (a (l + 1)) -
      L (poissonSquareLevelProlong m l) (WithLp.toLp 2 (a l)) = _
    rw [Matrix.toEuclideanLin_toLp]
    rfl
  rw [he, ← poissonSquareLevelBasis_stiffness, poissonStiffness_energyNorm,
    map_sub, ← poissonSquareLevelBasis_prolong,
    poissonBasisProlongation_expand]
  obtain ⟨u, hu, huB⟩ := poissonUnitSquare_dirichletH2 traceN f
  have hgrad (j : ℕ) : gradNorm (poissonH2InEnergy u - w j) ≤ C * h j * ‖u‖ :=
    hg m j f u (w j) hu (fmgSquareExact_isGalerkin traceN m f j)
  have hrev : gradNorm (w (l + 1) - poissonH2InEnergy u) =
      gradNorm (poissonH2InEnergy u - w (l + 1)) := by
    rw [← neg_sub, ← neg_one_smul ℝ, gradNorm_smul]
    simp
  have hw : h l = 2 * h (l + 1) := by
    have he' : h (l + 1) = h l / 2 := poissonSquareLevelSize_meshWidth m l 1
    linarith only [he']
  change gradNorm (w (l + 1) - w l) ≤ (3 * C * CΩ * ‖f‖) * h (l + 1)
  calc
    _ = gradNorm ((w (l + 1) - poissonH2InEnergy u) +
        (poissonH2InEnergy u - w l)) := by
      congr 1
      abel
    _ ≤ gradNorm (w (l + 1) - poissonH2InEnergy u) +
        gradNorm (poissonH2InEnergy u - w l) :=
      gradNorm_add_le _ _
    _ ≤ C * h (l + 1) * ‖u‖ + C * h l * ‖u‖ := by
      rw [hrev]
      exact add_le_add (hgrad _) (hgrad _)
    _ = (3 * C * h (l + 1)) * ‖u‖ := by rw [hw]; ring
    _ ≤ (3 * C * h (l + 1)) * (CΩ * ‖f‖) :=
      mul_le_mul_of_nonneg_left huB (by
        apply mul_nonneg (by positivity)
        exact (poissonSquareLevelWidth_pos m (l + 1)).le)
    _ = _ := by ring

private theorem fmgSquare_dim_grows (m l : ℕ) :
    2 * Fintype.card (poissonSquareLevel m l) ≤ Fintype.card (poissonSquareLevel m (l + 1)) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [poissonSquareLevelSize]
  nlinarith only [Nat.zero_le (poissonSquareLevelSize m l),
    Nat.zero_le (poissonSquareLevelSize m l * poissonSquareLevelSize m l)]

/-- Full multigrid on the physical bilinear hierarchy reaches first-order
energy accuracy with a fixed choice of sweeps and one V-cycle per level.
The arithmetic work is linear in the finest dimension when the fixed
local, transfer, and coarsest operations are charged at their level costs. -/
theorem poissonFullMultigrid_work_accuracy :
    ∃ (k : ℕ) (C : ℝ), 0 < k ∧ 0 ≤ C ∧
      (∀ (m : ℕ) (f : poissonL2 D) (l : ℕ),
        energyNorm (L (A m l))
          (poissonSquareFMGExact m f l - poissonSquareFullMultigrid m k f l) ≤
          C * ‖f‖ * poissonSquareLevelWidth m l 1) ∧
      (∀ (m base α β : ℕ) (localWork advance : ℕ → ℕ),
        let N := fun l => Fintype.card (poissonSquareLevel m l)
        base ≤ α * N 0 →
        (∀ l, localWork (l + 1) ≤ α * N (l + 1)) →
        (∀ l, advance (l + 1) ≤ β * N (l + 1)) →
        ∀ l, poissonFullVWork base localWork advance l ≤ 4 * (α + β) * N l) := by
  obtain ⟨K, hK, hV⟩ := theorem_2_15_physicalSquareQ1
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * K)
  have hk0 : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith only [hk, hK])
  have hq : K / (K + (k : ℝ)) ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hk]
  obtain ⟨C, hC, hC'⟩ := fmgSquare_coarse_defect
  refine ⟨k, C / 2, hk0, by positivity, ?_, ?_⟩
  · intro m f l
    let a (j : ℕ) := L (A m j)
    have hiso (j : ℕ) (v : EuclideanSpace ℝ (poissonSquareLevel m j)) :
        energyNorm (a (j + 1)) ((tr m j).prolong v) = energyNorm (a j) v := by
      simpa only [a, poissonEuclideanTransfer, ← poissonSquareLevel_galerkin m j] using
        poissonCoarseEnergy_eq (A m (j + 1)) (poissonSquareLevelProlong m j) v
    have hcycle (j : ℕ) (x : EuclideanSpace ℝ (poissonSquareLevel m j)) :
        energyNorm (a j) (residualError (a j) (poissonSquareQ1VCycle m k j) x) ≤
          energyNorm (a j) x / 4 := by
      have h := (hV m k hk0 j x 0 (a j x) rfl).1
      rw [residualCorrection_error _ _ rfl, sub_zero] at h
      exact h.trans (by
        simpa only [div_eq_mul_inv, one_mul, mul_comm] using
          mul_le_mul_of_nonneg_right hq (energyNorm_nonneg (a j) x))
    have he := poissonFullMultigrid_energy_bound a (poissonSquareQ1VCycle m k) (tr m)
      (poissonSquareFMGLoad m f) (poissonSquareFMGExact m f)
      (fun j => poissonSquareLevelWidth m j 1) (C * ‖f‖) (by positivity)
      (poissonSquareLevelWidth_pos m) (fun j => poissonSquareLevelSize_meshWidth m j 1)
      (fun j => (fmgSquareStiffness_posDef m j).isSymmetricCoercive_toEuclideanLin)
      (fmgSquareExact_solve m f) hiso (hC' m f) hcycle l
    change energyNorm (a l) (poissonSquareFMGExact m f l - poissonSquareFullMultigrid m k f l) ≤ _
    refine he.trans_eq ?_
    ring
  · intro m base α β localWork advance N hbase hlevel hadv l
    exact poissonFullVWork_le base localWork advance N α β hbase hlevel hadv
      (fmgSquare_dim_grows m) l

end
end ElmanSilvesterWathen.Chapter02
