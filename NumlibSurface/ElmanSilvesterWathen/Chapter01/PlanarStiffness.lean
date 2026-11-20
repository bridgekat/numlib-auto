/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PolynomialInverse
import NumlibSurface.ElmanSilvesterWathen.Chapter06.StreamlineError

/-!
# Planar Galerkin stiffness estimates

Theorem 1.33 of [elman2014finite] combines the fixed-domain mixed Poincaré
inequality, the local polynomial inverse estimate and the assembled nodal
mass bounds. The matrix is the principal block on homogeneous free nodes.
-/

namespace ElmanSilvesterWathen.Chapter01

open MeasureTheory TopologicalSpace EuclideanSpace SobolevMultiIndex Matrix
open scoped ENNReal Matrix InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "B₂" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)

variable {D : Opens V}

private abbrev restrictH1 {U : Opens V} (hU : U ≤ D) (u : H[D]) : H[U] :=
  restrictL ℝ B₂ 1 2 volume hU u

private theorem norm_le_of_polynomial_inverse {U : Opens V} (u : H[U]) {f : V → ℝ}
    (hf : fn u =ᵐ[μ[U]] f) {c : ℝ} (hc : 0 ≤ c)
    (h : sobolevSeminorm f 1 2 U volume ≤
      ENNReal.ofReal c * sobolevSeminorm f 0 2 U volume) :
    gradNorm u ≤ c * ‖poissonVolumeValue u‖ := by
  rw [← sobolevSeminorm_congr_ae (k := 1) hf, ← sobolevSeminorm_congr_ae (k := 0) hf] at h
  have h₁ : (sobolevSeminorm (fn u) 1 2 U volume).toReal = gradNorm u :=
    (sq_eq_sq₀ ENNReal.toReal_nonneg (gradNorm_nonneg u)).mp (poissonTriangleDerivativeSq_one u)
  have h₀ : (sobolevSeminorm (fn u) 0 2 U volume).toReal = ‖poissonVolumeValue u‖ := by
    apply (sq_eq_sq₀ ENNReal.toReal_nonneg (norm_nonneg _)).mp
    simpa only [poissonVolumeValue, Lp.norm_def, fnL_apply, poissonTriangleDerivativeSq] using
      (poissonTriangleDerivativeSq_zero ((memSobolev_fn u).mono_order (by decide : (0 : ℕ∞) ≤ 1)))
  have ht := (memSobolev_fn u).mono_order (by decide : (0 : ℕ∞) ≤ 1)
  have hb := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht.sobolevSeminorm_ne_top) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, h₁, h₀] at hb

private theorem sum_cell_integrals {E : Type*} [Fintype E] (U : E → Opens V)
    (hU : ∀ e, U e ≤ D)
    (hcover : (⋃ e, (U e : Set V)) =ᵐ[volume] (D : Set V))
    (hdisj : Pairwise (fun e e' => AEDisjoint volume (U e : Set V) (U e' : Set V)))
    {f : V → ℝ} (hf : Integrable f μ[D]) :
    ∫ x, f x ∂μ[D] = ∑ e, ∫ x, f x ∂μ[U e] := by
  have hμ : μ[D] = ∑ e, μ[U e] :=
    (Measure.restrict_congr_set hcover).symm.trans
      ((Measure.restrict_iUnion_ae hdisj
        (fun e => (U e).isOpen.measurableSet.nullMeasurableSet)).trans (Measure.sum_fintype _))
  rw [hμ]
  exact integral_finsetSum_measure fun e _ =>
    hf.mono_measure (Measure.restrict_mono (hU e) le_rfl)

private theorem gradNorm_sq_eq_sum {E : Type*} [Fintype E] (U : E → Opens V)
    (hU : ∀ e, U e ≤ D)
    (hcover : (⋃ e, (U e : Set V)) =ᵐ[volume] (D : Set V))
    (hdisj : Pairwise (fun e e' => AEDisjoint volume (U e : Set V) (U e' : Set V)))
    (u : H[D]) : gradNorm u ^ 2 = ∑ e, gradNorm (restrictH1 (hU e) u) ^ 2 := by
  let f (x : V) := ∑ j : Fin 2, weakDeriv u (MultiIndexLE.single j) x *
    weakDeriv u (MultiIndexLE.single j) x
  have hf : Integrable f μ[D] := integrable_finsetSum _ fun j _ =>
    (Lp.memLp (weakDeriv u (MultiIndexLE.single j))).integrable_mul
      (Lp.memLp (weakDeriv u (MultiIndexLE.single j)))
  simp only [← Elliptic.dirichletForm_self_eq_gradNorm_sq, Elliptic.dirichletForm_apply]
  refine (sum_cell_integrals U hU hcover hdisj hf).trans (Finset.sum_congr rfl fun e _ => ?_)
  apply integral_congr_ae
  filter_upwards [ae_all_iff.2 (fun j : Fin 2 =>
    weakDeriv_restrictL (hU e) u (MultiIndexLE.single j))] with x hx
  exact Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) (hx j).symm (hx j).symm

private theorem volumeNorm_sq_eq_sum {E : Type*} [Fintype E] (U : E → Opens V)
    (hU : ∀ e, U e ≤ D)
    (hcover : (⋃ e, (U e : Set V)) =ᵐ[volume] (D : Set V))
    (hdisj : Pairwise (fun e e' => AEDisjoint volume (U e : Set V) (U e' : Set V)))
    (u : H[D]) : ‖poissonVolumeValue u‖ ^ 2 =
      ∑ e, ‖poissonVolumeValue (restrictH1 (hU e) u)‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul, poissonVolumeValue, fnL_apply]
  have hf : Integrable (fun x => fn u x * fn u x) μ[D] :=
    (Lp.memLp (weakDeriv u 0)).integrable_mul (Lp.memLp (weakDeriv u 0))
  exact (sum_cell_integrals U hU hcover hdisj hf).trans (Finset.sum_congr rfl fun e _ =>
    integral_congr_ae ((fn_restrictL (hU e) u).symm.mul (fn_restrictL (hU e) u).symm))

private theorem gradNorm_sq_le_of_local_inverse {E : Type*} [Finite E] (U : E → Opens V)
    (hU : ∀ e, U e ≤ D)
    (hcover : (⋃ e, (U e : Set V)) =ᵐ[volume] (D : Set V))
    (hdisj : Pairwise (fun e e' => AEDisjoint volume (U e : Set V) (U e' : Set V)))
    (u : H[D]) {c : ℝ}
    (h : ∀ e, gradNorm (restrictH1 (hU e) u) ≤ c * ‖poissonVolumeValue (restrictH1 (hU e) u)‖) :
    gradNorm u ^ 2 ≤ c ^ 2 * ‖poissonVolumeValue u‖ ^ 2 := by
  let := Fintype.ofFinite E
  rw [gradNorm_sq_eq_sum U hU hcover hdisj, volumeNorm_sq_eq_sum U hU hcover hdisj, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (gradNorm_nonneg _) (h e) 2

section FreeNodes

variable {I J : Type*} {space : Submodule ℝ H[D]}

/-- The basis of the span of the selected free nodal functions. The essential
coefficients are omitted, as in the Galerkin matrix (1.21). -/
def poissonFreeNodalBasis (φ : Module.Basis I ℝ space) (ip : J ↪ I) :
    Module.Basis J ℝ (Submodule.span ℝ (Set.range fun j => (φ (ip j) : H[D]))) :=
  Module.Basis.span ((φ.linearIndependent.map' space.subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).comp ip ip.injective)

private theorem poissonFreeNodalBasis_coe (φ : Module.Basis I ℝ space) (ip : J ↪ I) (j : J) :
    (poissonFreeNodalBasis φ ip j : H[D]) = (φ (ip j) : H[D]) :=
  Module.Basis.coe_span_apply _ j

/-- The free stiffness matrix is the principal block of the full assembled
stiffness matrix, in the selected nodal ordering. -/
theorem poissonFreeNodalStiffness_eq_submatrix (φ : Module.Basis I ℝ space) (ip : J ↪ I) :
    poissonStiffness (poissonFreeNodalBasis φ ip) = (poissonStiffness φ).submatrix ip ip := by
  ext i j
  simp only [poissonStiffness, SesqForm.gramMatrix_apply, Matrix.submatrix_apply,
    poissonFreeNodalBasis_coe]

private theorem poissonFreeNodalMass_eq_submatrix (φ : Module.Basis I ℝ space) (ip : J ↪ I) :
    poissonMassMatrix (poissonFreeNodalBasis φ ip) = (poissonMassMatrix φ).submatrix ip ip := by
  ext i j
  simp only [poissonMassMatrix, SesqForm.gramMatrix_apply, Matrix.submatrix_apply,
    poissonFreeNodalBasis_coe]

private theorem dotProduct_self_nonnegative [Fintype J] (x : J → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem conditionNumber_le_of_quadratic [Fintype J] [DecidableEq J] [Nonempty J]
    {A : Matrix J J ℝ} (hA : A.PosDef) {l u : ℝ} (hl : 0 < l) (hu : 0 ≤ u)
    (h : ∀ x : J → ℝ, l * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) ∧ x ⬝ᵥ (A *ᵥ x) ≤ u * (x ⬝ᵥ x)) :
    poissonMatrixConditionNumber A ≤ u / l := by
  have he (i : J) : l ≤ hA.1.eigenvalues i ∧ hA.1.eigenvalues i ≤ u := by
    let x := (hA.1.eigenvectorBasis i).ofLp
    have hx : A *ᵥ x = hA.1.eigenvalues i • x := hA.1.mulVec_eigenvectorBasis i
    have hn : x ⬝ᵥ x = 1 := by
      have hn := hA.1.eigenvectorBasis.inner_eq_ite i i
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ite_eq_left trivial, x]
        using hn
    simpa only [hx, dotProduct_smul, smul_eq_mul, hn, mul_one] using h x
  rw [poissonMatrixConditionNumber_eq_eigenvalues hA]
  have hlo : l ≤ ⨅ i, hA.1.eigenvalues i := le_ciInf fun i => (he i).1
  exact (div_le_div_of_nonneg_right (ciSup_le fun i => (he i).2) (hl.trans_le hlo).le).trans
    (div_le_div_of_nonneg_left hu hl hlo)

private theorem stiffness_of_mass_and_inverse [Fintype I] [Fintype J] [DecidableEq J] [Nonempty J]
    (φ : Module.Basis I ℝ space) (ip : J ↪ I) {B : BoundaryData D} (T : B.TraceFamily)
    {Γ : Set V} {p a b k h : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (hP : ∀ v ∈ (poissonBoundaryTrace T Γ).ker, ‖poissonVolumeValue v‖ ≤ p * gradNorm v)
    (htrace : ∀ j, (φ (ip j) : H[D]) ∈ (poissonBoundaryTrace T Γ).ker)
    (hm : ∀ x : I → ℝ, a * h ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (poissonMassMatrix φ *ᵥ x) ∧
      x ⬝ᵥ (poissonMassMatrix φ *ᵥ x) ≤ b * h ^ 2 * (x ⬝ᵥ x))
    (hi : ∀ u : space,
      gradNorm (u : H[D]) ^ 2 ≤ (k / h) ^ 2 * ‖poissonVolumeValue (u : H[D])‖ ^ 2) :
    let A := poissonStiffness (poissonFreeNodalBasis φ ip)
    let c := a / p ^ 2
    let C := (max (k ^ 2) 1) * b
    A.PosDef ∧
      (∀ x : J → ℝ, c * h ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) ∧
        x ⬝ᵥ (A *ᵥ x) ≤ C * (x ⬝ᵥ x)) ∧
      poissonMatrixConditionNumber A ≤ (C / c) * h⁻¹ ^ 2 := by
  let ψ := poissonFreeNodalBasis φ ip
  let S := Submodule.span ℝ (Set.range fun j => (φ (ip j) : H[D]))
  have hker : S ≤ (poissonBoundaryTrace T Γ).ker := Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact htrace j)
  have hsub : S ≤ space := Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact (φ (ip j)).property)
  have hA := poissonStiffness_posDef_of_poincare ψ p fun v => hP v (hker v.property)
  have hbounds (x : J → ℝ) :
      (a / p ^ 2) * h ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (poissonStiffness ψ *ᵥ x) ∧
      x ⬝ᵥ (poissonStiffness ψ *ᵥ x) ≤ max (k ^ 2) 1 * b * (x ⬝ᵥ x) := by
    have hmass := planarMassScaling_submatrix (poissonMassMatrix φ) ip hm x
    rw [← poissonFreeNodalMass_eq_submatrix] at hmass
    have hlow := poissonMass_le_stiffness ψ (fun v => hP v (hker v.property)) x
    let v : S := ∑ j, x j • ψ j
    have hv : (v : H[D]) = ∑ j, x j • (ψ j : H[D]) := by simp [v]
    have hinv := hi ⟨v, hsub v.property⟩
    change gradNorm (v : H[D]) ^ 2 ≤ (k / h) ^ 2 * ‖poissonVolumeValue (v : H[D])‖ ^ 2 at hinv
    rw [hv, ← poissonStiffness_quadratic, ← poissonMassMatrix_quadratic] at hinv
    constructor
    · calc
        _ = (a * h ^ 2 * (x ⬝ᵥ x)) / p ^ 2 := by ring
        _ ≤ _ := (div_le_iff₀ (by positivity : 0 < p ^ 2)).mpr (by
          rw [mul_comm _ (p ^ 2)]
          exact hmass.1.trans hlow)
    · refine hinv.trans ((mul_le_mul_of_nonneg_left hmass.2 (sq_nonneg _)).trans ?_)
      have hc : (k / h) ^ 2 * (b * h ^ 2 * (x ⬝ᵥ x)) = k ^ 2 * b * (x ⬝ᵥ x) := by
        field_simp [hh.ne']
      rw [hc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le)
        (dotProduct_self_nonnegative x)
  refine ⟨hA, hbounds, ?_⟩
  refine (conditionNumber_le_of_quadratic hA (by positivity) (by positivity) hbounds).trans_eq ?_
  field_simp [ha.ne', hp.ne', hh.ne']

end FreeNodes

section MeshInverse

open MvPolynomial

private lemma triangle_meshSize_pos (T : Triangulation D) [Nonempty T.elems] :
    0 < T.meshSize := by
  let e : T.elems := Classical.choice inferInstance
  let K := poissonTriangleSimplex T e
  have hd : 0 < dist (K.points 0) (K.points 1) :=
    dist_pos.mpr (K.independent.injective.ne (by decide))
  refine hd.trans_le ?_
  calc
    _ ≤ poissonTriangleSize K :=
      K.dist_le_diam 0 1
    _ = Metric.diam (T.K e) := poissonTriangleSize_eq_diam_K T e
    _ ≤ _ := T.diam_le_meshSize e

private theorem triangle_restrict_polynomial (T : Triangulation D)
    (u : T.polySpace 2 1) (e : T.elems) :
    ∃ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ 1 ∧
      fn (restrictH1 (T.Kopens_le e) (u : H[D])) =ᵐ[μ[T.Kopens e]]
        fun x => eval (fun j => x j) p := by
  obtain ⟨q, hq, he⟩ := T.isPiecewisePoly_polySpaceRep 2 u e
  let L := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  let F := (T.linearPart e).symm
  let A := L.toLinearMap.comp (F.toLinearEquiv.toLinearMap.comp L.symm.toLinearMap)
  let c := L (-F (e.val 0))
  let p := bind₁ (Quadrature.affinePoly A c) q
  have hp := (totalDegree_bind₁_le_of_totalDegree_le_one (Quadrature.totalDegree_affinePoly_le A c)
    q).trans hq
  refine ⟨p, hp, (fn_restrictL (T.Kopens_le e) (u : H[D])).trans ?_⟩
  filter_upwards [ae_mono (Measure.restrict_mono (T.Kopens_le e) le_rfl)
    (T.fn_ae_eq_polySpaceRep 2 u), ae_restrict_mem (T.Kopens e).isOpen.measurableSet] with x hx hxe
  rw [hx, he x (T.K_subset_closedK e hxe)]
  have h := Quadrature.eval_add_eq_eval_bind₁ A c q (L x)
  change _ = eval (L x) p
  rw [show eval (L x) p = eval (A (L x) + c) q from h.symm]
  apply congrArg (fun v : Fin 2 → ℝ => eval v q)
  funext j
  change F (x - e.val 0) j = (F x + -F (e.val 0)) j
  rw [map_sub, sub_eq_add_neg]

private theorem triangle_inverse_family {G : Type*} (T : G → Triangulation D)
    [∀ g, Nonempty (T g).elems] (hs : definition_1_15 T) (hq : definition_1_31 T) :
    ∃ k : ℝ, ∀ g (u : (T g).polySpace 2 1),
      gradNorm (u : H[D]) ^ 2 ≤ (k / (T g).meshSize) ^ 2 *
        ‖poissonVolumeValue (u : H[D])‖ ^ 2 := by
  obtain ⟨θ₀, hθ₀, ha⟩ := hs
  obtain ⟨ρ, hρ, hq⟩ := hq
  obtain ⟨C, hC, hCinv⟩ := lemma_1_27_triangle 1
  let θ := min θ₀ (Real.pi / 3)
  have hθ : 0 < θ := lt_min hθ₀ (by positivity)
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ
    ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos]))
  refine ⟨C / (ρ * Real.sin θ), fun g u => ?_⟩
  let M := T g
  have hh := triangle_meshSize_pos M
  apply gradNorm_sq_le_of_local_inverse M.Kopens M.Kopens_le M.ae_eq_iUnion_K
    M.pairwise_disjoint_K.aedisjoint
  intro e
  let K := poissonTriangleSimplex M e
  let t := restrictH1 (M.Kopens_le e) (u : H[D])
  obtain ⟨p, hp, hrep⟩ := triangle_restrict_polynomial M u e
  have hsize : ρ * M.meshSize ≤ poissonTriangleSize K := by
    rw [poissonTriangleSize_eq_diam_K]
    exact hq g e
  have hθe : θ ≤ poissonTriangleMinAngle K := (min_le_left _ _).trans (ha g e)
  have hsinle : Real.sin θ ≤ Real.sin (poissonTriangleMinAngle K) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ θ)
      ((poissonTriangleMinAngle_le_pi_div_three K).trans (by linarith [Real.pi_pos])) hθe
  have hsinK : 0 < Real.sin (poissonTriangleMinAngle K) := hsin.trans_le hsinle
  have hsizeK : 0 < poissonTriangleSize K := (mul_pos hρ hh).trans_le hsize
  have hd : ρ * M.meshSize * Real.sin θ ≤ poissonTriangleSize K *
      Real.sin (poissonTriangleMinAngle K) :=
    mul_le_mul hsize hsinle hsin.le hsizeK.le
  have hinv := norm_le_of_polynomial_inverse t hrep
    (div_nonneg hC (mul_nonneg hsizeK.le hsinK.le)) (hCinv K p hp)
  refine hinv.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    _ ≤ C / (ρ * M.meshSize * Real.sin θ) :=
      div_le_div_of_nonneg_left hC (by positivity) hd
    _ = C / (ρ * Real.sin θ) / M.meshSize := by
      rw [div_div]
      congr 1
      ring

private theorem rectangle_restrict_polynomial {E : Type*}
    (M : PoissonRectangleQ1Mesh D E) (u : M.q1Space) (e : E) :
    ∃ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ 2 ∧
      fn (restrictH1 (M.cell_le e) (u : H[D])) =ᵐ[μ[(M.cells e).cell]]
        fun x => eval (fun j => x j) p := by
  obtain ⟨v, hv⟩ := u.property
  change M.q1Interp v = (u : H[D]) at hv
  obtain ⟨a, b, c, d, he⟩ := Chapter06.poissonRectangle_interpolate_eq_rectangularQ1 (M.cells e) v
  let p : MvPolynomial (Fin 2) ℝ := C a + C b * X 0 + C c * X 1 + C d * (X 0 * X 1)
  refine ⟨p, ?_, (fn_restrictL (M.cell_le e) (u : H[D])).trans ?_⟩
  · have hmono (k : ℝ) (i : Fin 2) : (C k * X i).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by simp)
    have hmix : (C d * (X (0 : Fin 2) * X 1)).totalDegree ≤ 2 := by
      apply (totalDegree_mul _ _).trans
      simpa only [totalDegree_C, zero_add, Nat.reduceAdd, totalDegree_X] using
        (totalDegree_mul (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) (X 1))
    refine (totalDegree_add _ _).trans (max_le ?_ hmix)
    refine (totalDegree_add _ _).trans (max_le ?_ ((hmono c 1).trans (by decide)))
    exact (totalDegree_add _ _).trans (max_le (by simp) ((hmono b 0).trans (by decide)))
  · rw [← hv]
    exact (M.fn_q1Interp_on_cell v e).trans (Filter.Eventually.of_forall fun x => by
      rw [he]
      simp [p, Chapter06.rectangularQ1])

private theorem rectangle_meshSize_pos {E : Type*} [Fintype E] [Nonempty E]
    (M : PoissonRectangleQ1Mesh D E) : 0 < M.meshSize := by
  let e : E := Classical.choice inferInstance
  exact (M.cells e).width_pos.trans_le ((le_max_left _ _).trans (M.size_le_meshSize e))

private theorem rectangle_inverse_family {G : Type*} {E : G → Type*}
    [∀ g, Fintype (E g)] [∀ g, Nonempty (E g)] (M : ∀ g, PoissonRectangleQ1Mesh D (E g))
    (hs : definition_1_18 (fun g => (M g).cells)) {ρ : ℝ} (hρ : 0 < ρ)
    (hq : ∀ g e, ρ * (M g).meshSize ≤ ((M g).cells e).size) :
    ∃ k : ℝ, ∀ g (u : (M g).q1Space),
      gradNorm (u : H[D]) ^ 2 ≤ (k / (M g).meshSize) ^ 2 *
        ‖poissonVolumeValue (u : H[D])‖ ^ 2 := by
  obtain ⟨β₀, hβ₀⟩ := hs
  obtain ⟨C, hC, hCinv⟩ := lemma_1_27_rectangle 2
  let β := max β₀ 1
  have hβ : 0 ≤ β := zero_le_one.trans (le_max_right _ _)
  refine ⟨C * β / ρ, fun g u => ?_⟩
  let T := M g
  have hh := rectangle_meshSize_pos T
  apply gradNorm_sq_le_of_local_inverse (fun e => (T.cells e).cell) T.cell_le T.ae_union
    T.pairwise_disjoint.aedisjoint
  intro e
  let K := T.cells e
  let t := restrictH1 (T.cell_le e) (u : H[D])
  obtain ⟨p, hp, hrep⟩ := rectangle_restrict_polynomial T u e
  have hsize : ρ * T.meshSize ≤ K.size := hq g e
  have hsizeK : 0 < K.size := (mul_pos hρ hh).trans_le hsize
  have hb : 0 ≤ K.aspect := zero_le_one.trans (hβ₀ g e).1
  have hble : K.aspect ≤ β := (hβ₀ g e).2.trans (le_max_left _ _)
  have hi := norm_le_of_polynomial_inverse t hrep
    (div_nonneg (mul_nonneg hC hb) hsizeK.le) (hCinv K p hp)
  refine hi.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    _ ≤ C * β / K.size :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hble hC) hsizeK.le
    _ ≤ C * β / (ρ * T.meshSize) :=
      div_le_div_of_nonneg_left (mul_nonneg hC hβ) (mul_pos hρ hh) hsize
    _ = C * β / ρ / T.meshSize := by rw [div_div]

end MeshInverse

/-- Uniform bounds for an assembled free Galerkin stiffness matrix. The
quadratic inequalities include the zero vector and the condition number uses
the Euclidean operator norm. -/
structure PlanarStiffnessBounds {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℝ) (c C h : ℝ) : Prop where
  posDef : A.PosDef
  quadratic : ∀ x : J → ℝ, c * h ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) ∧
    x ⬝ᵥ (A *ᵥ x) ≤ C * (x ⬝ᵥ x)
  conditionNumber : poissonMatrixConditionNumber A ≤ (C / c) * h⁻¹ ^ 2

/-- Equation (1.119) on nonzero coefficient vectors. -/
theorem PlanarStiffnessBounds.rayleigh {J : Type*} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℝ} {c C h : ℝ} (hb : PlanarStiffnessBounds A c C h)
    {x : J → ℝ} (hx : x ≠ 0) :
    c * h ^ 2 ≤ (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ x) ∧
      (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ x) ≤ C := by
  have hd : 0 < x ⬝ᵥ x := by
    have hne : ∃ j, x j ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hx (funext hn)
    obtain ⟨j, hj⟩ := hne
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
  exact ⟨(le_div_iff₀ hd).mpr (hb.quadratic x).1, (div_le_iff₀ hd).mpr (hb.quadratic x).2⟩

open scoped Classical in
/-- **Theorem 1.33** of [elman2014finite], for conforming triangular $P_1$.
The homogeneous trace is fixed over the family. Each matrix uses the selected
free nodal functions of the physical triangular discretization. -/
theorem theorem_1_33_triangular {G : Type*} {J : G → Type*}
    [∀ g, Fintype (J g)] [∀ g, DecidableEq (J g)] [∀ g, Nonempty (J g)]
    (M : G → Triangulation D) [∀ g, Nonempty (M g).elems]
    (hs : definition_1_15 M) (hq : definition_1_31 M)
    (free : ∀ g, J g ↪ TriangleGlobalNode (M g) (conformingTriangleP1 (M g)).node)
    {B : BoundaryData D} (T : B.TraceFamily) {Γ : Set V}
    (hΓ : B.σ Γ ≠ 0) (hD : IsPreconnected (D : Set V))
    (hcpt : IsCompactEmbedding (poissonVolumeValue : H[D] →L[ℝ] poissonL2 D).toLinearMap)
    (hfree : ∀ g j, (globalNodalBasis (conformingTriangleP1 (M g)) (free g j) : H[D]) ∈
      (poissonBoundaryTrace T Γ).ker) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g, PlanarStiffnessBounds
      (poissonStiffness (poissonFreeNodalBasis (globalNodalBasis (conformingTriangleP1 (M g)))
        (free g))) c C (M g).meshSize := by
  obtain ⟨a, b, ha, hb, hm⟩ := quasiUniformMassBounds M hs hq
  obtain ⟨p, hp, hP⟩ := lemma_1_2 T hΓ hD hcpt
  obtain ⟨k, hk⟩ := triangle_inverse_family M hs hq
  refine ⟨a / p ^ 2, max (k ^ 2) 1 * b, by positivity, by positivity, fun g => ?_⟩
  obtain ⟨hpos, hquad, hcond⟩ := stiffness_of_mass_and_inverse
    (globalNodalBasis (conformingTriangleP1 (M g))) (free g) T hp ha hb
      (triangle_meshSize_pos (M g)) hP (hfree g) (hm g) (hk g)
  exact ⟨hpos, hquad, hcond⟩

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

open scoped Classical in
/-- **Theorem 1.33** of [elman2014finite], for the actual conforming $Q_1$
space on fitted axis-aligned rectangular grids. The aspect ratio and
quasi-uniformity constants are shared by the grids. -/
theorem theorem_1_33_rectangular {G : Type*} {E J : G → Type*}
    [∀ g, Fintype (E g)] [∀ g, Nonempty (E g)]
    [∀ g, Fintype (J g)] [∀ g, DecidableEq (J g)] [∀ g, Nonempty (J g)]
    (M : ∀ g, PoissonRectangleQ1Mesh D (E g))
    (hs : definition_1_18 (fun g => (M g).cells)) {ρ : ℝ} (hρ : 0 < ρ)
    (hq : ∀ g e, ρ * (M g).meshSize ≤ ((M g).cells e).size)
    (free : ∀ g, J g ↪ (M g).Vertex)
    {B : BoundaryData D} (T : B.TraceFamily) {Γ : Set V}
    (hΓ : B.σ Γ ≠ 0) (hD : IsPreconnected (D : Set V))
    (hcpt : IsCompactEmbedding (poissonVolumeValue : H[D] →L[ℝ] poissonL2 D).toLinearMap)
    (hfree : ∀ g j, (poissonQ1MassBasis (M g) (free g j) : H[D]) ∈
      (poissonBoundaryTrace T Γ).ker) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g, PlanarStiffnessBounds
      (poissonStiffness (poissonFreeNodalBasis (poissonQ1MassBasis (M g)) (free g))) c C
      (M g).meshSize := by
  obtain ⟨a, b, ha, hb, hm⟩ := quasiUniformMassBounds_rectangular M hs hρ hq
  obtain ⟨p, hp, hP⟩ := lemma_1_2 T hΓ hD hcpt
  obtain ⟨k, hk⟩ := rectangle_inverse_family M hs hρ hq
  refine ⟨a / p ^ 2, max (k ^ 2) 1 * b, by positivity, by positivity, fun g => ?_⟩
  obtain ⟨hpos, hquad, hcond⟩ := stiffness_of_mass_and_inverse
    (poissonQ1MassBasis (M g)) (free g) T hp ha hb (rectangle_meshSize_pos (M g)) hP
    (hfree g) (hm g) (hk g)
  exact ⟨hpos, hquad, hcond⟩

private theorem p1_edge_unisolvent :
    IsEdgeUnisolvent referenceTriangleVertex baryCoord := by
  intro a b _ v hv x hx
  let P := referenceTriangleVertex a
  let Q := referenceTriangleVertex b
  change x ∈ segment ℝ P Q at hx
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  have ha : v P = 0 := hv a (left_mem_segment ℝ _ _)
  have hb : v Q = 0 := hv b (right_mem_segment ℝ _ _)
  have hshape (i : Fin 3) : baryCoord i (AffineMap.lineMap P Q t) =
      (1 - t) * baryCoord i P + t * baryCoord i Q := by
    rw [AffineMap.lineMap_apply_module]
    fin_cases i <;> simp [baryCoord, PiLp.add_apply, PiLp.smul_apply]
    ring
  change Approximation.nodalInterp referenceTriangleVertex baryCoord v
    (AffineMap.lineMap P Q t) = 0
  calc
    _ = (1 - t) * Approximation.nodalInterp referenceTriangleVertex baryCoord v P +
        t * Approximation.nodalInterp referenceTriangleVertex baryCoord v Q := by
      simp only [Approximation.nodalInterp_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
        hshape, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by
      rw [show _ = v P from isNodalBasis_baryCoord.nodalInterp_apply_node v a,
        show _ = v Q from isNodalBasis_baryCoord.nodalInterp_apply_node v b, ha, hb]
      ring

open scoped Classical in
/-- A triangular nodal basis function at a node away from the essential part
has zero trace when the essential part is a union of designated whole edges. -/
theorem poissonP1NodalBasis_mem_traceKer {B : BoundaryData D} (T : B.TraceFamily)
    (M : Triangulation D) (edges : Finset (M.elems × Fin 3))
    (i : TriangleGlobalNode M (conformingTriangleP1 M).node)
    (hi : i.val ∉ poissonP1EssentialEdges M edges) :
    (globalNodalBasis (conformingTriangleP1 M) i : H[D]) ∈
      (poissonBoundaryTrace T (poissonP1EssentialEdges M edges)).ker := by
  let P := conformingTriangleP1 M
  let Γ := poissonP1EssentialEdges M edges
  apply triangleFreeNodalSpace_le_traceKer P T (measurableSet_poissonP1EssentialEdges M edges)
    (poissonP1EssentialEdges_cover M edges) p1_edge_unisolvent
  refine ⟨globalNodalBasis P i, ?_, rfl⟩
  intro j hj
  have hne : j ≠ i := fun hij => hi (hij ▸ hj)
  rw [globalSimplicialNodalSpaces_apply, globalNodalBasis_eval, ite_eq_right hne]

open scoped Classical in
/-- A rectangular nodal basis function at a node away from the essential part
has zero trace when the essential part is a union of designated whole sides. -/
theorem poissonQ1NodalBasis_mem_traceKer {E : Type*} [Fintype E] {B : BoundaryData D}
    (T : B.TraceFamily) (M : PoissonRectangleQ1Mesh D E) (sides : Finset (E × Fin 4))
    (i : M.Vertex) (hi : i.val ∉ M.essentialSides sides) :
    (poissonQ1MassBasis M i : H[D]) ∈ (poissonBoundaryTrace T (M.essentialSides sides)).ker := by
  let a : M.Vertex → ℝ := Pi.single i 1
  have hbasis : poissonQ1MassBasis M i = M.q1NodalInterpolation a := by
    rw [poissonQ1MassBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  obtain ⟨v, hv, hvfn, hvnode⟩ := M.q1NodalInterpolation_hasRepresentative a
  obtain ⟨u, hu⟩ := (M.q1NodalInterpolation a).property
  change M.q1Interp u = (M.q1NodalInterpolation a : H[D]) at hu
  have hrep : M.glued u =ᵐ[μ[D]] v :=
    (M.fn_q1Interp u).symm.trans (hu.symm ▸ hvfn)
  have he := (M.continuousOn_glued u).eqOn_closure_of_ae_eq D.isOpen hv hrep
  have hzero (e : E) (j : Fin 4) (hj : (M.cells e).vertex j ∈ M.essentialSides sides) :
      u ((M.cells e).vertex j) = 0 := by
    let x := poissonQ1MassNode M e j
    have hx := closure_mono (M.cell_le e) ((M.cells e).vertex_mem_closure_cell j)
    have hne : x ≠ i := fun h => hi (congrArg Subtype.val h ▸ hj)
    calc
      _ = M.glued u x.val := (M.glued_vertex u e j).symm
      _ = v x.val := he hx
      _ = a x := hvnode x
      _ = 0 := Pi.single_eq_of_ne hne 1
  have ha : M.AgreeOnSideVertices sides u 0 := by
    intro e he
    exact ⟨hzero e.1 _ (Set.mem_iUnion₂.mpr ⟨e, he, left_mem_segment ℝ _ _⟩),
      hzero e.1 _ (Set.mem_iUnion₂.mpr ⟨e, he, right_mem_segment ℝ _ _⟩)⟩
  rw [hbasis, ← hu, LinearMap.mem_ker]
  change poissonBoundaryTrace T (M.essentialSides sides) (M.q1Interp u) = 0
  simpa only [show M.q1Interp (0 : V → ℝ) = 0 from map_zero M.q1InterpLinear, map_zero]
    using M.q1Interp_trace_eq_of_agree T sides ha

open scoped Classical in
/-- Theorem 1.33 for the entire free triangle nodal matrix, deleting exactly
the nodes on the designated essential edges of the fixed boundary. -/
theorem theorem_1_33_triangular_freeNodes {G : Type*} (M : G → Triangulation D)
    [∀ g, Nonempty (M g).elems] (hs : definition_1_15 M) (hq : definition_1_31 M)
    {B : BoundaryData D} (T : B.TraceFamily) {Γ : Set V}
    (hΓ : B.σ Γ ≠ 0) (hD : IsPreconnected (D : Set V))
    (hcpt : IsCompactEmbedding (poissonVolumeValue : H[D] →L[ℝ] poissonL2 D).toLinearMap)
    (edges : ∀ g, Finset ((M g).elems × Fin 3))
    (hΓe : ∀ g, poissonP1EssentialEdges (M g) (edges g) = Γ)
    (hne : ∀ g, Nonempty {i : TriangleGlobalNode (M g) (conformingTriangleP1 (M g)).node //
      i.val ∉ Γ}) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g, PlanarStiffnessBounds
      (poissonStiffness (poissonFreeNodalBasis (globalNodalBasis (conformingTriangleP1 (M g)))
        (Function.Embedding.subtype fun i => i.val ∉ Γ))) c C (M g).meshSize := by
  let := hne
  apply theorem_1_33_triangular M hs hq (fun _ => Function.Embedding.subtype _) T hΓ hD hcpt
  intro g j
  have hj : j.val.val ∉ poissonP1EssentialEdges (M g) (edges g) :=
    fun h => j.property (hΓe g ▸ h)
  have hz := poissonP1NodalBasis_mem_traceKer T (M g) (edges g) j.val hj
  let v : H[D] := globalNodalBasis (conformingTriangleP1 (M g)) j.val
  change v ∈ (poissonBoundaryTrace T (poissonP1EssentialEdges (M g) (edges g))).ker at hz
  change v ∈ (poissonBoundaryTrace T Γ).ker
  rwa [hΓe g] at hz

open scoped Classical in
/-- Theorem 1.33 for the entire free rectangular nodal matrix, deleting
exactly the nodes on the designated essential sides of the fixed boundary. -/
theorem theorem_1_33_rectangular_freeNodes {G : Type*} {E : G → Type*}
    [∀ g, Fintype (E g)] [∀ g, Nonempty (E g)]
    (M : ∀ g, PoissonRectangleQ1Mesh D (E g))
    (hs : definition_1_18 (fun g => (M g).cells)) {ρ : ℝ} (hρ : 0 < ρ)
    (hq : ∀ g e, ρ * (M g).meshSize ≤ ((M g).cells e).size)
    {B : BoundaryData D} (T : B.TraceFamily) {Γ : Set V}
    (hΓ : B.σ Γ ≠ 0) (hD : IsPreconnected (D : Set V))
    (hcpt : IsCompactEmbedding (poissonVolumeValue : H[D] →L[ℝ] poissonL2 D).toLinearMap)
    (sides : ∀ g, Finset (E g × Fin 4))
    (hΓe : ∀ g, (M g).essentialSides (sides g) = Γ)
    (hne : ∀ g, Nonempty {i : (M g).Vertex // i.val ∉ Γ}) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g, PlanarStiffnessBounds
      (poissonStiffness (poissonFreeNodalBasis (poissonQ1MassBasis (M g))
        (Function.Embedding.subtype fun i => i.val ∉ Γ))) c C (M g).meshSize := by
  let := hne
  apply theorem_1_33_rectangular M hs hρ hq (fun _ => Function.Embedding.subtype _) T hΓ hD hcpt
  intro g j
  have hj : j.val.val ∉ (M g).essentialSides (sides g) :=
    fun h => j.property (hΓe g ▸ h)
  have hz := poissonQ1NodalBasis_mem_traceKer T (M g) (sides g) j.val hj
  let v : H[D] := poissonQ1MassBasis (M g) j.val
  change v ∈ (poissonBoundaryTrace T ((M g).essentialSides (sides g))).ker at hz
  change v ∈ (poissonBoundaryTrace T Γ).ker
  rwa [hΓe g] at hz

end
end ElmanSilvesterWathen.Chapter01
