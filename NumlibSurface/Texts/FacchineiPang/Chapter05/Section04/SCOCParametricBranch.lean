/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.ParametricLiftDeterminant
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.PiecewiseInverse
import Numlib.Analysis.Calculus.FiniteSelection.Composition
import Numlib.Analysis.InnerProductSpace.Projection.ParametricSelection
import Numlib.Analysis.Variational.Equation.StrongStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCSmoothStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.StrongCoherentOrientation

/-!
# Parametric VI solution branches under MFCQ, joint CRCQ and SCOC
-/

open BrouwerDegree Constrained ContinuousLinearMap Filter InnerProductSpace Metric Set Topology
open scoped Topology

namespace FacchineiPang.Chapter05

variable {n m k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "Q" => E × P
local notation "V" => EuclideanSpace ℝ (Fin (n + m))
local notation "K" => parametricInequalityFeasible
local notation "Y" => parametricInequalityProjector

private noncomputable def coordinates : V ≃L[ℝ] Q :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv (m := n) (n := m)).symm).toContinuousLinearEquiv.trans
      EuclideanSpace.sumEquivProd

private theorem fixed_normal_bilipschitz_of_strong_stability {F : E → E} {C : Set E} {x : E}
    (hCcl : IsClosed C) (hCcv : Convex ℝ C) (hFc : Continuous F)
    (hF : ContDiffAt ℝ 1 F x) (hx : IsVariationalInequalitySolution F 0 0 C x)
    (hs : IsVIStronglyStableSolution C F x) :
    IsLocallyLipschitzHomeomorphAtOn univ (variationalInequalityNormalMap C F) (x - F x) := by
  let z := x - F x
  let proj := bestApprox C
  let N := variationalInequalityNormalMap C F
  have hne : C.Nonempty := ⟨x, hx.1⟩
  have hP : proj z = x := (sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hCcl hCcv).mp hx)).symm
  have hPC := lipschitzWith_bestApprox hne hCcl hCcv
  have hNc : Continuous N := ((hFc.comp hPC.continuous).add continuous_id).sub hPC.continuous
  obtain ⟨L, W, hW, hLip⟩ := hF.exists_lipschitzOnWith
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hW
  have hNs : IsEquationStronglyStableZero univ N z :=
    (proposition_5_3_6 hCcl hCcv hFc hx hδ (hLip.mono hBall)).mp hs
  have hT : proj ⁻¹' W ∈ 𝓝 z := by
    apply hPC.continuous.continuousAt
    change W ∈ 𝓝 (proj z)
    rwa [hP]
  have hId : LipschitzOnWith 1 (id : E → E) (proj ⁻¹' W) := LipschitzWith.id.lipschitzOnWith
  have hL := (hLip.comp hPC.lipschitzOnWith (mapsTo_preimage proj W)).add hId
  exact (hNs.isEquationStronglyRegularZero hNc.continuousOn).isLocallyLipschitzHomeomorphAtOn
    hNc.continuousOn ⟨_, proj ⁻¹' W, hT, hL.sub hPC.lipschitzOnWith⟩

/-- The moving-parameter conclusion of **Theorem 5.4.12(a)** of
[facchinei2003finite] under joint CRCQ, with fixed-slice strong stability
explicit. The augmented map uses the common SCOC signs of the actual
supported projector charts and the local index of the fixed slice. -/
theorem theorem_5_4_12_parametric_branch_of_joint_crcq_scoc_of_fixed_stability
    (d : BrouwerDegree V) {g : Fin k → Q → ℝ} {F : Q → E} {x : E} {p₀ : P}
    (hcs : ∀ p j, Continuous (fun y => g j (y, p)))
    (hcv : ∀ p j, ConvexOn ℝ univ (fun y => g j (y, p)))
    (hFc : Continuous (fun y => F (y, p₀))) (hF : ContDiffAt ℝ 1 F (x, p₀))
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K g p₀) x)
    (hM : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) (fun i y => g i (y, p₀)) x)
    (hC : IsJointInequalityCRCQPoint g (x, p₀))
    (hSCOC : definition_5_4_11 g F x p₀)
    (hs : IsVIStronglyStableSolution (K g p₀) (fun y => F (y, p₀)) x) :
    ∃ (u : P → E) (W : Set P) (s : ℕ) (B : Fin s → P → E),
      IsOpen W ∧ p₀ ∈ W ∧ u p₀ = x ∧ IsPiecewiseC1WithOn u B W ∧
      (∀ᶠ p in 𝓝 p₀, IsVariationalInequalitySolution (fun y => F (y, p)) 0 0 (K g p) (u p)) ∧
      ∀ᶠ q : Q in 𝓝 (x, p₀),
        IsVariationalInequalitySolution (fun y => F (y, q.2)) 0 0 (K g q.2) q.1 ↔
          q.1 = u q.2 := by
  classical
  let z := x - F (x, p₀)
  let q₀ : Q := (z, p₀)
  let e : V ≃L[ℝ] Q := coordinates
  let a := e.symm q₀
  let g₀ (i : Fin k) (y : E) := g i (y, p₀)
  let F₀ (y : E) := F (y, p₀)
  let N (q : Q) := variationalInequalityNormalMap (K g q.2) (fun y => F (y, q.2)) q.1
  let L := parametricLift e N
  let target (p : P) := e.symm (0, p)
  have he₀ : e a = q₀ := e.apply_symm_apply q₀
  have hcl (p : P) : IsClosed (K g p) := by
    rw [show K g p = ⋂ i, {y | g i (y, p) ≤ 0} by ext y; simp]
    exact isClosed_iInter fun i => isClosed_le (hcs p i) continuous_const
  have hcvK (p : P) : Convex ℝ (K g p) := by
    rw [show K g p = ⋂ i, {y | g i (y, p) ≤ 0} by ext y; simp]
    exact convex_iInter fun i => by simpa using (hcv p i).convex_le 0
  have hp : Y g q₀ = x := (sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero ⟨x, hx.1⟩
      (hcl p₀) (hcvK p₀)).mp hx)).symm
  have hN₀ : N q₀ = 0 := by
    change F (Y g q₀, p₀) + z - Y g q₀ = 0
    rw [hp]
    dsimp [z]
    abel
  have hL₀ : L a = target p₀ := by
    change e.symm (N (e a), (e a).2) = _
    rw [he₀, hN₀]
  have hgy (i : Fin k) : ContDiffAt ℝ 2 (g i) (Y g q₀, q₀.2) := hp.symm ▸ hg i
  have hMy : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) g₀ (Y g q₀) := hp.symm ▸ hM
  have hCy : IsJointInequalityCRCQPoint g (Y g q₀, q₀.2) := hp.symm ▸ hC
  have hnearK : ∀ᶠ p in 𝓝 p₀, (K g p).Nonempty := by
    have he := eventually_parametricInequalityProjector_feasible g hcs hcv q₀
      (fun i => (hgy i).of_le (by decide)) hMy
    have hparam : Tendsto (fun p : P => (z, p)) (𝓝 p₀) (𝓝 q₀) :=
      continuous_const.prodMk continuous_id |>.continuousAt
    exact (hparam.eventually he).mono fun p hp => ⟨Y g (z, p), hp.1⟩
  obtain ⟨l, f, ⟨hl, hf⟩, hsel⟩ :=
    exists_supportedParametricProjectionSelection_with_derivative g hcs hcv q₀ hgy hMy hCy
  let I := parametricSupportedProjectionBlocks g q₀
  let Nr (j : I) (q : Q) := F (f j q, q.2) + q.1 - f j q
  let Lr (j : I) := parametricLift e (Nr j)
  have hNrc (j : I) : ContDiffAt ℝ 1 (Nr j) q₀ := by
    have harg : ContDiffAt ℝ 1 (fun q : Q => (f j q, q.2)) q₀ :=
      (hf j).1.prodMk contDiffAt_snd
    have hb : (f j q₀, q₀.2) = (x, p₀) := Prod.ext ((hf j).2.1.trans hp) rfl
    exact ((((hb.symm ▸ hF : ContDiffAt ℝ 1 F (f j q₀, q₀.2)).comp q₀ harg).add
      contDiffAt_fst).sub (hf j).1)
  have hLrc (j : I) : ContDiffAt ℝ 1 (Lr j) a := by
    have hN : ContDiffAt ℝ 1 (Nr j) (e a) := he₀.symm ▸ hNrc j
    exact e.symm.toContinuousLinearMap.contDiff.comp_contDiffAt a
      ((hN.prodMk contDiffAt_snd).comp a e.toContinuousLinearMap.contDiff.contDiffAt)
  have hLrBase (j : I) : Lr j a = L a := by
    change e.symm (Nr j (e a), (e a).2) = e.symm (N (e a), (e a).2)
    rw [he₀]
    apply congrArg e.symm
    refine Prod.ext ?_ rfl
    change F (f j q₀, p₀) + z - f j q₀ = F (Y g q₀, p₀) + z - Y g q₀
    rw [(hf j).2.1]
  have hS₀ : HasStrongCoherentOrientation (activeSet g₀ x)
      (fun j => gradient (g₀ j) x) (F₀ x) (fixedInequalityLagrangianJacobian F₀ g₀ x) := hSCOC
  obtain ⟨σ, hσ, hsSign⟩ := hS₀
  obtain ⟨τ, hτ, hτσ⟩ : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ (τ : ℝ) = σ := by
    rcases hσ with rfl | rfl
    · exact ⟨1, Or.inl rfl, by norm_num⟩
    · exact ⟨-1, Or.inr rfl, by norm_num⟩
  have hg₀ (i : Fin k) : ContDiffAt ℝ 2 (g₀ i) x :=
    (hg i).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hF₀ : ContDiffAt ℝ 1 F₀ x :=
    hF.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hLrSign (j : I) : 0 < (τ : ℝ) * (fderiv ℝ (Lr j) a).toLinearMap.det := by
    rw [hτσ, det_fderiv_parametricLift_eq_fixed_slice e ((hNrc j).differentiableAt one_ne_zero)]
    have hlj := hl j
    change (j.1 : Set (Fin k)) ⊆ activeSet g₀ (Y g q₀) ∧
      (∀ i, 0 ≤ l j i) ∧
      supportedGradientMap g₀ j.1 (Y g q₀) (l j) = z - Y g q₀ at hlj
    rw [hp, show z - x = -F₀ x by dsimp [z, F₀]; abel] at hlj
    obtain ⟨hJ, hpos, he⟩ := hlj
    have hind : LinearIndependent ℝ (fun i : j.1 => gradient (g₀ i) x) := by
      have h := j.2.1
      change LinearIndependent ℝ (fun i : j.1 => gradient (g₀ i) (Y g q₀)) at h
      rwa [hp] at h
    let G := projectionNewtonMetric g₀ j.1 x (l j)
    let T := (supportedGradientMap g₀ j.1 x).toLinearMap
    let R := schurProjectionOperator G
      ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt
        (hcv p₀) j.1 x hg₀ (l j) hpos⟩
      T ((supportedGradientMap_injective_iff g₀ j.1 x).mpr hind)
    have hRf : HasFDerivAt (fun y => f j (y, p₀)) R z := by
      have hgBase (i : Fin k) : ContDiffAt ℝ 2 (g₀ i) (Y g q₀) := hp.symm ▸ hg₀ i
      let R' := schurProjectionOperator (projectionNewtonMetric g₀ j.1 (Y g q₀) (l j))
        ⟨1, one_pos, projectionNewtonMetric_isCoerciveWith_one_of_contDiffAt
          (hcv p₀) j.1 (Y g q₀) hgBase (l j) (hl j).2.1⟩
        (supportedGradientMap g₀ j.1 (Y g q₀)).toLinearMap
        ((supportedGradientMap_injective_iff g₀ j.1 (Y g q₀)).mpr j.2.1)
      have hf' : HasFDerivAt (fun y => f j (y, p₀)) R' z := (hf j).2.2
      have hEq : R' = R := by
        have hCongr {A A' : E →ₗ[ℝ] E} (hA : A.IsCoercive) (hA' : A'.IsCoercive)
            {B B' : EuclideanSpace ℝ j.1 →ₗ[ℝ] E} (hB : Function.Injective B)
            (hB' : Function.Injective B') (eA : A = A') (eB : B = B') :
            schurProjectionOperator A hA B hB = schurProjectionOperator A' hA' B' hB' := by
          subst A'
          subst B'
          rfl
        exact hCongr _ _ _ _ (by rw [hp]) (by rw [hp])
      exact hEq ▸ hf'
    let A := fderiv ℝ F₀ x
    have hA : HasFDerivAt F₀ A (f j q₀) :=
      ((hf j).2.1.trans hp).symm ▸ (hF₀.differentiableAt one_ne_zero).hasFDerivAt
    have hComp : HasFDerivAt (fun y : E => F (f j (y, p₀), p₀)) (A.comp R) z := by
      change HasFDerivAt (F₀ ∘ fun y : E => f j (y, p₀)) _ z
      exact hA.comp z hRf
    have hDeriv : HasFDerivAt (fun y => Nr j (y, p₀))
        (A.comp R + ContinuousLinearMap.id ℝ E - R) z :=
      (hComp.add (hasFDerivAt_id z)).sub hRf
    rw [hDeriv.fderiv]
    have heq : (A.comp R + ContinuousLinearMap.id ℝ E - R).toLinearMap =
        1 + (A.toLinearMap - 1) ∘ₗ R.toLinearMap := by
      apply LinearMap.ext
      intro y
      change A (R y) + y - R y = y + (A (R y) - R y)
      abel
    rw [heq]
    exact det_sign_of_projection_normal_chart (hF₀.differentiableAt one_ne_zero)
      hg₀ (hcv p₀) hpos hind hJ he hsSign
  have hYnear := eventually_continuousAt_parametricInequalityProjector g hcs hcv q₀
    (fun i => (hgy i).of_le (by decide)) hMy
  have hYc : ContinuousAt (Y g) q₀ := hYnear.self_of_nhds
  have harg : Tendsto (fun q : Q => (Y g q, q.2)) (𝓝 q₀) (𝓝 (x, p₀)) := by
    simpa only [hp] using hYc.tendsto.prodMk_nhds continuous_snd.continuousAt.tendsto
  have hSmoothF : ∀ᶠ w : Q in 𝓝 (x, p₀), ContDiffAt ℝ 1 F w := hF.eventually (by decide)
  have hNc : ∀ᶠ q in 𝓝 q₀, ContinuousAt N q := by
    filter_upwards [hYnear, harg.eventually hSmoothF] with q hY hFr
    have harg' : ContinuousAt (fun w : Q => (Y g w, w.2)) q :=
      hY.prodMk continuous_snd.continuousAt
    have hFr' : ContinuousAt (fun w : Q => F (Y g w, w.2)) q := by
      change ContinuousAt (F ∘ fun w : Q => (Y g w, w.2)) q
      exact ContinuousAt.comp (f := fun w : Q => (Y g w, w.2)) (g := F) hFr.continuousAt harg'
    exact (hFr'.add continuous_fst.continuousAt).sub hY
  have hET : Tendsto e (𝓝 a) (𝓝 q₀) := by
    simpa only [he₀] using e.continuous.continuousAt (x := a) |>.tendsto
  have hNear : ∀ᶠ w in 𝓝 a,
      ContinuousAt L w ∧ (∃ j : I, L w = Lr j w) ∧ ∀ j, ContDiffAt ℝ 1 (Lr j) w := by
    filter_upwards [hET.eventually (hNc.and hsel),
      eventually_all.mpr fun j => (hLrc j).eventually (by simp)] with w hw hs'
    obtain ⟨hN, j, hj⟩ := hw
    refine ⟨e.symm.continuous.continuousAt.comp
      ((hN.prodMk continuous_snd.continuousAt).comp e.continuous.continuousAt), ⟨j, ?_⟩, hs'⟩
    change e.symm (F (Y g (e w), (e w).2) + (e w).1 - Y g (e w), (e w).2) =
      e.symm (F (f j (e w), (e w).2) + (e w).1 - f j (e w), (e w).2)
    rw [hj]
  obtain ⟨U, hU, hUo, haU⟩ := _root_.mem_nhds_iff.mp hNear
  let r := Fintype.equivFin I
  have hLpc : IsPiecewiseC1WithOn L (fun j => Lr (r.symm j)) U := by
    refine ⟨⟨fun w hw => (hU hw).1.continuousWithinAt, fun w hw => ?_⟩,
      fun j w hw => ((hU hw).2.2 (r.symm j)).contDiffWithinAt⟩
    obtain ⟨j, hj⟩ := (hU hw).2.1
    exact ⟨r j, by simpa only [activePieces, mem_ofPred_eq, r.symm_apply_apply] using hj⟩
  have hFixed := fixed_normal_bilipschitz_of_strong_stability
    (hcl p₀) (hcvK p₀) hFc hF₀ hx hs
  obtain ⟨D, _, hD, hzD, K₁, K₂, hLip, hInv⟩ := hFixed
  have hIndex : d.index L a = 1 ∨ d.index L a = -1 :=
    index_parametricLift_eq_one_or_neg_one_of_bilipschitz_slice d e N z p₀ hUo haU
      hLpc.1.1 hD hzD hLip hInv
  have hLI := Chapter04.theorem_4_6_5_local_inverse_of_unit_index_and_coherent_charts
    d hLpc hUo haU (fun j => hLrBase (r.symm j)) hτ (fun j => hLrSign (r.symm j)) hIndex
  obtain ⟨D₀, _, hD₀, haD₀, O, hO, haO, inv, B₀, _, _, hInvO, ⟨hLeft, hRight⟩, _, hInvPC⟩ :=
    hLpc.exists_piecewiseC1_local_inverse hUo haU hLI (fun hOpen hLip hAnti =>
      d.isOpen_image_of_bilipschitz hOpen hLip hAnti)
  let W₀ := target ⁻¹' O
  have htarget : ContDiff ℝ 1 target :=
    e.symm.toContinuousLinearMap.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hW₀ : IsOpen W₀ := hO.preimage htarget.continuous
  have hpW₀ : p₀ ∈ W₀ := by
    change target p₀ ∈ O
    rwa [← hL₀]
  let v (p : P) := e (inv (target p))
  have hv₀ : v p₀ = q₀ := by
    change e (inv (target p₀)) = q₀
    rw [← hL₀, hLeft haD₀, he₀]
  have hvPC : IsPiecewiseC1WithOn v (fun i p => e (B₀ i (target p))) W₀ := by
    refine ⟨⟨e.continuous.comp_continuousOn
      (hInvPC.1.1.comp htarget.continuous.continuousOn (mapsTo_preimage target O)), ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨i, hi⟩ := hInvPC.1.2 (target p) hp
      exact ⟨i, congrArg e (show inv (target p) = B₀ i (target p) from hi)⟩
    · intro i
      exact e.toContinuousLinearMap.contDiff.comp_contDiffOn
        ((hInvPC.2 i).comp htarget.contDiffOn (mapsTo_preimage target O))
  obtain ⟨D₁, proj, hD₁, hq₁, hProj⟩ :=
    exists_open_piecewiseC1_parametricInequalityProjector g hcs hcv q₀ hgy hMy hCy
  obtain ⟨W, hWW₀, hW, hpW, huPC⟩ := hProj.exists_comp_near hvPC hD₁ hW₀ hpW₀
    (show v p₀ ∈ D₁ by rwa [hv₀])
  let u (p : P) := Y g (v p)
  have hvRoot {p : P} (hp : p ∈ W₀) : N (v p) = 0 ∧ (v p).2 = p := by
    have hh := congrArg e (hRight (show target p ∈ O from hp))
    have he : (N (v p), (v p).2) = (0, p) := by
      simpa only [L, parametricLift, target, e.apply_symm_apply, v] using hh
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  have huSolution : ∀ᶠ p in 𝓝 p₀,
      IsVariationalInequalitySolution (fun y => F (y, p)) 0 0 (K g p) (u p) := by
    filter_upwards [hW₀.mem_nhds hpW₀, hnearK] with p hp hne
    obtain ⟨hn, hvp⟩ := hvRoot hp
    have hn' : variationalInequalityNormalMap (K g p) (fun y => F (y, p)) (v p).1 = 0 := by
      simpa only [N, hvp] using hn
    simpa only [u, parametricInequalityProjector, hvp] using
      ((variationalInequalityNormalMap_eq_zero_iff hne (hcl p) (hcvK p)).mp hn').1
  let J := Finset (Fin k) × activePieces v (fun i p => e (B₀ i (target p))) p₀
  let := Fintype.ofFinite J
  let b := Fintype.equivFin J
  refine ⟨u, W, Fintype.card J, fun j => (fun i =>
    proj i.1 ∘ (fun p => e (B₀ i.2 (target p)))) (b.symm j), hW, hpW,
    (congrArg (Y g) hv₀).trans hp, ?_, huSolution, ?_⟩
  · refine ⟨⟨huPC.1.1, fun p hp => ?_⟩, fun j => huPC.2 (b.symm j)⟩
    obtain ⟨j, hj⟩ := huPC.1.2 p hp
    refine ⟨b j, ?_⟩
    change u p = (proj (b.symm (b j)).1 ∘ (fun q => e (B₀ (b.symm (b j)).2 (target q)))) p
    rw [b.symm_apply_apply]
    exact hj
  let inp (q : Q) : V := e.symm (q.1 - F q, q.2)
  have hinp₀ : inp (x, p₀) = a := rfl
  have hinp : Tendsto inp (𝓝 (x, p₀)) (𝓝 a) :=
    hinp₀ ▸ (e.symm.continuous.continuousAt.comp
      ((continuous_fst.continuousAt.sub hF.continuousAt).prodMk
        continuous_snd.continuousAt)).tendsto
  have hparam : Tendsto (Prod.snd : Q → P) (𝓝 (x, p₀)) (𝓝 p₀) :=
    continuous_snd.continuousAt
  filter_upwards [hinp.eventually (hD₀.mem_nhds haD₀), hparam.eventually huSolution,
    hparam.eventually hnearK] with q hq hsol hne
  refine ⟨fun hs => ?_, fun he => he.symm ▸ hsol⟩
  have hY : Y g (q.1 - F q, q.2) = q.1 := (sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne (hcl q.2) (hcvK q.2)).mp hs)).symm
  have hInp : L (inp q) = target q.2 := by
    change e.symm (N (e (inp q)), (e (inp q)).2) = _
    rw [show e (inp q) = (q.1 - F q, q.2) from e.apply_symm_apply _]
    apply congrArg e.symm
    refine Prod.ext ?_ rfl
    change F (Y g (q.1 - F q, q.2), q.2) + (q.1 - F q) - Y g (q.1 - F q, q.2) = 0
    rw [hY]
    change F q + (q.1 - F q) - q.1 = 0
    abel
  have hf := hLeft hq
  rw [hInp] at hf
  have he : v q.2 = (q.1 - F q, q.2) := by
    change e (inv (target q.2)) = _
    rw [hf]
    exact e.apply_symm_apply _
  exact hY.symm.trans (congrArg (Y g) he.symm)

/-- **Theorem 5.4.12(a)** of [facchinei2003finite], with joint CRCQ and
locally C² convex constraints. The fixed and moving normal maps obtain
their local inverses from the stated Brouwer degree interfaces. -/
theorem theorem_5_4_12_parametric_branch_of_joint_crcq_scoc
    (d₀ : BrouwerDegree E) (d : BrouwerDegree V) {g : Fin k → Q → ℝ} {F : Q → E} {x : E} {p₀ : P}
    (hcs : ∀ p j, Continuous (fun y => g j (y, p)))
    (hcv : ∀ p j, ConvexOn ℝ univ (fun y => g j (y, p)))
    (hFc : Continuous (fun y => F (y, p₀))) (hF : ContDiffAt ℝ 1 F (x, p₀))
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K g p₀) x)
    (hM : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) (fun i y => g i (y, p₀)) x)
    (hC : IsJointInequalityCRCQPoint g (x, p₀))
    (hSCOC : definition_5_4_11 g F x p₀) :
    IsVIStronglyStableSolution (K g p₀) (fun y => F (y, p₀)) x ∧
    ∃ (u : P → E) (W : Set P) (s : ℕ) (B : Fin s → P → E),
      IsOpen W ∧ p₀ ∈ W ∧ u p₀ = x ∧ IsPiecewiseC1WithOn u B W ∧
      (∀ᶠ p in 𝓝 p₀, IsVariationalInequalitySolution (fun y => F (y, p)) 0 0 (K g p) (u p)) ∧
      ∀ᶠ q : Q in 𝓝 (x, p₀),
        IsVariationalInequalitySolution (fun y => F (y, q.2)) 0 0 (K g q.2) q.1 ↔
          q.1 = u q.2 := by
  have hF₀ : ContDiffAt ℝ 1 (fun y : E => F (y, p₀)) x :=
    hF.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hM₀ : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) (fun i y => g i (y, p₀)) x := by
    rw [show (fun (i : Fin 0) (_ : E) => i.elim0 : Fin 0 → E → ℝ) = (fun _ _ => 0)
      from funext fun i => i.elim0] at hM
    exact hM
  have hS : HasStrongCoherentOrientation (activeSet (fun i y => g i (y, p₀)) x)
      (fun i => gradient (fun y => g i (y, p₀)) x) (F (x, p₀))
      (fixedInequalityLagrangianJacobian (fun y => F (y, p₀)) (fun i y => g i (y, p₀)) x) :=
    hSCOC
  have hg₀ (i : Fin k) : ContDiffAt ℝ 2 (fun y : E => g i (y, p₀)) x :=
    (hg i).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hFixed := theorem_5_4_12_strongly_stable_of_mfcq_crcq_scoc_of_local_c2 d₀ hFc hF₀
    (hcs p₀) hg₀ (hcv p₀) hx hM₀ hC.fixed_slice hS
  exact ⟨hFixed, theorem_5_4_12_parametric_branch_of_joint_crcq_scoc_of_fixed_stability
    d hcs hcv hFc hF hg hx hM hC hSCOC hFixed⟩

end FacchineiPang.Chapter05
