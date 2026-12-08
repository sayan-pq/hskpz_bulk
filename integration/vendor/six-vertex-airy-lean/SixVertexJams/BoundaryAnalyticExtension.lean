import SixVertexJams.AFBoundaryFreeEnergy
import SixVertexJams.AnalyticDivision
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Analytic extension of the boundary free energy at zero

The local analytic inverse of the spectral tilt exists across zero.
The single vanishing quotient in the boundary growth base is filled by
the quotient of its derivatives.
-/

open Set Filter
open scoped Topology

namespace SixVertexJams.Spectral

noncomputable section

private theorem analyticAt_aAt (P : Parameters) (ξ : ℝ) : AnalyticAt ℝ P.aAt ξ :=
  (Reference.analyticAt_spectralSine P.regime _).comp (analyticAt_const.sub analyticAt_id)

private theorem analyticAt_bAt (P : Parameters) (ξ : ℝ) : AnalyticAt ℝ P.bAt ξ :=
  (Reference.analyticAt_spectralSine P.regime _).comp (analyticAt_const.add analyticAt_id)

theorem analyticAt_tilt (P : Parameters) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    AnalyticAt ℝ P.tilt ξ := by
  have hArg : AnalyticAt ℝ P.tiltArg ξ :=
    (analyticAt_const.mul (analyticAt_bAt P ξ)).div
      (analyticAt_const.mul (analyticAt_aAt P ξ)) (mul_ne_zero P.b_pos.ne' (P.aAt_pos hξ).ne')
  exact hArg.log (P.tiltArg_pos hξ)

theorem tilt_strictMonoOn_full_strip (P : Parameters) :
    StrictMonoOn P.tilt (Ioo (-P.gammaPlus) P.gammaMinus) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun _ hx => (P.hasDerivAt_tilt hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(P.hasDerivAt_tilt hx').deriv]
    exact P.kernel_pos hx'

/-- An analytic inverse germ matching the positive spectral inverse,
including the value at zero. -/
theorem exists_analytic_inverse_germ_with_derivative (P : Parameters) {u : ℝ} (hu : 0 ≤ u) :
    ∃ ρ : ℝ → ℝ, AnalyticAt ℝ ρ u ∧ ρ u = P.inverse u ∧
      HasDerivAt ρ (P.kernel (P.inverse u))⁻¹ u ∧
      (∀ᶠ v in 𝓝 u, 0 ≤ v → ρ v = P.inverse v) := by
  let ξ := P.inverse u
  have hξ0 := P.inverse_mem hu
  have hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_neg_of_pos P.gammaPlus_pos).trans_le hξ0.1, hξ0.2⟩
  have ha := analyticAt_tilt P hξ
  have hd := P.hasDerivAt_tilt hξ
  have hStrict : HasStrictDerivAt P.tilt (P.kernel ξ) ξ := by
    obtain ⟨p, hp⟩ := ha
    have h := hp.hasStrictDerivAt
    exact (h.hasDerivAt.unique hd) ▸ h
  let i : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (P.kernel ξ) (P.kernel_pos hξ).ne')
  have hi : (i : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (P.kernel ξ) := by
    apply ContinuousLinearMap.ext
    intro t
    simp [i, Units.smul_def, smul_eq_mul, mul_comm]
  have hS : HasStrictFDerivAt P.tilt (i : ℝ →L[ℝ] ℝ) ξ := by
    rw [hi]
    exact hStrict.hasStrictFDerivAt
  let E := hS.toOpenPartialHomeomorph P.tilt
  have hE : (E : ℝ → ℝ) = P.tilt := hS.toOpenPartialHomeomorph_coe
  have hSrc : ξ ∈ E.source := hS.mem_toOpenPartialHomeomorph_source
  have hDst : u ∈ E.target := by
    have h := E.map_source hSrc
    rwa [show E ξ = u from (congrFun hE ξ).trans (P.tilt_inverse hu)] at h
  have hBase : E.symm u = ξ := by
    have h := E.left_inv hSrc
    rwa [show E ξ = u from (congrFun hE ξ).trans (P.tilt_inverse hu)] at h
  have hEDeriv : fderiv ℝ (E : ℝ → ℝ) ξ = i := by
    rw [hE]
    exact hS.hasFDerivAt.fderiv
  have hA : AnalyticAt ℝ E.symm u := by
    have h := E.analyticAt_symm' hSrc (by rw [hE]; exact ha) hEDeriv
    rwa [show E ξ = u from (congrFun hE ξ).trans (P.tilt_inverse hu)] at h
  have hIdentity : (fun v => P.tilt (E.symm v)) =ᶠ[𝓝 u] id :=
    (E.open_target.eventually_mem hDst).mono fun v hv => by
      rw [← hE]
      exact E.right_inv hv
  have hForward : HasDerivAt P.tilt (P.kernel ξ) (E.symm u) := by
    rw [hBase]
    exact hd
  have hSymm := hA.differentiableAt.hasDerivAt
  have hProd := ((hForward.comp u hSymm).congr_of_eventuallyEq hIdentity.symm).unique (hasDerivAt_id u)
  have hKernel : P.kernel ξ ≠ 0 := (P.kernel_pos hξ).ne'
  have hDeriv : deriv E.symm u = (P.kernel ξ)⁻¹ := by
    apply mul_left_cancel₀ hKernel
    rwa [mul_inv_cancel₀ hKernel]
  rw [hDeriv] at hSymm
  refine ⟨E.symm, hA, hBase, hSymm, ?_⟩
  have hEv : ∀ᶠ v in 𝓝 u, E.symm v ∈ Ioo (-P.gammaPlus) P.gammaMinus := by
    have hv := (E.continuousAt_symm hDst).tendsto
    rw [hBase] at hv
    exact hv (isOpen_Ioo.mem_nhds hξ)
  filter_upwards [E.open_target.eventually_mem hDst, hEv] with v hv hy
  intro hv0
  have hT : P.tilt (E.symm v) = v := by
    rw [← hE]
    exact E.right_inv hv
  have hy0 : 0 ≤ E.symm v := by
    by_contra! hneg
    have hZero : (0 : ℝ) ∈ Ioo (-P.gammaPlus) P.gammaMinus := zero_mem_real_strip P
    have h := tilt_strictMonoOn_full_strip P hy hZero hneg
    rw [hT, P.tilt_zero] at h
    exact hv0.not_gt h
  have hInv := P.inverse_tilt (show E.symm v ∈ Ico 0 P.gammaMinus from ⟨hy0, hy.2⟩)
  rw [hT] at hInv
  exact hInv.symm

theorem exists_analytic_inverse_germ (P : Parameters) {u : ℝ} (hu : 0 ≤ u) :
    ∃ ρ : ℝ → ℝ, AnalyticAt ℝ ρ u ∧ ρ u = P.inverse u ∧
      ∀ᶠ v in 𝓝 u, 0 ≤ v → ρ v = P.inverse v := by
  obtain ⟨ρ, hA, h₀, _, hE⟩ := exists_analytic_inverse_germ_with_derivative P hu
  exact ⟨ρ, hA, h₀, hE⟩

end

end SixVertexJams.Spectral

namespace SixVertexJams.BoundaryTransform

open Spectral

noncomputable section

private def filledGrowthBase (P : Parameters) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then 1 else boundaryGrowthBase P H x

private theorem filledGrowthBase_analyticAt_zero (P : Parameters) (H : ℝ → ℝ)
    (hA : ∀ x : ℝ, AnalyticAt ℝ H x) (h0 : H 0 = 0) (hD : HasDerivAt H 1 0)
    (hG : H P.gammaPlus ≠ 0) : AnalyticAt ℝ (filledGrowthBase P H) 0 := by
  have hS : HasDerivAt (sine P.regime) 1 0 := by
    have hOne : cosine P.regime 0 = 1 := by cases P.regime <;> simp [cosine]
    rw [← hOne]
    exact hasDerivAt_sine P.regime 0
  have hQ : AnalyticAt ℝ (fun x : ℝ => if x = 0 then 1 else H x / sine P.regime x) 0 := by
    simpa only [div_self one_ne_zero] using analyticAt_filledQuotient (hA 0)
      (Reference.analyticAt_spectralSine P.regime 0) h0 (sine_zero _) hD hS
      one_ne_zero one_ne_zero
  let B := fun x : ℝ => P.bAt x / P.b
  let C := fun x : ℝ => H P.gammaPlus / H (P.gammaPlus + x)
  let Q := fun x : ℝ => if x = 0 then 1 else H x / sine P.regime x
  have hB : AnalyticAt ℝ B 0 := (Spectral.analyticAt_bAt P 0).div analyticAt_const P.b_pos.ne'
  have hC : AnalyticAt ℝ C 0 := analyticAt_const.div
    ((hA _).comp (analyticAt_const.add analyticAt_id)) (by simpa only [add_zero] using hG)
  have hF : AnalyticAt ℝ (fun x => B x * C x * Q x) 0 := (hB.mul hC).mul hQ
  apply hF.congr
  refine .of_forall fun x => ?_
  by_cases hx : x = 0
  · subst x
    simp only [B, C, Q, filledGrowthBase, if_true, add_zero, show P.bAt 0 = P.b from rfl,
      div_self P.b_pos.ne', div_self hG, mul_one]
  · simp only [filledGrowthBase, Q, if_neg hx, B, C, boundaryGrowthBase]
    ring

private theorem growthBase_analyticAt_pos (P : Parameters) (H : ℝ → ℝ)
    (hA : ∀ x : ℝ, AnalyticAt ℝ H x)
    (hH : ∀ x ∈ Ioo 0 (P.gammaMinus + P.gammaPlus), 0 < H x)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 P.gammaMinus) :
    AnalyticAt ℝ (boundaryGrowthBase P H) ξ ∧ 0 < boundaryGrowthBase P H ξ := by
  have hStrip : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hξ.1, hξ.2⟩
  have hG := hH P.gammaPlus ⟨P.gammaPlus_pos, by linarith [P.gammaMinus_pos]⟩
  have hX := hH ξ ⟨hξ.1, by linarith [hξ.2, P.gammaPlus_pos]⟩
  have hB := hH (P.gammaPlus + ξ) ⟨add_pos P.gammaPlus_pos hξ.1, by linarith [hξ.2]⟩
  have hS := Inhomogeneous.sine_positive_shift P hξ
  constructor
  · exact ((Spectral.analyticAt_bAt P ξ).div analyticAt_const P.b_pos.ne').mul
      ((analyticAt_const.mul (hA ξ)).div ((Reference.analyticAt_spectralSine P.regime ξ).mul
        ((hA _).comp (analyticAt_const.add analyticAt_id))) (mul_ne_zero hS.ne' hB.ne'))
  · exact mul_pos (div_pos (P.bAt_pos hStrip) P.b_pos)
      (div_pos (mul_pos hG hX) (mul_pos hS hB))

theorem analyticAt_boundaryFreeEnergyCandidate_pos (P : Parameters) (H : ℝ → ℝ)
    (hA : ∀ x : ℝ, AnalyticAt ℝ H x)
    (hH : ∀ x ∈ Ioo 0 (P.gammaMinus + P.gammaPlus), 0 < H x) {u : ℝ} (hu : 0 < u) :
    AnalyticAt ℝ (boundaryFreeEnergyCandidate P H) u := by
  obtain ⟨ρ, hρ, hρu, hAgree⟩ := exists_analytic_inverse_germ P hu.le
  obtain ⟨hG, hGpos⟩ := growthBase_analyticAt_pos P H hA hH (P.inverse_mem_open hu)
  have hOuter : AnalyticAt ℝ (fun x => Real.log (boundaryGrowthBase P H x)) (ρ u) := by
    rw [hρu]
    exact hG.log hGpos
  apply (hOuter.comp (f := ρ) (x := u) hρ).congr
  filter_upwards [hAgree, Ioi_mem_nhds hu] with v hv hvPos
  change Real.log (boundaryGrowthBase P H (ρ v)) = Real.log (boundaryGrowthBase P H (P.inverse v))
  rw [hv (le_of_lt hvPos)]

/-- Analytic extension in Theorem 3.9 to a neighborhood of the closed positive ray.
The extension has the physical formula for every positive tilt and value zero at zero. -/
theorem exists_analytic_boundaryFreeEnergy_extension (P : Parameters) (H : ℝ → ℝ)
    (hA : ∀ x : ℝ, AnalyticAt ℝ H x) (h0 : H 0 = 0) (hD : HasDerivAt H 1 0)
    (hH : ∀ x ∈ Ioo 0 (P.gammaMinus + P.gammaPlus), 0 < H x) :
    ∃ F : ℝ → ℝ, F 0 = 0 ∧ EqOn F (boundaryFreeEnergyCandidate P H) (Ioi 0) ∧
      AnalyticOnNhd ℝ F (Ici 0) := by
  have hG := (hH P.gammaPlus ⟨P.gammaPlus_pos, by linarith [P.gammaMinus_pos]⟩).ne'
  obtain ⟨ρ, hρ, hρ0, hAgree⟩ := exists_analytic_inverse_germ P (u := 0) le_rfl
  have hInv0 : P.inverse 0 = 0 := by
    simpa only [P.tilt_zero] using P.inverse_tilt (show (0 : ℝ) ∈ Ico 0 P.gammaMinus from
      ⟨le_rfl, P.gammaMinus_pos⟩)
  rw [hInv0] at hρ0
  let E := fun u : ℝ => Real.log (filledGrowthBase P H (ρ u))
  have hE : AnalyticAt ℝ E 0 := by
    have hOuter : AnalyticAt ℝ (fun x => Real.log (filledGrowthBase P H x)) (ρ 0) := by
      rw [hρ0]
      exact (filledGrowthBase_analyticAt_zero P H hA h0 hD hG).log
        (by simp only [filledGrowthBase, if_true]; exact one_pos)
    exact hOuter.comp (f := ρ) (x := 0) hρ
  let F := fun u : ℝ => if 0 < u then boundaryFreeEnergyCandidate P H u else E u
  refine ⟨F, ?_, ?_, fun u hu => ?_⟩
  · simp only [F, lt_irrefl, if_false, E, hρ0, filledGrowthBase, if_true, Real.log_one]
  · intro u hu
    exact if_pos hu
  rcases eq_or_lt_of_le (show 0 ≤ u from hu) with h | h
  · subst u
    apply hE.congr
    filter_upwards [hAgree] with v hv
    by_cases hvPos : 0 < v
    · have hEq := hv hvPos.le
      have hInvpos : 0 < P.inverse v := (P.inverse_mem_open hvPos).1
      simp only [E, F, if_pos hvPos, filledGrowthBase, hEq, if_neg hInvpos.ne',
        boundaryFreeEnergyCandidate]
    · exact (if_neg hvPos).symm
  · apply (analyticAt_boundaryFreeEnergyCandidate_pos P H hA hH h).congr
    filter_upwards [Ioi_mem_nhds h] with v hv
    exact (if_pos (show 0 < v from hv)).symm

theorem continuous_boundaryFreeEnergy_analytic_extension (P : Parameters) :
    ∃ F : ℝ → ℝ, F 0 = 0 ∧ EqOn F (boundaryFreeEnergyCandidate P (continuousHReal P)) (Ioi 0) ∧
      AnalyticOnNhd ℝ F (Ici 0) := by
  apply exists_analytic_boundaryFreeEnergy_extension P (continuousHReal P)
  · intro x
    exact (Real.analyticAt_sin.comp (analyticAt_const.mul analyticAt_id)).div
      analyticAt_const (Reference.kappa_pos P).ne'
  · simp [continuousHReal]
  · have h := continuousHReal_hasDerivAt P 0
    simpa only [mul_zero, Real.cos_zero] using h
  · exact fun _ hx => continuousHReal_pos P hx

theorem af_boundaryFreeEnergy_analytic_extension (P : Parameters) :
    ∃ F : ℝ → ℝ, F 0 = 0 ∧ EqOn F (boundaryFreeEnergyCandidate P (afHReal P)) (Ioi 0) ∧
      AnalyticOnNhd ℝ F (Ici 0) :=
  exists_analytic_boundaryFreeEnergy_extension P (afHReal P) (analyticAt_afHReal P)
    (by simp [afHReal, Reference.afH_zero]) (afHReal_hasDerivAt_zero P)
    (fun _ hx => afHReal_pos P hx)

end

end SixVertexJams.BoundaryTransform
