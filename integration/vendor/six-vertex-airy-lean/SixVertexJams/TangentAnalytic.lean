import SixVertexJams.TangentGradient
import SixVertexJams.BoundaryAnalyticExtension

/-!
# Analyticity of the two tangent branches
-/

namespace SixVertexJams

open Set Filter Spectral BoundaryTransform
open scoped Topology

noncomputable section

theorem analyticAt_stepMean (W : Weights) {l : ℝ} (hl : 0 < l) :
    AnalyticAt ℝ (stepMean W) l := by
  let q := (W.c / W.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos W.c_pos W.b_pos) _
  have he : 0 < Real.exp l - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hl)
  have hExp : AnalyticAt ℝ Real.exp l := analyticAt_rexp
  have hd := hExp.sub (analyticAt_const (v := (1 : ℝ)))
  exact (analyticAt_const.mul hExp).div (hd.mul (hd.add analyticAt_const))
    (mul_pos he (add_pos he hq)).ne'

theorem analyticAt_rowFreeEnergy (W : Weights) {l : ℝ} (hl : 0 < l) :
    AnalyticAt ℝ (rowFreeEnergy W) l := by
  let q := (W.c / W.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos W.c_pos W.b_pos) _
  have he : 0 < Real.exp l - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hl)
  have hE : AnalyticAt ℝ (fun t => Real.exp t - 1) l := analyticAt_rexp.sub analyticAt_const
  have hG : AnalyticAt ℝ (fun t => 1 + q / (Real.exp t - 1)) l :=
    analyticAt_const.add (analyticAt_const.div hE he.ne')
  exact hG.log (add_pos zero_lt_one (div_pos hq he))

namespace Spectral

theorem analyticAt_secantMeanAtTilt (P : Parameters) {l : ℝ} (hl : 0 < l) :
    AnalyticAt ℝ (secantMeanAtTilt P) l := by
  suffices h : ∃ F : ℝ → ℝ, AnalyticAt ℝ F l ∧
      (∀ u > 0, HasDerivAt F (secantMeanAtTilt P u) u) by
    obtain ⟨F, hF, hD⟩ := h
    apply hF.deriv.congr
    filter_upwards [Ioi_mem_nhds hl] with u hu
    exact (hD u hu).deriv
  by_cases hr : P.regime = .antiferroelectric
  · exact ⟨_, analyticAt_boundaryFreeEnergyCandidate_pos P _ (analyticAt_afHReal P)
      (fun _ hx => afHReal_pos P hx) hl, fun _ hu => hasDerivAt_af_boundaryFreeEnergy P hr hu⟩
  · refine ⟨_, analyticAt_boundaryFreeEnergyCandidate_pos P (continuousHReal P) ?_
      (fun _ hx => continuousHReal_pos P hx) hl,
      fun _ hu => hasDerivAt_continuous_boundaryFreeEnergy P hr hu⟩
    intro a
    exact (Real.analyticAt_sin.comp (analyticAt_const.mul analyticAt_id)).div
      analyticAt_const (Reference.kappa_pos P).ne'

end Spectral

namespace Probe

theorem isOpen_largeDeviationDomain (P : Parameters) : IsOpen (largeDeviationDomain P) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hYOpen : IsOpen (arcticHeightRange P) := isOpen_Ioo
  have hG := (hasDerivAt_arcticGraph P hz.1).continuousAt.comp continuous_snd.continuousAt
  have hXY : ∀ᶠ w : ℝ × ℝ in 𝓝 z, arcticGraph P w.2 < w.1 :=
    hG.eventually_lt continuous_fst.continuousAt hz.2.1
  have hX : ∀ᶠ w : ℝ × ℝ in 𝓝 z, w.1 < 1 := continuous_fst.continuousAt (Iio_mem_nhds hz.2.2)
  have hY : ∀ᶠ w : ℝ × ℝ in 𝓝 z, w.2 ∈ arcticHeightRange P :=
    continuous_snd.continuousAt (hYOpen.mem_nhds hz.1)
  filter_upwards [hY, hXY, hX] with w hw hxy hx
  exact ⟨hw, hxy, hx⟩

/-- The local inverse preserves the height coordinate and solves the tangent equation. -/
private theorem tangent_inverse_germ (P : Parameters) {l y : ℝ} (hl : 0 < l)
    (hne : curveHeightAtTilt P l ≠ y) :
    ∃ ρ : (ℝ × ℝ) → ℝ × ℝ, AnalyticAt ℝ ρ (tangentAtTilt P y l, y) ∧
      ρ (tangentAtTilt P y l, y) = (l, y) ∧
      (∀ᶠ w in 𝓝 (tangentAtTilt P y l, y), tangentAtTilt P w.2 (ρ w).1 = w.1) := by
  let q := (P.weights.c / P.weights.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  let d := rowVariance q l * (curveHeightAtTilt P l - y)
  let v := stepMean P.weights l
  have hd : d ≠ 0 := mul_ne_zero (rowVariance_pos hq hl).ne' (sub_ne_zero.mpr hne)
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (d * p.1 + v * p.2, p.2)
      invFun := fun p => ((p.1 - v * p.2) / d, p.2)
      map_add' := fun a b => by
        refine Prod.ext ?_ rfl
        dsimp
        ring
      map_smul' := fun r p => by
        refine Prod.ext ?_ rfl
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      left_inv := fun p => by
        apply Prod.ext
        · change (d * p.1 + v * p.2 - v * p.2) / d = p.1
          apply (div_eq_iff hd).mpr
          ring
        · rfl
      right_inv := fun p => by
        apply Prod.ext
        · change d * ((p.1 - v * p.2) / d) + v * p.2 = p.1
          have h : d * ((p.1 - v * p.2) / d) = p.1 - v * p.2 := by
            field_simp [hd]
          rw [h]
          ring
        · rfl }
  let i := e.toContinuousLinearEquiv
  let F (p : ℝ × ℝ) := (tangentAtTilt P p.2 p.1, p.2)
  let z := (l, y)
  have hA : AnalyticAt ℝ F z := by
    have hS := (analyticAt_secantMeanAtTilt P hl).comp (analyticAt_fst (p := z))
    have hV := (analyticAt_stepMean P.weights hl).comp (analyticAt_fst (p := z))
    exact (hS.add (hV.mul analyticAt_snd)).prod analyticAt_snd
  have hD : HasFDerivAt F (i : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z := by
    have hX : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      hasFDerivAt_fst
    have hS := (hasDerivAt_secantMeanAtTilt P hl).hasFDerivAt.comp z hX
    have hV := (hasDerivAt_stepMean P.weights hl).hasFDerivAt.comp z hX
    have h := (hS.add (hV.fun_mul hasFDerivAt_snd)).prodMk hasFDerivAt_snd
    convert h using 1
    apply ContinuousLinearMap.ext
    intro t
    apply Prod.ext
    · change d * t.1 + v * t.2 = t.1 * secantMeanDerivativeAtTilt P l +
        (stepMean P.weights l * t.2 + y * (t.1 * (-rowVariance q l)))
      have hH := arcticHeight_mul_variance (F₂ := secantMeanDerivativeAtTilt P) hq hl
      rw [← curveHeightAtTilt_eq_arcticHeight P hl] at hH
      dsimp only [d, v]
      linear_combination t.1 * hH
    · rfl
  have hS : HasStrictFDerivAt F (i : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z :=
    hD.fderiv ▸ hA.hasStrictFDerivAt
  let E := hS.toOpenPartialHomeomorph F
  have hE : (E : (ℝ × ℝ) → ℝ × ℝ) = F := hS.toOpenPartialHomeomorph_coe
  have hSrc : z ∈ E.source := hS.mem_toOpenPartialHomeomorph_source
  have hAt : E z = (tangentAtTilt P y l, y) := congrFun hE z
  have hDst : (tangentAtTilt P y l, y) ∈ E.target := hAt ▸ E.map_source hSrc
  have hBase : E.symm (tangentAtTilt P y l, y) = z := hAt ▸ E.left_inv hSrc
  have hEDeriv : fderiv ℝ (E : (ℝ × ℝ) → ℝ × ℝ) z = i := hE ▸ hD.fderiv
  have hG := E.analyticAt_symm' hSrc (hE ▸ hA) hEDeriv
  rw [hAt] at hG
  refine ⟨E.symm, hG, hBase, ?_⟩
  filter_upwards [E.open_target.eventually_mem hDst] with w hw
  have he' : F (E.symm w) = w := by rw [← hE]; exact E.right_inv hw
  have h2 := congrArg Prod.snd he'
  have h1 := congrArg Prod.fst he'
  change (E.symm w).2 = w.2 at h2
  change tangentAtTilt P (E.symm w).2 (E.symm w).1 = w.1 at h1
  rwa [h2] at h1

/-- The lower branch in (1.14) depends analytically on the two spatial coordinates. -/
theorem analyticAt_leftTangentTilt (P : Parameters) {z : ℝ × ℝ}
    (hz : z ∈ largeDeviationDomain P) : AnalyticAt ℝ (leftTangentTilt P) z := by
  let l := leftTangentTilt P z
  obtain ⟨⟨hl, hlt⟩, he⟩ := leftTangentTilt_spec P hz
  change 0 < l at hl
  change l < curveTiltAtHeight P z.2 at hlt
  change tangentAtTilt P z.2 l = z.1 at he
  have hne := (curveHeightAtTilt_strictMonoOn P hl (curveTiltAtHeight_pos P hz.1) hlt).ne
  rw [curveHeightAtTilt_curveTiltAtHeight P hz.1] at hne
  obtain ⟨ρ, hA, hρ, hEq⟩ := tangent_inverse_germ P hl hne
  rw [he, Prod.mk.eta] at hA hρ hEq
  have hF : AnalyticAt ℝ (fun w => (ρ w).1) z := analyticAt_fst.comp hA
  have hC := hF.continuousAt
  have hV := (hasDerivAt_curveTiltAtHeight P hz.1).continuousAt.comp continuous_snd.continuousAt
  have h0 : (0 : ℝ) < (ρ z).1 := by rwa [hρ]
  have hL : (ρ z).1 < curveTiltAtHeight P z.2 := by rwa [hρ]
  have hp : ∀ᶠ w in 𝓝 z, 0 < (ρ w).1 := hC (Ioi_mem_nhds h0)
  have hBranch : ∀ᶠ w in 𝓝 z, (ρ w).1 < curveTiltAtHeight P w.2 := hC.eventually_lt hV hL
  apply hF.congr
  filter_upwards [(isOpen_largeDeviationDomain P).eventually_mem hz, hEq, hp, hBranch] with w hw ht h0 hL
  exact (existsUnique_left_tangentTilt P hw.1 hw.2.1).unique ⟨⟨h0, hL⟩, ht⟩
    (leftTangentTilt_spec P hw)

/-- The upper branch in (1.14) depends analytically on the two spatial coordinates. -/
theorem analyticAt_rightTangentTilt (P : Parameters) {z : ℝ × ℝ}
    (hz : z ∈ largeDeviationDomain P) : AnalyticAt ℝ (rightTangentTilt P) z := by
  let l := rightTangentTilt P z
  obtain ⟨hlt, he⟩ := rightTangentTilt_spec P hz
  change curveTiltAtHeight P z.2 < l at hlt
  change tangentAtTilt P z.2 l = z.1 at he
  have hy := curveTiltAtHeight_pos P hz.1
  have hl := hy.trans hlt
  have hne := (curveHeightAtTilt_strictMonoOn P hy hl hlt).ne'
  rw [curveHeightAtTilt_curveTiltAtHeight P hz.1] at hne
  obtain ⟨ρ, hA, hρ, hEq⟩ := tangent_inverse_germ P hl hne
  rw [he, Prod.mk.eta] at hA hρ hEq
  have hF : AnalyticAt ℝ (fun w => (ρ w).1) z := analyticAt_fst.comp hA
  have hV := (hasDerivAt_curveTiltAtHeight P hz.1).continuousAt.comp continuous_snd.continuousAt
  have hL : curveTiltAtHeight P z.2 < (ρ z).1 := by rwa [hρ]
  have hBranch : ∀ᶠ w in 𝓝 z, curveTiltAtHeight P w.2 < (ρ w).1 := hV.eventually_lt hF.continuousAt hL
  apply hF.congr
  filter_upwards [(isOpen_largeDeviationDomain P).eventually_mem hz, hEq, hBranch] with w hw ht hL
  exact (existsUnique_right_tangentTilt P hw.1 hw.2.1 hw.2.2).unique ⟨hL, ht⟩
    (rightTangentTilt_spec P hw)

theorem analyticAt_jointTangentParameters (P : Parameters) {z : ℝ × ℝ}
    (hz : z ∈ largeDeviationDomain P) : AnalyticAt ℝ (jointTangentParameters P) z := by
  have hL := analyticAt_leftTangentTilt P hz
  have hR := analyticAt_rightTangentTilt P hz
  have hl := (leftTangentTilt_spec P hz).1.1
  have hr := (curveTiltAtHeight_pos P hz.1).trans (rightTangentTilt_spec P hz).1
  exact (hR.sub hL).prod (((analyticAt_rowFreeEnergy P.weights hr).comp hR).sub
    ((analyticAt_rowFreeEnergy P.weights hl).comp hL))

end Probe

end

end SixVertexJams
