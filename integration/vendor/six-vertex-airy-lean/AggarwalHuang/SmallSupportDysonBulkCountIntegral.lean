import AggarwalHuang.SmallSupportDysonCentralCount
import AggarwalHuang.CircleVerticalWeightedGaussianMass
import AggarwalHuang.DysonVerticalPhaseDerivativeCircle
import AggarwalHuang.DysonCountPhaseFactor

/-!
# The complete actual bulk count contour integral
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

def bulkCountDerivativeConstant (h : ℝ) : ℝ := 2*(1+3/h)*(25+2/h)

def bulkDysonCountConstant (h : ℝ) : ℝ :=
  43200+bulkCountDerivativeConstant h*(4096*(3+16/h)/h^2)

theorem norm_smallSupport_bulkCountIntegrand_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i,|x i|≤(1/100:ℝ)) {u v r α h : ℝ} (hh : 0<h) (hv : h≤v)
    (hMass : dysonHeightMass x u v=criticalCount m)
    (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ)) (huEq : u=r*Real.cos α) (hvEq : v=r*Real.sin α)
    (p : ℝ×ℝ) (hp : p.2≠0) (hAway : (1/20:ℝ)≤|u| ∨ v/2≤|p.2|) :
    ‖dysonCircleVerticalCountIntegrand (criticalCount m)⁻¹ u r
      (dysonGraphEdge (criticalCount m)⁻¹ x u v) x p‖≤
      bulkCountDerivativeConstant h*((1+|p.2|)*circleVerticalGaussianMass (criticalCount m) v r α p) := by
  let N := criticalCount m
  let t := N⁻¹
  let y := dysonGraphEdge t x u v
  let W := verticalLinePoint u p.2
  let Z := circleMap (0:ℂ) r p.1
  let D := (W-(y:ℂ))/(t:ℂ)+∑ i,(W-(x i:ℂ))⁻¹
  have hN : 0<N := criticalCount_pos m
  have ht : 0<t := inv_pos.mpr hN
  have hvP : 0<v := hh.trans_le hv
  have hrP : 0<r := by linarith only [hr]
  have hCenter : u^2+v^2=r^2 := by
    rw [huEq,hvEq]
    nlinarith only [Real.sin_sq_add_cos_sq α]
  have hz : ‖Z‖=r := by rw [norm_circleMap_zero,abs_of_pos hrP]
  have hNodeZ (i : Fin (m+1)) : Z≠(x i:ℂ) := by
    intro he
    have hAbs : |x i|=r := by simpa only [he,Complex.norm_real,Real.norm_eq_abs] using hz
    exact ((hx i).trans_lt (by linarith only [hr] : (1/100:ℝ)<r)).ne hAbs
  have hSlit (i : Fin (m+1)) : W-(x i:ℂ)∈Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    exact Or.inr (by simpa only [W,Complex.sub_im,verticalLinePoint_im,Complex.ofReal_im,sub_zero] using hp)
  have hFac := gaussianInverseHeat_simplePole_eq_phaseDerivative x ht y W Z hSlit hNodeZ
  have hRaw : dysonCircleVerticalCountIntegrand t u r y x p=
      (Z*I)*I*(D/(W-Z))*Complex.exp (finiteDysonPhase t y x W-finiteDysonPhase t y x Z) := by
    unfold dysonCircleVerticalCountIntegrand
    dsimp only
    calc
      _ = (Z*I)*I*((gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y Z)⁻¹*
          deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y) W/(W-Z)) := by ring
      _ = _ := by rw [hFac]; ring
  have hQ := norm_smallSupport_dysonVerticalPhaseDerivative_div_circlePole_le hx hh hv hrHi hMass hCenter Z hz hAway
  change ‖D/(W-Z)‖≤bulkCountDerivativeConstant h*N*(1+|p.2|) at hQ
  have hPhase := norm_exp_smallSupport_vertical_circle_twoSaddles_le hx hvP hvP hMass hMass
    hrP.le (by linarith only [hrHi]) hCenter hp Z hz
  dsimp only at hPhase
  have hExp : (finiteDysonPhase t y x W-finiteDysonPhase t y x (verticalLinePoint u v))-
      (finiteDysonPhase t y x Z-finiteDysonPhase t y x (verticalLinePoint u v))=
      finiteDysonPhase t y x W-finiteDysonPhase t y x Z := by ring
  rw [hExp] at hPhase
  conv_rhs at hPhase => rw [sub_eq_add_neg,Real.exp_add]
  rw [show Z.re=r*Real.cos p.1 from re_circleMap_zero _ _,huEq] at hPhase
  rw [hRaw,norm_mul,norm_mul,norm_mul,norm_mul,hz,Complex.norm_I,mul_one,mul_one]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul hQ hPhase (norm_nonneg _) (by unfold bulkCountDerivativeConstant; positivity)) hrP.le
  convert h using 1 <;> (try simp only [circleVerticalGaussianMass,neg_mul]) <;> ring

theorem integrable_smallSupport_bulkCount_on_away_and_norm_integral_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : ∀ i,|x i|≤(1/100:ℝ))
    {u v r α h : ℝ} (hN : 2≤criticalCount m) (hh : 0<h) (hv : h≤v) (hvHi : v≤2)
    (hMass : dysonHeightMass x u v=criticalCount m)
    (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ)) (hα : α∈Ioo 0 Real.pi)
    (huEq : u=r*Real.cos α) (hvEq : v=r*Real.sin α)
    (R : Set (ℝ×ℝ)) (hR : MeasurableSet R)
    (hAway : ∀ p∈R,(1/20:ℝ)≤|u| ∨ v/2≤|p.2|) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    let t := (criticalCount m)⁻¹
    let y := dysonGraphEdge t x u v
    let H := R.indicator (dysonCircleVerticalCountIntegrand t u r y x)
    Integrable H (μ.prod volume) ∧ ‖∫ p : ℝ×ℝ,H p ∂μ.prod volume‖≤
      bulkCountDerivativeConstant h*(4096*(3+16/h)/h^2) := by
  intro μ t y H
  let G (p : ℝ×ℝ) := (1+|p.2|)*circleVerticalGaussianMass (criticalCount m) v r α p
  let C := bulkCountDerivativeConstant h
  have hC : 0≤C := by unfold C bulkCountDerivativeConstant; positivity
  obtain ⟨hGI,hGB⟩ := integrable_circleVerticalGaussianMass_weighted_and_integral_le hN hh hv hvHi
    (by linarith only [hr]) (by linarith only [hrHi]) hα (by simpa only [hvEq] using hv)
  have hFM : Measurable (dysonCircleVerticalCountIntegrand t u r y x) := by
    have hDC := continuous_gaussianInverseHeatIntegrand_deriv (dysonStartingPolynomial x) t y
    have hFC := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y).continuous
    unfold dysonCircleVerticalCountIntegrand verticalLinePoint
    dsimp only
    fun_prop
  have hNonzero : ∀ᵐ p : ℝ×ℝ ∂μ.prod volume,p.2≠0 :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_singleton (0:ℝ)).compl.preimage measurable_snd)).2
      (ae_of_all _ fun _ => ae_iff.mpr (by simp))
  have hDom : ∀ᵐ p : ℝ×ℝ ∂μ.prod volume,‖H p‖≤C*G p := hNonzero.mono fun p hp => by
    by_cases hpr : p∈R
    · rw [show H p=dysonCircleVerticalCountIntegrand t u r y x p from indicator_of_mem hpr _]
      exact norm_smallSupport_bulkCountIntegrand_le hx hh hv hMass hr hrHi huEq hvEq p hp (hAway p hpr)
    · rw [show H p=0 from indicator_of_notMem hpr _,norm_zero]
      unfold G circleVerticalGaussianMass
      have hNP : 0≤criticalCount m := (criticalCount_pos m).le
      have hrP : 0≤r := by linarith only [hr]
      positivity
  have hHI : Integrable H (μ.prod volume) := (hGI.const_mul C).mono' (hFM.indicator hR).aestronglyMeasurable hDom
  refine ⟨hHI,(norm_integral_le_of_norm_le (hGI.const_mul C) hDom).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hGB hC

theorem integrable_smallSupport_bulkCount_and_norm_integral_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : ∀ i,|x i|≤(1/100:ℝ))
    {u v r α h : ℝ} (hN : 2≤criticalCount m) (hh : 0<h) (hv : h≤v)
    (hMass : dysonHeightMass x u v=criticalCount m)
    (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ)) (hα : α∈Ioo 0 Real.pi)
    (huEq : u=r*Real.cos α) (hvEq : v=r*Real.sin α) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    let t := (criticalCount m)⁻¹
    let y := dysonGraphEdge t x u v
    let F := dysonCircleVerticalCountIntegrand t u r y x
    Integrable F (μ.prod volume) ∧ ‖∫ p : ℝ×ℝ,F p ∂μ.prod volume‖≤bulkDysonCountConstant h := by
  intro μ t y F
  have hvP : 0<v := hh.trans_le hv
  have hCenter : u^2+v^2=r^2 := by rw [huEq,hvEq]; nlinarith only [Real.sin_sq_add_cos_sq α]
  have hvHi : v≤2 := by
    have h := mul_le_mul_of_nonneg_left (Real.sin_le_one α) (show 0≤r by linarith only [hr])
    rw [←hvEq] at h
    linarith only [h,hrHi]
  by_cases hu : |u|≤(1/20:ℝ)
  · let A : Set (ℝ×ℝ) := {p | |p.2|≤v/2}
    have hA : MeasurableSet A := by apply measurableSet_le; fun_prop; exact measurable_const
    obtain ⟨hLI,hLB⟩ := integrable_smallSupport_centralCount_full_and_norm_integral_le hx hu hvP hMass hr hrHi hCenter
    obtain ⟨hHI,hHB⟩ := integrable_smallSupport_bulkCount_on_away_and_norm_integral_le hx hN hh hv hvHi
      hMass hr hrHi hα huEq hvEq Aᶜ hA.compl (fun p hp => Or.inr (lt_of_not_ge (show ¬|p.2|≤v/2 from hp)).le)
    have hSplit (p : ℝ×ℝ) : F p=A.indicator F p+Aᶜ.indicator F p := by
      by_cases hp : p∈A <;> simp [hp]
    have hFI : Integrable F (μ.prod volume) := (hLI.add hHI).congr (ae_of_all _ fun p => (hSplit p).symm)
    refine ⟨hFI,?_⟩
    rw [integral_congr_ae (ae_of_all _ hSplit),integral_add hLI hHI]
    have hExp : Real.exp (-criticalCount m/20)≤1 := Real.exp_le_one_iff.mpr (by have hNP := (criticalCount_pos m).le; linarith)
    exact ((norm_add_le _ _).trans (add_le_add hLB hHB)).trans (by unfold bulkDysonCountConstant; nlinarith only [hExp])
  · obtain ⟨hI,hB⟩ := integrable_smallSupport_bulkCount_on_away_and_norm_integral_le hx hN hh hv hvHi
      hMass hr hrHi hα huEq hvEq univ MeasurableSet.univ (fun _ _ => Or.inl (le_of_not_ge hu))
    simp only [indicator_univ] at hI hB
    refine ⟨hI,hB.trans ?_⟩
    unfold bulkDysonCountConstant
    linarith

end
end AggarwalHuang
