import AggarwalHuang.SeparatedCirclePoleBounds

/-!
# Integrated Gaussian pole bounds for separated saddle circles
-/

namespace AggarwalHuang

open Set Complex MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

theorem integrable_circleVerticalGaussianPole_near_and_integral_le
    {N v c r α g : ℝ} (hN : 0<N) (hv : 0<v) (hr : 0<r) (hrHi : r≤2)
    (hα : α∈Ioo 0 Real.pi) (hg : 0<g) (hGap : g≤|c-r*Real.cos α|) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    let A : Set (ℝ×ℝ) := {p | |r*Real.cos p.1-r*Real.cos α|≤g/2}
    let F := A.indicator (circleVerticalGaussianPole N v c r α)
    Integrable F (μ.prod volume) ∧
      (∫ p : ℝ×ℝ, F p ∂μ.prod volume)≤4096/(g*v*(r*Real.sin α)) := by
  intro μ A F
  let fw (a : ℝ) := Real.exp (-(N*v^2/64)*(|a|-v)^2)
  let fc (θ : ℝ) := Real.exp (-(N/2)*(r*Real.cos θ-r*Real.cos α)^2)
  let M (p : ℝ×ℝ) := (4*N/g)*(fc p.1*fw p.2)
  have hA : MeasurableSet A := by
    apply measurableSet_le
    · fun_prop
    · exact measurable_const
  have hFm : AEStronglyMeasurable F (μ.prod volume) :=
    ((measurable_circleVerticalGaussianPole _ _ _ _ _).indicator hA).aestronglyMeasurable
  obtain ⟨hwI,hwB⟩ := critical_vertical_gaussian_mass_le hN hv
  have hcI : Integrable fc μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by linarith only [Real.pi_pos] : -Real.pi≤Real.pi)).mp
      ((by unfold fc; fun_prop : Continuous fc).intervalIntegrable _ _)
  have hcB : (∫ θ : ℝ, fc θ ∂μ)≤32/(Real.sqrt N*(r*Real.sin α)) := by
    rw [show (∫ θ : ℝ, fc θ ∂μ)=∫ θ in (-Real.pi)..Real.pi, fc θ from
      (intervalIntegral.integral_of_le (by linarith only [Real.pi_pos] : -Real.pi≤Real.pi)).symm]
    exact critical_circle_gaussian_mass_le hN hr hα
  have hMI : Integrable M (μ.prod volume) := (hcI.mul_prod hwI).const_mul (4*N/g)
  have hDom (p : ℝ×ℝ) : F p≤M p := by
    by_cases hp : p∈A
    · rw [show F p=circleVerticalGaussianPole N v c r α p from indicator_of_mem hp _]
      exact (circleVerticalGaussianPole_near_le hN.le hr.le hrHi hg hGap hp).trans_eq (by
        dsimp only [M,fc,fw]
        ring)
    · rw [show F p=0 from indicator_of_notMem hp _]
      dsimp only [M,fc,fw]
      positivity
  have hFn (p : ℝ×ℝ) : 0≤F p := by
    by_cases hp : p∈A
    · rw [show F p=circleVerticalGaussianPole N v c r α p from indicator_of_mem hp _]
      exact circleVerticalGaussianPole_nonneg hN.le hr.le _ _ _ _
    · rw [show F p=0 from indicator_of_notMem hp _]
  have hFI : Integrable F (μ.prod volume) := hMI.mono' hFm (ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (hFn p)]
    exact hDom p)
  refine ⟨hFI,?_⟩
  have h := integral_mono_ae hFI hMI (ae_of_all _ hDom)
  have hMVal : (∫ p : ℝ×ℝ, M p ∂μ.prod volume)=
      (4*N/g)*(∫ θ : ℝ, fc θ ∂μ)*(∫ a : ℝ, fw a) := by
    dsimp only [M]
    rw [integral_const_mul,integral_prod_mul]
    ring
  rw [hMVal] at h
  have hV₂ : 0<r*Real.sin α := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2)
  have hMass : (4*N/g)*(∫ θ : ℝ, fc θ ∂μ)*(∫ a : ℝ, fw a)≤
      (4*N/g)*(32/(Real.sqrt N*(r*Real.sin α)))*(32/(Real.sqrt N*v)) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hcB (by positivity)
    · exact hwB
    · exact integral_nonneg (fun a => Real.exp_nonneg _)
    · positivity
  refine h.trans (hMass.trans_eq ?_)
  have hS : Real.sqrt N≠0 := (Real.sqrt_pos.mpr hN).ne'
  field_simp [hg.ne',hv.ne',hr.ne',(Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne',hS]
  nlinarith only [Real.sq_sqrt hN.le]

theorem integrable_circleVerticalGaussianPole_far_compact_and_integral_le
    {N v c r α g : ℝ} (hN : 0≤N) (hr : (1/2:ℝ)≤r) (hrHi : r≤2)
    (hc : |c|≤2) (hg : 0<g) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    let ν := (volume : Measure ℝ).restrict (Ioc (-2:ℝ) 2)
    let A : Set (ℝ×ℝ) := {p | g/2 < |r*Real.cos p.1-r*Real.cos α|}
    let F := A.indicator (circleVerticalGaussianPole N v c r α)
    Integrable F (μ.prod ν) ∧
      (∫ p : ℝ×ℝ, F p ∂μ.prod ν)≤432*N*Real.exp (-(N*g^2/8)) := by
  intro μ ν A F
  let C := 2*N*Real.exp (-(N*g^2/8))
  let P (p : ℝ×ℝ) := ‖(verticalLinePoint c p.2-circleMap 0 r p.1)⁻¹‖
  have hC : 0≤C := by dsimp only [C]; positivity
  have hr₀ : 0≤r := by linarith only [hr]
  have hA : MeasurableSet A := by apply measurableSet_lt; exact measurable_const; fun_prop
  have hFm : AEStronglyMeasurable F (μ.prod ν) :=
    ((measurable_circleVerticalGaussianPole _ _ _ _ _).indicator hA).aestronglyMeasurable
  obtain ⟨hPI,hPB⟩ := integrable_circle_vertical_compact_pole_and_integral_le hr hrHi hc
  have hMI : Integrable (fun p => C*P p) (μ.prod ν) := hPI.const_mul C
  have hDom (p : ℝ×ℝ) : F p≤C*P p := by
    by_cases hp : p∈A
    · rw [show F p=circleVerticalGaussianPole N v c r α p from indicator_of_mem hp _]
      exact circleVerticalGaussianPole_far_le hN hr₀ hrHi hg (show g/2≤|r*Real.cos p.1-r*Real.cos α| from hp.le)
    · rw [show F p=0 from indicator_of_notMem hp _]
      exact mul_nonneg hC (norm_nonneg _)
  have hFn (p : ℝ×ℝ) : 0≤F p := by
    by_cases hp : p∈A
    · rw [show F p=circleVerticalGaussianPole N v c r α p from indicator_of_mem hp _]
      exact circleVerticalGaussianPole_nonneg hN hr₀ _ _ _ _
    · rw [show F p=0 from indicator_of_notMem hp _]
  have hFI : Integrable F (μ.prod ν) := hMI.mono' hFm (ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (hFn p)]
    exact hDom p)
  refine ⟨hFI,?_⟩
  have h := integral_mono_ae hFI hMI (ae_of_all _ hDom)
  rw [integral_const_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hPB hC).trans_eq (by dsimp only [C]; ring))

theorem integrable_circleVerticalGaussianPole_far_tail_and_integral_le
    {N v c r α g : ℝ} (hN : 0<N) (hv : 0<v) (hr : 0≤r) (hrHi : r≤(3/2:ℝ))
    (hg : 0<g) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    let ν := (volume : Measure ℝ).restrict (Ioc (-2:ℝ) 2)ᶜ
    let A : Set (ℝ×ℝ) := {p | g/2 < |r*Real.cos p.1-r*Real.cos α|}
    let F := A.indicator (circleVerticalGaussianPole N v c r α)
    Integrable F (μ.prod ν) ∧
      (∫ p : ℝ×ℝ, F p ∂μ.prod ν)≤256*Real.pi*N*Real.exp (-(N*g^2/8))/(Real.sqrt N*v) := by
  intro μ ν A F
  let C := 4*N*Real.exp (-(N*g^2/8))
  let fw (a : ℝ) := Real.exp (-(N*v^2/64)*(|a|-v)^2)
  have hC : 0≤C := by dsimp only [C]; positivity
  have hA : MeasurableSet A := by apply measurableSet_lt; exact measurable_const; fun_prop
  have hFm : AEStronglyMeasurable F (μ.prod ν) :=
    ((measurable_circleVerticalGaussianPole _ _ _ _ _).indicator hA).aestronglyMeasurable
  obtain ⟨hwI,hwB⟩ := critical_vertical_gaussian_mass_le hN hv
  have hMI : Integrable (fun p : ℝ×ℝ => C*fw p.2) (μ.prod ν) := by
    simpa only [one_mul] using ((integrable_const (1:ℝ) : Integrable (fun _ : ℝ => (1:ℝ)) μ).mul_prod
      (hwI.restrict (s:=(Ioc (-2:ℝ) 2)ᶜ))).const_mul C
  have hTail : ∀ᵐ p ∂μ.prod ν, p.2∉Ioc (-2:ℝ) 2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.compl.preimage measurable_snd)).2
      (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioc.compl)
  have hDom : ∀ᵐ p ∂μ.prod ν, F p≤C*fw p.2 := by
    filter_upwards [hTail] with p hp
    by_cases hpa : p∈A
    · rw [show F p=circleVerticalGaussianPole N v c r α p from indicator_of_mem hpa _]
      have ha : 2≤|p.2| := by
        by_contra ha
        have hAbs : |p.2|<2 := lt_of_not_ge ha
        exact hp ⟨(abs_lt.mp hAbs).1,(abs_lt.mp hAbs).2.le⟩
      exact circleVerticalGaussianPole_far_tail_le hN.le hr hrHi hg hpa.le ha
    · rw [show F p=0 from indicator_of_notMem hpa _]
      exact mul_nonneg hC (Real.exp_nonneg _)
  have hFn (p : ℝ×ℝ) : 0≤F p := by
    by_cases hp : p∈A
    · rw [show F p=circleVerticalGaussianPole N v c r α p from indicator_of_mem hp _]
      exact circleVerticalGaussianPole_nonneg hN.le hr _ _ _ _
    · rw [show F p=0 from indicator_of_notMem hp _]
  have hFI : Integrable F (μ.prod ν) := hMI.mono' hFm (hDom.mono fun p hp => by
    rwa [Real.norm_of_nonneg (hFn p)])
  refine ⟨hFI,?_⟩
  have h := integral_mono_ae hFI hMI hDom
  have hOne : (∫ θ : ℝ, (1:ℝ) ∂μ)=2*Real.pi := by
    change (∫ θ in Ioc (-Real.pi) Real.pi, (1:ℝ))=2*Real.pi
    rw [←intervalIntegral.integral_of_le (by linarith only [Real.pi_pos] : -Real.pi≤Real.pi),
      intervalIntegral.integral_const]
    simp only [smul_eq_mul,mul_one]
    ring
  have hMVal : (∫ p : ℝ×ℝ, C*fw p.2 ∂μ.prod ν)=C*(2*Real.pi)*(∫ a : ℝ, fw a ∂ν) := by
    rw [integral_const_mul]
    rw [show (fun p : ℝ×ℝ => fw p.2)=(fun p : ℝ×ℝ => (1:ℝ)*fw p.2) by funext p; ring,
      integral_prod_mul (fun _ : ℝ => (1:ℝ)) fw,hOne]
    ring
  rw [hMVal] at h
  have hwCut : (∫ a : ℝ, fw a ∂ν)≤32/(Real.sqrt N*v) :=
    (setIntegral_le_integral hwI (ae_of_all _ fun _ => Real.exp_nonneg _)).trans hwB
  exact h.trans ((mul_le_mul_of_nonneg_left hwCut (mul_nonneg hC Real.two_pi_pos.le)).trans_eq
    (by dsimp only [C]; ring))

end
end AggarwalHuang
