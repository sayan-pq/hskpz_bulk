import AggarwalHuang.MorseLocalFarPairIntegral

/-! # A Gaussian strip estimate with a small horizontal Morse core -/
namespace AggarwalHuang
open Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem small_ascent_far_gaussian_strip_integrable_integral_norm_le
    {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    {P r : ℝ} (hP : 2 ≤ P) (hr : 0 < r)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hSub : S ⊆ Icc (-(r/30)) (r/30) ×ˢ Ioi ((P^2)⁻¹))
    (f V Z W : ℝ → ℂ) (β : ℝ → ℝ) {F : ℝ × ℝ → 𝔼}
    (hM : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict S))
    (hBeta : ∀ p ∈ S,0 ≤ β p.1 ∧ β p.1 ≤ 100*(P^2)⁻¹)
    (hPair : ∀ p ∈ S,r*‖V p.1‖*‖W p.2‖/‖f p.1-Z p.2‖^2 ≤
      1024*(1+p.2⁻¹)*(1+(Real.log (‖f p.1-star (Z p.2)‖/‖f p.1-Z p.2‖))^2))
    (hLog : ∀ p ∈ S,|Real.log (‖f p.1-star (Z p.2)‖/‖f p.1-Z p.2‖)| ≤
      2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1000+11*(β p.1+p.2))
    (hDom : ∀ p ∈ S,‖F p‖ ≤ 9*localFarPhaseWeightedPair f V Z W β p) :
    IntegrableOn F S ((volume : Measure ℝ).prod volume) ∧
      (∫ p in S,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 1000000000000000*(Real.log P)^4 := by
  let C := dysonNearFarLogConstant P
  let T := Icc (-(r/30)) (r/30) ×ˢ Ioi ((P^2)⁻¹)
  let μ := (volume : Measure ℝ).restrict (Icc (-(r/30)) (r/30))
  let ν := (volume : Measure ℝ).restrict (Ioi ((P^2)⁻¹))
  let E := fun p : ℝ × ℝ => (9216*C^2/r)*exponentialQuarticPoleWeight p.2
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hG : Integrable exponentialQuarticPoleWeight ν := integrableOn_exponentialQuarticPoleWeight hε
  have hOne : Integrable (fun _ : ℝ => (1:ℝ)) μ := integrable_const 1
  have hE : Integrable E (μ.prod ν) := by
    have h := (hOne.mul_prod hG).const_mul (9216*C^2/r)
    simpa only [one_mul] using h
  have hET : IntegrableOn E T ((volume : Measure ℝ).prod volume) := by
    simpa only [E,T,μ,ν,IntegrableOn,Measure.prod_restrict] using hE
  have hDomE (p : ℝ × ℝ) (hp : p ∈ S) : ‖F p‖ ≤ E p := by
    have hq : 0 < p.2 := hε.trans (hSub hp).2
    have hSmallPair : (r/64)*‖V p.1‖*‖W p.2‖/‖f p.1-Z p.2‖^2 ≤
        16*(1+p.2⁻¹)*(1+(Real.log (‖f p.1-star (Z p.2)‖/‖f p.1-Z p.2‖))^2) := by
      have h := mul_le_mul_of_nonneg_left (hPair p hp) (by norm_num : (0:ℝ) ≤ 1/64)
      convert h using 1 <;> ring
    have hK := localFarPhaseWeightedPair_le_quartic_envelope hP (by positivity : 0 < r/64)
      f V Z W β hq (hBeta p hp).1 (hBeta p hp).2 hSmallPair (hLog p hp)
    have h := (hDom p hp).trans (mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ) ≤ 9))
    convert h using 1
    dsimp only [E,C]
    ring
  have hI : IntegrableOn F S ((volume : Measure ℝ).prod volume) :=
    (hET.mono_set hSub).mono' hM ((ae_restrict_mem hS).mono hDomE)
  have hCompare := integral_mono_ae hI.norm (hET.mono_set hSub) ((ae_restrict_mem hS).mono hDomE)
  have hPos : ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict T,0 ≤ E p := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioi)] with p hp
    exact mul_nonneg (by dsimp only [C];positivity) (exponentialQuarticPoleWeight_nonneg (hε.trans hp.2).le)
  have hSetCompare := setIntegral_mono_set hET hPos (ae_of_all _ fun _ hmem => hSub hmem)
  have hMeasure : (∫ _ : ℝ,(1:ℝ) ∂μ)=r/15 := by
    rw [integral_const]
    simp only [μ,MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,mul_one,
      Real.volume_real_Icc_of_le (by linarith only [hr] : -(r/30) ≤ r/30)]
    ring
  have hExact : (∫ p in T,E p ∂((volume : Measure ℝ).prod volume))=
      (9216/15:ℝ)*C^2*(∫ q,exponentialQuarticPoleWeight q ∂ν) := by
    change (∫ p,E p ∂((volume : Measure ℝ).prod volume).restrict T)=_
    rw [show ((volume : Measure ℝ).prod volume).restrict T=μ.prod ν by
      simp only [T,μ,ν,Measure.prod_restrict]]
    have h := integral_prod_mul (μ:=μ) (ν:=ν) (fun _ : ℝ => (1:ℝ)) exponentialQuarticPoleWeight
    simp only [one_mul,hMeasure] at h
    dsimp only [E]
    rw [integral_const_mul,h]
    field_simp [hr.ne']
  have hFinal := hCompare.trans (hSetCompare.trans_eq hExact)
  have hMoment : (∫ q,exponentialQuarticPoleWeight q ∂ν) ≤ 182*Real.log P :=
    integral_exponentialQuarticPoleWeight_le_log hP
  have hBound := hFinal.trans (mul_le_mul_of_nonneg_left hMoment (by positivity : 0 ≤ (9216/15:ℝ)*C^2))
  have hL := dyson_log_two_le_log_count hP
  have hL0 : 0 ≤ Real.log P := by linarith only [hL]
  obtain ⟨hC,hCB⟩ := dysonNearFarLogConstant_bounds hP
  have hSq := (sq_le_sq₀ (by linarith only [hC] : 0 ≤ dysonNearFarLogConstant P)
    (by positivity : 0 ≤ 10000*Real.log P)).mpr hCB
  have hScaled := mul_le_mul_of_nonneg_right hSq (by positivity : 0 ≤ (9216/15:ℝ)*182*Real.log P)
  have hLift := mul_le_mul_of_nonneg_right hL (pow_nonneg hL0 3)
  refine ⟨hI,?_⟩
  dsimp only [C] at hBound
  nlinarith only [hBound,hScaled,hLift,pow_nonneg hL0 4]

end
end AggarwalHuang
