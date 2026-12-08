import AggarwalHuang.DysonMorseFarGaussianPoleMass
import AggarwalHuang.ConjugatedFourPoleDomination

/-! # A genuine triple integral from local Cauchy mass and uniform far pole sections -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

theorem triple_inverse_le_half_single_times_squared {a b c : ℝ} (hb : 0 ≤ b) :
    1/(a*b*c) ≤ (1/b)*(1/a^2+1/c^2)/2 := by
  have hAM : a⁻¹*c⁻¹ ≤ ((a⁻¹)^2+(c⁻¹)^2)/2 := by nlinarith only [sq_nonneg (a⁻¹-c⁻¹)]
  have h := mul_le_mul_of_nonneg_left hAM (inv_nonneg.mpr hb)
  convert h using 1 <;> simp only [one_div,mul_inv_rev,inv_pow] <;> ring

theorem three_pole_far_sections_integrable_integral_norm_le
    (μ ν ρ : Measure ℝ) [SFinite μ] [SFinite ν] [SFinite ρ]
    (K A C : ℝ×ℝ → ℝ) {L M : ℝ} (hM : 0 ≤ M)
    (hKM : Measurable K) (hAM : Measurable A) (hCM : Measurable C)
    (hK0 : ∀ p,0 ≤ K p) (hA0 : ∀ p,0 ≤ A p) (hC0 : ∀ p,0 ≤ C p)
    (hKI : Integrable K (μ.prod ν)) (hKB : (∫ p,K p ∂μ.prod ν) ≤ L)
    (hAI : ∀ᵐ p ∂μ,Integrable (fun q => A (p,q)) ρ ∧ (∫ q,A (p,q) ∂ρ) ≤ M)
    (hCI : ∀ᵐ p ∂ν,Integrable (fun q => C (p,q)) ρ ∧ (∫ q,C (p,q) ∂ρ) ≤ M)
    (F : (ℝ×ℝ)×ℝ → ℂ) (hFM : AEStronglyMeasurable F ((μ.prod ν).prod ρ))
    (hDom : ∀ᵐ p ∂(μ.prod ν).prod ρ,‖F p‖ ≤ K p.1*(A (p.1.1,p.2)+C (p.1.2,p.2))) :
    Integrable F ((μ.prod ν).prod ρ) ∧
      (∫ p,‖F p‖ ∂(μ.prod ν).prod ρ) ≤ 2*M*L := by
  let G := fun p : (ℝ×ℝ)×ℝ => K p.1*(A (p.1.1,p.2)+C (p.1.2,p.2))
  have hGM : Measurable G := by dsimp only [G];fun_prop
  have hG0 (p : (ℝ×ℝ)×ℝ) : 0 ≤ G p := mul_nonneg (hK0 _) (add_nonneg (hA0 _) (hC0 _))
  have hSections : ∀ᵐ p ∂μ.prod ν,
      (Integrable (fun q => A (p.1,q)) ρ ∧ (∫ q,A (p.1,q) ∂ρ) ≤ M) ∧
      (Integrable (fun q => C (p.2,q)) ρ ∧ (∫ q,C (p.2,q) ∂ρ) ≤ M) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hAI,Measure.quasiMeasurePreserving_snd.ae hCI] with p hA hC
    exact ⟨hA,hC⟩
  have hSectionI : ∀ᵐ p ∂μ.prod ν,Integrable (fun q => G (p,q)) ρ := by
    filter_upwards [hSections] with p hp
    exact (hp.1.1.add hp.2.1).const_mul (K p)
  have hInnerBound : ∀ᵐ p ∂μ.prod ν,(∫ q,‖G (p,q)‖ ∂ρ) ≤ (2*M)*K p := by
    filter_upwards [hSections] with p hp
    have hNorm : (fun q => ‖G (p,q)‖)=(fun q => G (p,q)) :=
      funext (fun q => (Real.norm_eq_abs _).trans (abs_of_nonneg (hG0 (p,q))))
    rw [hNorm]
    change (∫ q,K p*(A (p.1,q)+C (p.2,q)) ∂ρ) ≤ _
    rw [integral_const_mul,integral_add hp.1.1 hp.2.1]
    have h := mul_le_mul_of_nonneg_left (add_le_add hp.1.2 hp.2.2) (hK0 p)
    convert h using 1; ring
  have hInnerM : AEStronglyMeasurable (fun p : ℝ×ℝ => ∫ q,‖G (p,q)‖ ∂ρ) (μ.prod ν) :=
    hGM.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  have hScaledI : Integrable (fun p => (2*M)*K p) (μ.prod ν) := hKI.const_mul _
  have hInnerI : Integrable (fun p : ℝ×ℝ => ∫ q,‖G (p,q)‖ ∂ρ) (μ.prod ν) :=
    hScaledI.mono' hInnerM (hInnerBound.mono (fun p hp => by
      rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact hp))
  have hGI : Integrable G ((μ.prod ν).prod ρ) :=
    (integrable_prod_iff hGM.aestronglyMeasurable).mpr ⟨hSectionI,hInnerI⟩
  have hGB : (∫ p,‖G p‖ ∂(μ.prod ν).prod ρ) ≤ 2*M*L := by
    rw [integral_prod _ hGI.norm]
    calc
      _ ≤ ∫ p,(2*M)*K p ∂μ.prod ν := integral_mono_ae hInnerI hScaledI hInnerBound
      _ = (2*M)*(∫ p,K p ∂μ.prod ν) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hKB (by positivity)
  have hFI : Integrable F ((μ.prod ν).prod ρ) := hGI.mono' hFM hDom
  refine ⟨hFI,?_⟩
  have hNG : (fun p => ‖G p‖)=G := funext (fun p => (Real.norm_eq_abs _).trans (abs_of_nonneg (hG0 p)))
  calc
    _ ≤ ∫ p,G p ∂(μ.prod ν).prod ρ := integral_mono_ae hFI.norm hGI hDom
    _ = ∫ p,‖G p‖ ∂(μ.prod ν).prod ρ := congrArg (fun H => ∫ p,H p ∂(μ.prod ν).prod ρ) hNG.symm
    _ ≤ _ := hGB


theorem farGaussianPoleSection_reflected_integrable_integral_le
    (w : ℂ) (Z V : ℝ → ℂ) {Q M : ℝ} (hw : 0 ≤ w.im)
    (hZM : Measurable Z) (hVM : Measurable V)
    (hZU : ∀ q ∈ Ioi Q,0 ≤ (Z q).im) (hZI : InjOn Z (Ioi Q))
    (hI : IntegrableOn (fun q => Real.exp (-q/2)*‖V q‖/‖w-Z q‖^2) (Ioi Q) volume)
    (hB : (∫ q in Ioi Q,Real.exp (-q/2)*‖V q‖/‖w-Z q‖^2) ≤ M) (e f : Bool) :
    IntegrableOn (fun q => Real.exp (-q/2)*‖V q‖/
      ‖dysonConjugateIf e w-dysonConjugateIf f (Z q)‖^2) (Ioi Q) volume ∧
    (∫ q in Ioi Q,Real.exp (-q/2)*‖V q‖/
      ‖dysonConjugateIf e w-dysonConjugateIf f (Z q)‖^2) ≤ M := by
  let K := fun q => Real.exp (-q/2)*‖V q‖/‖dysonConjugateIf e w-dysonConjugateIf f (Z q)‖^2
  have hBad : {q : ℝ | q ∈ Ioi Q ∧ Z q=w}.Subsingleton := by
    intro p hp q hq
    exact hZI hp.1 hq.1 (hp.2.trans hq.2.symm)
  have hNo : ∀ᵐ q ∂volume.restrict (Ioi Q),¬(q ∈ Ioi Q ∧ Z q=w) :=
    ae_restrict_of_ae (hBad.countable.ae_notMem (volume : Measure ℝ))
  have hKM : Measurable K := by cases e <;> cases f <;> simp only [K,dysonConjugateIf,Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have hDom : ∀ᵐ q ∂volume.restrict (Ioi Q),K q ≤ Real.exp (-q/2)*‖V q‖/‖w-Z q‖^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,hNo] with q hq hNo
    have hD : 0 < ‖w-Z q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hNo ⟨hq,he.symm⟩))
    have hN := norm_sub_le_norm_conjugateIf_sub hw (hZU q hq) e f
    exact div_le_div_of_nonneg_left (by positivity : 0 ≤ Real.exp (-q/2)*‖V q‖)
      (sq_pos_of_pos hD) ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hN)
  have hKI : IntegrableOn K (Ioi Q) volume := hI.mono' hKM.aestronglyMeasurable (hDom.mono (fun q hq => by
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp only [K];positivity)]
    exact hq))
  exact ⟨hKI,(integral_mono_ae hKI hI hDom).trans hB⟩


theorem injOn_positiveCurveExtension_of_unit_phase (Φ : ℂ → ℂ)
    (Z : C(Ioi (0:ℝ),ℂ)) (s c : ℂ) (hPhase : ∀ q,Φ (Z q)=c+(q.val:ℂ))
    {Q : ℝ} (hQ : 0 ≤ Q) : InjOn (positiveCurveExtension Z s) (Ioi Q) := by
  intro p hp q hq he
  have hp0 : 0 < p := hQ.trans_lt hp
  have hq0 : 0 < q := hQ.trans_lt hq
  have h := congrArg Φ he
  rw [positiveCurveExtension_of_pos Z s hp0,positiveCurveExtension_of_pos Z s hq0,hPhase,hPhase] at h
  have hRe := congrArg Complex.re h
  simpa only [Complex.add_re,Complex.ofReal_re,add_right_inj] using hRe


theorem norm_three_pole_le_local_cauchy_far_sections {w c z dw dc dz g : ℂ} {q : ℝ}
    (hG : ‖g‖ ≤ 3*Real.exp (-q/2)) :
    ‖dw*dc*dz*g/((w-c)*(w-z)*(c-z))‖ ≤
      (3/2:ℝ)*‖dw*dc/(w-c)‖*
        (Real.exp (-q/2)*‖dz‖/‖w-z‖^2+Real.exp (-q/2)*‖dz‖/‖c-z‖^2) := by
  have hA : 0 ≤ ‖dw‖*‖dc‖*‖dz‖/(‖w-c‖*‖w-z‖*‖c-z‖) := by positivity
  have hFirst := mul_le_mul_of_nonneg_left hG hA
  have hAM := triple_inverse_le_half_single_times_squared (a:=‖w-z‖) (b:=‖w-c‖) (c:=‖c-z‖) (norm_nonneg _)
  have hSecond := mul_le_mul_of_nonneg_left hAM
    (by positivity : 0 ≤ 3*Real.exp (-q/2)*‖dw‖*‖dc‖*‖dz‖)
  simp only [norm_mul,norm_div] at *
  calc
    _ = (‖dw‖*‖dc‖*‖dz‖/(‖w-c‖*‖w-z‖*‖c-z‖))*‖g‖ := by ring
    _ ≤ (‖dw‖*‖dc‖*‖dz‖/(‖w-c‖*‖w-z‖*‖c-z‖))*(3*Real.exp (-q/2)) := hFirst
    _ = (3*Real.exp (-q/2)*‖dw‖*‖dc‖*‖dz‖)*(1/(‖w-z‖*‖w-c‖*‖c-z‖)) := by ring
    _ ≤ (3*Real.exp (-q/2)*‖dw‖*‖dc‖*‖dz‖)*((1/‖w-c‖)*(1/‖w-z‖^2+1/‖c-z‖^2)/2) := hSecond
    _ = _ := by ring

end
end AggarwalHuang
