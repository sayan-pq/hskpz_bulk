import AggarwalHuang.MorseLocalFarPairIntegral
import AggarwalHuang.DysonMixedSteepHalfHeightGeometry
import AggarwalHuang.DysonMorseNearFarPair
import AggarwalHuang.DysonMorseRayRegularityBounds
import AggarwalHuang.DysonBandGlobalSteepHeight
import AggarwalHuang.DysonBandSaddleSensitivity
import AggarwalHuang.DysonSteepPhaseCycle

/-!
# The actual local-Morse and exterior-steep pole-pair integral

The source-controlled phase gaps, local height and velocity regularity,
and the global steep height theorem supply every analytic hypothesis
of the fixed-radius local--far integral bound.
-/

namespace AggarwalHuang

open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

def dysonMorseLocalFarWeightedPair {n : ℕ} (x : Fin n → ℝ) (t b κ : ℝ)
    (G : OpenPartialHomeomorph ℂ ℂ) (d : ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (sZ : ℂ) : ℝ×ℝ → ℝ :=
  localFarPhaseWeightedPair (dysonMorseRay G d) (deriv (dysonMorseRay G d))
    (positiveCurveExtension Z sZ)
    (fun q => (deriv (finiteDysonPhase t b x) (positiveCurveExtension Z sZ q))⁻¹)
    (fun p => κ*p^2/2)

theorem dysonMorse_local_far_pair_integrable_integral_le_log_four {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r κ σ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 100000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=ball ((u₁:ℂ)+(v₁:ℂ)*I) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    (d : ℂ) (hdLower : (6/7:ℝ) ≤ ‖d‖) (hdUpper : ‖d‖ ≤ 8/7)
    (hr : 0 < r) (hκ : 0 < κ) (hσ : σ=1 ∨ σ= -1)
    (hDirection : dysonSaddleHessian x u₁ v₁*d^2=((σ*κ:ℝ):ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹) (hSmall : 10*r ≤ v₁/6400)
    (Z : C(Ioi (0:ℝ),ℂ)) (hZUpper : ∀ q,0 < (Z q).im)
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-((σ*q.val:ℝ):ℂ))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₂ v₂))) :
    let K := dysonMorseLocalFarWeightedPair x t (dysonGraphEdge t x u₂ v₂) κ G d Z (stieltjesSpectralPoint u₂ v₂)
    let μ := (volume : Measure ℝ).restrict (Icc (-(10*r)) (10*r))
    let ν := (volume : Measure ℝ).restrict (Ioi (100*(P^2)⁻¹))
    Integrable K (μ.prod ν) ∧ (∫ p,K p ∂μ.prod ν) ≤ 100000000000000*(Real.log P)^4 := by
  intro K μ ν
  let f := dysonMorseRay G d
  let V := deriv f
  let β := fun p : ℝ => κ*p^2/2
  let s₂ := stieltjesSpectralPoint u₂ v₂
  let Z₀ := positiveCurveExtension Z s₂
  let W := fun q : ℝ => (deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) (Z₀ q))⁻¹
  have hP2 : 2 ≤ P := (by norm_num : (2:ℝ)≤100000).trans hP
  have hP1 : 1 ≤ P := (by norm_num : (1:ℝ)≤100000).trans hP
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hσAbs : |σ|=1 := by rcases hσ with rfl|rfl <;> norm_num
  have hBand₁Half : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/2 := hBand₁.trans (by norm_num)
  have hBand₂Half : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x s₂).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/2 := hBand₂.trans (by norm_num)
  have hScaleNorm : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*r^2=(P^2)⁻¹ := by
    rw [norm_div,hDirection,Complex.norm_real,Real.norm_eq_abs,abs_mul,hσAbs,abs_of_pos hκ,
      one_mul,Complex.norm_ofNat]
    nlinarith only [hScale]
  have hBeta (p : ℝ) (hp : p ∈ Icc (-(10*r)) (10*r)) : 0 ≤ β p ∧ β p ≤ 100*(P^2)⁻¹ := by
    have hScale' : (κ/2)*r^2=(P^2)⁻¹ := by nlinarith only [hScale]
    have h := local_quadratic_phase_mem_Icc (div_nonneg hκ.le (by norm_num)) hr.le hScale' (abs_le.mpr hp)
    change 0 ≤ (κ/2)*p^2 ∧ (κ/2)*p^2 ≤ 100*(P^2)⁻¹ at h
    dsimp only [β]
    constructor <;> nlinarith only [h.1,h.2]
  have hLocalPhase (p : ℝ) (hp : p ∈ Icc (-(10*r)) (10*r)) :
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (f p)=
        finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+((σ*β p:ℝ):ℂ) := by
    have h := dysonMorseRay_phase_eq x ht hv₁ hMass₁ G hG hSrc hTarget hdUpper hSmall (abs_le.mpr hp)
    rw [hDirection] at h
    change finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (f p)-
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)=_ at h
    dsimp only [β]
    push_cast at h ⊢
    linear_combination h
  have hZRealPhase (q : ℝ) (hq : 0 < q) :
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z₀ q)=
        finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x s₂-((σ*q:ℝ):ℂ) := by
    rw [show Z₀ q=Z ⟨q,hq⟩ from positiveCurveExtension_of_pos Z s₂ hq]
    exact hZPhase ⟨q,hq⟩
  have hFarHeight (q : ℝ) (hq : 0 < q) : Real.sqrt t/8*Real.exp (-4*q) ≤ (Z₀ q).im := by
    have hFarSign : -σ=1 ∨ -σ= -1 := by rcases hσ with rfl|rfl <;> norm_num
    have hFarPhase (a : Ioi (0:ℝ)) : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z a)=
        finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x s₂+(a.val:ℂ)*(((-σ:ℝ):ℂ)) := by
      rw [hZPhase a]
      push_cast
      ring
    have hHeight := dyson_band_global_steep_branch_height_lower_bound x ht hv₂ hMass₂ k₂ hBand₂Half
      hFarSign Z hZUpper hFarPhase hZEndpoint ⟨q,hq⟩
    rw [show Z₀ q=Z ⟨q,hq⟩ from positiveCurveExtension_of_pos Z s₂ hq]
    exact (mul_le_mul_of_nonneg_right (by linarith only [Real.sqrt_nonneg t] : Real.sqrt t/8 ≤ Real.sqrt t/4)
      (Real.exp_nonneg _)).trans hHeight
  have hLocalHeight (p : ℝ) (hp : p ∈ Icc (-(10*r)) (10*r)) :
      Real.sqrt t/8*Real.exp (-4*β p) ≤ (f p).im := by
    have hHeight := sqrt_time_div_eight_le_im_dysonMorseRay x hv₁ G hG hSrc hTarget hdUpper hSmall
      (abs_le.mpr hp) (sqrt_time_div_four_lt_dyson_band_saddle_height x ht hv₁ hMass₁ k₁ hBand₁Half).le
    have hExp : Real.exp (-4*β p) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [(hBeta p hp).1])
    exact ((mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ Real.sqrt t/8)).trans_eq (mul_one _)).trans hHeight
  have hFCont : ContinuousOn f (Icc (-(10*r)) (10*r)) :=
    continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G hG hSrc hTarget hdUpper hSmall id continuous_id
      (fun _ hp => abs_le.mpr hp)
  let f₀ := (Icc (-(10*r)) (10*r)).piecewise f (fun _ => (0:ℂ))
  have hFMeas : Measurable f₀ := hFCont.measurable_piecewise continuousOn_const measurableSet_Icc
  have hVMeas : Measurable V := measurable_deriv f
  have hZMeas : Measurable Z₀ := measurable_positiveComplexCurveExtension Z s₂
  have hWMeas : Measurable W := ((measurable_deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x)).comp hZMeas).inv
  have hBetaMeas : Measurable β := by dsimp only [β];fun_prop
  have hPairMeas : AEStronglyMeasurable (localFarPhaseWeightedPair f V Z₀ W β) (μ.prod ν) := by
    have hMK : Measurable (localFarPhaseWeightedPair f₀ V Z₀ W β) := by
      unfold localFarPhaseWeightedPair
      fun_prop
    apply hMK.aestronglyMeasurable.congr
    have hAE : ∀ᵐ p : ℝ×ℝ ∂μ.prod ν,p.1 ∈ Icc (-(10*r)) (10*r) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc : ∀ᵐ p ∂μ,p ∈ Icc (-(10*r)) (10*r))
    filter_upwards [hAE] with p hp
    simp only [localFarPhaseWeightedPair,f₀,Set.piecewise,if_pos hp]
  apply localFarPhaseWeightedPair_integral_le_log_four_of_geometry hP2 hr f V Z₀ W β hPairMeas hBeta
  · intro p hp q hq
    have hq0 : 0 < q := (by positivity : 0 < 100*(P^2)⁻¹).trans hq
    have hUpperZ : 0 < (Z₀ q).im := by
      rw [show Z₀ q=Z ⟨q,hq0⟩ from positiveCurveExtension_of_pos Z s₂ hq0]
      exact hZUpper ⟨q,hq0⟩
    have hPair := dysonMorse_near_far_pair_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁Half hBand₂
      hP hN hT hInv hA hAP hX ha hb hShift hG hSrc hTarget hr hdLower hdUpper
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using abs_le.mpr hp) hScaleNorm
      (hBeta p hp).1 hq.le hσAbs hUpperZ (hLocalPhase p hp) (hZRealPhase q hq0)
    have hVelocity := dysonMorseRay_real_deriv_eq_complex x ht hv₁ hMass₁ G hG hSrc hTarget hdUpper hSmall (abs_le.mpr hp)
    dsimp only [V,W,f,Z₀,s₂]
    rw [hVelocity]
    exact hPair
  · intro p hp q hq
    have hq0 : 0 < q := (by positivity : 0 < 100*(P^2)⁻¹).trans hq
    have hq100 : 100*(P^2)⁻¹ < q := hq
    have hCut : (P^2)⁻¹ ≤ β p+q := by nlinarith only [hq100,(hBeta p hp).1,hε]
    have hW' : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (f p)=
        dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)+((σ*β p:ℝ):ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
      exact hLocalPhase p hp
    have hZ' : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z₀ q)=
        dysonCriticalPhase x ht (dysonGraphEdge t x u₂ v₂)-((σ*q:ℝ):ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
      exact hZRealPhase q hq0
    exact (dyson_mixed_steep_commonCap_half_height_geometry x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
      hP1 hN hT hInv hA hAP hX ha hb hShift (hBeta p hp).1 hq0.le hCut hσAbs hW' hZ'
      (hLocalHeight p hp) (hFarHeight q hq0)).2.2

end
end AggarwalHuang
