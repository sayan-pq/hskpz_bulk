import AggarwalHuang.ReflectedRemoteLogBoundedRealConvergence
import AggarwalHuang.DysonBareGaussianPairWholeDescent
import AggarwalHuang.DysonDescentSheetRealSourceBound
import AggarwalHuang.DysonRadialRemoteEndpointParameter

/-! # True whole-descent remote inner logarithms vanish by a uniform real-coordinate cap -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

def dysonGaussianPairInnerRemoteLogKernel {n : ℕ} (x : Fin n → ℝ) (t a b E : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s₁ s₂ : ℂ) (remote : ℂ) (e f : Bool) (p : ℝ×ℝ) : ℂ :=
  dysonColoredGaussianPairPhaseKernel x t a b E W Z s₁ s₂ e f p*
    (Complex.log (dysonConjugateIf e (positiveCurveExtension W s₁ p.1)-remote)-
      Complex.log (dysonConjugateIf e (positiveCurveExtension W s₁ p.1)-conj remote))

theorem DysonDescentGraphPhaseData.inner_remote_endpoint_log_tendsto_zero_of_real_height_ends {m : ℕ}
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (Z : C(Ioi (0:ℝ),ℂ)) (hZUpper : ∀ r,0 < (Z r).im)
    (hZPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))

    (R : α → ℂ) (hRReal : Tendsto (fun q => |(R q).re|) l atTop)
    (hRHeight : Tendsto (fun q => (R q).im) l (𝓝 0)) (low : Bool)
    (E : ℝ) (hE : E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂) (e f : Bool) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let s₁ := stieltjesSpectralPoint u₁ v₁
    let s₂ := stieltjesSpectralPoint u₂ v₂
    let T := Ioi (0:ℝ) ×ˢ Ioi ((P^2)⁻¹)
    let K := fun q => dysonGaussianPairInnerRemoteLogKernel x t a b E (D.sheet low) Z s₁ s₂ (R q) e f
    (∀ᶠ q in l,IntegrableOn (K q) T (volume.prod volume)) ∧
    Tendsto (fun q => ∫ p in T,‖K q p‖ ∂volume.prod volume) l (𝓝 0) ∧
    Tendsto (fun q => ∫ p in T,K q p ∂volume.prod volume) l (𝓝 0) := by
  intro a b s₁ s₂ T K
  let W := D.sheet low
  let H := dysonColoredGaussianPairPhaseKernel x t a b E W Z s₁ s₂ e f
  let V := fun p : ℝ×ℝ => dysonConjugateIf e (positiveCurveExtension W s₁ p.1)
  let μ := (volume.prod volume).restrict T
  have hH := dyson_colored_gaussian_pair_whole_descent_far_ascent_integrable_of_source x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    W Z (D.sheet_upper low) hZUpper (D.sheet_phase low) hZPhase (D.sheet_endpoint low) hZEndpoint E hE e f
  have hHI : Integrable H μ := hH.1
  have hVMeas : Measurable V := by
    have hW := measurable_positiveComplexCurveExtension W s₁
    have he := (continuous_dysonConjugateIf e).measurable
    exact he.comp (hW.comp measurable_fst)
  have hAE : ∀ᵐ p ∂μ,p ∈ T := ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  have hVBound : ∀ᵐ p ∂μ,|(V p).re| ≤ 200*P^5 := by
    filter_upwards [hAE] with p hp
    dsimp only [V]
    rw [positiveCurveExtension_of_pos W s₁ hp.1]
    have h := D.sheet_real_source_bound k₁ hBand₁ (by linarith only [hP]) hN hT hInv hA hAP hX ha low ⟨p.1,hp.1⟩
    cases e <;> simpa only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,Complex.conj_re] using h
  have hNonreal : ∀ᵐ p ∂μ,(V p).im ≠ 0 := by
    filter_upwards [hAE] with p hp
    dsimp only [V]
    rw [positiveCurveExtension_of_pos W s₁ hp.1]
    have h := (D.sheet_upper low ⟨p.1,hp.1⟩).ne'
    cases e
    · exact h
    · change -(W ⟨p.1,hp.1⟩).im ≠ 0
      exact neg_ne_zero.mpr h
  exact reflected_remote_log_bounded_real_l1_tendsto_zero H V hHI hVMeas (200*P^5)
    hVBound hNonreal R hRReal hRHeight

theorem DysonDescentGraphPhaseData.inner_remote_ascent_endpoint_log_tendsto_zero {m : ℕ}
    {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (Z : C(Ioi (0:ℝ),ℂ)) (hZUpper : ∀ r,0 < (Z r).im)
    (hZPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))

    (ER : ℝ) (offset : ℂ) (R : C(Ioi (0:ℝ),ℂ)) (hRUpper : ∀ q,0 < (R q).im)
    (hRPhase : ∀ q,finiteDysonPhase t ER x (R q)=offset+(q.val:ℂ)) (low : Bool)
    (E : ℝ) (hE : E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂) (e f : Bool) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let s₁ := stieltjesSpectralPoint u₁ v₁
    let s₂ := stieltjesSpectralPoint u₂ v₂
    let T := Ioi (0:ℝ) ×ˢ Ioi ((P^2)⁻¹)
    let K := fun q => dysonGaussianPairInnerRemoteLogKernel x t a b E (D.sheet low) Z s₁ s₂ (R q) e f
    (∀ᶠ q in atTop,IntegrableOn (K q) T (volume.prod volume)) ∧
    Tendsto (fun q => ∫ p in T,‖K q p‖ ∂volume.prod volume) atTop (𝓝 0) ∧
    Tendsto (fun q => ∫ p in T,K q p ∂volume.prod volume) atTop (𝓝 0) := by
  exact DysonDescentGraphPhaseData.inner_remote_endpoint_log_tendsto_zero_of_real_height_ends ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift D Z hZUpper hZPhase hZEndpoint R
    (tendsto_abs_re_shifted_ascent_atTop x ht ER offset R hRUpper hRPhase)
    (tendsto_shifted_dyson_ascent_height_zero x ht ER offset R hRUpper hRPhase) low E hE e f

theorem DysonDescentGraphPhaseData.inner_remote_radial_endpoint_log_tendsto_zero {m : ℕ}
    {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (Z : C(Ioi (0:ℝ),ℂ)) (hZUpper : ∀ r,0 < (Z r).im)
    (hZPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))

    {uR vR : ℝ} (hvR : 0 < vR) (S : ℝ → ℂ) (hS : Continuous S)
    (hSUpper : ∀ r,0 < (S r).im)
    (hSPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x uR vR) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x uR vR) x (stieltjesSpectralPoint uR vR)+
        ((‖dysonSaddleHessian x uR vR‖*r^2/2:ℝ):ℂ)) (endpointLeft low : Bool)
    (E : ℝ) (hE : E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂) (e f : Bool) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let s₁ := stieltjesSpectralPoint u₁ v₁
    let s₂ := stieltjesSpectralPoint u₂ v₂
    let T := Ioi (0:ℝ) ×ˢ Ioi ((P^2)⁻¹)
    let K := fun R => dysonGaussianPairInnerRemoteLogKernel x t a b E (D.sheet low) Z s₁ s₂
      (S (if endpointLeft then -R else R)) e f
    (∀ᶠ R in atTop,IntegrableOn (K R) T (volume.prod volume)) ∧
    Tendsto (fun R => ∫ p in T,‖K R p‖ ∂volume.prod volume) atTop (𝓝 0) ∧
    Tendsto (fun R => ∫ p in T,K R p ∂volume.prod volume) atTop (𝓝 0) := by
  intro a b s₁ s₂ T K
  obtain ⟨R,q,hRU,hRP,hq,hEq⟩ := dyson_radial_remote_endpoint_ascent_reparametrization x hvR S hS hSUpper hSPhase endpointLeft
  have hBase := DysonDescentGraphPhaseData.inner_remote_ascent_endpoint_log_tendsto_zero ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift D Z hZUpper hZPhase hZEndpoint
    (dysonGraphEdge t x uR vR) (finiteDysonPhase t (dysonGraphEdge t x uR vR) x (stieltjesSpectralPoint uR vR))
    R hRU hRP low E hE e f
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hq.eventually hBase.1,hEq] with R hI hEnd
    simpa only [hEnd,K] using hI
  · apply (hBase.2.1.comp hq).congr'
    filter_upwards [hEq] with R hEnd
    simp only [Function.comp_apply,hEnd,K,T,a,b,s₁,s₂]
  · apply (hBase.2.2.comp hq).congr'
    filter_upwards [hEq] with R hEnd
    simp only [Function.comp_apply,hEnd,K,T,a,b,s₁,s₂]

end
end AggarwalHuang
