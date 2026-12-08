import AggarwalHuang.DysonGraphInnerRemoteLogPhaseIdentity
import AggarwalHuang.DysonFarAscentAvoidsDescentGraph
import AggarwalHuang.FourPhaseSliceIntegralBound

/-! # Source-only vanishing of the actual whole-Ga inner remote-log contribution -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

theorem DysonDescentGraphPhaseData.graph_inner_remote_endpoint_log_tendsto_zero_of_real_height_ends {m : ℕ}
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
    (hRHeight : Tendsto (fun q => (R q).im) l (𝓝 0))
    (E : ℝ) (hE : E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂) (f : Bool) :
    let b := dysonGraphEdge t x u₂ v₂
    let s₂ := stieltjesSpectralPoint u₂ v₂
    let H := fun q => dysonGraphInnerRemoteLogPhaseKernel x t b E D.graph Z s₂ (R q) f
    (∀ᶠ q in l,IntegrableOn (H q) (Ioi ((P^2)⁻¹)) volume) ∧
    Tendsto (fun q => ∫ r in Ioi ((P^2)⁻¹),‖H q r‖) l (𝓝 0) ∧
    Tendsto (fun q => ∫ r in Ioi ((P^2)⁻¹),H q r) l (𝓝 0) := by
  intro b s₂ H
  let a := dysonGraphEdge t x u₁ v₁
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let ε := (P^2)⁻¹
  let T := Ioi (0:ℝ) ×ˢ Ioi ε
  let K := fun low e q => dysonGaussianPairInnerRemoteLogKernel x t a b E (D.sheet low) Z s₁ s₂ (R q) e f
  let M := fun low e q => ∫ p in T,‖K low e q p‖ ∂volume.prod volume
  let B := fun q => M false false q+M true false q+M false true q+M true true q
  have hPhase (low e : Bool) := DysonDescentGraphPhaseData.inner_remote_endpoint_log_tendsto_zero_of_real_height_ends
    ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift D Z
    hZUpper hZPhase hZEndpoint R hRReal hRHeight low E hE e f
  have hNonneg (low e : Bool) (q : α) : 0 ≤ M low e q := integral_nonneg fun p => norm_nonneg _
  have hMB (low e : Bool) (q : α) : M low e q ≤ B q := by
    cases low <;> cases e <;> dsimp only [B] <;>
      linarith only [hNonneg false false q,hNonneg true false q,hNonneg false true q,hNonneg true true q]
  have hMassB : Tendsto B l (𝓝 0) := by
    have h := (((hPhase false false).2.1.add (hPhase true false).2.1).add
      (hPhase false true).2.1).add (hPhase true true).2.1
    simpa only [zero_add] using h
  have hε : 0 < ε := by
    dsimp only [ε]
    have hP0 : 0 < P := by linarith only [hP]
    positivity
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hReal (y : ℝ) (hy : 0 < y) :
      (finiteDysonPhase t a x (D.graph.path y)).re ≤ (dysonCriticalPhase x ht a).re := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
    exact (D.phase y hy).2
  have hImag (y : ℝ) (hy : 0 < y) :
      (finiteDysonPhase t a x (D.graph.path y)).im=(dysonCriticalPhase x ht a).im := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
    exact (D.phase y hy).1
  have hAvoid (r : ℝ) (hr : ε < r) :
      (D.graph.path (dysonConjugateIf f (positiveCurveExtension Z s₂ r)).im).re ≠
        (dysonConjugateIf f (positiveCurveExtension Z s₂ r)).re := by
    have hr0 : 0 < r := hε.trans hr
    have hCrit : finiteDysonPhase t b x (Z ⟨r,hr0⟩)=dysonCriticalPhase x ht b+(r:ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
      exact hZPhase ⟨r,hr0⟩
    have hAv := dyson_far_ascent_avoids_descent_graph x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl hP1
      hN hT hInv hA hAP hX ha hb hShift D.graph hReal hImag hr.le (hZUpper ⟨r,hr0⟩) hCrit
    rw [positiveCurveExtension_of_pos Z s₂ hr0]
    cases f <;> simpa only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,Complex.conj_im,
      Complex.conj_re,D.reflection] using hAv
  have hAbs : Tendsto (fun q => |(R q).im|) l (𝓝 0) := by simpa only [abs_zero] using hRHeight.abs
  have hEach : ∀ᶠ q in l,
      IntegrableOn (H q) (Ioi ε) volume ∧ (∫ r in Ioi ε,‖H q r‖) ≤ 4*B q := by
    filter_upwards [(hPhase false false).1,(hPhase true false).1,(hPhase false true).1,(hPhase true true).1,
      hRReal.eventually_ge_atTop (max 2 (2*D.realBound)),hAbs.eventually_le_const (by norm_num : (0:ℝ)<1/2)]
      with q h00 h10 h01 h11 hFar hY
    have hFour := fourPhaseSlice_integrable_integral_norm_le (K false false q) (K true false q)
      (K false true q) (K true true q) h00 h10 h01 h11
      (hMB false false q) (hMB true false q) (hMB false true q) (hMB true true q)
    let S := fun r => -(∫ p in Ioi (0:ℝ),K false false q (p,r))+(∫ p in Ioi (0:ℝ),K true false q (p,r))+
      (∫ p in Ioi (0:ℝ),K false true q (p,r))-(∫ p in Ioi (0:ℝ),K true true q (p,r))
    have hEq (r : ℝ) (hr : r ∈ Ioi ε) : H q r=S r :=
      D.inner_remote_log_four_slice_identity E b Z s₂ (R q) f r (hAvoid r hr) hFar hY
    have hAE : S=ᵐ[(volume : Measure ℝ).restrict (Ioi ε)] H q :=
      (ae_restrict_mem measurableSet_Ioi).mono fun r hr => (hEq r hr).symm
    refine ⟨hFour.1.congr hAE,?_⟩
    exact (integral_congr_ae (hAE.mono fun r hr => congrArg norm hr)).symm.trans_le hFour.2
  have hMass : Tendsto (fun q => ∫ r in Ioi ε,‖H q r‖) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun q => integral_nonneg (fun r => norm_nonneg (H q r)))
      (hEach.mono fun q h => h.2)
    simpa only [mul_zero] using hMassB.const_mul 4
  exact ⟨hEach.mono (fun q h => h.1),hMass,squeeze_zero_norm'
    (Eventually.of_forall fun q => norm_integral_le_integral_norm (H q)) hMass⟩

end
end AggarwalHuang
