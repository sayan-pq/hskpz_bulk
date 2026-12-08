import AggarwalHuang.DysonWindowDampedSignedFarRegion
import AggarwalHuang.DysonDampedLocalMiddleIntegral

/-! # The original damped principal kernel on the full positive/far phase strip -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000

theorem dyson_halfPhase_window_damped_signed_graph_residue_full_phase_integrable_log_five {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hOrder : dysonGraphEdge t x u₂ v₂ ≤ dysonGraphEdge t x u₁ v₁)
    (hWindow₁ : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hWindow₂ : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im) (hZU : ∀ r,0 < (Z r).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hEndpoint : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ)) (eW eZ : Bool) :
    let T := Ioi (0:ℝ) ×ˢ Ioi ((P^2)⁻¹)
    let F := dysonDampedSignedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) z₀ eW eZ
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        (2*10^31:ℝ)*(Real.log P)^5 := by
  intro T F
  let ε := (P^2)⁻¹
  let Q := 100*ε
  let M := Ioo (0:ℝ) Q ×ˢ Ioc ε Q
  let A₀ := Ioc (0:ℝ) Q ×ˢ Ioc ε Q
  let R := {p : ℝ×ℝ | 0 < p.1 ∧ 0 < p.2 ∧ (Q < p.1 ∨ Q < p.2)}
  let B₀ := T ∩ R
  let μ : Measure (ℝ×ℝ) := (volume : Measure ℝ).prod volume
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hLog0 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hStrict : dysonGraphEdge t x u₂ v₂ < dysonGraphEdge t x u₁ v₁ := by
    apply lt_of_le_of_ne hOrder
    intro hh
    rw [hh,sub_self,abs_zero] at hShift
    have hPos : 0 < (10000*P^10)⁻¹ := by positivity
    linarith only [hShift,hPos]
  obtain ⟨hBand₂,hBand₁,-⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
    hv₂ hv₁ hMass₂ hMass₁ rfl rfl hP1 hN hInv hOrder hWindow₂ hWindow₁
  have hWE := dyson_band_affine_phase_lift_saddle_endpoint x ht hv₁ hMass₁ k
    (hBand₁.trans_lt (by norm_num : (1/4:ℝ)<1/2)) (-1) W hWU
    (fun q => by simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hWP q)
  have hZE := dyson_band_affine_phase_lift_saddle_endpoint x ht hv₂ hMass₂ k
    (hBand₂.trans_lt (by norm_num : (1/4:ℝ)<1/2)) 1 Z hZU
    (fun q => by simpa only [Complex.ofReal_one,mul_one] using hZP q)
  have hMiddle := dyson_damped_signed_graph_residue_local_middle_integrable_bound x ht hv₁ hv₂ hMass₁ hMass₂
    k k hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hStrict hShift W Z hWU hZU hWP hZP hWE hZE
    z₀ hz₀ hEndpoint eW eZ
  have hFar := dyson_halfPhase_window_damped_signed_graph_residue_far_region_integrable_log_five x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ hP hN hT hInv hA hAP hX ha hb hOrder hWindow₁ hWindow₂ hShift
    W Z hWU hZU hWP hZP hz₀ hEndpoint eW eZ
  have hAE : M=ᵐ[μ] A₀ := Measure.set_prod_ae_eq Ioo_ae_eq_Ioc (Filter.Eventually.of_forall fun _ => Iff.rfl)
  have hAI : IntegrableOn F A₀ μ := hMiddle.1.congr_set_ae hAE.symm
  have hAB : (∫ p in A₀,‖F p‖ ∂μ) ≤ (10^31:ℝ)*(Real.log P)^5 :=
    (setIntegral_congr_set hAE).symm.trans_le hMiddle.2
  have hBI : IntegrableOn F B₀ μ := hFar.1.mono_set inter_subset_right
  have hFarB : (∫ p in R,‖F p‖ ∂μ) ≤ (10^28:ℝ)*Real.exp 2*(Real.log P)^5 := by
    convert hFar.2 using 1
    norm_num
  have hBB : (∫ p in B₀,‖F p‖ ∂μ) ≤ (10^28:ℝ)*Real.exp 2*(Real.log P)^5 :=
    (setIntegral_mono_set hFar.1.norm (ae_of_all _ fun p => norm_nonneg (F p)) (ae_of_all _ fun _ hmem => inter_subset_right hmem)).trans hFarB
  have hRM : MeasurableSet R := by
    change MeasurableSet
      ({p : ℝ × ℝ | 0 < p.1} ∩ ({p : ℝ × ℝ | 0 < p.2} ∩
        ({p : ℝ × ℝ | Q < p.1} ∪ {p : ℝ × ℝ | Q < p.2})))
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_lt measurable_const measurable_fst).union
          (measurableSet_lt measurable_const measurable_snd)))
  have hBM : MeasurableSet B₀ := (measurableSet_Ioi.prod measurableSet_Ioi).inter hRM
  have hDisj : Disjoint A₀ B₀ := by
    apply disjoint_left.mpr
    intro p hp hq
    rcases hq.2.2.2 with hq|hq
    · exact hq.not_ge hp.1.2
    · exact hq.not_ge hp.2.2
  have hUnion : A₀ ∪ B₀=T := by
    ext p
    constructor
    · rintro (hp|hp)
      · exact ⟨hp.1.1,hp.2.1⟩
      · exact hp.1
    · intro hp
      by_cases hFarP : Q < p.1 ∨ Q < p.2
      · exact Or.inr ⟨hp,⟨hp.1,hε.trans hp.2,hFarP⟩⟩
      · exact Or.inl ⟨⟨hp.1,le_of_not_gt (fun hh => hFarP (Or.inl hh))⟩,
          ⟨hp.2,le_of_not_gt (fun hh => hFarP (Or.inr hh))⟩⟩
  refine ⟨?_,?_⟩
  · rw [←hUnion]
    exact hAI.union hBI
  · rw [←hUnion,setIntegral_union hDisj hBM hAI.norm hBI.norm]
    have hExp : Real.exp 2 ≤ 9 := by
      rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
      have hh : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      nlinarith only [hh,Real.exp_nonneg (1:ℝ)]
    have hScale := mul_le_mul_of_nonneg_right hExp (pow_nonneg hLog0 5)
    nlinarith only [hAB,hBB,hScale,pow_nonneg hLog0 5]

end
end AggarwalHuang
