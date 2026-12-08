import AggarwalHuang.PositiveFarStripUnion

/-! # Four genuine phase slices inherit their joint norm budgets -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem phasePair_slice_integrable_integral_norm_le {Q B : ℝ} (F : ℝ×ℝ → ℂ)
    (hI : IntegrableOn F (Ioi (0:ℝ) ×ˢ Ioi Q) (volume.prod volume))
    (hB : (∫ p in Ioi (0:ℝ) ×ˢ Ioi Q,‖F p‖ ∂volume.prod volume) ≤ B) :
    IntegrableOn (fun r => ∫ q in Ioi (0:ℝ),F (q,r)) (Ioi Q) volume ∧
      (∫ r in Ioi Q,‖∫ q in Ioi (0:ℝ),F (q,r)‖) ≤ B := by
  let μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let ν := (volume : Measure ℝ).restrict (Ioi Q)
  have hProd : Integrable F (μ.prod ν) := by
    simpa only [μ,ν,Measure.prod_restrict,IntegrableOn] using hI
  have hSlice := hProd.integral_prod_right
  have hNormSlice := hProd.norm.integral_prod_right
  have hBound := integral_mono_ae hSlice.norm hNormSlice
    (ae_of_all ν fun r => norm_integral_le_integral_norm (fun q => F (q,r)))
  rw [←integral_prod_symm (fun p => ‖F p‖) hProd.norm] at hBound
  exact ⟨hSlice,hBound.trans (by simpa only [μ,ν,Measure.prod_restrict,IntegrableOn] using hB)⟩

theorem fourPhaseSlice_integrable_integral_norm_le {Q B : ℝ}
    (F₀ F₁ F₂ F₃ : ℝ×ℝ → ℂ)
    (hI₀ : IntegrableOn F₀ (Ioi (0:ℝ) ×ˢ Ioi Q) (volume.prod volume))
    (hI₁ : IntegrableOn F₁ (Ioi (0:ℝ) ×ˢ Ioi Q) (volume.prod volume))
    (hI₂ : IntegrableOn F₂ (Ioi (0:ℝ) ×ˢ Ioi Q) (volume.prod volume))
    (hI₃ : IntegrableOn F₃ (Ioi (0:ℝ) ×ˢ Ioi Q) (volume.prod volume))
    (hB₀ : (∫ p in Ioi (0:ℝ) ×ˢ Ioi Q,‖F₀ p‖ ∂volume.prod volume) ≤ B)
    (hB₁ : (∫ p in Ioi (0:ℝ) ×ˢ Ioi Q,‖F₁ p‖ ∂volume.prod volume) ≤ B)
    (hB₂ : (∫ p in Ioi (0:ℝ) ×ˢ Ioi Q,‖F₂ p‖ ∂volume.prod volume) ≤ B)
    (hB₃ : (∫ p in Ioi (0:ℝ) ×ˢ Ioi Q,‖F₃ p‖ ∂volume.prod volume) ≤ B) :
    let H := fun r : ℝ => -(∫ q in Ioi (0:ℝ),F₀ (q,r))+(∫ q in Ioi (0:ℝ),F₁ (q,r))+
      (∫ q in Ioi (0:ℝ),F₂ (q,r))-(∫ q in Ioi (0:ℝ),F₃ (q,r))
    IntegrableOn H (Ioi Q) volume ∧ (∫ r in Ioi Q,‖H r‖) ≤ 4*B := by
  intro H
  let ν := (volume : Measure ℝ).restrict (Ioi Q)
  let A₀ := fun r : ℝ => ∫ q in Ioi (0:ℝ),F₀ (q,r)
  let A₁ := fun r : ℝ => ∫ q in Ioi (0:ℝ),F₁ (q,r)
  let A₂ := fun r : ℝ => ∫ q in Ioi (0:ℝ),F₂ (q,r)
  let A₃ := fun r : ℝ => ∫ q in Ioi (0:ℝ),F₃ (q,r)
  obtain ⟨hA₀,hN₀⟩ := phasePair_slice_integrable_integral_norm_le F₀ hI₀ hB₀
  obtain ⟨hA₁,hN₁⟩ := phasePair_slice_integrable_integral_norm_le F₁ hI₁ hB₁
  obtain ⟨hA₂,hN₂⟩ := phasePair_slice_integrable_integral_norm_le F₂ hI₂ hB₂
  obtain ⟨hA₃,hN₃⟩ := phasePair_slice_integrable_integral_norm_le F₃ hI₃ hB₃
  change Integrable A₀ ν at hA₀
  change Integrable A₁ ν at hA₁
  change Integrable A₂ ν at hA₂
  change Integrable A₃ ν at hA₃
  have hH : Integrable H ν := ((hA₀.neg.add hA₁).add hA₂).sub hA₃
  let M := fun r => ‖A₀ r‖+‖A₁ r‖+‖A₂ r‖+‖A₃ r‖
  have hM : Integrable M ν := ((hA₀.norm.add hA₁.norm).add hA₂.norm).add hA₃.norm
  have hPoint (r : ℝ) : ‖H r‖ ≤ M r := by
    have hTri := (norm_add_le (-A₀ r+A₁ r) (A₂ r)).trans
      (add_le_add_left (norm_add_le (-A₀ r) (A₁ r)) ‖A₂ r‖)
    have hAll := (norm_sub_le (-A₀ r+A₁ r+A₂ r) (A₃ r)).trans (add_le_add_left hTri ‖A₃ r‖)
    simpa only [norm_neg] using hAll
  have hCompare := integral_mono_ae hH.norm hM (ae_of_all ν hPoint)
  have hMI : (∫ r,M r ∂ν)=(∫ r,‖A₀ r‖ ∂ν)+(∫ r,‖A₁ r‖ ∂ν)+
      (∫ r,‖A₂ r‖ ∂ν)+(∫ r,‖A₃ r‖ ∂ν) := by
    have h01 := integral_add hA₀.norm hA₁.norm
    have h012 := integral_add (hA₀.norm.add hA₁.norm) hA₂.norm
    have h0123 := integral_add ((hA₀.norm.add hA₁.norm).add hA₂.norm) hA₃.norm
    simp only [Pi.add_apply] at h01 h012 h0123
    dsimp only [M]
    rw [h0123,h012,h01]
  refine ⟨hH,hCompare.trans ?_⟩
  rw [hMI]
  change (∫ r,‖A₀ r‖ ∂ν) ≤ B at hN₀
  change (∫ r,‖A₁ r‖ ∂ν) ≤ B at hN₁
  change (∫ r,‖A₂ r‖ ∂ν) ≤ B at hN₂
  change (∫ r,‖A₃ r‖ ∂ν) ≤ B at hN₃
  linarith only [hN₀,hN₁,hN₂,hN₃]

end
end AggarwalHuang
