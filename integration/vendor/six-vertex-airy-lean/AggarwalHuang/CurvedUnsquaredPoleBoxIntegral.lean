import AggarwalHuang.SimplePoleBoxIntegral

/-!
# Unsquared poles between curved local contours

Shifted planar distance bounds give genuine two- and three-variable
integrability. The translated planar exceptional sets have zero measure.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

def curvedPoleBoxKernel (f g : ℝ → ℂ) (p : ℝ×ℝ) : ℝ := ‖f p.1-g p.2‖⁻¹

def curvedSharedPoleBoxKernel (g f h : ℝ → ℂ) (p : ℝ×(ℝ×ℝ)) : ℝ :=
  ‖g p.1-f p.2.1‖⁻¹*‖g p.1-h p.2.2‖⁻¹

theorem inverse_norm_le_shifted_planar_pole {z : ℂ} {a b : ℝ}
    (ha : a ≠ 0) (hBound : Real.sqrt (a^2+b^2) ≤ 15*‖z‖) :
    ‖z‖⁻¹ ≤ 15*verticalPoleSlice a b := by
  have hS : 0 < Real.sqrt (a^2+b^2) := Real.sqrt_pos.mpr (by positivity)
  have hZ : 0 < ‖z‖ := by nlinarith only [hS,hBound]
  unfold verticalPoleSlice
  have h : (1:ℝ)/‖z‖ ≤ 15/Real.sqrt (a^2+b^2) :=
    (div_le_div_iff₀ hZ hS).mpr (by simpa only [one_mul] using hBound)
  simpa only [one_div,div_eq_mul_inv,one_mul] using h

theorem integrable_curvedPoleBoxKernel_and_integral_le {R : ℝ} (hR : 0 < R)
    (f g : ℝ → ℂ) (hf : ContinuousOn f (Icc (-R) R)) (hg : ContinuousOn g (Icc (-R) R))
    (a b : ℝ)
    (hPlanar : ∀ p ∈ Icc (-R) R,∀ q ∈ Icc (-R) R,
      Real.sqrt ((p-a)^2+(q-b)^2) ≤ 15*‖f p-g q‖) :
    let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
    Integrable (curvedPoleBoxKernel f g) (μ.prod μ) ∧
      (∫ p,curvedPoleBoxKernel f g p ∂μ.prod μ) ≤ 750*R := by
  intro μ
  let f₀ := (Icc (-R) R).piecewise f (fun _ => (0:ℂ))
  let g₀ := (Icc (-R) R).piecewise g (fun _ => (0:ℂ))
  have hFM : Measurable f₀ := hf.measurable_piecewise continuousOn_const measurableSet_Icc
  have hGM : Measurable g₀ := hg.measurable_piecewise continuousOn_const measurableSet_Icc
  have hDomain : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ,p.1 ∈ Icc (-R) R ∧ p.2 ∈ Icc (-R) R := by
    have hA : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ,p.1 ∈ Icc (-R) R :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc : ∀ᵐ q ∂μ,q ∈ Icc (-R) R)
    have hB : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ,p.2 ∈ Icc (-R) R :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc : ∀ᵐ q ∂μ,q ∈ Icc (-R) R)
    exact hA.and hB
  have hMeas : AEStronglyMeasurable (curvedPoleBoxKernel f g) (μ.prod μ) := by
    have hM : Measurable (curvedPoleBoxKernel f₀ g₀) := by unfold curvedPoleBoxKernel;fun_prop
    apply hM.aestronglyMeasurable.congr
    filter_upwards [hDomain] with p hp
    simp only [curvedPoleBoxKernel,f₀,g₀,Set.piecewise,if_pos hp.1,if_pos hp.2]
  have hNe : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ,p.1 ≠ a :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae (by
      simpa only [Set.mem_singleton_iff] using (Set.countable_singleton a).ae_notMem (volume : Measure ℝ)))
  have hBound : ∀ᵐ p ∂μ.prod μ,curvedPoleBoxKernel f g p ≤ 15*simplePoleBoxKernel a b p := by
    filter_upwards [hDomain,hNe] with p hp hpa
    exact inverse_norm_le_shifted_planar_pole (sub_ne_zero.mpr hpa) (hPlanar p.1 hp.1 p.2 hp.2)
  obtain ⟨hK,hKB⟩ := integrable_simplePoleBoxKernel_and_integral_le hR a b
  have hEnvelope := hK.const_mul 15
  have hI : Integrable (curvedPoleBoxKernel f g) (μ.prod μ) := hEnvelope.mono' hMeas
    (hBound.mono fun p hp => by
      rwa [Real.norm_of_nonneg (by unfold curvedPoleBoxKernel;positivity : 0 ≤ curvedPoleBoxKernel f g p)])
  refine ⟨hI,(integral_mono_ae hI hEnvelope hBound).trans ?_⟩
  rw [integral_const_mul]
  have h := mul_le_mul_of_nonneg_left hKB (by norm_num : (0:ℝ)≤15)
  exact h.trans_eq (by ring)

theorem integrable_curvedSharedPoleBoxKernel_and_integral_le {R : ℝ} (hR : 0 < R)
    (g f h : ℝ → ℂ) (hg : ContinuousOn g (Icc (-R) R))
    (hf : ContinuousOn f (Icc (-R) R)) (hh : ContinuousOn h (Icc (-R) R))
    (a b c d : ℝ)
    (hPlanar₁ : ∀ p ∈ Icc (-R) R,∀ q ∈ Icc (-R) R,
      Real.sqrt ((p-a)^2+(q-b)^2) ≤ 15*‖g p-f q‖)
    (hPlanar₂ : ∀ p ∈ Icc (-R) R,∀ q ∈ Icc (-R) R,
      Real.sqrt ((p-c)^2+(q-d)^2) ≤ 15*‖g p-h q‖) :
    let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
    Integrable (curvedSharedPoleBoxKernel g f h) (μ.prod (μ.prod μ)) ∧
      (∫ p,curvedSharedPoleBoxKernel g f h p ∂μ.prod (μ.prod μ)) ≤ 135000*R := by
  intro μ
  let g₀ := (Icc (-R) R).piecewise g (fun _ => (0:ℂ))
  let f₀ := (Icc (-R) R).piecewise f (fun _ => (0:ℂ))
  let h₀ := (Icc (-R) R).piecewise h (fun _ => (0:ℂ))
  have hGM : Measurable g₀ := hg.measurable_piecewise continuousOn_const measurableSet_Icc
  have hFM : Measurable f₀ := hf.measurable_piecewise continuousOn_const measurableSet_Icc
  have hHM : Measurable h₀ := hh.measurable_piecewise continuousOn_const measurableSet_Icc
  have hDomain : ∀ᵐ p : ℝ×(ℝ×ℝ) ∂μ.prod (μ.prod μ),
      p.1 ∈ Icc (-R) R ∧ p.2.1 ∈ Icc (-R) R ∧ p.2.2 ∈ Icc (-R) R := by
    have hA : ∀ᵐ p : ℝ×(ℝ×ℝ) ∂μ.prod (μ.prod μ),p.1 ∈ Icc (-R) R :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc : ∀ᵐ q ∂μ,q ∈ Icc (-R) R)
    have hPair : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ,p.1 ∈ Icc (-R) R ∧ p.2 ∈ Icc (-R) R := by
      have hB : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ,p.1 ∈ Icc (-R) R :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc : ∀ᵐ q ∂μ,q ∈ Icc (-R) R)
      have hC : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ,p.2 ∈ Icc (-R) R :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc : ∀ᵐ q ∂μ,q ∈ Icc (-R) R)
      exact hB.and hC
    have hBC : ∀ᵐ p : ℝ×(ℝ×ℝ) ∂μ.prod (μ.prod μ),p.2.1 ∈ Icc (-R) R ∧ p.2.2 ∈ Icc (-R) R :=
      Measure.quasiMeasurePreserving_snd.ae hPair
    exact hA.and hBC
  have hMeas : AEStronglyMeasurable (curvedSharedPoleBoxKernel g f h) (μ.prod (μ.prod μ)) := by
    have hM : Measurable (curvedSharedPoleBoxKernel g₀ f₀ h₀) := by unfold curvedSharedPoleBoxKernel;fun_prop
    apply hM.aestronglyMeasurable.congr
    filter_upwards [hDomain] with p hp
    simp only [curvedSharedPoleBoxKernel,g₀,f₀,h₀,Set.piecewise,if_pos hp.1,if_pos hp.2.1,if_pos hp.2.2]
  have hNe (v : ℝ) : ∀ᵐ p : ℝ×(ℝ×ℝ) ∂μ.prod (μ.prod μ),p.1 ≠ v :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae (by
      simpa only [Set.mem_singleton_iff] using (Set.countable_singleton v).ae_notMem (volume : Measure ℝ)))
  have hBound : ∀ᵐ p ∂μ.prod (μ.prod μ),curvedSharedPoleBoxKernel g f h p ≤
      225*sharedVariablePoleBoxKernel a b c d p := by
    filter_upwards [hDomain,hNe a,hNe c] with p hp hpa hpc
    have h₁ := inverse_norm_le_shifted_planar_pole (sub_ne_zero.mpr hpa) (hPlanar₁ p.1 hp.1 p.2.1 hp.2.1)
    have h₂ := inverse_norm_le_shifted_planar_pole (sub_ne_zero.mpr hpc) (hPlanar₂ p.1 hp.1 p.2.2 hp.2.2)
    have h := mul_le_mul h₁ h₂ (by positivity : 0 ≤ ‖g p.1-h p.2.2‖⁻¹)
      (by unfold verticalPoleSlice;positivity : 0 ≤ 15*verticalPoleSlice (p.1-a) (p.2.1-b))
    refine h.trans_eq ?_
    change 15 * verticalPoleSlice (p.1-a) (p.2.1-b) *
      (15 * verticalPoleSlice (p.1-c) (p.2.2-d)) =
      225 * (verticalPoleSlice (p.1-a) (p.2.1-b) *
        verticalPoleSlice (p.1-c) (p.2.2-d))
    ring
  obtain ⟨hK,hKB⟩ := integrable_sharedVariablePoleBoxKernel_and_integral_le hR a b c d
  have hEnvelope := hK.const_mul 225
  have hI : Integrable (curvedSharedPoleBoxKernel g f h) (μ.prod (μ.prod μ)) := hEnvelope.mono' hMeas
    (hBound.mono fun p hp => by
      rwa [Real.norm_of_nonneg (by unfold curvedSharedPoleBoxKernel;positivity : 0 ≤ curvedSharedPoleBoxKernel g f h p)])
  refine ⟨hI,(integral_mono_ae hI hEnvelope hBound).trans ?_⟩
  rw [integral_const_mul]
  have h := mul_le_mul_of_nonneg_left hKB (by norm_num : (0:ℝ)≤225)
  exact h.trans_eq (by ring)

end
end AggarwalHuang
