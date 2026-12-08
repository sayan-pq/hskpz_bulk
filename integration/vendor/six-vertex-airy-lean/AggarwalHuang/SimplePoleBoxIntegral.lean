import AggarwalHuang.SharedVariablePoleBoxIntegral

/-! # A single translated planar pole has a uniform box integral -/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

def simplePoleBoxKernel (a b : ℝ) (p : ℝ×ℝ) : ℝ := verticalPoleSlice (p.1-a) (p.2-b)

theorem integrable_simplePoleBoxKernel_and_integral_le {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
    Integrable (simplePoleBoxKernel a b) (μ.prod μ) ∧
      (∫ p,simplePoleBoxKernel a b p ∂μ.prod μ) ≤ 50*R := by
  intro μ
  let X (q : ℝ) := |q-a|^(-(1/4:ℝ))
  let Y (q : ℝ) := |q-b|^(-(3/4:ℝ))
  obtain ⟨hX,hXB⟩ := integrable_abs_sub_rpow_box_and_integral_le hR
    (by norm_num : -1 < -(1/4:ℝ)) (by norm_num : -(1/4:ℝ) < 0) a
  obtain ⟨hY,hYB⟩ := integrable_abs_sub_rpow_box_and_integral_le hR
    (by norm_num : -1 < -(3/4:ℝ)) (by norm_num : -(3/4:ℝ) < 0) b
  have hDI : Integrable (fun p : ℝ×ℝ => X p.1*Y p.2) (μ.prod μ) := hX.mul_prod hY
  have hMeas : AEStronglyMeasurable (simplePoleBoxKernel a b) (μ.prod μ) := by
    apply Measurable.aestronglyMeasurable
    unfold simplePoleBoxKernel verticalPoleSlice
    fun_prop
  have hNe (v : ℝ) : ∀ᵐ q : ℝ ∂μ,q ≠ v := by
    apply ae_restrict_of_ae
    simpa only [Set.mem_singleton_iff] using (Set.countable_singleton v).ae_notMem (volume : Measure ℝ)
  have hA : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ,p.1 ≠ a := Measure.quasiMeasurePreserving_fst.ae (hNe a)
  have hB : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ,p.2 ≠ b := Measure.quasiMeasurePreserving_snd.ae (hNe b)
  have hDom : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ,‖simplePoleBoxKernel a b p‖ ≤ X p.1*Y p.2 := by
    filter_upwards [hA,hB] with p ha hb
    rw [Real.norm_of_nonneg (by unfold simplePoleBoxKernel verticalPoleSlice;positivity)]
    exact verticalPoleSlice_le_fractional_product (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)
  have hI := hDI.mono' hMeas hDom
  refine ⟨hI,(integral_mono_ae hI hDI (hDom.mono fun p hp => (le_abs_self _).trans hp)).trans ?_⟩
  rw [integral_prod_mul X Y]
  have hXN : 0 ≤ ∫ q,X q ∂μ := integral_nonneg (fun _ => by dsimp only [X];positivity)
  have hYN : 0 ≤ ∫ q,Y q ∂μ := integral_nonneg (fun _ => by dsimp only [Y];positivity)
  have hXBound : (∫ q,X q ∂μ) ≤ 5*R^(3/4:ℝ) := by
    norm_num at hXB
    nlinarith only [hXB,Real.rpow_nonneg hR.le (3/4:ℝ)]
  have hYBound : (∫ q,Y q ∂μ) ≤ 10*R^(1/4:ℝ) := by norm_num at hYB;exact hYB
  calc
    _ ≤ (5*R^(3/4:ℝ))*(10*R^(1/4:ℝ)) := mul_le_mul hXBound hYBound hYN (by positivity)
    _ = 50*R := by rw [show (5*R^(3/4:ℝ))*(10*R^(1/4:ℝ))=50*(R^(3/4:ℝ)*R^(1/4:ℝ)) by ring,
        ← Real.rpow_add hR];norm_num

theorem integrable_disjointPoleBoxKernel_and_integral_le {R : ℝ} (hR : 0 < R) (a b c d : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
    Integrable (fun p : (ℝ×ℝ)×(ℝ×ℝ) => simplePoleBoxKernel a b p.1*simplePoleBoxKernel c d p.2)
      ((μ.prod μ).prod (μ.prod μ)) ∧
      (∫ p : (ℝ×ℝ)×(ℝ×ℝ),simplePoleBoxKernel a b p.1*simplePoleBoxKernel c d p.2
        ∂((μ.prod μ).prod (μ.prod μ))) ≤ 2500*R^2 := by
  intro μ
  obtain ⟨hI,hB⟩ := integrable_simplePoleBoxKernel_and_integral_le hR a b
  obtain ⟨hJ,hC⟩ := integrable_simplePoleBoxKernel_and_integral_le hR c d
  refine ⟨hI.mul_prod hJ,?_⟩
  rw [integral_prod_mul]
  have hJN : 0 ≤ ∫ p,simplePoleBoxKernel c d p ∂μ.prod μ :=
    integral_nonneg (fun _ => by unfold simplePoleBoxKernel verticalPoleSlice;positivity)
  have h := mul_le_mul hB hC hJN (by positivity : 0 ≤ 50*R)
  nlinarith only [h]

end
end AggarwalHuang
