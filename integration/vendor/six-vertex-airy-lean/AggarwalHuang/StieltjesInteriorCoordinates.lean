import AggarwalHuang.StieltjesInteriorHeight

/-!
# Horizontal coordinates of the upper-half-plane Stieltjes inverse
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

def stieltjesInteriorPoint (μ : Measure ℝ) (τ E η : ℝ) : ℂ :=
  stieltjesSpectralPoint E (stieltjesInteriorHeight μ τ E η)

theorem continuousAt_stieltjesInteriorPoint
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ContinuousAt (fun q : ℝ × ℝ => stieltjesInteriorPoint μ τ q.1 q.2) (E,η) := by
  unfold stieltjesInteriorPoint stieltjesSpectralPoint
  exact (Complex.continuous_ofReal.comp continuous_fst).continuousAt.add
    ((Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_stieltjesInteriorHeight μ hμ hτ E hη)).mul continuous_const.continuousAt)

theorem admissible_stieltjesInteriorPoint
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (E : ℝ)
    {η : ℝ} (hη : 0 < η) :
    let w := stieltjesInteriorPoint μ τ E η
    0 < w.im ∧
    (∀ᵐ x : ℝ ∂μ, (x:ℂ)-w ≠ 0) ∧
    Integrable (fun x : ℝ => ‖((x:ℂ)-w)⁻¹‖^2) μ ∧
    (∫ x, ‖((x:ℂ)-w)⁻¹‖^2 ∂μ) < τ⁻¹ := by
  intro w
  let v := stieltjesInteriorHeight μ τ E η
  obtain ⟨hv,hEq⟩ := stieltjesInteriorHeight_spec μ hμ hτ E hη
  have hv₀ : 0 < v := hη.trans hv
  have hw : 0 < w.im := by simpa only [w,stieltjesInteriorPoint,stieltjesSpectralPoint_im] using hv₀
  refine ⟨hw,ae_of_all _ (fun x => ?_),?_,?_⟩
  · intro he
    have h := congrArg Complex.im he
    simp only [Complex.sub_im,Complex.ofReal_im,zero_sub,Complex.zero_im,neg_eq_zero] at h
    exact hw.ne' h
  · simp_rw [norm_stieltjes_resolvent_sq]
    exact integrable_stieltjesHeightKernel μ E hv₀
  · simp_rw [norm_stieltjes_resolvent_sq]
    unfold shiftedStieltjesHeightIntegral at hEq
    change stieltjesHeightIntegral μ E v < τ⁻¹
    linarith only [hEq,div_pos hη (mul_pos hτ hv₀)]

theorem stieltjesCharacteristic_interiorPoint_im
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (E : ℝ)
    {η : ℝ} (hη : 0 < η) :
    (stieltjesCharacteristic μ τ (stieltjesInteriorPoint μ τ E η)).im = η := by
  let w := stieltjesInteriorPoint μ τ E η
  let v := stieltjesInteriorHeight μ τ E η
  obtain ⟨hv,hEq⟩ := stieltjesInteriorHeight_spec μ hμ hτ E hη
  have hv₀ : 0 < v := hη.trans hv
  have hs : w.im = v := stieltjesSpectralPoint_im _ _
  have hw : 0 < w.im := hs ▸ hv₀
  have hJ : (∫ x, (stieltjesQuadraticDenominator w x)⁻¹ ∂μ) = τ⁻¹-η/(τ*v) := by
    apply eq_sub_of_add_eq
    exact hEq
  change (stieltjesCharacteristic μ τ w).im = η
  rw [stieltjesCharacteristic,Complex.sub_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,add_zero,stieltjesTransform_im μ hw,hJ,hs]
  field_simp [hτ.ne',hv₀.ne']
  ring

def stieltjesInteriorCoordinate (μ : Measure ℝ) (τ E η : ℝ) : ℝ :=
  (stieltjesCharacteristic μ τ (stieltjesInteriorPoint μ τ E η)).re

theorem continuousAt_stieltjesInteriorCoordinate
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ContinuousAt (fun q : ℝ × ℝ => stieltjesInteriorCoordinate μ τ q.1 q.2) (E,η) := by
  let f (q : ℝ × ℝ) := stieltjesInteriorPoint μ τ q.1 q.2
  have hF : ContinuousAt f (E,η) := continuousAt_stieltjesInteriorPoint μ hμ hτ E hη
  have hw := (admissible_stieltjesInteriorPoint μ hμ hτ E hη).1
  have hC : ContinuousAt (stieltjesCharacteristic μ τ) (f (E,η)) :=
    (hasDerivAt_stieltjesCharacteristic μ τ hw).continuousAt
  exact Complex.continuous_re.continuousAt.comp (hC.comp hF)

theorem continuous_stieltjesInteriorCoordinate
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {η : ℝ} (hη : 0 < η) :
    Continuous (fun E => stieltjesInteriorCoordinate μ τ E η) := by
  apply continuous_iff_continuousAt.mpr
  intro E
  have hT : ContinuousAt (fun y : ℝ => (y,η)) E :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact ContinuousAt.comp_of_eq (f := fun y : ℝ => (y,η))
    (continuousAt_stieltjesInteriorCoordinate μ hμ hτ E hη) hT rfl

theorem strictMono_stieltjesInteriorCoordinate
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {η : ℝ} (hη : 0 < η) :
    StrictMono (fun E => stieltjesInteriorCoordinate μ τ E η) := by
  intro E F hEF
  obtain ⟨-,hE,hEI,hEJ⟩ := admissible_stieltjesInteriorPoint μ hμ hτ E hη
  obtain ⟨-,hF,hFI,hFJ⟩ := admissible_stieltjesInteriorPoint μ hμ hτ F hη
  have hJ₁ := (mul_le_mul_of_nonneg_left hEJ.le hτ.le).trans_eq (mul_inv_cancel₀ hτ.ne')
  have hJ₂ := (mul_le_mul_of_nonneg_left hFJ.le hτ.le).trans_eq (mul_inv_cancel₀ hτ.ne')
  exact re_stieltjesCharacteristic_lt_of_im_eq_of_re_lt μ hμ hτ
    (by simpa only [stieltjesInteriorPoint,stieltjesSpectralPoint_re] using hEF)
    hE hF hEI hFI hJ₁ hJ₂
    ((stieltjesCharacteristic_interiorPoint_im μ hμ hτ F hη).trans
      (stieltjesCharacteristic_interiorPoint_im μ hμ hτ E hη).symm)

theorem abs_stieltjesInteriorCoordinate_sub_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (E : ℝ)
    {η : ℝ} (hη : 0 < η) :
    |stieltjesInteriorCoordinate μ τ E η-E| ≤ τ*((τ⁻¹+μ.real univ)/2) := by
  obtain ⟨-,-,hI,hJ⟩ := admissible_stieltjesInteriorPoint μ hμ hτ E hη
  have hm := norm_stieltjesTransform_le_of_square_bound μ hI hJ.le
  unfold stieltjesInteriorCoordinate stieltjesCharacteristic
  rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    show (stieltjesInteriorPoint μ τ E η).re = E from stieltjesSpectralPoint_re _ _,
    sub_sub_cancel_left,abs_neg,abs_mul,abs_of_pos hτ]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hm) hτ.le

theorem surjective_of_bounded_sub_id {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, |f x-x| ≤ C) :
    Function.Surjective f := by
  intro y
  let a := y-C-1
  let b := y+C+1
  have ha := (abs_le.mp (h a)).2
  have hb := (abs_le.mp (h b)).1
  have hab : a ≤ b := by dsimp only [a,b]; linarith only [hC]
  have hya : f a ≤ y := by dsimp only [a] at ha ⊢; linarith only [ha]
  have hyb : y ≤ f b := by dsimp only [b] at hb ⊢; linarith only [hb]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc hab hf.continuousOn (show y ∈ Icc (f a) (f b) from ⟨hya,hyb⟩)
  exact ⟨x,hx⟩

def stieltjesInteriorOrderIso
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {η : ℝ} (hη : 0 < η) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun E => stieltjesInteriorCoordinate μ τ E η)
    (strictMono_stieltjesInteriorCoordinate μ hμ hτ hη)
    (surjective_of_bounded_sub_id (continuous_stieltjesInteriorCoordinate μ hμ hτ hη)
      (mul_nonneg hτ.le (div_nonneg (add_nonneg (inv_nonneg.mpr hτ.le) ENNReal.toReal_nonneg) (by norm_num)))
      (fun E => abs_stieltjesInteriorCoordinate_sub_le μ hμ hτ E hη))

end

end AggarwalHuang
