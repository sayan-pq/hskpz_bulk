import AggarwalHuang.StieltjesDerivatives
import Mathlib.Topology.Order.IntermediateValue

/-!
# The continuous positive-height branch of the Stieltjes equation
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

def stieltjesSpectralPoint (E v : ℝ) : ℂ := (E:ℂ)+(v:ℂ)*Complex.I

@[simp] theorem stieltjesSpectralPoint_re (E v : ℝ) : (stieltjesSpectralPoint E v).re = E := by
  simp [stieltjesSpectralPoint,Complex.mul_re]

@[simp] theorem stieltjesSpectralPoint_im (E v : ℝ) : (stieltjesSpectralPoint E v).im = v := by
  simp [stieltjesSpectralPoint,Complex.mul_im]

def stieltjesHeightIntegral (μ : Measure ℝ) (E v : ℝ) : ℝ :=
  ∫ x, (stieltjesQuadraticDenominator (stieltjesSpectralPoint E v) x)⁻¹ ∂μ

theorem integrable_stieltjesHeightKernel (μ : Measure ℝ) [IsFiniteMeasure μ]
    (E : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun x => (stieltjesQuadraticDenominator (stieltjesSpectralPoint E v) x)⁻¹) μ := by
  have hi := (integrable_stieltjesPowerIntegrand μ 2
    (w := stieltjesSpectralPoint E v) (by simpa using hv)).norm
  have he (x : ℝ) : ‖stieltjesPowerIntegrand 2 (stieltjesSpectralPoint E v) x‖ =
      (stieltjesQuadraticDenominator (stieltjesSpectralPoint E v) x)⁻¹ := by
    rw [stieltjesPowerIntegrand,norm_pow,norm_inv,inv_pow,Complex.sq_norm,
      normSq_sub_real_eq_stieltjesQuadraticDenominator]
  simp_rw [he] at hi
  exact hi

theorem continuousAt_stieltjesHeightIntegral (μ : Measure ℝ) [IsFiniteMeasure μ]
    (E v : ℝ) (hv : 0 < v) :
    ContinuousAt (fun q : ℝ × ℝ => stieltjesHeightIntegral μ q.1 q.2) (E,v) := by
  let w (q : ℝ × ℝ) := stieltjesSpectralPoint q.1 q.2
  have hW : Continuous w := by unfold w stieltjesSpectralPoint; fun_prop
  have hM : ContinuousAt (stieltjesTransform μ) (w (E,v)) := by
    have h := hasDerivAt_stieltjesPowerIntegral μ 0 (w := w (E,v)) (by simpa [w] using hv)
    exact h.continuousAt
  let f (q : ℝ × ℝ) := (stieltjesTransform μ (w q)).im / q.2
  have hF : ContinuousAt f (E,v) :=
    (Complex.continuous_im.continuousAt.comp (hM.comp hW.continuousAt)).div
      continuous_snd.continuousAt hv.ne'
  have hN : ∀ᶠ q : ℝ × ℝ in 𝓝 (E,v), 0 < q.2 :=
    continuous_snd.continuousAt.eventually (lt_mem_nhds hv)
  apply hF.congr
  filter_upwards [hN] with q hq
  have hs := stieltjesTransform_im μ (w := w q) (by simpa [w] using hq)
  change f q = stieltjesHeightIntegral μ q.1 q.2
  dsimp only [f]
  rw [hs,show (w q).im = q.2 by simp [w],mul_div_cancel_left₀ _ hq.ne']
  rfl

theorem strictAntiOn_stieltjesHeightIntegral (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (E : ℝ) :
    StrictAntiOn (stieltjesHeightIntegral μ E) (Ioi 0) := by
  intro v hv u hu hvu
  let f (z x : ℝ) := (stieltjesQuadraticDenominator (stieltjesSpectralPoint E z) x)⁻¹
  have hI (z : ℝ) (hz : 0 < z) : Integrable (f z) μ :=
    integrable_stieltjesHeightKernel μ E hz
  have hPos (x : ℝ) : 0 < f v x-f u x := by
    apply sub_pos.mpr
    have hSq : v^2 < u^2 := pow_lt_pow_left₀ hvu hv.le (by decide)
    have hP : 0 < (x-E)^2+v^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hv 2)
    have hD : (x-E)^2+v^2 < (x-E)^2+u^2 := add_lt_add_right hSq _
    simpa only [f,stieltjesQuadraticDenominator,stieltjesSpectralPoint_re,stieltjesSpectralPoint_im]
      using (inv_lt_inv₀ (hP.trans hD) hP).mpr hD
  have hSupp : Function.support (fun x => f v x-f u x) = univ := by
    ext x
    exact ⟨fun _ => mem_univ _,fun _ => (hPos x).ne'⟩
  have h := (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (hPos x).le)
    ((hI v hv).sub (hI u hu))).mpr (by rw [hSupp]; exact Measure.measure_univ_pos.mpr hμ)
  rw [integral_sub (hI v hv) (hI u hu)] at h
  exact sub_pos.mp h

theorem stieltjesHeightIntegral_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    (E : ℝ) {v : ℝ} (hv : 0 < v) :
    stieltjesHeightIntegral μ E v ≤ μ.real univ/v^2 := by
  have hf := integrable_stieltjesHeightKernel μ E hv
  have h (x : ℝ) : (stieltjesQuadraticDenominator (stieltjesSpectralPoint E v) x)⁻¹ ≤ (v^2)⁻¹ := by
    simp only [stieltjesQuadraticDenominator,stieltjesSpectralPoint_re,stieltjesSpectralPoint_im]
    have hP : v^2 ≤ (x-E)^2+v^2 := le_add_of_nonneg_left (sq_nonneg _)
    exact (inv_le_inv₀ ((pow_pos hv 2).trans_le hP) (pow_pos hv 2)).mpr hP
  refine (integral_mono hf (integrable_const _) h).trans_eq ?_
  rw [integral_const,smul_eq_mul,div_eq_mul_inv]

theorem exists_stieltjesHeight_eq_of_lt_gt
    (μ : Measure ℝ) [IsFiniteMeasure μ] (E : ℝ) {u v c : ℝ}
    (hu : 0 < u) (huv : u < v)
    (hU : c < stieltjesHeightIntegral μ E u)
    (hV : stieltjesHeightIntegral μ E v < c) :
    ∃ y ∈ Ioo u v, stieltjesHeightIntegral μ E y = c := by
  have hC : ContinuousOn (stieltjesHeightIntegral μ E) (Icc u v) := by
    intro y hy
    have ht : ContinuousAt (fun t : ℝ => (E,t)) y :=
      (continuous_const.prodMk continuous_id).continuousAt
    have he := (continuousAt_stieltjesHeightIntegral μ E y (hu.trans_le hy.1)).comp ht
    exact he.continuousWithinAt
  obtain ⟨y,hy,hEq⟩ := intermediate_value_Icc' huv.le hC ⟨hV.le,hU.le⟩
  refine ⟨y,⟨hy.1.lt_of_ne ?_,hy.2.lt_of_ne ?_⟩,hEq⟩
  · intro h
    subst y
    exact hU.ne hEq.symm
  · intro h
    subst y
    exact hV.ne hEq

theorem exists_stieltjesHeight_eq_of_lt
    (μ : Measure ℝ) [IsFiniteMeasure μ] (E : ℝ) {u c : ℝ} (hu : 0 < u) (hc : 0 < c)
    (hU : c < stieltjesHeightIntegral μ E u) :
    ∃ y, u < y ∧ stieltjesHeightIntegral μ E y = c := by
  let v := u+1+μ.real univ/c
  have hμ : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  have hv : u < v := by dsimp only [v]; linarith only [show 0 ≤ μ.real univ/c by positivity]
  have hv₁ : 1 ≤ v := by dsimp only [v]; linarith only [hu,show 0 ≤ μ.real univ/c by positivity]
  have hv₂ : μ.real univ/c < v := by dsimp only [v]; linarith only [hu]
  have hEq : μ.real univ/(v^2) < c := by
    apply (div_lt_iff₀ (show 0 < v^2 by positivity)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp (hv₂.trans_le (by simpa only [pow_one] using
      (pow_le_pow_right₀ hv₁ (show (1:ℕ) ≤ 2 by decide))))
  obtain ⟨y,hy,hY⟩ := exists_stieltjesHeight_eq_of_lt_gt μ E hu hv hU
    ((stieltjesHeightIntegral_le μ E (hu.trans hv)).trans_lt hEq)
  exact ⟨y,hy.1,hY⟩

/-- The height vanishes where the characteristic equation has no
positive imaginary solution. -/
def stieltjesVerticalRoot (μ : Measure ℝ) (c E : ℝ) : ℝ := by
  classical
  exact if h : ∃ v > 0, stieltjesHeightIntegral μ E v = c then Classical.choose h else 0

theorem stieltjesVerticalRoot_pos_of_witness
    {μ : Measure ℝ} {c E v : ℝ} (hv : 0 < v) (he : stieltjesHeightIntegral μ E v = c) :
    0 < stieltjesVerticalRoot μ c E := by
  have h : ∃ v > 0, stieltjesHeightIntegral μ E v = c := ⟨v,hv,he⟩
  unfold stieltjesVerticalRoot
  rw [dif_pos h]
  exact (Classical.choose_spec h).1

theorem stieltjesVerticalRoot_nonneg (μ : Measure ℝ) (c E : ℝ) :
    0 ≤ stieltjesVerticalRoot μ c E := by
  by_cases h : ∃ v > 0, stieltjesHeightIntegral μ E v = c
  · obtain ⟨v,hv,he⟩ := h
    exact (stieltjesVerticalRoot_pos_of_witness hv he).le
  · simp [stieltjesVerticalRoot,h]

theorem stieltjesHeightIntegral_verticalRoot_eq
    {μ : Measure ℝ} {c E : ℝ} (h : 0 < stieltjesVerticalRoot μ c E) :
    stieltjesHeightIntegral μ E (stieltjesVerticalRoot μ c E) = c := by
  unfold stieltjesVerticalRoot at *
  split_ifs at h ⊢ with hE
  · exact (Classical.choose_spec hE).2
  · exact (lt_irrefl 0 h).elim

theorem stieltjesVerticalRoot_eq_of_witness
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {c E v : ℝ} (hv : 0 < v) (hV : stieltjesHeightIntegral μ E v = c) :
    stieltjesVerticalRoot μ c E = v := by
  have h := stieltjesVerticalRoot_pos_of_witness hv hV
  exact (strictAntiOn_stieltjesHeightIntegral μ hμ E).injOn h hv
    ((stieltjesHeightIntegral_verticalRoot_eq h).trans hV.symm)

end

end AggarwalHuang
