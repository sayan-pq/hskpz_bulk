import AggarwalHuang.ThreeParameterJacobian
import AggarwalHuang.QuadraticPhasePairTransfer

/-! # A quadratic phase coordinate with one signed linear native coordinate -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

def signedClippedOpenInterval (κ R B α : ℝ) : Set ℝ :=
  {s | 0 < α*s ∧ α*s < R ∧ κ*s^2/2 ≤ B}

theorem measurableSet_signedClippedOpenInterval (κ R B α : ℝ) :
    MeasurableSet (signedClippedOpenInterval κ R B α) := by
  have h₁ : MeasurableSet {s : ℝ | 0 < α*s} := measurableSet_lt measurable_const (measurable_const.mul measurable_id)
  have h₂ : MeasurableSet {s : ℝ | α*s < R} := measurableSet_lt (measurable_const.mul measurable_id) measurable_const
  have h₃ : MeasurableSet {s : ℝ | κ*s^2/2 ≤ B} :=
    measurableSet_le (show Measurable (fun s : ℝ => κ*s^2/2) by fun_prop) measurable_const
  exact h₁.inter (h₂.inter h₃)

theorem signedClippedOpenInterval_subset_Icc {κ R B α : ℝ} (hα : α=1 ∨ α= -1) :
    signedClippedOpenInterval κ R B α ⊆ Icc (-R) R := by
  intro s hs
  rcases hα with rfl|rfl <;> simp only [signedClippedOpenInterval,mem_setOf_eq,one_mul,neg_one_mul] at hs
  · exact ⟨by linarith only [hs.1,hs.2.1],hs.2.1.le⟩
  · exact ⟨by linarith only [hs.2.1],by linarith only [hs.1,hs.2.1]⟩

theorem image_signedClippedOpenInterval {κ R B α ε : ℝ}
    (hα : α=1 ∨ α= -1) (hε : ε=1 ∨ ε= -1) :
    (fun s : ℝ => (α*ε)*s) '' signedClippedOpenInterval κ R B ε=
      signedClippedOpenInterval κ R B α := by
  have hαSq : α^2=1 := by rcases hα with rfl|rfl <;> norm_num
  have hεSq : ε^2=1 := by rcases hε with rfl|rfl <;> norm_num
  have hcSq : (α*ε)^2=1 := by rw [mul_pow,hαSq,hεSq,one_mul]
  have hFlip (s : ℝ) : α*((α*ε)*s)=ε*s := by
    calc
      _ = α^2*(ε*s) := by ring
      _ = ε*s := by rw [hαSq,one_mul]
  have hBack (s : ℝ) : ε*((α*ε)*s)=α*s := by
    calc
      _ = ε^2*(α*s) := by ring
      _ = α*s := by rw [hεSq,one_mul]
  have hPhase (s : ℝ) : κ*((α*ε)*s)^2/2=κ*s^2/2 := by rw [mul_pow,hcSq,one_mul]
  ext s
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨by simpa only [hFlip] using hp.1,by simpa only [hFlip] using hp.2.1,
      by simpa only [hPhase] using hp.2.2⟩
  · intro hs
    refine ⟨(α*ε)*s,⟨?_,?_,?_⟩,?_⟩
    · simpa only [hBack] using hs.1
    · simpa only [hBack] using hs.2.1
    · simpa only [hPhase] using hs.2.2
    · change (α*ε)*((α*ε)*s)=s
      calc
        _ = (α*ε)^2*s := by ring
        _ = s := by rw [hcSq,one_mul]

section
variable {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]

theorem quadratic_linear_phase_triple_integrable_norm_le
    {κ R Rc Qclip α ε B : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (hα : α=1 ∨ α= -1) (hε : ε=1 ∨ ε= -1) (e : Bool)
    {S : Set ℝ} (hS : MeasurableSet S) (F K : ThreeParameterPoint → 𝔼)
    (hK : IntegrableOn K (Icc (-R) R ×ˢ
      ((Icc (-Rc) Rc ∩ {s : ℝ | κ*s^2/2 ≤ Qclip}) ×ˢ S)) threeParameterVolume)
    (hB : (∫ p in Icc (-R) R ×ˢ ((Icc (-Rc) Rc ∩ {s : ℝ | κ*s^2/2 ≤ Qclip}) ×ˢ S),
      ‖K p‖ ∂threeParameterVolume) ≤ B)
    (hM : AEStronglyMeasurable (fun p : ThreeParameterPoint => |κ*p.1| •
      F (threeParameterMap (dysonRadialPhaseParameter κ) (fun s => (α*ε)*s) id p))
      (threeParameterVolume.restrict
        (morseSignedOpenInterval R e ×ˢ (signedClippedOpenInterval κ Rc Qclip ε ×ˢ S))))
    (hDom : ∀ p ∈ morseSignedOpenInterval R e ×ˢ (signedClippedOpenInterval κ Rc Qclip ε ×ˢ S),
      ‖|κ*p.1| • F (threeParameterMap (dysonRadialPhaseParameter κ) (fun s => (α*ε)*s) id p)‖ ≤ ‖K p‖) :
    IntegrableOn F (Ioo 0 (κ*R^2/2) ×ˢ (signedClippedOpenInterval κ Rc Qclip α ×ˢ S)) threeParameterVolume ∧
      (∫ p in Ioo 0 (κ*R^2/2) ×ˢ (signedClippedOpenInterval κ Rc Qclip α ×ˢ S),
        ‖F p‖ ∂threeParameterVolume) ≤ B := by
  have hcAbs : |α*ε|=1 := by rcases hα with rfl|rfl <;> rcases hε with rfl|rfl <;> norm_num
  have hc : α*ε ≠ 0 := fun h => by rw [h,abs_zero] at hcAbs;norm_num at hcAbs
  have hSub : morseSignedOpenInterval R e ×ˢ (signedClippedOpenInterval κ Rc Qclip ε ×ˢ S) ⊆
      Icc (-R) R ×ˢ ((Icc (-Rc) Rc ∩ {s : ℝ | κ*s^2/2 ≤ Qclip}) ×ˢ S) := by
    intro p hp
    exact ⟨morseSignedOpenInterval_subset_Icc hR.le e hp.1,
      ⟨signedClippedOpenInterval_subset_Icc hε hp.2.1,hp.2.1.2.2⟩,hp.2.2⟩
  have hIB : (∫ p in morseSignedOpenInterval R e ×ˢ (signedClippedOpenInterval κ Rc Qclip ε ×ˢ S),
      ‖K p‖ ∂threeParameterVolume) ≤ B :=
    (setIntegral_mono_set hK.norm (ae_of_all _ fun p => norm_nonneg (K p)) (ae_of_all _ fun _ hmem => hSub hmem)).trans hB
  have h := threeParameter_image_integrable_norm_le_of_dom
    (dysonRadialPhaseParameter κ) (fun s => (α*ε)*s) id (fun p => κ*p) (fun _ => α*ε) (fun _ => 1)
    (measurableSet_morseSignedOpenInterval R e) (measurableSet_signedClippedOpenInterval κ Rc Qclip ε) hS
    (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ p)
    (fun p _ => by simpa only [mul_one,id_eq] using (hasDerivAt_id p).const_mul (α*ε))
    (fun p _ => hasDerivAt_id p) (injOn_dysonRadialPhaseParameter_signed hκ e)
    (fun _ _ _ _ h => mul_left_cancel₀ hc h) (injOn_id S) F K (hK.mono_set hSub) hIB
    (by simpa only [mul_one,abs_mul,hcAbs,mul_one] using hM)
    (by simpa only [mul_one,abs_mul,hcAbs,mul_one] using hDom)
  simpa only [image_dysonRadialPhaseParameter_signed hκ hR,image_signedClippedOpenInterval hα hε,image_id] using h

end
end
end AggarwalHuang
