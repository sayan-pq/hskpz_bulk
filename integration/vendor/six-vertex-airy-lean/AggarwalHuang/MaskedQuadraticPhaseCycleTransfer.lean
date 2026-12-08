import AggarwalHuang.QuadraticPhasePairTransfer
import AggarwalHuang.FourParameterImageDomination

/-! # Quadratic local coordinates and unchanged far coordinates in one actual image map -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

def maskedQuadraticPhaseParameter (κ : ℝ) (isLocal : Bool) (p : ℝ) : ℝ :=
  if isLocal then dysonRadialPhaseParameter κ p else p

def maskedQuadraticPhaseDerivative (κ : ℝ) (isLocal : Bool) (p : ℝ) : ℝ :=
  if isLocal then κ*p else 1

def maskedQuadraticPhysicalInterval (R Q : ℝ) (isLocal sign : Bool) : Set ℝ :=
  if isLocal then morseSignedOpenInterval R sign else Ioi Q

def maskedQuadraticPhysicalBoundInterval (R Q : ℝ) (isLocal : Bool) : Set ℝ :=
  if isLocal then Icc (-R) R else Ioi Q

def maskedQuadraticPhaseInterval (Q : ℝ) (isLocal : Bool) : Set ℝ :=
  if isLocal then Ioo 0 Q else Ioi Q

def fourIntervalProduct (S₁ S₂ S₃ S₄ : Set ℝ) : Set FourPoleBoxPoint :=
  (S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄)

def maskedQuadraticPhaseCell (Q : ℝ) (l₁ l₂ l₃ l₄ : Bool) : Set FourPoleBoxPoint :=
  fourIntervalProduct (maskedQuadraticPhaseInterval Q l₁) (maskedQuadraticPhaseInterval Q l₂)
    (maskedQuadraticPhaseInterval Q l₃) (maskedQuadraticPhaseInterval Q l₄)

def maskedQuadraticPhysicalCell (R Q : ℝ) (l₁ l₂ l₃ l₄ s₁ s₂ s₃ s₄ : Bool) : Set FourPoleBoxPoint :=
  fourIntervalProduct (maskedQuadraticPhysicalInterval R Q l₁ s₁) (maskedQuadraticPhysicalInterval R Q l₂ s₂)
    (maskedQuadraticPhysicalInterval R Q l₃ s₃) (maskedQuadraticPhysicalInterval R Q l₄ s₄)

def maskedQuadraticPhysicalBoundCell (R Q : ℝ) (l₁ l₂ l₃ l₄ : Bool) : Set FourPoleBoxPoint :=
  fourIntervalProduct (maskedQuadraticPhysicalBoundInterval R Q l₁) (maskedQuadraticPhysicalBoundInterval R Q l₂)
    (maskedQuadraticPhysicalBoundInterval R Q l₃) (maskedQuadraticPhysicalBoundInterval R Q l₄)

theorem hasDerivAt_maskedQuadraticPhaseParameter (κ p : ℝ) (isLocal : Bool) :
    HasDerivAt (maskedQuadraticPhaseParameter κ isLocal) (maskedQuadraticPhaseDerivative κ isLocal p) p := by
  cases isLocal
  · exact hasDerivAt_id p
  · exact hasDerivAt_dysonRadialPhaseParameter κ p

theorem measurableSet_maskedQuadraticPhysicalInterval (R Q : ℝ) (isLocal sign : Bool) :
    MeasurableSet (maskedQuadraticPhysicalInterval R Q isLocal sign) := by
  cases isLocal
  · exact measurableSet_Ioi
  · exact measurableSet_morseSignedOpenInterval R sign

theorem injOn_maskedQuadraticPhaseParameter {κ R Q : ℝ} (hκ : 0 < κ) (isLocal sign : Bool) :
    InjOn (maskedQuadraticPhaseParameter κ isLocal) (maskedQuadraticPhysicalInterval R Q isLocal sign) := by
  cases isLocal
  · exact fun _ _ _ _ h => h
  · exact injOn_dysonRadialPhaseParameter_signed hκ sign

theorem image_maskedQuadraticPhaseParameter {κ R Q : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (hQ : κ*R^2/2=Q) (isLocal sign : Bool) :
    maskedQuadraticPhaseParameter κ isLocal '' maskedQuadraticPhysicalInterval R Q isLocal sign=
      maskedQuadraticPhaseInterval Q isLocal := by
  cases isLocal
  · exact Set.image_id _
  · unfold maskedQuadraticPhaseParameter maskedQuadraticPhysicalInterval maskedQuadraticPhaseInterval
    simpa only [if_true, hQ] using image_dysonRadialPhaseParameter_signed hκ hR sign

theorem maskedQuadraticPhysicalInterval_subset_bound {R Q : ℝ} (hR : 0 ≤ R) (isLocal sign : Bool) :
    maskedQuadraticPhysicalInterval R Q isLocal sign ⊆ maskedQuadraticPhysicalBoundInterval R Q isLocal := by
  cases isLocal
  · exact Subset.rfl
  · exact morseSignedOpenInterval_subset_Icc hR sign

section
variable {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]

theorem maskedQuadraticPhase_cycle_image_integrable_norm_le {κ R Q B : ℝ}
    (hκ : 0 < κ) (hR : 0 < R) (hQ : κ*R^2/2=Q)
    (l₁ l₂ l₃ l₄ s₁ s₂ s₃ s₄ : Bool) (F K : FourPoleBoxPoint → 𝔼)
    (hK : IntegrableOn K (maskedQuadraticPhysicalBoundCell R Q l₁ l₂ l₃ l₄) fourPoleRealVolume)
    (hB : (∫ p in maskedQuadraticPhysicalBoundCell R Q l₁ l₂ l₃ l₄,‖K p‖ ∂fourPoleRealVolume) ≤ B)
    (hM : AEStronglyMeasurable (fun p : FourPoleBoxPoint =>
      |maskedQuadraticPhaseDerivative κ l₁ p.1.1*maskedQuadraticPhaseDerivative κ l₂ p.1.2*
        maskedQuadraticPhaseDerivative κ l₃ p.2.1*maskedQuadraticPhaseDerivative κ l₄ p.2.2| •
      F (fourParameterMap (maskedQuadraticPhaseParameter κ l₁) (maskedQuadraticPhaseParameter κ l₂)
        (maskedQuadraticPhaseParameter κ l₃) (maskedQuadraticPhaseParameter κ l₄) p))
      (fourPoleRealVolume.restrict (maskedQuadraticPhysicalCell R Q l₁ l₂ l₃ l₄ s₁ s₂ s₃ s₄)))
    (hDom : ∀ p ∈ maskedQuadraticPhysicalCell R Q l₁ l₂ l₃ l₄ s₁ s₂ s₃ s₄,
      ‖|maskedQuadraticPhaseDerivative κ l₁ p.1.1*maskedQuadraticPhaseDerivative κ l₂ p.1.2*
          maskedQuadraticPhaseDerivative κ l₃ p.2.1*maskedQuadraticPhaseDerivative κ l₄ p.2.2| •
        F (fourParameterMap (maskedQuadraticPhaseParameter κ l₁) (maskedQuadraticPhaseParameter κ l₂)
          (maskedQuadraticPhaseParameter κ l₃) (maskedQuadraticPhaseParameter κ l₄) p)‖ ≤ ‖K p‖) :
    IntegrableOn F (maskedQuadraticPhaseCell Q l₁ l₂ l₃ l₄) fourPoleRealVolume ∧
      (∫ p in maskedQuadraticPhaseCell Q l₁ l₂ l₃ l₄,‖F p‖ ∂fourPoleRealVolume) ≤ B := by
  have hSubset : maskedQuadraticPhysicalCell R Q l₁ l₂ l₃ l₄ s₁ s₂ s₃ s₄ ⊆
      maskedQuadraticPhysicalBoundCell R Q l₁ l₂ l₃ l₄ :=
    Set.prod_mono
      (Set.prod_mono (maskedQuadraticPhysicalInterval_subset_bound hR.le l₁ s₁)
        (maskedQuadraticPhysicalInterval_subset_bound hR.le l₂ s₂))
      (Set.prod_mono (maskedQuadraticPhysicalInterval_subset_bound hR.le l₃ s₃)
        (maskedQuadraticPhysicalInterval_subset_bound hR.le l₄ s₄))
  have hIB := (setIntegral_mono_set hK.norm (ae_of_all _ fun p => norm_nonneg (K p))
    (ae_of_all _ fun _ hmem => hSubset hmem)).trans hB
  have h := fourParameter_image_integrable_norm_le_of_dom
    (maskedQuadraticPhaseParameter κ l₁) (maskedQuadraticPhaseParameter κ l₂)
    (maskedQuadraticPhaseParameter κ l₃) (maskedQuadraticPhaseParameter κ l₄)
    (maskedQuadraticPhaseDerivative κ l₁) (maskedQuadraticPhaseDerivative κ l₂)
    (maskedQuadraticPhaseDerivative κ l₃) (maskedQuadraticPhaseDerivative κ l₄)
    (measurableSet_maskedQuadraticPhysicalInterval R Q l₁ s₁)
    (measurableSet_maskedQuadraticPhysicalInterval R Q l₂ s₂)
    (measurableSet_maskedQuadraticPhysicalInterval R Q l₃ s₃)
    (measurableSet_maskedQuadraticPhysicalInterval R Q l₄ s₄)
    (fun p _ => hasDerivAt_maskedQuadraticPhaseParameter κ p l₁)
    (fun p _ => hasDerivAt_maskedQuadraticPhaseParameter κ p l₂)
    (fun p _ => hasDerivAt_maskedQuadraticPhaseParameter κ p l₃)
    (fun p _ => hasDerivAt_maskedQuadraticPhaseParameter κ p l₄)
    (injOn_maskedQuadraticPhaseParameter hκ l₁ s₁) (injOn_maskedQuadraticPhaseParameter hκ l₂ s₂)
    (injOn_maskedQuadraticPhaseParameter hκ l₃ s₃) (injOn_maskedQuadraticPhaseParameter hκ l₄ s₄)
    F K (hK.mono_set hSubset) hIB hM hDom
  simpa only [image_maskedQuadraticPhaseParameter hκ hR hQ,
    maskedQuadraticPhaseCell,fourIntervalProduct] using h

end
end
end AggarwalHuang
