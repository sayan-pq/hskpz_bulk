import AggarwalHuang.ExponentialQuadrantLogIntegral

/-!
# Integrating continuous quadrant kernels with affine/logarithmic majorants

Continuity only on the positive quadrant supplies the required
almost-everywhere measurability for its actual restricted product
measure.  The previously proved exponential moments and logarithmic
integral then give explicit universal integral bounds.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

local notation "μ" => positiveExponentialMeasure.prod positiveExponentialMeasure
local notation "S" => Set.prod (Ioi (0:ℝ)) (Ioi (0:ℝ))

theorem ae_mem_positive_quadrant : ∀ᵐ p ∂μ,p ∈ S := by
  change ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Ioi 0)).prod (volume.restrict (Ioi 0))),p ∈ S
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

theorem aestronglyMeasurable_positive_quadrant_of_continuousOn {K : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K S) : AEStronglyMeasurable K μ := by
  change AEStronglyMeasurable K
    (((volume : Measure ℝ).restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))
  rw [Measure.prod_restrict]
  exact hK.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)

theorem integrable_exponentialQuadrant_weight :
    Integrable (fun p : ℝ × ℝ => Real.exp (-p.1-p.2)) μ := by
  have h := integrable_positive_exp_neg.mul_prod integrable_positive_exp_neg
  apply h.congr
  exact Filter.Eventually.of_forall fun p => by
    change Real.exp (-p.1)*Real.exp (-p.2)=Real.exp (-p.1-p.2)
    rw [show -p.1-p.2= -p.1+(-p.2) by ring,Real.exp_add]

def exponentialQuadrantAffineMajorant (C A : ℝ) (p : ℝ × ℝ) : ℝ :=
  C*Real.exp (-p.1-p.2)+A*(Real.exp (-p.1-p.2)*(p.1+p.2))

theorem integrable_exponentialQuadrantAffineMajorant (C A : ℝ) :
    Integrable (exponentialQuadrantAffineMajorant C A) μ :=
  (integrable_exponentialQuadrant_weight.const_mul C).add
    (integrable_exponentialQuadrant_firstSum.const_mul A)

theorem integral_exponentialQuadrantAffineMajorant (C A : ℝ) :
    (∫ p,exponentialQuadrantAffineMajorant C A p ∂μ)=C+2*A := by
  unfold exponentialQuadrantAffineMajorant
  rw [integral_add (integrable_exponentialQuadrant_weight.const_mul C)
    (integrable_exponentialQuadrant_firstSum.const_mul A),integral_const_mul,integral_const_mul,
    integral_exponentialQuadrant_weight,integral_exponentialQuadrant_firstSum]
  ring

private theorem integrable_exponentialQuadrant_of_domination {K H : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K S) (hKN : ∀ p ∈ S,0 ≤ K p)
    (hH : Integrable H μ) (hHN : ∀ p ∈ S,0 ≤ H p)
    (hBound : ∀ p ∈ S,Real.exp (-p.1-p.2)*K p ≤ H p) :
    Integrable (fun p => Real.exp (-p.1-p.2)*K p) μ := by
  have hCont : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-p.1-p.2)*K p) S :=
    ((Real.continuous_exp.comp (continuous_fst.neg.sub continuous_snd)).continuousOn).mul hK
  apply hH.mono' (aestronglyMeasurable_positive_quadrant_of_continuousOn hCont)
  filter_upwards [ae_mem_positive_quadrant] with p hp
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by have hN := mul_nonneg (Real.exp_nonneg (-p.1-p.2)) (hKN p hp); linarith [hHN p hp],hBound p hp⟩

theorem integrable_exponentialQuadrant_of_affine_majorant {K : ℝ × ℝ → ℝ} {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hK : ContinuousOn K S)
    (hKN : ∀ p ∈ S,0 ≤ K p) (hBound : ∀ p ∈ S,K p ≤ C+A*(p.1+p.2)) :
    Integrable (fun p => Real.exp (-p.1-p.2)*K p) μ := by
  apply integrable_exponentialQuadrant_of_domination hK hKN
    (integrable_exponentialQuadrantAffineMajorant C A)
  · intro p hp
    unfold exponentialQuadrantAffineMajorant
    exact add_nonneg (mul_nonneg hC (Real.exp_nonneg _))
      (mul_nonneg hA (mul_nonneg (Real.exp_nonneg _) (add_nonneg hp.1.le hp.2.le)))
  · intro p hp
    calc
      _ ≤ Real.exp (-p.1-p.2)*(C+A*(p.1+p.2)) :=
        mul_le_mul_of_nonneg_left (hBound p hp) (Real.exp_nonneg _)
      _ = _ := by unfold exponentialQuadrantAffineMajorant; ring

theorem integral_exponentialQuadrant_le_of_affine_majorant {K : ℝ × ℝ → ℝ} {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hK : ContinuousOn K S)
    (hKN : ∀ p ∈ S,0 ≤ K p) (hBound : ∀ p ∈ S,K p ≤ C+A*(p.1+p.2)) :
    (∫ p,Real.exp (-p.1-p.2)*K p ∂μ) ≤ C+2*A := by
  have h := integral_mono_ae (integrable_exponentialQuadrant_of_affine_majorant hC hA hK hKN hBound)
    (integrable_exponentialQuadrantAffineMajorant C A)
    (ae_mem_positive_quadrant.mono fun p hp => by
      have h := mul_le_mul_of_nonneg_left (hBound p hp) (Real.exp_nonneg (-p.1-p.2))
      dsimp only [exponentialQuadrantAffineMajorant]
      nlinarith only [h])
  rwa [integral_exponentialQuadrantAffineMajorant] at h

theorem integrable_exponentialQuadrant_of_log_majorant {K : ℝ × ℝ → ℝ} {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hK : ContinuousOn K S)
    (hKN : ∀ p ∈ S,0 ≤ K p)
    (hBound : ∀ p ∈ S,K p ≤ C+A*(p.1+p.2)+|Real.log (p.1+p.2)|) :
    Integrable (fun p => Real.exp (-p.1-p.2)*K p) μ := by
  apply integrable_exponentialQuadrant_of_domination hK hKN
    ((integrable_exponentialQuadrantAffineMajorant C A).add integrable_exponentialQuadrantLogKernel)
  · intro p hp
    change 0 ≤ exponentialQuadrantAffineMajorant C A p+exponentialQuadrantLogKernel p
    unfold exponentialQuadrantAffineMajorant exponentialQuadrantLogKernel
    exact add_nonneg
      (add_nonneg (mul_nonneg hC (Real.exp_nonneg _))
        (mul_nonneg hA (mul_nonneg (Real.exp_nonneg _) (add_nonneg hp.1.le hp.2.le))))
      (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
  · intro p hp
    change Real.exp (-p.1-p.2)*K p ≤
      exponentialQuadrantAffineMajorant C A p+exponentialQuadrantLogKernel p
    calc
      _ ≤ Real.exp (-p.1-p.2)*(C+A*(p.1+p.2)+|Real.log (p.1+p.2)|) :=
        mul_le_mul_of_nonneg_left (hBound p hp) (Real.exp_nonneg _)
      _ = _ := by unfold exponentialQuadrantAffineMajorant exponentialQuadrantLogKernel; ring

theorem integral_exponentialQuadrant_le_of_log_majorant {K : ℝ × ℝ → ℝ} {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hK : ContinuousOn K S)
    (hKN : ∀ p ∈ S,0 ≤ K p)
    (hBound : ∀ p ∈ S,K p ≤ C+A*(p.1+p.2)+|Real.log (p.1+p.2)|) :
    (∫ p,Real.exp (-p.1-p.2)*K p ∂μ) ≤ C+2*A+6 := by
  have hInt := (integrable_exponentialQuadrantAffineMajorant C A).add integrable_exponentialQuadrantLogKernel
  have h := integral_mono_ae (integrable_exponentialQuadrant_of_log_majorant hC hA hK hKN hBound) hInt
    (ae_mem_positive_quadrant.mono fun p hp => by
      have h := mul_le_mul_of_nonneg_left (hBound p hp) (Real.exp_nonneg (-p.1-p.2))
      change Real.exp (-p.1-p.2)*K p ≤
        exponentialQuadrantAffineMajorant C A p+exponentialQuadrantLogKernel p
      unfold exponentialQuadrantAffineMajorant exponentialQuadrantLogKernel
      nlinarith only [h])
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_exponentialQuadrantAffineMajorant C A) integrable_exponentialQuadrantLogKernel,
    integral_exponentialQuadrantAffineMajorant] at h
  linarith only [h,integral_exponentialQuadrantLogKernel_le_six]

theorem exponentialQuadrant_integrable_integral_le_of_log_majorant {K : ℝ × ℝ → ℝ} {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hK : ContinuousOn K S)
    (hKN : ∀ p ∈ S,0 ≤ K p)
    (hBound : ∀ p ∈ S,K p ≤ C+A*(p.1+p.2)+|Real.log (p.1+p.2)|) :
    Integrable (fun p => Real.exp (-p.1-p.2)*K p) μ ∧
      (∫ p,Real.exp (-p.1-p.2)*K p ∂μ) ≤ C+2*A+6 :=
  ⟨integrable_exponentialQuadrant_of_log_majorant hC hA hK hKN hBound,
    integral_exponentialQuadrant_le_of_log_majorant hC hA hK hKN hBound⟩

end
end AggarwalHuang
