import AggarwalHuang.ExponentialQuadrantLogIntegral

/-!
# Exponential line integrals with affine, logarithmic, and half-power bounds

Continuity on the open positive half-line supplies measurability for
its actual reference measure. Explicit Gamma moments integrate the
half-inverse-power majorant; affine and absolute-logarithmic bounds
follow without extra integrability premises.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

local notation "μ" => positiveExponentialMeasure
local notation "S" => Ioi (0:ℝ)

theorem ae_mem_positive_line : ∀ᵐ q ∂μ,0 < q := ae_restrict_mem measurableSet_Ioi

theorem aestronglyMeasurable_positive_line_of_continuousOn {K : ℝ → ℝ}
    (hK : ContinuousOn K S) : AEStronglyMeasurable K μ :=
  hK.aestronglyMeasurable measurableSet_Ioi

theorem abs_log_le_self_add_half_inverse {q : ℝ} (hq : 0 < q) :
    |Real.log q| ≤ q+2*q^(-(1/2:ℝ)) := by
  have h := Real.log_le_rpow_div (inv_nonneg.mpr hq.le) (by norm_num : 0 < (1/2:ℝ))
  rw [Real.log_inv,←Real.rpow_neg_eq_inv_rpow] at h
  have hPower : 0 ≤ q^(-(1/2:ℝ)) := Real.rpow_nonneg hq.le _
  rw [abs_le]
  constructor
  · linarith
  · have hLog := Real.log_le_self hq.le
    linarith

def exponentialLineHalfMajorant (C A B q : ℝ) : ℝ :=
  C*Real.exp (-q)+A*(Real.exp (-q)*q)+B*(Real.exp (-q)*q^(-(1/2:ℝ)))

theorem integrable_exponentialLineHalfMajorant (C A B : ℝ) :
    Integrable (exponentialLineHalfMajorant C A B) μ :=
  ((integrable_positive_exp_neg.const_mul C).add (integrable_positive_exp_first.const_mul A)).add
    (integrable_positive_exp_half_inverse.const_mul B)

theorem integral_exponentialLineHalfMajorant (C A B : ℝ) :
    (∫ q,exponentialLineHalfMajorant C A B q ∂μ)=C+A+B*Real.sqrt Real.pi := by
  have hAdd := integral_add
    ((integrable_positive_exp_neg.const_mul C).add (integrable_positive_exp_first.const_mul A))
    (integrable_positive_exp_half_inverse.const_mul B)
  simp only [Pi.add_apply] at hAdd
  unfold exponentialLineHalfMajorant
  rw [hAdd,integral_add (integrable_positive_exp_neg.const_mul C) (integrable_positive_exp_first.const_mul A)]
  rw [integral_const_mul,integral_const_mul,integral_const_mul,integral_positive_exp_neg,
    integral_positive_exp_first,integral_positive_exp_half_inverse]
  ring

theorem integrable_exponentialLine_of_half_inverse_majorant {K : ℝ → ℝ} {C A B : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : ContinuousOn K S)
    (hKN : ∀ q ∈ S,0 ≤ K q)
    (hBound : ∀ q ∈ S,K q ≤ C+A*q+B*q^(-(1/2:ℝ))) :
    Integrable (fun q => Real.exp (-q)*K q) μ := by
  have hCont : ContinuousOn (fun q => Real.exp (-q)*K q) S :=
    (Real.continuous_exp.comp continuous_id.neg).continuousOn.mul hK
  apply (integrable_exponentialLineHalfMajorant C A B).mono'
    (aestronglyMeasurable_positive_line_of_continuousOn hCont)
  filter_upwards [ae_mem_positive_line] with q hq
  have hMajorant : 0 ≤ exponentialLineHalfMajorant C A B q := by
    unfold exponentialLineHalfMajorant
    exact add_nonneg (add_nonneg (mul_nonneg hC (Real.exp_nonneg _))
      (mul_nonneg hA (mul_nonneg (Real.exp_nonneg _) hq.le)))
      (mul_nonneg hB (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hq.le _)))
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · have hNonneg := mul_nonneg (Real.exp_nonneg (-q)) (hKN q hq)
    linarith
  · have h := mul_le_mul_of_nonneg_left (hBound q hq) (Real.exp_nonneg (-q))
    unfold exponentialLineHalfMajorant
    nlinarith only [h]

theorem integral_exponentialLine_le_of_half_inverse_majorant {K : ℝ → ℝ} {C A B : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : ContinuousOn K S)
    (hKN : ∀ q ∈ S,0 ≤ K q)
    (hBound : ∀ q ∈ S,K q ≤ C+A*q+B*q^(-(1/2:ℝ))) :
    (∫ q,Real.exp (-q)*K q ∂μ) ≤ C+A+B*Real.sqrt Real.pi := by
  have h := integral_mono_ae (integrable_exponentialLine_of_half_inverse_majorant hC hA hB hK hKN hBound)
    (integrable_exponentialLineHalfMajorant C A B)
    (ae_mem_positive_line.mono fun q hq => by
      have h := mul_le_mul_of_nonneg_left (hBound q hq) (Real.exp_nonneg (-q))
      unfold exponentialLineHalfMajorant
      nlinarith only [h])
  rwa [integral_exponentialLineHalfMajorant] at h

theorem integrable_exponentialLine_of_affine_majorant {K : ℝ → ℝ} {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hK : ContinuousOn K S)
    (hKN : ∀ q ∈ S,0 ≤ K q) (hBound : ∀ q ∈ S,K q ≤ C+A*q) :
    Integrable (fun q => Real.exp (-q)*K q) μ :=
  integrable_exponentialLine_of_half_inverse_majorant hC hA le_rfl hK hKN
    (fun q hq => by simpa only [zero_mul,add_zero] using hBound q hq)

theorem integral_exponentialLine_le_of_affine_majorant {K : ℝ → ℝ} {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hK : ContinuousOn K S)
    (hKN : ∀ q ∈ S,0 ≤ K q) (hBound : ∀ q ∈ S,K q ≤ C+A*q) :
    (∫ q,Real.exp (-q)*K q ∂μ) ≤ C+A := by
  simpa only [zero_mul,add_zero] using integral_exponentialLine_le_of_half_inverse_majorant hC hA
    (show (0:ℝ) ≤ 0 from le_rfl) hK hKN
    (fun q hq => by simpa only [zero_mul,add_zero] using hBound q hq)

private theorem log_majorant_le_half_inverse {K : ℝ → ℝ} {C A : ℝ}
    (hBound : ∀ q ∈ S,K q ≤ C+A*q+|Real.log q|) :
    ∀ q ∈ S,K q ≤ C+(A+1)*q+2*q^(-(1/2:ℝ)) := by
  intro q hq
  have hLog := abs_log_le_self_add_half_inverse hq
  have h := hBound q hq
  nlinarith only [h,hLog]

theorem integrable_exponentialLine_of_log_majorant {K : ℝ → ℝ} {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hK : ContinuousOn K S)
    (hKN : ∀ q ∈ S,0 ≤ K q) (hBound : ∀ q ∈ S,K q ≤ C+A*q+|Real.log q|) :
    Integrable (fun q => Real.exp (-q)*K q) μ :=
  integrable_exponentialLine_of_half_inverse_majorant hC (by linarith : 0 ≤ A+1)
    (by norm_num : 0 ≤ (2:ℝ)) hK hKN (log_majorant_le_half_inverse hBound)

theorem integral_exponentialLine_le_of_log_majorant {K : ℝ → ℝ} {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hK : ContinuousOn K S)
    (hKN : ∀ q ∈ S,0 ≤ K q) (hBound : ∀ q ∈ S,K q ≤ C+A*q+|Real.log q|) :
    (∫ q,Real.exp (-q)*K q ∂μ) ≤ C+A+5 := by
  have h := integral_exponentialLine_le_of_half_inverse_majorant hC (by linarith : 0 ≤ A+1)
    (by norm_num : 0 ≤ (2:ℝ)) hK hKN (log_majorant_le_half_inverse hBound)
  have hPi : Real.sqrt Real.pi ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [Real.pi_lt_four]⟩
  linarith

theorem exponentialLine_integrable_integral_le_of_log_majorant {K : ℝ → ℝ} {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hK : ContinuousOn K S)
    (hKN : ∀ q ∈ S,0 ≤ K q) (hBound : ∀ q ∈ S,K q ≤ C+A*q+|Real.log q|) :
    Integrable (fun q => Real.exp (-q)*K q) μ ∧ (∫ q,Real.exp (-q)*K q ∂μ) ≤ C+A+5 :=
  ⟨integrable_exponentialLine_of_log_majorant hC hA hK hKN hBound,
    integral_exponentialLine_le_of_log_majorant hC hA hK hKN hBound⟩

theorem integrable_positive_exp_abs_log :
    Integrable (fun q : ℝ => Real.exp (-q)*|Real.log q|) μ := by
  have hLog : ContinuousOn (fun q : ℝ => |Real.log q|) S :=
    continuous_abs.comp_continuousOn (continuousOn_id.log (fun q hq => hq.ne'))
  exact integrable_exponentialLine_of_log_majorant (C := 0) (A := 0) le_rfl le_rfl hLog
    (fun _ _ => abs_nonneg _) (fun _ _ => by simp)

theorem integral_positive_exp_abs_log_le_five :
    (∫ q : ℝ,Real.exp (-q)*|Real.log q| ∂μ) ≤ 5 := by
  have hLog : ContinuousOn (fun q : ℝ => |Real.log q|) S :=
    continuous_abs.comp_continuousOn (continuousOn_id.log (fun q hq => hq.ne'))
  simpa only [zero_add] using integral_exponentialLine_le_of_log_majorant (C := 0) (A := 0) le_rfl le_rfl
    hLog (fun _ _ => abs_nonneg _) (fun _ _ => by simp)

end
end AggarwalHuang
