import AggarwalHuang.ExponentialCutoffInverseMoment

/-!
# A genuine cutoff double-integral bound for quadratic pair majorants

Only continuity on the cutoff quadrant is assumed. The inverse pole
weights and their quadratic moments are integrated using the actual
one-dimensional exponential moment theorems.
-/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

lemma exponentialCutoffPair_moment_budget {C L m₀ m₂ : ℝ}
    (hC : 0 ≤ C) (hL : 1 ≤ L) (h₀ : 0 ≤ m₀) (h₂ : 0 ≤ m₂)
    (hm₀ : m₀ ≤ L) (hm₂ : m₂ ≤ 3) :
    16*((1+2*C^2)*(m₀*m₀)+484*(m₂*m₀+m₀*m₂)) ≤ 50000*(C+1)^2*L^2 := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hSq : m₀*m₀ ≤ L^2 := by nlinarith
  have hProd : m₀*m₂ ≤ 3*L := by
    have h := mul_le_mul hm₀ hm₂ h₂ hL0
    nlinarith
  have h1 : 16*((1+2*C^2)*(m₀*m₀)+484*(m₂*m₀+m₀*m₂)) ≤
      16*((1+2*C^2)*L^2+2904*L) := by
    have h := mul_le_mul_of_nonneg_left hSq (show 0 ≤ 1+2*C^2 by positivity)
    nlinarith
  have hL2 : L ≤ L^2 := by nlinarith
  have hCoeff : 16*(2905+2*C^2) ≤ 50000*(C+1)^2 := by nlinarith
  calc
    _ ≤ 16*((1+2*C^2)*L^2+2904*L) := h1
    _ ≤ (16*(2905+2*C^2))*L^2 := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff (sq_nonneg L)

set_option maxHeartbeats 800000 in
theorem exponentialCutoffPair_integrable_integral_le {ε C : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    (K : ℝ × ℝ → ℝ) (hK : ContinuousOn K ((Ioi ε) ×ˢ (Ioi ε)))
    (hNonneg : ∀ p ∈ (Ioi ε) ×ˢ (Ioi ε),0 ≤ K p)
    (hBound : ∀ p ∈ (Ioi ε) ×ˢ (Ioi ε),
      K p ≤ 16*(1+p.1⁻¹)*(1+p.2⁻¹)*(1+(C+11*(p.1+p.2))^2)) :
    let μ := (volume : Measure ℝ).restrict (Ioi ε)
    Integrable (fun p : ℝ × ℝ => Real.exp (-p.1-p.2)*K p) (μ.prod μ) ∧
      (∫ p : ℝ × ℝ,Real.exp (-p.1-p.2)*K p ∂μ.prod μ) ≤
        50000*(C+1)^2*(2-Real.log ε)^2 := by
  intro μ
  let w := exponentialCutoffPoleWeight
  let w₂ (q : ℝ) := w q*q^2
  let F (p : ℝ × ℝ) := Real.exp (-p.1-p.2)*K p
  let D (p : ℝ × ℝ) := 16*((1+2*C^2)*(w p.1*w p.2)+
    484*(w₂ p.1*w p.2+w p.1*w₂ p.2))
  have hw : Integrable w μ := integrableOn_exponentialCutoffPoleWeight hε
  have hw₂ : Integrable w₂ μ := integrableOn_exponentialCutoffPoleWeight_second hε
  have h00 : Integrable (fun p : ℝ × ℝ => w p.1*w p.2) (μ.prod μ) := hw.mul_prod hw
  have h20 : Integrable (fun p : ℝ × ℝ => w₂ p.1*w p.2) (μ.prod μ) := hw₂.mul_prod hw
  have h02 : Integrable (fun p : ℝ × ℝ => w p.1*w₂ p.2) (μ.prod μ) := hw.mul_prod hw₂
  have hD : Integrable D (μ.prod μ) :=
    ((h00.const_mul (1+2*C^2)).add ((h20.add h02).const_mul 484)).const_mul 16
  have hMeas : AEStronglyMeasurable F (μ.prod μ) := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    have hE : Continuous (fun p : ℝ × ℝ => Real.exp (-p.1-p.2)) := by fun_prop
    exact (hE.continuousOn.mul hK).aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  have hAe : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ,p ∈ (Ioi ε) ×ˢ (Ioi ε) := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  have hWeightPos (q : ℝ) (hq : ε < q) : 0 ≤ w q := by
    have hq0 : 0 < q := hε.trans hq
    exact mul_nonneg (Real.exp_nonneg _) (add_nonneg zero_le_one (inv_nonneg.mpr hq0.le))
  have hFD (p : ℝ × ℝ) (hp : p ∈ (Ioi ε) ×ˢ (Ioi ε)) : F p ≤ D p := by
    have hq : 0 < p.1 := hε.trans hp.1
    have hr : 0 < p.2 := hε.trans hp.2
    have hPole : 0 ≤ (1+p.1⁻¹)*(1+p.2⁻¹) :=
      mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr hq.le))
        (add_nonneg zero_le_one (inv_nonneg.mpr hr.le))
    have hSq : (C+11*(p.1+p.2))^2 ≤ 2*C^2+484*(p.1^2+p.2^2) := by
      nlinarith [sq_nonneg (C-11*(p.1+p.2)),sq_nonneg (p.1-p.2)]
    calc
      F p ≤ Real.exp (-p.1-p.2)*(16*(1+p.1⁻¹)*(1+p.2⁻¹)*(1+(C+11*(p.1+p.2))^2)) :=
        mul_le_mul_of_nonneg_left (hBound p hp) (Real.exp_nonneg _)
      _ = (16*(w p.1*w p.2))*(1+(C+11*(p.1+p.2))^2) := by
        dsimp [w,exponentialCutoffPoleWeight]
        rw [show -p.1-p.2= -p.1+(-p.2) by ring,Real.exp_add]
        ring
      _ ≤ (16*(w p.1*w p.2))*((1+2*C^2)+484*(p.1^2+p.2^2)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hSq])
          (mul_nonneg (by norm_num) (mul_nonneg (hWeightPos _ hp.1) (hWeightPos _ hp.2)))
      _ = D p := by dsimp [D,w₂];ring
  have hNorm : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ,‖F p‖ ≤ D p := hAe.mono (fun p hp => by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hNonneg p hp))]
    exact hFD p hp)
  have hInt : Integrable F (μ.prod μ) := hD.mono' hMeas hNorm
  refine ⟨hInt,?_⟩
  have hCompare : (∫ p,F p ∂μ.prod μ) ≤ ∫ p,D p ∂μ.prod μ :=
    integral_mono_ae hInt hD (hAe.mono hFD)
  have hIntegralD : (∫ p,D p ∂μ.prod μ)=
      16*((1+2*C^2)*((∫ q,w q ∂μ)*(∫ q,w q ∂μ))+
        484*((∫ q,w₂ q ∂μ)*(∫ q,w q ∂μ)+(∫ q,w q ∂μ)*(∫ q,w₂ q ∂μ))) := by
    have hA : Integrable (fun p : ℝ × ℝ => (1+2*C^2)*(w p.1*w p.2)) (μ.prod μ) :=
      h00.const_mul (1+2*C^2)
    have hSum : Integrable (fun p : ℝ × ℝ => w₂ p.1*w p.2+w p.1*w₂ p.2) (μ.prod μ) := h20.add h02
    have hB : Integrable (fun p : ℝ × ℝ => 484*(w₂ p.1*w p.2+w p.1*w₂ p.2)) (μ.prod μ) := hSum.const_mul 484
    have hAdd : (∫ p : ℝ × ℝ,w₂ p.1*w p.2+w p.1*w₂ p.2 ∂μ.prod μ)=
      (∫ p : ℝ × ℝ,w₂ p.1*w p.2 ∂μ.prod μ)+(∫ p : ℝ × ℝ,w p.1*w₂ p.2 ∂μ.prod μ) :=
      integral_add h20 h02
    dsimp only [D]
    rw [integral_const_mul,integral_add hA hB,
      integral_const_mul,integral_const_mul,hAdd,
      integral_prod_mul w w,integral_prod_mul w₂ w,integral_prod_mul w w₂]
  have hZero : 0 ≤ ∫ q,w q ∂μ := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono (fun q hq => hWeightPos q hq))
  have hSecond : 0 ≤ ∫ q,w₂ q ∂μ := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono (fun q hq => mul_nonneg (hWeightPos q hq) (sq_nonneg q)))
  have hMoment0 : (∫ q,w q ∂μ) ≤ 2-Real.log ε := integral_exponentialCutoffPoleWeight_le hε hε1
  have hMoment2 : (∫ q,w₂ q ∂μ) ≤ 3 := integral_exponentialCutoffPoleWeight_second_le hε
  have hLog : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
  apply hCompare.trans
  rw [hIntegralD]
  exact exponentialCutoffPair_moment_budget hC (by linarith) hZero hSecond hMoment0 hMoment2

end
end AggarwalHuang
