import AggarwalHuang.ExponentialCutoffPairMajorant

/-!
# The cutoff exponential majorant for mixed-observation inverse disks
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem exponentialCutoffMixedPair_integrable_integral_le {ε C : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C) (K : ℝ × ℝ → ℝ)
    (hK : ContinuousOn K (Ioi ε ×ˢ Ioi ε))
    (hNonneg : ∀ p ∈ Ioi ε ×ˢ Ioi ε,0 ≤ K p)
    (hBound : ∀ p ∈ Ioi ε ×ˢ Ioi ε,
      K p ≤ 64*(1+p.1⁻¹)*(1+p.2⁻¹)*(1+(C+11*(p.1+p.2))^2)) :
    let μ := (volume : Measure ℝ).restrict (Ioi ε)
    Integrable (fun p : ℝ × ℝ => Real.exp (-p.1-p.2)*K p) (μ.prod μ) ∧
      (∫ p : ℝ × ℝ,Real.exp (-p.1-p.2)*K p ∂μ.prod μ) ≤
        200000*(C+1)^2*(2-Real.log ε)^2 := by
  intro μ
  let L (p : ℝ × ℝ) := K p/4
  have hL : ContinuousOn L (Ioi ε ×ˢ Ioi ε) := hK.div_const 4
  have hLN (p : ℝ × ℝ) (hp : p ∈ Ioi ε ×ˢ Ioi ε) : 0 ≤ L p :=
    div_nonneg (hNonneg p hp) (by norm_num)
  have hLB (p : ℝ × ℝ) (hp : p ∈ Ioi ε ×ˢ Ioi ε) :
      L p ≤ 16*(1+p.1⁻¹)*(1+p.2⁻¹)*(1+(C+11*(p.1+p.2))^2) := by
    have h := hBound p hp
    dsimp only [L]
    linarith only [h]
  obtain ⟨hInt,hIntegral⟩ := exponentialCutoffPair_integrable_integral_le hε hε1 hC L hL hLN hLB
  have hEq : (fun p : ℝ × ℝ => Real.exp (-p.1-p.2)*K p)=
      (fun p => 4*(Real.exp (-p.1-p.2)*L p)) := by
    funext p
    dsimp only [L]
    ring
  rw [hEq]
  refine ⟨hInt.const_mul 4,?_⟩
  rw [integral_const_mul]
  linarith only [hIntegral]

end
end AggarwalHuang
