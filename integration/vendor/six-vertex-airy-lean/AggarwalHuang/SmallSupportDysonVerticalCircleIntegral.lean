import AggarwalHuang.CircleVerticalGaussianIntegralBound
import AggarwalHuang.SmallSupportDysonVerticalCirclePhase
import AggarwalHuang.DysonTwoSaddleGaussianFactor
import AggarwalHuang.DysonCircularArcIntegrals

/-!
# The centered vertical–circle double integral for separated Dyson saddles
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

def dysonVerticalCirclePhaseIntegrand {m : ℕ} (u₁ v₁ u₂ v₂ r : ℝ)
    (x : Fin (m+1) → ℝ) (p : ℝ×ℝ) : ℂ :=
  let N := criticalCount m
  let t := N⁻¹
  let y₁ := dysonGraphEdge t x u₁ v₁
  let y₂ := dysonGraphEdge t x u₂ v₂
  let W := verticalLinePoint u₁ p.2
  let Z := circleMap 0 r p.1
  (N:ℂ)*(Z*I)*I*Complex.exp
    ((finiteDysonPhase t y₁ x W-finiteDysonPhase t y₁ x (verticalLinePoint u₁ v₁))-
      (finiteDysonPhase t y₂ x Z-finiteDysonPhase t y₂ x (verticalLinePoint u₂ v₂)))*(W-Z)⁻¹

theorem measurable_dysonVerticalCirclePhaseIntegrand {m : ℕ}
    (u₁ v₁ u₂ v₂ r : ℝ) (x : Fin (m+1) → ℝ) :
    Measurable (dysonVerticalCirclePhaseIntegrand u₁ v₁ u₂ v₂ r x) := by
  unfold dysonVerticalCirclePhaseIntegrand finiteDysonPhase verticalLinePoint
  fun_prop

theorem norm_dysonVerticalCirclePhaseIntegrand_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u₁ v₁ u₂ v₂ r α : ℝ}
    (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hr : 0≤r) (hrHi : r≤2) (hu₂ : u₂=r*Real.cos α) (hv₂Eq : v₂=r*Real.sin α)
    (p : ℝ×ℝ) (hp : p.2≠0) :
    ‖dysonVerticalCirclePhaseIntegrand u₁ v₁ u₂ v₂ r x p‖≤
      circleVerticalGaussianPole (criticalCount m) v₁ u₁ r α p := by
  have hCenter : u₂^2+v₂^2=r^2 := by
    rw [hu₂,hv₂Eq]
    nlinarith only [Real.sin_sq_add_cos_sq α]
  have hz : ‖circleMap (0:ℂ) r p.1‖=r := by rw [norm_circleMap_zero,abs_of_nonneg hr]
  have hP := norm_exp_smallSupport_vertical_circle_twoSaddles_le hx hv₁ hv₂ hMass₁ hMass₂
    hr hrHi hCenter hp (circleMap 0 r p.1) hz
  dsimp only at hP
  rw [re_circleMap_zero] at hP
  conv_rhs at hP => rw [hu₂,sub_eq_add_neg,Real.exp_add]
  have hN : 0<criticalCount m := criticalCount_pos m
  unfold dysonVerticalCirclePhaseIntegrand circleVerticalGaussianPole
  dsimp only
  rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hN,hz,Complex.norm_I,mul_one,mul_one]
  simpa only [mul_assoc,neg_mul] using
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (mul_nonneg hN.le hr))
      (norm_nonneg ((verticalLinePoint u₁ p.2-circleMap 0 r p.1)⁻¹))

theorem integrable_dysonVerticalCirclePhaseIntegrand_and_norm_integral_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ r α g : ℝ} (hv₁ : 0<v₁) (hv₁Hi : v₁≤2) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ)) (hu₁ : |u₁|≤2)
    (hα : α∈Ioo 0 Real.pi) (hu₂ : u₂=r*Real.cos α) (hv₂Eq : v₂=r*Real.sin α)
    (hg : 0<g) (hGap : g≤|u₁-u₂|) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    let F := dysonVerticalCirclePhaseIntegrand u₁ v₁ u₂ v₂ r x
    Integrable F (μ.prod volume) ∧
      ‖∫ p : ℝ×ℝ, F p ∂μ.prod volume‖≤(4096/g+30208/g^2)/(v₁*v₂) := by
  intro μ F
  have hN : 0<criticalCount m := criticalCount_pos m
  have hNOne : 1≤criticalCount m := by unfold criticalCount; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hGap' : g≤|u₁-r*Real.cos α| := by simpa only [hu₂] using hGap
  obtain ⟨hJI,_⟩ := integrable_circleVerticalGaussianPole_and_integral_le hN hv₁ hr hrHi hu₁ hα hg hGap'
  have hNonzero : ∀ᵐ p : ℝ×ℝ ∂μ.prod volume, p.2≠0 :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_singleton (0:ℝ)).compl.preimage measurable_snd)).2
      (ae_of_all _ fun _ => ae_iff.mpr (by simp))
  have hBound : ∀ᵐ p : ℝ×ℝ ∂μ.prod volume,
      ‖F p‖≤circleVerticalGaussianPole (criticalCount m) v₁ u₁ r α p :=
    hNonzero.mono fun p hp =>
      norm_dysonVerticalCirclePhaseIntegrand_le hx hv₁ hv₂ hMass₁ hMass₂
        (by linarith only [hr]) (by linarith only [hrHi]) hu₂ hv₂Eq p hp
  have hFI : Integrable F (μ.prod volume) := hJI.mono'
    (measurable_dysonVerticalCirclePhaseIntegrand u₁ v₁ u₂ v₂ r x).aestronglyMeasurable hBound
  refine ⟨hFI,?_⟩
  calc
    _ ≤ ∫ p : ℝ×ℝ, circleVerticalGaussianPole (criticalCount m) v₁ u₁ r α p ∂μ.prod volume :=
      norm_integral_le_of_norm_le hJI hBound
    _ ≤ (4096/g+30208/g^2)/(v₁*(r*Real.sin α)) :=
      integral_circleVerticalGaussianPole_uniform_le hNOne hv₁ hv₁Hi hr hrHi hu₁ hα hg hGap'
    _ = _ := by rw [hv₂Eq]

end
end AggarwalHuang
