import AggarwalHuang.CircleVerticalGaussianMass

/-!
# A uniform Gaussian pole bound from the local pole mass
-/

namespace AggarwalHuang

open Set Complex MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

theorem integrable_circleVerticalGaussianPole_of_truncated_pole
    {N v c r α R κ : ℝ} (hN : 0<N) (hv : 0<v) (hr : 0<r) (hrHi : r≤2)
    (hα : α∈Ioo 0 Real.pi) (hR : 0<R) (_hκ : 0<κ)
    (hPI : Integrable (fun p : ℝ×ℝ => truncatedComplexPole R 0
      (verticalLinePoint c p.2-circleMap 0 r p.1))
      (((volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)).prod volume))
    (hPB : (∫ p : ℝ×ℝ, truncatedComplexPole R 0 (verticalLinePoint c p.2-circleMap 0 r p.1)
      ∂((volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)).prod volume)≤4*Real.pi*R/κ) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    Integrable (circleVerticalGaussianPole N v c r α) (μ.prod volume) ∧
      (∫ p : ℝ×ℝ, circleVerticalGaussianPole N v c r α p ∂μ.prod volume)≤
        8*Real.pi*N*R/κ+2048/(R*v*(r*Real.sin α)) := by
  intro μ
  let P (p : ℝ×ℝ) := truncatedComplexPole R 0 (verticalLinePoint c p.2-circleMap 0 r p.1)
  let G := circleVerticalGaussianMass N v r α
  let M (p : ℝ×ℝ) := (N*r)*P p+R⁻¹*G p
  obtain ⟨hGI,hGB⟩ := integrable_circleVerticalGaussianMass_and_integral_le hN hv hr hrHi hα
  have hMI : Integrable M (μ.prod volume) := (hPI.const_mul (N*r)).add (hGI.const_mul R⁻¹)
  have hBound : ∀ p : ℝ×ℝ, circleVerticalGaussianPole N v c r α p≤M p :=
    circleVerticalGaussianPole_le_truncated_majorant hN.le hr.le hR
  have hJI : Integrable (circleVerticalGaussianPole N v c r α) (μ.prod volume) :=
    hMI.mono' (measurable_circleVerticalGaussianPole _ _ _ _ _).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (circleVerticalGaussianPole_nonneg hN.le hr.le _ _ _ _)]
        exact hBound p)
  refine ⟨hJI,(integral_mono_ae hJI hMI (ae_of_all _ hBound)).trans ?_⟩
  unfold M
  rw [integral_add (hPI.const_mul _) (hGI.const_mul _),integral_const_mul,integral_const_mul]
  have hNear : (N*r)*(∫ p : ℝ×ℝ, P p ∂μ.prod volume)≤8*Real.pi*N*R/κ := by
    calc
      _ ≤ (N*2)*(4*Real.pi*R/κ) := mul_le_mul
        (mul_le_mul_of_nonneg_left hrHi hN.le) hPB
        (integral_nonneg fun p => by
          change 0≤truncatedComplexPole R 0 (verticalLinePoint c p.2-circleMap 0 r p.1)
          unfold truncatedComplexPole
          split_ifs <;> positivity) (by positivity)
      _ = _ := by ring
  have hFar : R⁻¹*(∫ p : ℝ×ℝ, G p ∂μ.prod volume)≤2048/(R*v*(r*Real.sin α)) := by
    exact (mul_le_mul_of_nonneg_left hGB (inv_nonneg.mpr hR.le)).trans_eq (by ring)
  exact add_le_add hNear hFar

theorem circleVerticalGaussianPole_far_le_half {N v c r α θ a g : ℝ}
    (hN : 0≤N) (hr : 0≤r) (hg : 0<g)
    (hFar : g/2≤|r*Real.cos θ-r*Real.cos α|) :
    circleVerticalGaussianPole N v c r α (θ,a)≤
      (2*Real.exp (-(N*g^2/16)))*circleVerticalGaussianPole (N/2) v c r α (θ,a) := by
  have hWSq : 0≤v^2*(|a|-v)^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hW : Real.exp (-(N*v^2/64)*(|a|-v)^2)≤
      Real.exp (-((N/2)*v^2/64)*(|a|-v)^2) := by
    apply Real.exp_le_exp.mpr
    have h := mul_nonneg hN hWSq
    nlinarith only [h]
  have hSq := pow_le_pow_left₀ (half_pos hg).le hFar 2
  rw [sq_abs] at hSq
  have hZ : Real.exp (-(N/2)*(r*Real.cos θ-r*Real.cos α)^2)≤
      Real.exp (-(N*g^2/16))*Real.exp (-((N/2)/2)*(r*Real.cos θ-r*Real.cos α)^2) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hSq hN]
  unfold circleVerticalGaussianPole
  calc
    _ ≤ N*r*Real.exp (-((N/2)*v^2/64)*(|a|-v)^2)*
        (Real.exp (-(N*g^2/16))*Real.exp (-((N/2)/2)*(r*Real.cos θ-r*Real.cos α)^2))*
        ‖(verticalLinePoint c a-circleMap 0 r θ)⁻¹‖ := by gcongr
    _ = _ := by ring

end
end AggarwalHuang
