import AggarwalHuang.SmallSupportDysonUnequalLocalKernel

/-!
# Converting the saddle-height ratio into physical edge depths
-/

namespace AggarwalHuang

noncomputable section

theorem saddleHeightRatio_sq_le_depth_ratio {v₁ v₂ d₁ d₂ : ℝ}
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hd₁ : 0<d₁) (hd₂ : 0<d₂)
    (hLower₁ : d₁/30≤v₁^2) (hLower₂ : d₂/30≤v₂^2)
    (hUpper₁ : v₁^2≤3*d₁) (hUpper₂ : v₂^2≤3*d₂) :
    ((v₁+v₂)/min v₁ v₂)^2≤180*(d₁+d₂)^2/(d₁*d₂) := by
  let V := min v₁ v₂
  let S := v₁+v₂
  have hV : 0<V := lt_min hv₁ hv₂
  have hS : S^2≤6*(d₁+d₂) := by
    dsimp only [S]
    nlinarith only [hUpper₁,hUpper₂,sq_nonneg (v₁-v₂)]
  have hProd : d₁*d₂≤30*V^2*(d₁+d₂) := by
    by_cases h12 : v₁≤v₂
    · have hLo : d₁≤30*v₁^2 := by linarith only [hLower₁]
      have h₁ := mul_le_mul_of_nonneg_right hLo hd₂.le
      have h₂ := mul_le_mul_of_nonneg_left (show d₂≤d₁+d₂ by linarith only [hd₁])
        (show 0≤30*v₁^2 by positivity)
      simpa only [V,min_eq_left h12] using h₁.trans h₂
    · have hLo : d₂≤30*v₂^2 := by linarith only [hLower₂]
      have h₁ := mul_le_mul_of_nonneg_left hLo hd₁.le
      have h₂ := mul_le_mul_of_nonneg_left (show d₁≤d₁+d₂ by linarith only [hd₂])
        (show 0≤30*v₂^2 by positivity)
      have h₃ : d₁*d₂≤30*v₂^2*(d₁+d₂) := by nlinarith only [h₁,h₂]
      simpa only [V,min_eq_right (le_of_not_ge h12)] using h₃
  have hQ : (d₁*d₂)/V^2≤30*(d₁+d₂) :=
    (div_le_iff₀ (pow_pos hV 2)).2 (by nlinarith only [hProd])
  apply (le_div_iff₀ (mul_pos hd₁ hd₂)).2
  calc
    _ = S^2*((d₁*d₂)/V^2) := by dsimp only [S,V]; field_simp [hV.ne']
    _ ≤ (6*(d₁+d₂))*(30*(d₁+d₂)) :=
      mul_le_mul hS hQ (by positivity) (by positivity)
    _ = _ := by ring

theorem saddleHeightRatio_sq_div_distance_le_depth_product {v₁ v₂ d₁ d₂ Δ : ℝ}
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hd₁ : 0<d₁) (hd₂ : 0<d₂) (hΔ : 0<Δ)
    (hLower₁ : d₁/30≤v₁^2) (hLower₂ : d₂/30≤v₂^2)
    (hUpper₁ : v₁^2≤3*d₁) (hUpper₂ : v₂^2≤3*d₂)
    (hFar : d₁+d₂≤5*Δ) :
    ((v₁+v₂)/min v₁ v₂)^2/Δ^2≤4500/(d₁*d₂) := by
  have hR := saddleHeightRatio_sq_le_depth_ratio hv₁ hv₂ hd₁ hd₂ hLower₁ hLower₂ hUpper₁ hUpper₂
  have hSquare : (d₁+d₂)^2≤25*Δ^2 := by
    have h := mul_le_mul hFar hFar (by positivity : 0≤d₁+d₂) (by positivity : 0≤5*Δ)
    nlinarith only [h]
  have hA : ((v₁+v₂)/min v₁ v₂)^2*(d₁*d₂)≤180*(d₁+d₂)^2 :=
    (le_div_iff₀ (mul_pos hd₁ hd₂)).mp hR
  apply (div_le_div_iff₀ (pow_pos hΔ 2) (mul_pos hd₁ hd₂)).2
  nlinarith only [hA,hSquare]

theorem saddleHeightRatio_sq_le_of_depth_window {v₁ v₂ d₁ d₂ d : ℝ}
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hd : 0<d)
    (hd₁ : d/2≤d₁ ∧ d₁≤3*d/2) (hd₂ : d/2≤d₂ ∧ d₂≤3*d/2)
    (hLower₁ : d₁/30≤v₁^2) (hLower₂ : d₂/30≤v₂^2)
    (hUpper₁ : v₁^2≤3*d₁) (hUpper₂ : v₂^2≤3*d₂) :
    ((v₁+v₂)/min v₁ v₂)^2≤6480 := by
  have hD₁ : 0<d₁ := by linarith only [hd,hd₁.1]
  have hD₂ : 0<d₂ := by linarith only [hd,hd₂.1]
  have hR := saddleHeightRatio_sq_le_depth_ratio hv₁ hv₂ hD₁ hD₂ hLower₁ hLower₂ hUpper₁ hUpper₂
  have hProd : d^2≤4*(d₁*d₂) := by
    have h := mul_le_mul (show d≤2*d₁ by linarith only [hd₁.1])
      (show d≤2*d₂ by linarith only [hd₂.1]) hd.le (by positivity : 0≤2*d₁)
    nlinarith only [h]
  have hSum : (d₁+d₂)^2≤9*d^2 := by
    have h := mul_le_mul (show d₁+d₂≤3*d by linarith only [hd₁.2,hd₂.2])
      (show d₁+d₂≤3*d by linarith only [hd₁.2,hd₂.2])
      (by positivity : 0≤d₁+d₂) (by positivity : 0≤3*d)
    nlinarith only [h]
  apply hR.trans
  apply (div_le_iff₀ (mul_pos hD₁ hD₂)).2
  nlinarith only [hProd,hSum]

end
end AggarwalHuang
