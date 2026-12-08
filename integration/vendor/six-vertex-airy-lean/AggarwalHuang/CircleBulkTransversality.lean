import AggarwalHuang.SeparatedCirclePoleBounds

/-!
# Uniformly transverse circular crossings near a bulk saddle
-/

namespace AggarwalHuang

open Set

noncomputable section

theorem circle_vertical_transverse_of_bulk
    {r u v c h R : ℝ} (hr : 0≤r) (hrHi : r≤(3/2:ℝ))
    (hh : 0<h) (hv : h≤v) (hCenter : u^2+v^2=r^2)
    (hc : |c-u|≤h^2/32) (hR : R≤h^2/32) :
    ∀ θ : ℝ, |c-r*Real.cos θ|<R → h/2≤|r*Real.sin θ| := by
  intro θ hθ
  have hvP : 0<v := hh.trans_le hv
  have huAbs : |u|≤r := by
    have hU : u^2≤r^2 := by nlinarith only [hCenter,sq_nonneg v]
    have hAbs : |u|^2=u^2 := sq_abs u
    nlinarith only [hU,hAbs,abs_nonneg u,hr]
  have hxAbs : |r*Real.cos θ|≤r := by
    rw [abs_mul,abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos θ,Real.cos_le_one θ⟩) hr).trans_eq (mul_one r)
  have hDiff : |r*Real.cos θ-u|≤h^2/16 := by
    have hTriangle := abs_sub_le (r*Real.cos θ) c u
    rw [abs_sub_comm (r*Real.cos θ) c] at hTriangle
    linarith only [hTriangle,hc,hθ,hR]
  have hSum : |r*Real.cos θ+u|≤4 :=
    (abs_add_le _ _).trans ((add_le_add hxAbs huAbs).trans (by linarith only [hrHi]))
  have hSqDiff : |(r*Real.cos θ)^2-u^2|≤h^2/4 := by
    rw [sq_sub_sq,abs_mul,mul_comm]
    calc
      _ ≤ (h^2/16)*4 := mul_le_mul hDiff hSum (abs_nonneg _) (by positivity)
      _ = h^2/4 := by ring
  have hTrig : (r*Real.sin θ)^2+(r*Real.cos θ)^2=r^2 := by
    nlinarith only [Real.sin_sq_add_cos_sq θ]
  have hvSq : h^2≤v^2 := pow_le_pow_left₀ hh.le hv 2
  have hLower : h^2/2≤(r*Real.sin θ)^2 := by
    have hLow := (abs_le.mp hSqDiff).2
    nlinarith only [hLow,hCenter,hTrig,hvSq]
  have hAbsSq : |r*Real.sin θ|^2=(r*Real.sin θ)^2 := sq_abs _
  nlinarith only [hLower,hAbsSq,abs_nonneg (r*Real.sin θ),hh]

end
end AggarwalHuang
