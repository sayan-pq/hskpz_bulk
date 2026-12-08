import AggarwalHuang.HermiteMehler
import AggarwalHuang.HermiteEdgeIndex

/-!
# A heat-kernel bound on spectral tails

The centered Laplace sum of squared Hermite functions is uniformly
bounded after multiplying by the Airy mesh. This controls omitted
degrees on either side of the spectral edge.
-/

namespace AggarwalHuang

open Set Filter
open SixVertexJams.Dyson
open scoped Topology

noncomputable section

private theorem hermiteHeatDensity_mehler {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (X : ℝ) :
    heatDensity 1 X * mehlerKernel ρ X X =
      (Real.sqrt ((2*Real.pi)*(1-ρ^2)))⁻¹ *
      Real.exp (-(1-ρ)/(1+ρ)*X^2/2) := by
  have hv : 0 < 1-ρ^2 :=
    sub_pos.mpr ((sq_lt_one_iff₀ hρ.le).mpr hρ')
  have hρ'' : 0 < 1+ρ := by positivity
  have hR : 0 < heatDensity 1 X := by unfold heatDensity; positivity
  rw [mehlerKernel,← mul_div_assoc,mul_div_cancel_left₀ _ hR.ne',heatDensity]
  congr 2
  have hDen : 2*(1-ρ^2) ≠ 0 := mul_ne_zero (by norm_num) hv.ne'
  field_simp [hDen,hρ''.ne']
  ring

private theorem hasDerivAt_mehlerHyperbolic (r : ℝ) :
    HasDerivAt (fun t : ℝ => (1-Real.exp (-t))/(1+Real.exp (-t)))
      (2*Real.exp (-r)/(1+Real.exp (-r))^2) r := by
  have hE := ((hasDerivAt_id' r).neg).exp
  have hN := ((hasDerivAt_const r (1:ℝ)).sub hE)
  have hD := ((hasDerivAt_const r (1:ℝ)).add hE)
  have hP : 0 < 1+Real.exp (-r) := by positivity
  refine (hN.div hD hP.ne').congr_deriv ?_
  simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply]
  ring

private theorem mehlerHyperbolic_ge_cubic {r : ℝ} (hr : 0 ≤ r) :
    r/2-r^3/24 ≤ (1-Real.exp (-r))/(1+Real.exp (-r)) := by
  let q := fun t : ℝ => (1-Real.exp (-t))/(1+Real.exp (-t))
  have hCont : Continuous q := by
    unfold q
    exact (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).div
      (continuous_const.add (Real.continuous_exp.comp continuous_neg)) (fun _ => by positivity)
  have hFirst (x : ℝ) (hx : 0 ≤ x) : q x ≤ x/2 := by
    let f := fun t : ℝ => t/2-q t
    have hDeriv (t : ℝ) : HasDerivAt f (1/2-2*Real.exp (-t)/(1+Real.exp (-t))^2) t := by
      convert (((hasDerivAt_id' t).div_const 2).sub (hasDerivAt_mehlerHyperbolic t)) using 1
    have hSlope (t : ℝ) : 0 ≤ deriv f t := by
      rw [(hDeriv t).deriv]
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (by positivity : 0 < (1+Real.exp (-t))^2)).mpr
      nlinarith only [sq_nonneg (1-Real.exp (-t))]
    have hM : Monotone f := monotone_of_deriv_nonneg
      (fun t => (hDeriv t).differentiableAt) hSlope
    have h := hM hx
    change (0:ℝ)/2-q 0 ≤ x/2-q x at h
    have hz : q 0 = 0 := by simp [q]
    rw [zero_div,hz,sub_zero] at h
    linarith only [h]
  let F := fun t : ℝ => q t-(t/2-t^3/24)
  have hDeriv (t : ℝ) : HasDerivAt F
      (2*Real.exp (-t)/(1+Real.exp (-t))^2-(1/2-3*t^2/24)) t := by
    convert (hasDerivAt_mehlerHyperbolic t).sub
      (((hasDerivAt_id' t).div_const 2).sub (((hasDerivAt_id' t).pow 3).div_const 24)) using 1
    norm_num
  have hSlope (t : ℝ) (ht : t ∈ interior (Ici (0:ℝ))) : 0 ≤ deriv F t := by
    rw [(hDeriv t).deriv]
    have ht' : 0 ≤ t := interior_subset ht
    have hQ : 0 ≤ q t := by
      apply div_nonneg _ (by positivity)
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht'))
    have hSq := pow_le_pow_left₀ hQ (hFirst t ht') 2
    have hA : 2*Real.exp (-t)/(1+Real.exp (-t))^2 = (1-q t^2)/2 := by
      dsimp only [q]
      field_simp [(show (1:ℝ)+Real.exp (-t) ≠ 0 by positivity)]
      ring
    rw [hA]
    nlinarith only [hSq]
  have hF : Continuous F := hCont.sub ((continuous_id.div_const 2).sub ((continuous_id.pow 3).div_const 24))
  have hM := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hF.continuousOn
    (fun t _ => (hDeriv t).differentiableAt.differentiableWithinAt) hSlope
  have h0 : (0:ℝ) ∈ Ici 0 := by simp
  have h := hM h0 (show r ∈ Ici 0 from hr) hr
  change q 0-(0/2-0^3/24) ≤ q r-(r/2-r^3/24) at h
  norm_num [q] at h ⊢
  linarith only [h]

/-- The diagonal Mehler bound is uniform in the spatial coordinate.
On the right of the edge, it decays exponentially. -/
theorem hermiteEdge_mehler_weight_bound_of_step {d : ℝ} (hd : 0 < d)
    {n : ℕ} (hn : 0 < n) (hStep : d*hermiteEdgeStep n ≤ 1) (x : ℝ) :
    hermiteEdgeStep n *
      (∑' k : ℕ, Real.exp (((n:ℝ)-(k:ℝ))*d*hermiteEdgeStep n) *
        hermiteEdgeTransplanted n k x ^ 2) ≤
      Real.sqrt (1/(Real.pi*d)) *
        Real.exp (d^3/12 + d*max (-x) 0 - (d/2)*max x 0) := by
  classical
  let h := hermiteEdgeStep
  let X := fun n => hermiteEdgeSpace n x
  let r := fun n => d*h n
  let ρ := fun n => Real.exp (-(r n))
  have hR : r n ≤ 1 := hStep
  let C := Real.sqrt (1/(Real.pi*d)) *
    Real.exp (d^3/12 + d*max (-x) 0 - (d/2)*max x 0)
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hh : 0 < h n := hermiteEdgeStep_pos hn
  have hr : 0 < r n := mul_pos hd hh
  have hρ : 0 < ρ n := Real.exp_pos _
  have hρ' : ρ n < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr)
  have hRho : |ρ n| < 1 := by simpa only [abs_of_pos hρ] using hρ'
  have hWeight (k : ℕ) :
      Real.exp (((n:ℝ)-(k:ℝ))*d*h n)*hermiteEdgeTransplanted n k x^2 =
      (Real.exp ((n:ℝ)*r n)*((n:ℝ)^(1/12:ℝ))^2*heatDensity 1 (X n)) *
        (ρ n^k*gaussianHermite k (X n)*gaussianHermite k (X n)) := by
    have he : Real.exp (((n:ℝ)-(k:ℝ))*d*h n) = Real.exp ((n:ℝ)*r n)*(ρ n)^k := by
      dsimp only [ρ]
      rw [← Real.exp_nat_mul,← Real.exp_add]
      congr 1
      dsimp only [r]
      ring
    rw [he]
    change _ * ((n:ℝ)^(1/12:ℝ)*hermiteLebesgue k (X n))^2 = _
    rw [hermiteLebesgue,mul_pow,mul_pow,Real.sq_sqrt]
    · ring
    · unfold heatDensity; positivity
  have hRpow : h n*((n:ℝ)^(1/12:ℝ))^2 = (n:ℝ)^(-(1/6:ℝ)) := by
    change (n:ℝ)^(-(1/3:ℝ))*((n:ℝ)^(1/12:ℝ))^2 = _
    rw [← Real.rpow_mul_natCast hN.le,← Real.rpow_add hN]
    norm_num
  simp only [h] at hRpow
  change h n*(∑' k : ℕ, Real.exp (((n:ℝ)-(k:ℝ))*d*h n) *
    hermiteEdgeTransplanted n k x^2) ≤ C
  simp_rw [hWeight,tsum_mul_left,tsum_gaussianHermite_eq_mehlerKernel hRho]
  have hIdent := hermiteHeatDensity_mehler hρ hρ' (X n)
  rw [show hermiteEdgeStep n *
      (Real.exp ((n:ℝ)*r n)*((n:ℝ)^(1/12:ℝ))^2*
        heatDensity 1 (X n)*mehlerKernel (ρ n) (X n) (X n)) =
      ((hermiteEdgeStep n)*((n:ℝ)^(1/12:ℝ))^2)*Real.exp ((n:ℝ)*r n)*
        (heatDensity 1 (X n)*mehlerKernel (ρ n) (X n) (X n)) by ring,hRpow,hIdent]
  have hVar : r n/2 ≤ 1-(ρ n)^2 := by
    have hE := Real.add_one_le_exp (2*r n)
    have hD : 0 < Real.exp (2*r n) := Real.exp_pos _
    have hInv : Real.exp (-(r n))^2 = (Real.exp (2*r n))⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      push_cast
      ring
    dsimp only [ρ]
    rw [hInv]
    have hh' : 0 ≤ 1-r n/2 := by linarith only [hR]
    have hM := mul_le_mul_of_nonneg_left hE hh'
    have hR' : (r n)^2 ≤ r n := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hR)]
    have he : (Real.exp (2*r n))⁻¹ ≤ 1-r n/2 := by
      rw [← one_div]
      apply (div_le_iff₀ hD).mpr
      nlinarith only [hM,hR',hr.le]
    linarith only [he]
  have hPref : (n:ℝ)^(-(1/6:ℝ))*(Real.sqrt ((2*Real.pi)*(1-(ρ n)^2)))⁻¹ ≤
      Real.sqrt (1/(Real.pi*d)) := by
    have hQ : 0 < Real.pi*d*h n := by positivity
    have hV : Real.pi*d*h n ≤ (2*Real.pi)*(1-(ρ n)^2) := by
      have hM := mul_le_mul_of_nonneg_left hVar (show 0 ≤ 2*Real.pi by positivity)
      change d*h n/2 ≤ _ at hVar
      dsimp only [r] at hM
      linarith only [hM]
    have hS : Real.sqrt (Real.pi*d*h n) ≤ Real.sqrt ((2*Real.pi)*(1-(ρ n)^2)) :=
      Real.sqrt_le_sqrt hV
    have hp : 0 < Real.sqrt (Real.pi*d*h n) := Real.sqrt_pos.mpr hQ
    have hx : Real.sqrt (h n) = (n:ℝ)^(-(1/6:ℝ)) := by
      change Real.sqrt ((n:ℝ)^(-(1/3:ℝ))) = _
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hN.le]
      norm_num
    rw [← hx]
    refine (mul_le_mul_of_nonneg_left (inv_anti₀ hp hS) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi*d),mul_inv,
      Real.sqrt_div zero_le_one,Real.sqrt_one]
    have hS2 : 0 < Real.sqrt (h n) := Real.sqrt_pos.mpr hh
    field_simp [hS2.ne',ne_of_gt (show 0 < Real.sqrt (Real.pi*d) by positivity)]
  have hX : (X n)^2 = 4*(n:ℝ)+4*x*(n:ℝ)^(1/3:ℝ) +
      x^2*(n:ℝ)^(-(1/3:ℝ)) := by
    have hOne : (n:ℝ)^(-(1/6:ℝ))*Real.sqrt (n:ℝ) = (n:ℝ)^(1/3:ℝ) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hN]
      norm_num
    have hTwo : ((n:ℝ)^(-(1/6:ℝ)))^2 = (n:ℝ)^(-(1/3:ℝ)) := by
      rw [← Real.rpow_mul_natCast hN.le]
      norm_num
    change (2*Real.sqrt (n:ℝ)+(n:ℝ)^(-(1/6:ℝ))*x)^2=_
    rw [show (2*Real.sqrt (n:ℝ)+(n:ℝ)^(-(1/6:ℝ))*x)^2 =
      4*(Real.sqrt (n:ℝ))^2+4*x*((n:ℝ)^(-(1/6:ℝ))*Real.sqrt (n:ℝ))+
        x^2*((n:ℝ)^(-(1/6:ℝ)))^2 by ring, hOne,hTwo,Real.sq_sqrt hN.le]
  have hExp : (n:ℝ)*r n - (1-ρ n)/(1+ρ n)*(X n)^2/2 ≤
      d^3/12 + d*max (-x) 0 - (d/2)*max x 0 := by
    have hQ := mehlerHyperbolic_ge_cubic hr.le
    have hR2 : (r n)^2 ≤ 1 := by
      exact pow_le_pow_left₀ hr.le hR 2 |>.trans_eq (one_pow _)
    have hU₁ : 1/2 ≤ 1 - (r n)^2/12 := by linarith only [hR2]
    have hU₂ : 1 - (r n)^2/12 ≤ 1 := by linarith only [sq_nonneg (r n)]
    have hCoef : 0 ≤ r n/2 - (r n)^3/24 := by
      have h := mul_nonneg hr.le (show 0 ≤ 1-(r n)^2/12 by linarith only [hU₁])
      nlinarith only [h]
    have hLo : 4*(n:ℝ) + 4*x*(n:ℝ)^(1/3:ℝ) ≤ (X n)^2 := by
      rw [hX]
      exact le_add_of_nonneg_right (by positivity)
    have hCube : (n:ℝ)*(r n)^3 = d^3 := by
      dsimp only [r,h,hermiteEdgeStep]
      rw [mul_pow,← Real.rpow_mul_natCast hN.le]
      norm_num [Real.rpow_neg_one]
      field_simp [hN.ne']
    have hP : (n:ℝ)^(1/3:ℝ)*r n = d := by
      dsimp only [r,h,hermiteEdgeStep]
      rw [mul_left_comm,← Real.rpow_add hN]
      norm_num
    have hLower : (r n/2-(r n)^3/24)*(4*(n:ℝ)+4*x *(n:ℝ)^(1/3:ℝ))/2 ≤
        (1-ρ n)/(1+ρ n)*(X n)^2/2 :=
      div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hLo hCoef).trans
          (mul_le_mul_of_nonneg_right hQ (sq_nonneg _))) (by norm_num)
    have he :
        (n:ℝ)*r n - (r n/2-(r n)^3/24)*(4*(n:ℝ)+4*x*(n:ℝ)^(1/3:ℝ))/2 =
          d^3/12 - d*x*(1-(r n)^2/12) := by
      calc
        _ = ((n:ℝ)*(r n)^3)/12 - ((n:ℝ)^(1/3:ℝ)*r n)*x*(1-(r n)^2/12) := by ring
        _ = _ := by rw [hCube,hP]
    refine (sub_le_sub_left hLower _).trans (he.le.trans ?_)
    rcases le_or_gt 0 x with hx|hx
    · rw [max_eq_right (neg_nonpos.mpr hx),max_eq_left hx,mul_zero,add_zero]
      have h := mul_le_mul_of_nonneg_left hU₁ (mul_nonneg hd.le hx)
      nlinarith only [h]
    · rw [max_eq_left (neg_nonneg.mpr hx.le),max_eq_right hx.le,mul_zero,sub_zero]
      have h := mul_le_mul_of_nonneg_left hU₂ (mul_nonneg hd.le (neg_nonneg.mpr hx.le))
      nlinarith only [h]
  rw [show (n:ℝ)^(-(1/6:ℝ))*Real.exp ((n:ℝ)*r n)*
      ((Real.sqrt ((2*Real.pi)*(1-(ρ n)^2)))⁻¹*
        Real.exp (-(1-ρ n)/(1+ρ n)*(X n)^2/2)) =
      ((n:ℝ)^(-(1/6:ℝ))*(Real.sqrt ((2*Real.pi)*(1-(ρ n)^2)))⁻¹)*
        (Real.exp ((n:ℝ)*r n)*Real.exp (-(1-ρ n)/(1+ρ n)*(X n)^2/2)) by ring,
    ← Real.exp_add]
  have hA : (n:ℝ)*r n + (-(1-ρ n)/(1+ρ n)*(X n)^2/2) =
      (n:ℝ)*r n - (1-ρ n)/(1+ρ n)*(X n)^2/2 := by ring
  rw [hA]
  exact mul_le_mul hPref (Real.exp_le_exp.mpr hExp) (Real.exp_nonneg _) (by positivity)


/-- A scalar diagonal Mehler sum bounds both spectral tails. The
factor in front of the sum is the Airy Riemann-mesh normalization. -/
theorem exists_hermiteEdge_mehler_weight_bound (d x : ℝ) (hd : 0 < d) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      hermiteEdgeStep n *
        (∑' k : ℕ, Real.exp (((n:ℝ)-(k:ℝ))*d*hermiteEdgeStep n) *
          hermiteEdgeTransplanted n k x ^ 2) ≤ C := by
  refine ⟨Real.sqrt (1/(Real.pi*d)) *
    Real.exp (d^3/12 + d*max (-x) 0 - (d/2)*max x 0),by positivity,?_⟩
  have hZero := (tendsto_hermiteEdgeStep.mono_right nhdsWithin_le_nhds).const_mul d
  have hStep : ∀ᶠ n : ℕ in atTop, d*hermiteEdgeStep n ≤ 1 :=
    hZero.eventually_le_const (by simpa only [mul_zero] using (zero_lt_one : (0:ℝ)<1))
  filter_upwards [eventually_gt_atTop 0,hStep] with n hn hN
  exact hermiteEdge_mehler_weight_bound_of_step hd hn hN x

end

end AggarwalHuang
