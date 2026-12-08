import AggarwalHuang.GaussianShiftedPoleIntegral

/-!
# Gaussian simple poles separated from the saddle
-/

namespace AggarwalHuang

open Set Complex MeasureTheory Real

noncomputable section

theorem gaussian_separation_linear_prefactor_le {a D : ℝ} (ha : 0<a) (hD : 0<D) :
    Real.sqrt a*D*Real.exp (-a*D^2/8)≤2 := by
  let s := a*D^2/8
  let X := Real.sqrt a*D
  have hS : 0≤s := by unfold s; positivity
  have hSq : X^2=8*s := by
    dsimp only [X,s]
    rw [mul_pow,Real.sq_sqrt ha.le]
    ring
  have hX : X≤2*Real.exp s := by
    have hExp := Real.add_one_le_exp s
    have hExp1 := Real.one_le_exp hS
    nlinarith only [sq_nonneg (X-4),hSq,hExp,hExp1]
  have h := mul_le_mul_of_nonneg_right hX (Real.exp_nonneg (-s))
  have hCancel : Real.exp s*Real.exp (-s)=1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  change X*Real.exp (-a*D^2/8)≤2
  rw [show -a*D^2/8= -s by dsimp only [s]; ring]
  nlinarith only [h,hCancel]

/-- Away from the saddle, the uniform simple-pole bound improves to
the inverse separation divided by the Gaussian quadratic scale. -/
theorem integral_gaussianShiftedComplexPole_le_separated {a : ℝ}
    (ha : 0<a) {c : ℂ} (hc : c≠0) :
    (∫ z : ℂ, gaussianShiftedComplexPole a c z)≤14*Real.pi/(a*‖c‖) := by
  let D := ‖c‖
  let E := Real.exp (-a*D^2/8)
  let G (z : ℂ) := Real.exp (-a*‖z‖^2)
  let B (z : ℂ) := (2/D)*G z+E*gaussianShiftedComplexPole (a/2) c z
  have hD : 0<D := norm_pos_iff.mpr hc
  have hHalf : 0<a/2 := by positivity
  have hGI : Integrable G volume := integrable_complex_gaussian_sq ha
  obtain ⟨hHI,hHBound⟩ := integrable_gaussianShiftedComplexPole_and_integral_le hHalf c
  obtain ⟨hFI,_hFBound⟩ := integrable_gaussianShiftedComplexPole_and_integral_le ha c
  have hBI : Integrable B volume := (hGI.const_mul (2/D)).add (hHI.const_mul E)
  have hPoint (z : ℂ) : gaussianShiftedComplexPole a c z≤B z := by
    have hFNonneg : 0≤gaussianShiftedComplexPole (a/2) c z := by unfold gaussianShiftedComplexPole; positivity
    have hGNonneg : 0≤G z := Real.exp_nonneg _
    by_cases hz : ‖z‖≤D/2
    · have hDist : D/2≤‖z-c‖ := by
        have hTriangle := norm_sub_le z c
        have hC : ‖c‖≤‖z‖+‖z-c‖ := by
          calc
            _ = ‖z-(z-c)‖ := by congr 1; abel
            _ ≤ _ := norm_sub_le _ _
        linarith only [hz,hC]
      change G z/‖z-c‖≤(2/D)*G z+E*gaussianShiftedComplexPole (a/2) c z
      exact ((div_le_div_of_nonneg_left hGNonneg (by positivity : 0<D/2) hDist).trans_eq
        (by field_simp [hD.ne'])).trans (le_add_of_nonneg_right (mul_nonneg (Real.exp_nonneg _) hFNonneg))
    · have hNorm : D/2<‖z‖ := lt_of_not_ge hz
      have hExp : Real.exp (-a*‖z‖^2)≤E*Real.exp (-(a/2)*‖z‖^2) := by
        dsimp only [E]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hSq : D^2/4≤‖z‖^2 := by nlinarith only [hNorm,hD,norm_nonneg z]
        nlinarith only [mul_le_mul_of_nonneg_left hSq ha.le]
      change Real.exp (-a*‖z‖^2)/‖z-c‖≤(2/D)*G z+E*(Real.exp (-(a/2)*‖z‖^2)/‖z-c‖)
      exact ((div_le_div_of_nonneg_right hExp (norm_nonneg _)).trans_eq (by ring)).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) hGNonneg))
  have hIntegral : (∫ z : ℂ, gaussianShiftedComplexPole a c z)≤
      (2/D)*(Real.pi/a)+E*(3*Real.pi/Real.sqrt (a/2)) := by
    refine (integral_mono_ae hFI hBI (ae_of_all _ hPoint)).trans ?_
    unfold B
    rw [integral_add (hGI.const_mul (2/D)) (hHI.const_mul E),integral_const_mul,integral_const_mul,
      integral_complex_gaussian_sq ha]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hHBound (Real.exp_nonneg _)) _
  have hSP : 0<Real.sqrt a := Real.sqrt_pos.mpr ha
  have hTP : 0<Real.sqrt (a/2) := Real.sqrt_pos.mpr hHalf
  have hSqS : (Real.sqrt a)^2=a := Real.sq_sqrt ha.le
  have hSqT : (Real.sqrt (a/2))^2=a/2 := Real.sq_sqrt hHalf.le
  have hST : Real.sqrt a≤2*Real.sqrt (a/2) := by nlinarith only [hSqS,hSqT,hSP,hTP]
  have hDecay := gaussian_separation_linear_prefactor_le ha hD
  have hEA : E*(a*D)≤4*Real.sqrt (a/2) := by
    calc
      _ = E*((Real.sqrt a)^2*D) := by rw [hSqS]
      _ = Real.sqrt a*(Real.sqrt a*D*E) := by ring
      _ ≤ Real.sqrt a*2 := mul_le_mul_of_nonneg_left hDecay hSP.le
      _ ≤ _ := by linarith only [hST]
  have hTerm : E*(3*Real.pi/Real.sqrt (a/2))≤12*Real.pi/(a*D) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hTP (mul_pos ha hD)).mpr
    have h := mul_le_mul_of_nonneg_left hEA (show 0≤3*Real.pi by positivity)
    nlinarith only [h]
  refine hIntegral.trans ((add_le_add_right hTerm _).trans_eq ?_)
  change (2/D)*(Real.pi/a)+12*Real.pi/(a*D)=14*Real.pi/(a*D)
  field_simp [ha.ne',hD.ne']
  ring

end
end AggarwalHuang
