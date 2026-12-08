import AggarwalHuang.HalfExponentialQuarticPoleMoment
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The full half-quartic weight admits a quadratic phase budget -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1900000

theorem halfQuartic_quadratic_log_moment_integrable_integral_le {P : ℝ}
    (hP : 1000000 ≤ P) :
    let F := fun q : ℝ => halfExponentialQuarticPoleWeight q*(Real.log P+q)^2
    IntegrableOn F (Ioi ((P^2)⁻¹)) volume ∧
      (∫ q in Ioi ((P^2)⁻¹), F q) ≤ (10^8:ℝ)*(Real.log P)^3 := by
  intro F
  let ε := (P^2)⁻¹
  let L := Real.log P
  let W := halfExponentialQuarticPoleWeight
  let G := fun q : ℝ => (1056:ℝ)*L^2*W ((1/2)*q)
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP,Real.exp_one_lt_d9])
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
  have hDominates (q : ℝ) (hq : 0 < q) : F q ≤ G q := by
    have hE := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ q/4)
    have hE₁ := Real.one_le_exp (by positivity : 0 ≤ q/4)
    have hExpNorm : (1+q)^2 ≤ 66*Real.exp (q/4) := by
      nlinarith only [hE,hE₁,sq_nonneg (q-1),hq]
    have hLogPoly : (L+q)^2 ≤ L^2*(1+q)^2 := by
      have hLe : L+q ≤ L*(1+q) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) hq.le]
      simpa only [mul_pow] using pow_le_pow_left₀ (add_nonneg hL0 hq.le) hLe 2
    have hPair : (L+q)^2 ≤ 66*L^2*Real.exp (q/4) := by
      exact hLogPoly.trans ((mul_le_mul_of_nonneg_left hExpNorm (sq_nonneg L)).trans_eq (by ring))
    have hDecay := mul_le_mul_of_nonneg_left hPair (Real.exp_nonneg (-q/2))
    have hExpEq : Real.exp (-q/2)*(66*L^2*Real.exp (q/4))=66*L^2*Real.exp (-q/4) := by
      calc
        _ = 66*L^2*(Real.exp (-q/2)*Real.exp (q/4)) := by ring
        _ = _ := by rw [←Real.exp_add,show -q/2+q/4= -q/4 by ring]
    rw [hExpEq] at hDecay
    have hPole : 1+q⁻¹ ≤ 1+((1/2:ℝ)*q)⁻¹ := by
      rw [mul_inv_rev]
      norm_num
      linarith only [inv_nonneg.mpr hq.le]
    have hPoly : (1+q)^4 ≤ 16*(1+((1/2:ℝ)*q))^4 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+q)
        (show 1+q ≤ 2*(1+((1/2:ℝ)*q)) by linarith only []) 4
      simpa only [mul_pow,show (2:ℝ)^4=16 by norm_num] using h
    have hprod := mul_le_mul hPole hPoly (by positivity : 0 ≤ (1+q)^4)
      (by positivity : 0 ≤ 1+((1/2:ℝ)*q)⁻¹)
    have hAll := mul_le_mul hDecay hprod (mul_nonneg (by positivity : 0 ≤ 1+q⁻¹) (by positivity))
      (by positivity : 0 ≤ 66*L^2*Real.exp (-q/4))
    dsimp only [F,G,W,halfExponentialQuarticPoleWeight]
    change Real.exp (-q/2)*(1+q⁻¹)*(1+q)^4*(L+q)^2 ≤ _
    rw [show -(1/2*q)/2= -q/4 by ring]
    convert hAll using 1 <;> ring
  have hW₀ := halfExponentialQuarticPoleWeight_integrable_integral_le
    (show 0 < (1/2:ℝ)*ε by positivity) (show (1/2:ℝ)*ε ≤ 1 by linarith only [hε1,hε])
  have hW₁ := (integrableOn_Ioi_comp_mul_left_iff W ε (a:=(1/2:ℝ)) (by norm_num)).mpr hW₀.1
  have hGI : IntegrableOn G (Ioi ε) volume := hW₁.const_mul _
  have hFMeas : Measurable F := by dsimp only [F,halfExponentialQuarticPoleWeight]; fun_prop
  have hN (q : ℝ) (hq : q ∈ Ioi ε) : 0 ≤ F q :=
    mul_nonneg (halfExponentialQuarticPoleWeight_nonneg (hε.trans hq).le) (sq_nonneg _)
  have hI : IntegrableOn F (Ioi ε) volume := hGI.mono' hFMeas.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => by
      rw [Real.norm_of_nonneg (hN q hq)]
      exact hDominates q (hε.trans hq))
  refine ⟨hI,?_⟩
  have hB := integral_mono_ae hI hGI ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => hDominates q (hε.trans hq))
  change (∫ q in Ioi ε,F q) ≤ (∫ q in Ioi ε,1056*L^2*W ((1/2)*q)) at hB
  rw [integral_const_mul,integral_comp_mul_left_Ioi W ε (by norm_num : (0:ℝ)<1/2)] at hB
  simp only [smul_eq_mul,show ((1/2:ℝ)⁻¹)=2 by norm_num] at hB
  have hMoment := hW₀.2
  rw [show (1/2:ℝ)*ε=ε/2 by ring,Real.log_div hε.ne' (by norm_num)] at hMoment
  have hεLog : Real.log ε= -2*L := by
    dsimp only [ε,L]
    rw [Real.log_inv,Real.log_pow]
    norm_num
  rw [hεLog] at hMoment
  have hL2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hBudget : 2912-32*(-2*L-Real.log 2) ≤ 3100*L := by linarith only [hL2,hL]
  have hWB := mul_le_mul_of_nonneg_left (hMoment.trans hBudget) (by positivity : 0 ≤ 2112*L^2)
  change 2112*L^2*(∫ q in Ioi (ε/2),W q) ≤ _ at hWB
  rw [show (1/2:ℝ)*ε=ε/2 by ring] at hB
  have hL3 := pow_nonneg hL0 3
  change (∫ q in Ioi ε,F q) ≤ (10^8:ℝ)*L^3
  linarith only [hWB,hB,hL3]

end
end AggarwalHuang
