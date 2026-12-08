import AggarwalHuang.DysonMorseComplementRealIBP
import AggarwalHuang.ContinuousRectangleIntegral

/-!
# Real count contributions on finite steep rectangles

Integration by parts eliminates the ascent velocity before integration
in the descent coordinate. The bound uses the genuine logarithmic
boundary slices and logarithmic product integral, not contour lengths.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem continuousOn_exp_curvePole_rectangle {a b c d : ℝ} {W Z V : ℝ → ℂ}
    (hW : ContinuousOn W (Icc a b)) (hZ : ContinuousOn Z (Icc c d))
    (hV : ContinuousOn V (Icc c d))
    (hNo : ∀ q ∈ Icc a b,∀ r ∈ Icc c d,W q ≠ Z r) :
    ContinuousOn (fun p : ℝ × ℝ => Real.exp (-p.1-p.2)*(V p.2/(W p.1-Z p.2)).re)
      ((Icc a b) ×ˢ Icc c d) := by
  have h₁ : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (Icc a b ×ˢ Icc c d) (Icc a b) := fun _ hp => hp.1
  have h₂ : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (Icc a b ×ˢ Icc c d) (Icc c d) := fun _ hp => hp.2
  have hD : ContinuousOn (fun p : ℝ × ℝ => W p.1-Z p.2) ((Icc a b) ×ˢ Icc c d) :=
    (hW.comp continuous_fst.continuousOn h₁).sub
      (hZ.comp continuous_snd.continuousOn h₂)
  have hNum : ContinuousOn (fun p : ℝ × ℝ => V p.2) ((Icc a b) ×ˢ Icc c d) :=
    hV.comp continuous_snd.continuousOn h₂
  have hQ := hNum.div hD (fun p hp => sub_ne_zero.mpr (hNo p.1 hp.1 p.2 hp.2))
  exact (Real.continuous_exp.comp (continuous_fst.neg.sub continuous_snd)).continuousOn.mul
    (Complex.continuous_re.comp_continuousOn hQ)

theorem intervalIntegrable_intervalIntegral_exp_curvePole
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {W Z V : ℝ → ℂ}
    (hW : ContinuousOn W (Icc a b)) (hZ : ContinuousOn Z (Icc c d))
    (hV : ContinuousOn V (Icc c d))
    (hNo : ∀ q ∈ Icc a b,∀ r ∈ Icc c d,W q ≠ Z r) :
    IntervalIntegrable (fun q => ∫ r in c..d,Real.exp (-q-r)*(V r/(W q-Z r)).re) volume a b :=
  (continuousOn_intervalIntegral_of_continuousOn_rectangle hcd
    (continuousOn_exp_curvePole_rectangle hW hZ hV hNo)).intervalIntegrable_of_Icc hab

set_option maxHeartbeats 1600000 in
theorem abs_integral_integral_exp_curvePole_le_log_norm
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {W Z V : ℝ → ℂ}
    (hW : ContinuousOn W (Icc a b)) (hZ : ContinuousOn Z (Icc c d))
    (hV : ContinuousOn V (Icc c d))
    (hZD : ∀ r ∈ Ioo c d,HasDerivAt Z (V r) r)
    (hNo : ∀ q ∈ Icc a b,∀ r ∈ Icc c d,W q ≠ Z r) :
    |∫ q in a..b,∫ r in c..d,Real.exp (-q-r)*(V r/(W q-Z r)).re| ≤
      Real.exp (-c)*(∫ q in a..b,Real.exp (-q)*|Real.log ‖W q-Z c‖|)+
      Real.exp (-d)*(∫ q in a..b,Real.exp (-q)*|Real.log ‖W q-Z d‖|)+
      ∫ q in a..b,∫ r in c..d,Real.exp (-q-r)*|Real.log ‖W q-Z r‖| := by
  let L (p : ℝ × ℝ) := |Real.log ‖W p.1-Z p.2‖|
  have hL : ContinuousOn L ((Icc a b) ×ˢ Icc c d) := by
    have h₁ : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (Icc a b ×ˢ Icc c d) (Icc a b) := fun _ hp => hp.1
    have h₂ : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (Icc a b ×ˢ Icc c d) (Icc c d) := fun _ hp => hp.2
    have hDiff : ContinuousOn (fun p : ℝ × ℝ => W p.1-Z p.2) ((Icc a b) ×ˢ Icc c d) :=
      (hW.comp continuous_fst.continuousOn h₁).sub
        (hZ.comp continuous_snd.continuousOn h₂)
    exact (hDiff.norm.log (fun p hp =>
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hNo p.1 hp.1 p.2 hp.2)))).abs
  have hLc : ContinuousOn (fun q => L (q,c)) (Icc a b) :=
    hL.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hq => ⟨hq,⟨le_rfl,hcd⟩⟩)
  have hLd : ContinuousOn (fun q => L (q,d)) (Icc a b) :=
    hL.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hq => ⟨hq,⟨hcd,le_rfl⟩⟩)
  have hExpY : Continuous (fun p : ℝ × ℝ => Real.exp (-p.2)) :=
    Real.continuous_exp.comp continuous_snd.neg
  let weighted (p : ℝ × ℝ) : ℝ := Real.exp (-p.2) * L p
  have hWeighted : ContinuousOn weighted (Icc a b ×ˢ Icc c d) := hExpY.continuousOn.mul hL
  have hLI : ContinuousOn (fun q => ∫ r in c..d,Real.exp (-r)*L (q,r)) (Icc a b) := by
    change ContinuousOn (fun q : ℝ => ∫ r in c..d, weighted (q, r)) (Icc a b)
    exact continuousOn_intervalIntegral_of_continuousOn_rectangle
      (a := a) (b := b) (c := c) (d := d) (f := weighted) hcd hWeighted
  have hExp : ContinuousOn (fun q : ℝ => Real.exp (-q)) (Icc a b) :=
    (Real.continuous_exp.comp continuous_id.neg).continuousOn
  let B (q : ℝ) := Real.exp (-q)*(Real.exp (-c)*L (q,c)+Real.exp (-d)*L (q,d)+
    ∫ r in c..d,Real.exp (-r)*L (q,r))
  have hcC := (continuousOn_const (c := Real.exp (-c))).mul hLc
  have hdC := (continuousOn_const (c := Real.exp (-d))).mul hLd
  have hBC : ContinuousOn B (Icc a b) := by
    have h := hExp.mul ((hcC.add hdC).add hLI)
    exact h
  have hBI := hExp.mul hLI
  have hBInt : IntervalIntegrable B volume a b := hBC.intervalIntegrable_of_Icc hab
  have hPoint (q : ℝ) (hq : q ∈ Icc a b) :
      ‖∫ r in c..d,Real.exp (-q-r)*(V r/(W q-Z r)).re‖ ≤ B q := by
    have h := abs_integral_exp_re_div_sub_le_log_norm hcd hZ hV hZD (W q) (hNo q hq)
    simp_rw [show ∀ r : ℝ,-q-r= -q+(-r) by intro r; ring,Real.exp_add]
    rw [show (fun r => Real.exp (-q)*Real.exp (-r)*(V r/(W q-Z r)).re)=
      (fun r => Real.exp (-q)*(Real.exp (-r)*(V r/(W q-Z r)).re)) by funext r; ring,
      intervalIntegral.integral_const_mul,Real.norm_eq_abs,abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
  have hBound := intervalIntegral.norm_integral_le_of_norm_le hab
    (ae_of_all _ fun q hq => hPoint q ⟨hq.1.le,hq.2⟩) hBInt
  rw [Real.norm_eq_abs] at hBound
  apply hBound.trans_eq
  have hB : B=(fun q => Real.exp (-c)*(Real.exp (-q)*L (q,c))+
      Real.exp (-d)*(Real.exp (-q)*L (q,d))+Real.exp (-q)*(∫ r in c..d,Real.exp (-r)*L (q,r))) := by
    funext q
    dsimp only [B]
    ring
  have hcI : IntervalIntegrable (fun q => Real.exp (-c)*(Real.exp (-q)*L (q,c))) volume a b :=
    ((continuousOn_const (c := Real.exp (-c))).mul (hExp.mul hLc)).intervalIntegrable_of_Icc hab
  have hdI : IntervalIntegrable (fun q => Real.exp (-d)*(Real.exp (-q)*L (q,d))) volume a b :=
    ((continuousOn_const (c := Real.exp (-d))).mul (hExp.mul hLd)).intervalIntegrable_of_Icc hab
  have hTailI : IntervalIntegrable (fun q => Real.exp (-q)*(∫ r in c..d,Real.exp (-r)*L (q,r))) volume a b :=
    hBI.intervalIntegrable_of_Icc hab
  have hSumI : IntervalIntegrable
      (fun q => Real.exp (-c)*(Real.exp (-q)*L (q,c)) + Real.exp (-d)*(Real.exp (-q)*L (q,d)))
      volume a b := hcI.add hdI
  rw [hB, intervalIntegral.integral_add hSumI hTailI,
    intervalIntegral.integral_add hcI hdI, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  apply congrArg (fun v : ℝ =>
    Real.exp (-c)*(∫ q in a..b,Real.exp (-q)*|Real.log ‖W q-Z c‖|) +
    Real.exp (-d)*(∫ q in a..b,Real.exp (-q)*|Real.log ‖W q-Z d‖|) + v)
  apply intervalIntegral.integral_congr
  intro q _
  change Real.exp (-q) * (∫ r in c..d, Real.exp (-r) * L (q, r)) =
    ∫ r in c..d, Real.exp (-q-r) * L (q, r)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  change Real.exp (-q) * (Real.exp (-r) * L (q, r)) = Real.exp (-q-r) * L (q, r)
  rw [show -q-r= -q+(-r) by ring,Real.exp_add]
  ring

end
end AggarwalHuang
