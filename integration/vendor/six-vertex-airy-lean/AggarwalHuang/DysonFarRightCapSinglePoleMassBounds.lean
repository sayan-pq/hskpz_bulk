import AggarwalHuang.DysonFarLeftCapSinglePoleMassBounds
import AggarwalHuang.DysonGaussianSinglePoleMassReflection

/-! # Right-cap bounds with the actual Gaussian single-pole masses -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 5000000

theorem norm_dyson_combined_cross_far_right_cap_first_le_with_single_pole_masses {n : ℕ}
    (x : Fin n → ℝ) {t a b L : ℝ} (ht : 0 < t) (hab : b ≤ a)
    (hL : 0 < L) (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    (cR cL : ℝ) (cap z : ℂ)
    (hCapNodes : ∀ i,cap ≠ (x i:ℂ)) (hZNodes : ∀ i,z ≠ (x i:ℂ))
    (hCapA : (GA.path cap.im).re < cap.re) (hCapB : (GB.path cap.im).re < cap.re)
    (hRCap : cap.re < cR) (hRZ : z.re < cR) (hLCap : cL < cap.re) (hLZ : cL < z.re)
    (hCapNonneg : 0 ≤ cap.re)
    (hExtA : BA+L/2 ≤ |cap.re|) (hExtB : BB+L/2 ≤ |cap.re|)
    (hGap : L/2 ≤ ‖cap-z‖)
    (hOffA : (GA.path z.im).re ≠ z.re) (hOffB : (GB.path z.im).re ≠ z.re) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let C := ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖
    let R0 := Real.exp (((a-b)/t)*|(a+b)/2|)
    let R := Real.exp (((a-b)/t)*(BB+|(a+b)/2|))
    let MassA := gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a z
    let MassB := gaussianGraphSinglePoleAbsoluteMass GB (dysonStartingPolynomial x) t b z
    ‖dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL cap z‖ ≤
      (4*C/L^2)*(R0*‖(Fa z)⁻¹‖*MassB+‖(Fb cap)⁻¹‖*(MassB+R*MassA)) := by
  intro Fa Fb C R0 R MassA MassB
  have hNodes (w : ℂ) (hw : ∀ i,w ≠ (x i:ℂ)) : ∀ i,-conj w ≠ ((-x i:ℝ):ℂ) := by
    intro i he
    apply hw i
    have h := congrArg (fun v : ℂ => -conj v) he
    simpa only [map_neg,Complex.ofReal_neg,Complex.conj_ofReal,Complex.conj_conj,neg_neg] using h
  have hSide (G : VerticalGraph) (hw : (G.path cap.im).re < cap.re) :
      (-conj cap).re ≤ (G.negConj.path (-conj cap).im).re := by
    simp only [G.negConj_path,Complex.neg_re,Complex.conj_re,Complex.neg_im,Complex.conj_im,neg_neg]
    exact neg_le_neg hw.le
  have hExtA : BA+L/2 ≤ |(-conj cap).re| := by simpa only [Complex.neg_re,Complex.conj_re,abs_neg] using hExtA
  have hExtB : BB+L/2 ≤ |(-conj cap).re| := by simpa only [Complex.neg_re,Complex.conj_re,abs_neg] using hExtB
  have hGapM : L/2 ≤ ‖-conj cap- -conj z‖ := by
    rw [show -conj cap- -conj z= -conj (cap-z) by simp only [map_sub];ring,norm_neg,Complex.norm_conj]
    exact hGap
  have hRCapM : (-conj cap).re < -cL := by simpa only [Complex.neg_re,Complex.conj_re] using neg_lt_neg hLCap
  have hRZM : (-conj z).re < -cL := by simpa only [Complex.neg_re,Complex.conj_re] using neg_lt_neg hLZ
  have hLCapM : -cR < (-conj cap).re := by simpa only [Complex.neg_re,Complex.conj_re] using neg_lt_neg hRCap
  have hLZM : -cR < (-conj z).re := by simpa only [Complex.neg_re,Complex.conj_re] using neg_lt_neg hRZ
  have hMid : (-b+-a)/2= -((a+b)/2) := by ring
  have hNonpos : (-conj cap).re ≤ 0 := by
    simpa only [Complex.neg_re,Complex.conj_re] using neg_nonpos.mpr hCapNonneg
  have h := norm_dyson_combined_cross_far_left_cap_second_le_with_single_pole_masses
    (fun i => -x i) ht (by linarith only [hab] : -a ≤ -b) hL GB.negConj GA.negConj
    (GB.negConj_real_bound hBB) (GB.negConj_velocity_aestronglyMeasurable hVB) (GB.negConj_velocity_bound hMB)
    (GA.negConj_real_bound hBA) (GA.negConj_velocity_aestronglyMeasurable hVA) (GA.negConj_velocity_bound hMA)
    (-cL) (-cR) (-conj cap) (-conj z) (hNodes cap hCapNodes) (hNodes z hZNodes)
    (hSide GB hCapB) (hSide GA hCapA) hRCapM hRZM hLCapM hLZM hNonpos
    hExtB hExtA hGapM (GB.negConj_separated hOffB) (GA.negConj_separated hOffA)
  have hRef := congrArg norm (dysonCovarianceCombinedCrossOuterKernel_neg_conj_source x GA GB t a b cR cL
    cap z hCapA.ne hOffA hCapB.ne hOffB hRCap.ne' hRZ.ne' hLCap.ne hLZ.ne)
  simp only [Complex.norm_conj] at hRef
  dsimp only at h
  rw [hRef] at h
  simpa only [gaussianGraphSinglePoleAbsoluteMass_neg_conj_source,norm_inverse_gaussian_neg_conj_source,
    neg_sub_neg,hMid,abs_neg] using h

theorem norm_dyson_combined_cross_far_right_cap_second_le_with_single_pole_masses {n : ℕ}
    (x : Fin n → ℝ) {t a b L : ℝ} (ht : 0 < t) (hab : b ≤ a)
    (hL : 0 < L) (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    (cR cL : ℝ) (cap z : ℂ)
    (hCapNodes : ∀ i,cap ≠ (x i:ℂ)) (hZNodes : ∀ i,z ≠ (x i:ℂ))
    (hCapA : (GA.path cap.im).re < cap.re) (hCapB : (GB.path cap.im).re < cap.re)
    (hRCap : cap.re < cR) (hRZ : z.re < cR) (hLCap : cL < cap.re) (hLZ : cL < z.re)
    (hExtA : BA+L/2 ≤ |cap.re|) (hExtB : BB+L/2 ≤ |cap.re|)
    (hGap : L/2 ≤ ‖cap-z‖)
    (hOffA : (GA.path z.im).re ≠ z.re) (hOffB : (GB.path z.im).re ≠ z.re) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let C := ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖
    let R := Real.exp (((a-b)/t)*(BA+|(a+b)/2|))
    let MassA := gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a z
    let MassB := gaussianGraphSinglePoleAbsoluteMass GB (dysonStartingPolynomial x) t b z
    ‖dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z cap‖ ≤
      (4*C/L^2)*(‖(Fb z)⁻¹‖*MassB+‖(Fa cap)⁻¹‖*(R*MassB+MassA)) := by
  intro Fa Fb C R MassA MassB
  have hNodes (w : ℂ) (hw : ∀ i,w ≠ (x i:ℂ)) : ∀ i,-conj w ≠ ((-x i:ℝ):ℂ) := by
    intro i he
    apply hw i
    have h := congrArg (fun v : ℂ => -conj v) he
    simpa only [map_neg,Complex.ofReal_neg,Complex.conj_ofReal,Complex.conj_conj,neg_neg] using h
  have hSide (G : VerticalGraph) (hw : (G.path cap.im).re < cap.re) :
      (-conj cap).re ≤ (G.negConj.path (-conj cap).im).re := by
    simp only [G.negConj_path,Complex.neg_re,Complex.conj_re,Complex.neg_im,Complex.conj_im,neg_neg]
    exact neg_le_neg hw.le
  have hExtA : BA+L/2 ≤ |(-conj cap).re| := by simpa only [Complex.neg_re,Complex.conj_re,abs_neg] using hExtA
  have hExtB : BB+L/2 ≤ |(-conj cap).re| := by simpa only [Complex.neg_re,Complex.conj_re,abs_neg] using hExtB
  have hGapM : L/2 ≤ ‖-conj cap- -conj z‖ := by
    rw [show -conj cap- -conj z= -conj (cap-z) by simp only [map_sub];ring,norm_neg,Complex.norm_conj]
    exact hGap
  have hRCapM : (-conj cap).re < -cL := by simpa only [Complex.neg_re,Complex.conj_re] using neg_lt_neg hLCap
  have hRZM : (-conj z).re < -cL := by simpa only [Complex.neg_re,Complex.conj_re] using neg_lt_neg hLZ
  have hLCapM : -cR < (-conj cap).re := by simpa only [Complex.neg_re,Complex.conj_re] using neg_lt_neg hRCap
  have hLZM : -cR < (-conj z).re := by simpa only [Complex.neg_re,Complex.conj_re] using neg_lt_neg hRZ
  have hMid : (-b+-a)/2= -((a+b)/2) := by ring
  have h := norm_dyson_combined_cross_far_left_cap_first_le_with_single_pole_masses
    (fun i => -x i) ht (by linarith only [hab] : -a ≤ -b) hL GB.negConj GA.negConj
    (GB.negConj_real_bound hBB) (GB.negConj_velocity_aestronglyMeasurable hVB) (GB.negConj_velocity_bound hMB)
    (GA.negConj_real_bound hBA) (GA.negConj_velocity_aestronglyMeasurable hVA) (GA.negConj_velocity_bound hMA)
    (-cL) (-cR) (-conj cap) (-conj z) (hNodes cap hCapNodes) (hNodes z hZNodes)
    (hSide GB hCapB) (hSide GA hCapA) hRCapM hRZM hLCapM hLZM 
    hExtB hExtA hGapM (GB.negConj_separated hOffB) (GA.negConj_separated hOffA)
  have hRef := congrArg norm (dysonCovarianceCombinedCrossOuterKernel_neg_conj_source x GA GB t a b cR cL
    z cap hOffA hCapA.ne hOffB hCapB.ne hRZ.ne' hRCap.ne' hLZ.ne hLCap.ne)
  simp only [Complex.norm_conj] at hRef
  dsimp only at h
  rw [hRef] at h
  simpa only [gaussianGraphSinglePoleAbsoluteMass_neg_conj_source,norm_inverse_gaussian_neg_conj_source,
    neg_sub_neg,hMid,abs_neg] using h

end
end AggarwalHuang
