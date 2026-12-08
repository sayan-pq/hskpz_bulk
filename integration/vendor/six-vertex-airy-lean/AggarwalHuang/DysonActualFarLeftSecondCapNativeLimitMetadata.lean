import AggarwalHuang.DysonSourceFarLeftSecondCapNativeBound
import AggarwalHuang.RealGapCapBudgetLimit
import AggarwalHuang.DysonRadialClosingWindowGrowth
import AggarwalHuang.DysonBoundedDescentGraphMetadata
import AggarwalHuang.DysonMixedAscentTailCuts

/-! # Actual first left closing caps on the whole real-gap remainder of either far arm -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 6000000

theorem dyson_actual_far_left_second_cap_native_mass_tendsto_zero_of_metadata {m : ℕ}
    (x : Fin (m+1) → ℝ) {t ua va ub vb A P : ℝ}
    (ht : 0 < t) (hva : 0 < va) (hvb : 0 < vb)
    (hMassa : dysonHeightMass x ua va=t⁻¹) (hMassb : dysonHeightMass x ub vb=t⁻¹)
    (kb : ℕ)
    (hBandb : |(finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb)).im-
      Real.pi*((kb:ℝ)+1/2)| ≤ 1/4)
    (hP : 2 ≤ P) (hN : criticalCount m ≤ P) (hTime : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x ua va| ≤ P) (hb : |dysonGraphEdge t x ub vb| ≤ P)
    (hab : dysonGraphEdge t x ub vb ≤ dysonGraphEdge t x ua va)
    (hShift : |dysonGraphEdge t x ua va-dysonGraphEdge t x ub vb| ≤ (10000*P^10)⁻¹)
    (DA : DysonBoundedDescentGraphMetadata x t ua va)
    (DB : DysonBoundedDescentGraphMetadata x t ub vb)
    (Se : ℝ → ℂ) (hSe : Continuous Se) (hSeU : ∀ r,0 < (Se r).im)
    (hSeP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ua va) x (Se r)=
      finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va)+
        ((‖dysonSaddleHessian x ua va‖*r^2/2:ℝ):ℂ))
    (hSeLeft : Tendsto (fun r => (Se r).re) atBot atBot)
    (So : ℝ → ℂ) (hSoD : Differentiable ℝ So) (hSoDC : Continuous (deriv So))
    (hSo0 : So 0=stieltjesSpectralPoint ub vb) (hSoU : ∀ r,0 < (So r).im)
    (hSoP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ub vb) x (So r)=
      finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb)+
        ((‖dysonSaddleHessian x ub vb‖*r^2/2:ℝ):ℂ))
    (hSoLeft : Tendsto (fun r => (So r).re) atBot atBot)
    (hSoRight : Tendsto (fun r => (So r).re) atTop atTop)
    (cR cL : ℝ → ℝ)
    (hLines : ∀ᶠ T in atTop,cL T < (Se (-T)).re ∧ (Se (-T)).re < cR T ∧
      ∀ r ∈ Icc (-T) T,cL T < (So r).re ∧ (So r).re < cR T)
    (outerLeft e f : Bool) :
    let Z := fun T => Se (-T)
    let J := fun T => radialFarArm (dysonResidueRadialCutoff x ub vb P) outerLeft ∩
      Icc (-T) T ∩ {r | (Z T).re/2 ≤ (So r).re}
    let μ := fun T => (volume.restrict (Icc 0 (Z T).im)).prod (volume.restrict (J T))
    let F := fun T => dysonCombinedSecondVerticalCapKernel x DA.graph DB.graph t
      (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) (cR T) (cL T) (Z T).re So e f
    (∀ᶠ T in atTop,Integrable (F T) (μ T)) ∧
    Tendsto (fun T => ∫ p,‖F T p‖ ∂μ T) atTop (𝓝 0) ∧
    Tendsto (fun T => ∫ p,F T p ∂μ T) atTop (𝓝 0) := by
  intro Z J μ F
  let a := dysonGraphEdge t x ua va
  let b := dysonGraphEdge t x ub vb
  let r0 := dysonResidueRadialCutoff x ub vb P
  let κ := ‖dysonSaddleHessian x ub vb‖
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  obtain ⟨hr0,hScale⟩ := dysonResidueRadialCutoff_properties x ub hvb hP0
  change 0 < r0 at hr0
  change κ*r0^2/2=(P^2)⁻¹ at hScale
  have hCut (r : ℝ) (hr : r ≤ -r0 ∨ r0 ≤ r) : (P^2)⁻¹ ≤ κ*r^2/2 := by
    have hAbs : r0 ≤ |r| := by
      rcases hr with hr|hr
      · exact (show r0 ≤ -r by linarith only [hr]).trans (neg_le_abs _)
      · exact hr.trans (le_abs_self _)
    have hSq := pow_le_pow_left₀ hr0.le hAbs 2
    rw [sq_abs] at hSq
    rw [←hScale]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (norm_nonneg _)) (by norm_num)
  have hSideA (r : ℝ) (hr : r ≤ -r0 ∨ r0 ≤ r) :
      (DA.graph.path (So r).im).re < (So r).re ↔ 0 < r :=
    dyson_mixed_radial_graph_rightCut_iff_pos_of_phase_cutoff x ht hva hvb hMassa hMassb hP1 hN hTime hInv
      hA hAP hX ha hb hShift DA.graph DA.bounded_re DA.phase
      So hSoD.continuous hSoU hSoP hSoRight hSoLeft (hCut r hr)
  have hSideB (r : ℝ) (hr : r ≤ -r0 ∨ r0 ≤ r) :
      (DB.graph.path (So r).im).re < (So r).re ↔ 0 < r :=
    dyson_mixed_radial_graph_rightCut_iff_pos_of_phase_cutoff x ht hvb hvb hMassb hMassb hP1 hN hTime hInv
      hA hAP hX hb hb (by rw [sub_self,abs_zero];positivity) DB.graph DB.bounded_re DB.phase
      So hSoD.continuous hSoU hSoP hSoRight hSoLeft (hCut r hr)
  have hLeftA (r : ℝ) (hr : r ≤ -r0) : (So r).re < (DA.graph.path (So r).im).re := by
    have hNe := dyson_mixed_radial_graph_ne_of_phase_cutoff x ht hva hvb hMassa hMassb hP1 hN hTime hInv
      hA hAP hX ha hb hShift DA.graph DA.phase So hSoU hSoP (hCut r (Or.inl hr))
    have hNot : ¬(DA.graph.path (So r).im).re < (So r).re := fun h => by
      have hp := (hSideA r (Or.inl hr)).mp h
      linarith only [hp,hr,hr0]
    exact lt_of_le_of_ne (not_lt.mp hNot) hNe.symm
  have hLeftB (r : ℝ) (hr : r ≤ -r0) : (So r).re < (DB.graph.path (So r).im).re := by
    have hNe := dyson_mixed_radial_graph_ne_of_phase_cutoff x ht hvb hvb hMassb hMassb hP1 hN hTime hInv
      hA hAP hX hb hb (by rw [sub_self,abs_zero];positivity) DB.graph DB.phase So hSoU hSoP (hCut r (Or.inl hr))
    have hNot : ¬(DB.graph.path (So r).im).re < (So r).re := fun h => by
      have hp := (hSideB r (Or.inl hr)).mp h
      linarith only [hp,hr,hr0]
    exact lt_of_le_of_ne (not_lt.mp hNot) hNe.symm
  have hRightA (r : ℝ) (hr : r0 ≤ r) : (DA.graph.path (So r).im).re < (So r).re :=
    (hSideA r (Or.inr hr)).mpr (hr0.trans_le hr)
  have hRightB (r : ℝ) (hr : r0 ≤ r) : (DB.graph.path (So r).im).re < (So r).re :=
    (hSideB r (Or.inr hr)).mpr (hr0.trans_le hr)
  have hExistsA : ∃ dA : ℝ,0 < dA ∧ ∀ r ∈ radialFarArm r0 outerLeft,∀ y,dA ≤ ‖DA.graph.path y-So r‖ := by
    cases outerLeft
    · obtain ⟨dA,hdA,hDA⟩ := DA.graph.exists_uniform_right_far_pole_distance DA.velocity_bound So hSoD.continuous DA.bounded_re hSoRight hRightA
      exact ⟨dA,hdA,fun r hr => hDA r (le_of_lt hr)⟩
    · obtain ⟨dA,hdA,hDA⟩ := DA.graph.exists_uniform_left_far_pole_distance DA.velocity_bound So hSoD.continuous DA.bounded_re hSoLeft hLeftA
      exact ⟨dA,hdA,fun r hr => hDA r (le_of_lt hr)⟩
  have hExistsB : ∃ dB : ℝ,0 < dB ∧ ∀ r ∈ radialFarArm r0 outerLeft,∀ y,dB ≤ ‖DB.graph.path y-So r‖ := by
    cases outerLeft
    · obtain ⟨dB,hdB,hDB⟩ := DB.graph.exists_uniform_right_far_pole_distance DB.velocity_bound So hSoD.continuous DB.bounded_re hSoRight hRightB
      exact ⟨dB,hdB,fun r hr => hDB r (le_of_lt hr)⟩
    · obtain ⟨dB,hdB,hDB⟩ := DB.graph.exists_uniform_left_far_pole_distance DB.velocity_bound So hSoD.continuous DB.bounded_re hSoLeft hLeftB
      exact ⟨dB,hdB,fun r hr => hDB r (le_of_lt hr)⟩
  obtain ⟨dA,hdA,hDA⟩ := hExistsA
  obtain ⟨dB,hdB,hDB⟩ := hExistsB
  let d := min dA dB
  have hd : 0 < d := lt_min hdA hdB
  have hDAFar (r : ℝ) (hr : r ∈ radialFarArm r0 outerLeft) (y : ℝ) : d ≤ ‖DA.graph.path y-So r‖ :=
    (min_le_left _ _).trans (hDA r hr y)
  have hDBFar (r : ℝ) (hr : r ∈ radialFarArm r0 outerLeft) (y : ℝ) : d ≤ ‖DB.graph.path y-So r‖ :=
    (min_le_right _ _).trans (hDB r hr y)
  let L := fun T => |(Z T).re|
  obtain ⟨CW,hCW,hL,hWindow⟩ := dyson_radial_closing_window_polynomial_growth x ht hva hvb hMassb hA hX
    Se hSe hSeU hSeP So hSoD hSoDC hSo0 hSoU hSoP true
  change Tendsto L atTop atTop at hL
  have hNeg : ∀ᶠ T in atTop,(Z T).re ≤ 0 := by
    have h := hSeLeft.comp tendsto_neg_atTop_atBot
    exact h.eventually_le_atBot 0
  have hJMeas (T : ℝ) : MeasurableSet (J T) :=
    ((measurableSet_radialFarArm r0 outerLeft).inter measurableSet_Icc).inter
      (measurableSet_le measurable_const (Complex.continuous_re.comp hSoD.continuous).measurable)
  let W := fun T => ∫ r in J T,‖deriv So r‖
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  let NA := ∫ y,‖DA.graph.velocity y*Fa (DA.graph.path y)‖
  let NB := ∫ y,‖DB.graph.velocity y*Fb (DB.graph.path y)‖
  let C := ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖
  let R0 := Real.exp (((a-b)/t)*|(a+b)/2|)
  let R := Real.exp (((a-b)/t)*(DA.realBound+|(a+b)/2|))
  let Single := (‖Fb (stieltjesSpectralPoint ub vb)‖⁻¹/d)*NA*(20000000*P^3*Real.log P)
  let B := (NA+R*NB)/d
  have hSingle0 : 0 ≤ Single := by
    have hNA : 0 ≤ NA := integral_nonneg (fun _ => norm_nonneg _)
    have hLog : 0 ≤ Real.log P := Real.log_nonneg hP1
    dsimp only [Single]
    positivity
  have hB0 : 0 ≤ B := by
    have hNA : 0 ≤ NA := integral_nonneg (fun _ => norm_nonneg _)
    have hNB : 0 ≤ NB := integral_nonneg (fun _ => norm_nonneg _)
    dsimp only [B,R]
    positivity
  have hGrowth : ∀ᶠ T in atTop,0 ≤ (Z T).im ∧ (Z T).im ≤ 1 ∧ 0 ≤ W T ∧ W T ≤ CW*(1+L T)^2 := by
    filter_upwards [hWindow] with T hT
    refine ⟨hT.2.1,hT.2.2.1,integral_nonneg (fun _ => norm_nonneg _),?_⟩
    have hRestr : (volume : Measure ℝ).restrict (J T) ≤ volume.restrict (Icc (-T) T) :=
      Measure.restrict_mono_ae (ae_of_all _ fun _ hp => hp.1.2)
    exact (integral_mono_measure hRestr (ae_of_all _ fun _ => norm_nonneg _) hT.2.2.2.2.2.1.norm).trans hT.2.2.2.2.2.2
  have hBudget := tendsto_real_gap_cap_budget_zero L (fun T => (Z T).im) W hL (C:=C) (S:=R0*Single) (B:=B) (CW:=CW)
    (norm_nonneg ((2*Real.pi*I:ℂ)*(t:ℂ)^2))
    (mul_nonneg (Real.exp_nonneg _) hSingle0) hB0 ht hGrowth
  have hData : ∀ᶠ T in atTop,Integrable (F T) (μ T) ∧
      (∫ p,‖F T p‖ ∂μ T) ≤ (Z T).im*(4*C/(L T)^2)*(R0*Single+Real.exp (-(L T)^2/(16*t))*B*W T) := by
    filter_upwards [hWindow,hNeg,hLines,hL.eventually_ge_atTop 4,hL.eventually_ge_atTop (A+1),
      hL.eventually_ge_atTop (2*|a|),hL.eventually_ge_atTop (2*DA.realBound),hL.eventually_ge_atTop (2*DB.realBound)]
      with T hT hNT hLinesT hL4 hSource hLE hBA hBB
    have hReal : (Z T).re= -L T := by dsimp only [L];rw [abs_of_nonpos hNT,neg_neg]
    have hZReal : (Se (-T)).re = -L T := hReal
    have hGeom := dyson_source_far_left_second_cap_native_integrable_bound x ht hvb hMassb kb hBandb hP hN hTime hInv
      hA hAP hX hb hab DA.graph DB.graph DA.bounded_re DA.velocity_measurable DA.velocity_bound
      DB.bounded_re DB.velocity_measurable DB.velocity_bound DA.reflection DB.reflection
      So hSoD hSoDC hSoU hSoP outerLeft hd hDAFar hDBFar hT.2.1 hT.2.2.1 hL4 hSource hLE hBA hBB
      (cR T) (cL T) (by simpa only [←hReal] using hLinesT.1) (by simpa only [←hReal] using hLinesT.2.1)
      (J T) (hJMeas T) (fun _ hr => hr.1.1) (fun _ hr => hr.1.2)
      (fun r hr => by
        have hNear : (Z T).re / 2 ≤ (So r).re := hr.2
        rw [hReal] at hNear
        exact hNear) (fun r hr => hLinesT.2.2 r hr.1.2) e f
    simpa only [F,μ,a,b,Fa,Fb,C,R0,R,NA,NB,Single,B,W,hReal,hZReal,Z,ite_true] using hGeom
  exact ⟨hData.mono fun _ h => h.1,
    squeeze_zero' (Eventually.of_forall fun T => integral_nonneg (fun _ => norm_nonneg _))
      (hData.mono fun _ h => h.2) hBudget,
    squeeze_zero_norm' (hData.mono fun T h => (norm_integral_le_integral_norm _).trans h.2) hBudget⟩

end
end AggarwalHuang
