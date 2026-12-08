import AggarwalHuang.DysonNormalizedResidueKernelArms
import AggarwalHuang.DysonCommonCappedResidueWindow
import AggarwalHuang.DysonCappedFarRectangleIntegrability

/-! # Exact normalized residue kernels on the four actual capped far cells -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

def dysonFarResidueArmKernel (t a b : ℝ) (lowLeft highLeft : Bool) : ℂ → ℂ → ℂ :=
  if lowLeft then (if highLeft then (fun _ _ => 0) else (fun z w => 1/(z-w)^2))
  else (if highLeft then (fun z w => Complex.exp ((((b-a)/t:ℝ):ℂ)*(z-w))/(z-w)^2) else (fun _ _ => 0))

private theorem reflected_graph_right_iff (G : VerticalGraph)
    (hEven : ∀ y,(G.path (-y)).re=(G.path y).re) (e : Bool) (z : ℂ) :
    ((G.path (poleStripReflection e z).im).re < (poleStripReflection e z).re) ↔
      (G.path z.im).re < z.re := by
  cases e <;> simp only [poleStripReflection,Bool.false_eq_true,↓reduceIte,Complex.conj_im,Complex.conj_re,hEven]

private theorem capped_far_graph_right_iff
    {S : ℝ → ℂ} {GA GB : VerticalGraph} {r T : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T) (left : Bool) (q : ℝ)
    (hq : q ∈ Icc (if left then -T-1 else r) (if left then -r else T+1)) :
    (((GA.path ((C.selectArc left).path q).im).re < ((C.selectArc left).path q).re) ↔ left=false) ∧
    (((GB.path ((C.selectArc left).path q).im).re < ((C.selectArc left).path q).re) ↔ left=false) := by
  cases left
  · exact ⟨by simpa [DysonRealCappedFarArcPair.selectArc] using (C.right_data q hq).2.1,by simpa [DysonRealCappedFarArcPair.selectArc] using (C.right_data q hq).2.2⟩
  · exact ⟨by simpa [DysonRealCappedFarArcPair.selectArc] using not_lt_of_ge (C.left_data q hq).2.1.le,
      by simpa [DysonRealCappedFarArcPair.selectArc] using not_lt_of_ge (C.left_data q hq).2.2.le⟩

theorem dyson_normalized_capped_far_point_eq_arm_cases {n : ℕ}
    (x : Fin n → ℝ) {S₁ S₂ : ℝ → ℂ} {GA GB : VerticalGraph} {r₁ r₂ T P cL cR : ℝ}
    (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    {t : ℝ} (ht : 0 < t) (a b : ℝ)
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T) (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T)
    (W : DysonCommonCappedResidueWindow x S₁ S₂ GA GB r₁ r₂ T P cL cR C₁ C₂)
    (lowLeft highLeft reflect : Bool) (p : ℝ × ℝ)
    (hp : p ∈ Icc (if lowLeft then -T-1 else r₂) (if lowLeft then -r₂ else T+1) ×ˢ
      Icc (if highLeft then -T-1 else r₁) (if highLeft then -r₁ else T+1)) :
    dysonNormalizedFullResidueKernel x GA GB t a b cR cL ((C₂.selectArc lowLeft).path p.1)
      (poleStripReflection reflect ((C₁.selectArc highLeft).path p.2))=
      dysonFarResidueArmKernel t a b lowLeft highLeft ((C₂.selectArc lowLeft).path p.1)
        (poleStripReflection reflect ((C₁.selectArc highLeft).path p.2)) := by
  let z := (C₂.selectArc lowLeft).path p.1
  let w := (C₁.selectArc highLeft).path p.2
  have hRe : (poleStripReflection reflect w).re=w.re := by cases reflect <;> simp [poleStripReflection]
  have hNodes : ∀ i,poleStripReflection reflect w ≠ (x i:ℂ) := by
    intro i he
    cases reflect
    · exact W.nodes₁ highLeft p.2 hp.2 i he
    · have h := congrArg conj he
      apply W.nodes₁ highLeft p.2 hp.2 i
      simpa only [poleStripReflection,↓reduceIte,Complex.conj_conj,Complex.conj_ofReal] using h
  have hLow := capped_far_graph_right_iff C₂ lowLeft p.1 hp.1
  have hHigh := capped_far_graph_right_iff C₁ highLeft p.2 hp.2
  have hAHigh := (reflected_graph_right_iff GA hEvenA reflect w).trans hHigh.2
  have hBHigh := (reflected_graph_right_iff GB hEvenB reflect w).trans hHigh.1
  have hCase := dysonNormalizedFullResidueKernel_eq_arm_cases x GA GB ht a b cR cL z (poleStripReflection reflect w)
    (W.nodes₂ lowLeft p.1 hp.1) hNodes (W.far₂ lowLeft p.1 hp.1).2
    (by rw [hRe];exact (W.far₁ highLeft p.2 hp.2).2)
    (W.far₂ lowLeft p.1 hp.1).1 (by rw [hRe];exact (W.far₁ highLeft p.2 hp.2).1)
    (lowLeft=false) (highLeft=false) hLow.1 hAHigh hLow.2 hBHigh
  cases lowLeft <;> cases highLeft <;> simpa only [dysonFarResidueArmKernel,Bool.false_eq_true,
    Bool.true_eq_false,↓reduceIte] using hCase

theorem dyson_normalized_capped_far_cells_integrable {n : ℕ}
    (x : Fin n → ℝ) {S₁ S₂ : ℝ → ℂ} {GA GB : VerticalGraph} {r₁ r₂ T P cL cR : ℝ}
    (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    {t : ℝ} (ht : 0 < t) (a b : ℝ)
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T) (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T)
    (W : DysonCommonCappedResidueWindow x S₁ S₂ GA GB r₁ r₂ T P cL cR C₁ C₂)
    (lowLeft highLeft reflect : Bool) :
    IntegrableOn (dysonNativeProductKernel (C₂.selectArc lowLeft)
      (if reflect then (C₁.selectArc highLeft).conjugate else C₁.selectArc highLeft)
      (dysonNormalizedFullResidueKernel x GA GB t a b cR cL))
      (Icc (if lowLeft then -T-1 else r₂) (if lowLeft then -r₂ else T+1) ×ˢ
        Icc (if highLeft then -T-1 else r₁) (if highLeft then -r₁ else T+1)) (volume.prod volume) := by
  let E := Icc (if lowLeft then -T-1 else r₂) (if lowLeft then -r₂ else T+1) ×ˢ
    Icc (if highLeft then -T-1 else r₁) (if highLeft then -r₁ else T+1)
  have hCoef : (((b-a)/t:ℝ):ℂ)= -(((a-b)/t:ℝ):ℂ) := by push_cast;ring
  have hModel : IntegrableOn (dysonNativeProductKernel (C₂.selectArc lowLeft)
      (if reflect then (C₁.selectArc highLeft).conjugate else C₁.selectArc highLeft)
      (dysonFarResidueArmKernel t a b lowLeft highLeft)) E (volume.prod volume) := by
    have hBase := dyson_capped_far_rectangles_joint_integrable C₁ C₂ ((a-b)/t)
    have hZero {α β c d : ℝ} (U : DysonContourArc α β) (V : DysonContourArc c d) :
        dysonNativeProductKernel U V (fun _ _ => (0:ℂ))=(fun _ => 0) := by
      funext p
      simp only [dysonNativeProductKernel,mul_zero]
    cases lowLeft <;> cases highLeft
    · simp only [dysonFarResidueArmKernel,Bool.false_eq_true,↓reduceIte,hZero]
      exact integrableOn_zero
    · simpa only [E,dysonFarResidueArmKernel,DysonRealCappedFarArcPair.selectArc,Bool.false_eq_true,
        Bool.true_eq_false,↓reduceIte,hCoef] using hBase.2 reflect
    · simpa only [E,dysonFarResidueArmKernel,DysonRealCappedFarArcPair.selectArc,Bool.false_eq_true,
        Bool.true_eq_false,↓reduceIte] using hBase.1 reflect
    · simp only [dysonFarResidueArmKernel,↓reduceIte,hZero]
      exact integrableOn_zero
  apply hModel.congr
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  have h := dyson_normalized_capped_far_point_eq_arm_cases x hEvenA hEvenB ht a b C₁ C₂ W lowLeft highLeft reflect p hp
  unfold dysonNativeProductKernel
  have hMul := congrArg (fun z => (C₂.selectArc lowLeft).velocity p.1*
    (if reflect then conj ((C₁.selectArc highLeft).velocity p.2) else (C₁.selectArc highLeft).velocity p.2)*z) h.symm
  cases reflect <;> simpa only [poleStripReflection,Bool.false_eq_true,↓reduceIte,DysonContourArc.conjugate] using hMul

theorem DysonContourArc.double_integral_congr_on_rectangle
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (U : DysonContourArc a b) (V : DysonContourArc c d)
    (F H : ℂ → ℂ → ℂ)
    (hEq : ∀ r ∈ Icc a b,∀ s ∈ Icc c d,F (U.path r) (V.path s)=H (U.path r) (V.path s)) :
    U.integral (fun z => V.integral (F z))=U.integral (fun z => V.integral (H z)) := by
  unfold DysonContourArc.integral
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hab] at hr
  change U.velocity r*(∫ s in c..d,V.velocity s*F (U.path r) (V.path s))=
    U.velocity r*(∫ s in c..d,V.velocity s*H (U.path r) (V.path s))
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hcd] at hs
  change V.velocity s*F (U.path r) (V.path s)=V.velocity s*H (U.path r) (V.path s)
  rw [hEq r hr s hs]

theorem dyson_normalized_capped_far_integral_eq_model {n : ℕ}
    (x : Fin n → ℝ) {S₁ S₂ : ℝ → ℂ} {GA GB : VerticalGraph} {r₁ r₂ T P cL cR : ℝ}
    (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    {t : ℝ} (ht : 0 < t) (a b : ℝ)
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T) (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T)
    (W : DysonCommonCappedResidueWindow x S₁ S₂ GA GB r₁ r₂ T P cL cR C₁ C₂)
    (lowLeft highLeft reflect : Bool) :
    (C₂.selectArc lowLeft).integral (fun z =>
      (if reflect then (C₁.selectArc highLeft).conjugate else C₁.selectArc highLeft).integral
        (dysonNormalizedFullResidueKernel x GA GB t a b cR cL z))=
    (C₂.selectArc lowLeft).integral (fun z =>
      (if reflect then (C₁.selectArc highLeft).conjugate else C₁.selectArc highLeft).integral
        (dysonFarResidueArmKernel t a b lowLeft highLeft z)) := by
  have hLow : (if lowLeft then -T-1 else r₂) ≤ (if lowLeft then -r₂ else T+1) := by
    cases lowLeft <;> simp only [Bool.false_eq_true,↓reduceIte] <;> linarith only [C₂.order]
  have hHigh : (if highLeft then -T-1 else r₁) ≤ (if highLeft then -r₁ else T+1) := by
    cases highLeft <;> simp only [Bool.false_eq_true,↓reduceIte] <;> linarith only [C₁.order]
  apply DysonContourArc.double_integral_congr_on_rectangle hLow hHigh
  intro r hr s hs
  have h := dyson_normalized_capped_far_point_eq_arm_cases x hEvenA hEvenB ht a b C₁ C₂ W lowLeft highLeft reflect (r,s) ⟨hr,hs⟩
  cases reflect <;> simpa only [poleStripReflection,Bool.false_eq_true,↓reduceIte,DysonContourArc.conjugate] using h

end
end AggarwalHuang
