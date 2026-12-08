import AggarwalHuang.DysonCappedLeftCoreExteriorBranchCorrectionBound
import AggarwalHuang.NativeCoreFarEndpointLogBounds
import AggarwalHuang.DysonRadialCutoffEndpointLogData
import AggarwalHuang.DysonRadialCoreEndpointLogRate

/-! # All fixed cutoff logarithms in the actual capped left core interaction have source bounds -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 3200000

theorem DysonDescentGraphPhaseData.capped_left_core_fixed_endpoint_log_bounds
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (A : ℝ) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S)) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwnCut : ∀ p,(D.graph.path (S p).im).re<(S p).re ↔ 0 < p)
    :
    let r := dysonResidueRadialCutoff x u v P
    let U := c1DysonContourArc S hS hSD (-r) r
    ∀ᶠ T : ℝ in atTop,∀ (G : VerticalGraph) (C : DysonRealCappedFarArcPair S G D.graph r T),
      ∀ c : ℝ,u+4*r<c → (∀ q ∈ Icc (-T-1) (-r),(C.leftArc.path q).re<c) →
        NativeCoreFarEndpointLogBounds U C.leftArc
          (fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z)
          ((10^31:ℝ)*(Real.log P)^5+1) (4000000*Real.log P) := by
  intro r U
  let H := dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph
  have hShift : |dysonGraphEdge t x u v-dysonGraphEdge t x u v| ≤ (10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero]
    positivity
  let Data (i : Bool) := dyson_radial_cutoff_endpoint_log_data_of_source x ht hv hv hMass hMass
    k k hBand hBand hP hN hT hInv hA hAP hX hE hE hShift S S hUpper hPhase
    hS.continuous hZero hUpper hPhase i true
  have hFar (i e j : Bool) := dyson_descentGraph_endpointLog_capped_far_integrable_of_source_data_fixed
    x ht hv hv hMass hMass k k hBand hBand hP hN hT hInv hA hAP hX hE hE hShift D
    S hS hSD hZero hUpper hPhase true (S (if i then -r else r)) (Data i)
    (dysonGraphEdge t x u v) (Or.inl rfl) e j false
  have hAll := Filter.eventually_all.mpr fun i : Bool => Filter.eventually_all.mpr fun e : Bool =>
    Filter.eventually_all.mpr fun j : Bool => hFar i e j
  filter_upwards [hAll] with T hAll
  intro G C c hc hExterior
  let Q := fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z
  have hOrder : -T-1 ≤ -r := by linarith only [C.order]
  have hQH (q : ℝ) (hq : q ∈ Icc (-T-1) (-r)) (e : Bool) :
      Q (dysonConjugateIf e (C.leftArc.path q))=H (dysonConjugateIf e (C.leftArc.path q)) := by
    apply (dysonGraphCountIntegrand_eq_verticalKernel_of_left x ht (dysonGraphEdge t x u v) c D.graph
      D.bounded_re D.velocity_measurable D.velocity_bound _ _).symm
    · rw [D.graph_re_conjugateIf,re_dysonConjugateIf]
      exact (C.left_data q hq).2.2
    · rw [re_dysonConjugateIf]
      exact hExterior q hq
  have hFarQ (e i j : Bool) :
      IntervalIntegrable (fun q => (if e then C.leftArc.conjugate else C.leftArc).velocity q*
        (Q ((if e then C.leftArc.conjugate else C.leftArc).path q)*
          Complex.log ((if e then C.leftArc.conjugate else C.leftArc).path q-dysonConjugateIf j (U.path (if i then -r else r))))) volume (-T-1) (-r) ∧
      (∫ q in (-T-1)..(-r),‖(if e then C.leftArc.conjugate else C.leftArc).velocity q*
        (Q ((if e then C.leftArc.conjugate else C.leftArc).path q)*
          Complex.log ((if e then C.leftArc.conjugate else C.leftArc).path q-dysonConjugateIf j (U.path (if i then -r else r))))‖) ≤
        (10^31:ℝ)*(Real.log P)^5+1 := by
    let F := fun q => (if e then C.leftArc.conjugate else C.leftArc).velocity q*
      (Q ((if e then C.leftArc.conjugate else C.leftArc).path q)*
        Complex.log ((if e then C.leftArc.conjugate else C.leftArc).path q-dysonConjugateIf j (U.path (if i then -r else r))))
    have hSource := hAll i e j G D.graph C
    have hEq (q : ℝ) (hq : q ∈ Set.uIcc (-T-1) (-r)) :
        F q=cappedFarEndpointLogNativeKernel C H (S (if i then -r else r)) true e j false q := by
      rw [uIcc_of_le hOrder] at hq
      have hH := hQH q hq e
      cases e <;> dsimp only [F,cappedFarEndpointLogNativeKernel,cappedFarSignedKernel,
        DysonRealCappedFarArcPair.selectArc,dysonConjugateIf,Bool.false_eq_true] at hH ⊢
      all_goals simp only [Bool.false_eq_true,↓reduceIte] at hH ⊢
      all_goals try dsimp only [DysonContourArc.conjugate]
      all_goals rw [hH];rfl
    refine ⟨hSource.1.congr (fun q hq => (hEq q (uIoc_subset_uIcc hq)).symm),?_⟩
    calc
      _ = ∫ q in (-T-1)..(-r),‖cappedFarEndpointLogNativeKernel C H (S (if i then -r else r)) true e j false q‖ :=
        intervalIntegral.integral_congr (fun q hq => congrArg norm (hEq q hq))
      _ ≤ _ := hSource.2
  have hCore (e j : Bool) := D.radial_core_count_endpoint_log_mass_le_commonCap k hBand hP
    S hS hSD hZero hUpper hPhase hOwnCut hc hN hT hInv true e j
  refine ⟨(fun e i j => (hFarQ e i j).1),(fun e i j => (hFarQ e i j).2),?_,?_⟩
  · intro e j
    have h := (hCore e j).1
    cases e <;> cases j <;> simpa only [U,Q,c1DysonContourArc,DysonContourArc.conjugate,
      dysonConjugateIf,Bool.false_eq_true,if_false,if_true,C.left_end,mul_assoc] using h
  · intro e j
    have h := (hCore e j).2.1
    cases e <;> cases j <;> simpa only [U,Q,c1DysonContourArc,DysonContourArc.conjugate,
      dysonConjugateIf,Bool.false_eq_true,if_false,if_true,C.left_end,mul_assoc] using h

theorem DysonDescentGraphPhaseData.capped_left_core_fixed_endpoint_log_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (A : ℝ) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S)) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwnCut : ∀ p,(D.graph.path (S p).im).re<(S p).re ↔ 0 < p)
    :
    let r := dysonResidueRadialCutoff x u v P
    let U := c1DysonContourArc S hS hSD (-r) r
    ∀ᶠ T : ℝ in atTop,∀ (G : VerticalGraph) (C : DysonRealCappedFarArcPair S G D.graph r T),
      ∀ c : ℝ,u+4*r<c → (∀ q ∈ Icc (-T-1) (-r),(C.leftArc.path q).re<c) →
        ‖nativeCoreFarFixedEndpointLogPair U C.leftArc
          (fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z)‖ ≤
          8*((10^31:ℝ)*(Real.log P)^5+1)+4*(4000000*Real.log P) := by
  intro r U
  have hr : 0 < r := (dysonResidueRadialCutoff_properties x u hv
    (by linarith only [hP] : 0 < P)).1
  have hSource := D.capped_left_core_fixed_endpoint_log_bounds k hBand hP A hN hT hInv hA hAP hX hE
    S hS hSD hZero hUpper hPhase hOwnCut
  filter_upwards [hSource] with T hSource
  intro G C c hc hExterior
  exact (hSource G C c hc hExterior).norm_le (by linarith only [hr]) (by linarith only [C.order])

end
end AggarwalHuang
