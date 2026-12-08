import AggarwalHuang.DysonCappedLeftCoreReflectedDefectBound
import AggarwalHuang.DysonArcWeightedMeasurableMultiplier
import AggarwalHuang.DysonGraphEndpointLogCappedFarIntegral

/-! # A source-derived native mass bound for the core defect on its true capped left arm -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2800000

theorem DysonDescentGraphPhaseData.capped_left_core_count_defect_mass_bound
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
    (hLeft : Tendsto (fun p => (S p).re) atBot atBot) :
    let r := dysonResidueRadialCutoff x u v P
    let U := c1DysonContourArc S hS hSD (-r) r
    let H := dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph
    ∀ᶠ T : ℝ in atTop,∀ (GA GB : VerticalGraph) (C : DysonRealCappedFarArcPair S GA GB r T),∀ e : Bool,
      IntervalIntegrable (cappedFarSignedKernel C true e (fun z => H z*nativeReflectedSimplePoleLogDefect U z))
        volume (-T-1) (-r) ∧
      (∫ q in (-T-1)..(-r),‖cappedFarSignedKernel C true e (fun z => H z*nativeReflectedSimplePoleLogDefect U z) q‖) ≤
        32*((8*10^25:ℝ)*(Real.log P)^4+1) := by
  intro r U H
  have hr : 0 < r := (dysonResidueRadialCutoff_properties x u hv
    (by linarith only [hP] : 0 < P)).1
  have hShift : |dysonGraphEdge t x u v-dysonGraphEdge t x u v| ≤ (10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero]
    positivity
  have hBare (e : Bool) := dyson_descentGraph_count_capped_far_integrable_of_source x ht hv hv hMass hMass
    k k hBand hBand hP hN hT hInv hA hAP hX hE hE hShift D S hS hSD hZero hUpper hPhase
    true (dysonGraphEdge t x u v) (Or.inl rfl) e
  have hAll := Filter.eventually_all.mpr hBare
  have hRemote := (hLeft.comp tendsto_neg_atTop_atBot).eventually (eventually_lt_atBot (u-4*r))
  have hF : Measurable (nativeReflectedSimplePoleLogDefect U) :=
    measurable_nativeReflectedSimplePoleLogDefect (by linarith only [hr]) U
  filter_upwards [hAll,hRemote] with T hAll hRemote
  intro GA GB C e
  have hB := hAll e GA GB C
  let V : DysonContourArc (-T-1) (-r) := if e then C.leftArc.conjugate else C.leftArc
  have hB' : IntervalIntegrable (fun q => V.velocity q*H (V.path q)) volume (-T-1) (-r) ∧
      (∫ q in (-T-1)..(-r),‖V.velocity q*H (V.path q)‖) ≤ (8*10^25:ℝ)*(Real.log P)^4+1 := by
    cases e <;> simpa only [V,H,cappedFarSignedKernel,DysonRealCappedFarArcPair.selectArc,
      dysonConjugateIf,Bool.false_eq_true,if_false,if_true,DysonContourArc.conjugate] using! hB
  have hBound (q : ℝ) (hq : q ∈ Ioo (-T-1) (-r)) :
      ‖nativeReflectedSimplePoleLogDefect U (V.path q)‖ ≤ 32 := by
    have h := D.capped_left_core_reflected_defect_bound k hBand hP S hS hSD hZero hUpper hPhase hOwnCut
      T GA GB C hRemote q ⟨hq.1.le,hq.2.le⟩ hq.2 e
    have heq : V.path q=dysonConjugateIf e (C.leftArc.path q) := by cases e <;> rfl
    rw [←heq] at h
    exact h.trans (by linarith only [Real.pi_lt_four])
  have hWeighted := V.native_mass_mul_measurable_bound (by linarith only [C.order]) H _ hF hB'.1 hBound
  have hFinal := hWeighted.2.trans (mul_le_mul_of_nonneg_left hB'.2 (by norm_num : (0:ℝ)≤32))
  have hResult : IntervalIntegrable (fun q => V.velocity q*(H (V.path q)*nativeReflectedSimplePoleLogDefect U (V.path q))) volume (-T-1) (-r) ∧
      (∫ q in (-T-1)..(-r),‖V.velocity q*(H (V.path q)*nativeReflectedSimplePoleLogDefect U (V.path q))‖) ≤
        32*((8*10^25:ℝ)*(Real.log P)^4+1) := ⟨hWeighted.1,hFinal⟩
  cases e <;> simpa only [V,cappedFarSignedKernel,DysonRealCappedFarArcPair.selectArc,
    dysonConjugateIf,Bool.false_eq_true,if_false,if_true,DysonContourArc.conjugate] using! hResult

end
end AggarwalHuang
