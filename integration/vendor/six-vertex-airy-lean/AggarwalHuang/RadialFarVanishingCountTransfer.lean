import AggarwalHuang.RadialFarCountTransfer

/-! # Native vanishing limits transfer for arbitrary families of count factors -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem radial_far_count_phase_vanishing_transfer
    {α : Type*} {l : Filter α} {n : ℕ} (x : Fin n → ℝ)
    {t κ R Q : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hR : 0 < R) (hScale : κ*R^2/2=Q)
    (b : ℝ) (offset : ℂ) (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t b x (S r)=offset+((κ*r^2/2:ℝ):ℂ))
    (V : C(Ioi (0:ℝ),ℂ)) (s : ℂ) (left : Bool)
    (hAgree : ∀ r ∈ radialFarArm R left,
      positiveCurveExtension V s (dysonRadialPhaseParameter κ r)=S r)
    (H : α → ℂ → ℂ) (f : Bool)
    (hI : ∀ᶠ q in l,IntegrableOn (radialFarCountPhaseKernel x t b V s (H q) f) (Ioi Q) volume)
    (hMass : Tendsto (fun q => ∫ r in Ioi Q,‖radialFarCountPhaseKernel x t b V s (H q) f r‖) l (𝓝 0)) :
    (∀ᶠ q in l,IntegrableOn (radialFarCountNativeKernel S (H q) f) (radialFarArm R left) volume) ∧
    Tendsto (fun q => ∫ r in radialFarArm R left,‖radialFarCountNativeKernel S (H q) f r‖) l (𝓝 0) ∧
    Tendsto (fun q => ∫ r in radialFarArm R left,radialFarCountNativeKernel S (H q) f r) l (𝓝 0) := by
  have hTransfer : ∀ᶠ q in l,
      IntegrableOn (radialFarCountNativeKernel S (H q) f) (radialFarArm R left) volume ∧
      (∫ r in radialFarArm R left,‖radialFarCountNativeKernel S (H q) f r‖)=
        ∫ r in Ioi Q,‖radialFarCountPhaseKernel x t b V s (H q) f r‖ :=
    hI.mono fun q hq => radial_far_count_phase_transfer x ht hκ hR hScale b offset S hDiff hUpper hPhase
      V s left hAgree (H q) f hq
  have hNativeMass : Tendsto (fun q => ∫ r in radialFarArm R left,
      ‖radialFarCountNativeKernel S (H q) f r‖) l (𝓝 0) := by
    apply hMass.congr'
    exact hTransfer.mono fun _ h => h.2.symm
  exact ⟨hTransfer.mono fun _ h => h.1,hNativeMass,squeeze_zero_norm'
    (Eventually.of_forall fun q => norm_integral_le_integral_norm
      (radialFarCountNativeKernel S (H q) f)) hNativeMass⟩

theorem dyson_radialFarArmPhaseBranch_source_properties {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (hv : 0 < v)
    (S : ℝ → ℂ) (hS : Continuous S) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) (left : Bool) :
    let V := radialFarArmPhaseBranch S hS ‖dysonSaddleHessian x u v‖ left
    (∀ q,0 < (V q).im) ∧
      (∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (V q)=
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)) ∧
      Tendsto V (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)) := by
  intro V
  have hV : (∀ q,0 < (V q).im) ∧
      (∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (V q)=
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)) := by
    cases left
    · exact dysonRadialPhaseBranch_properties x hv S hS hUpper hPhase
    · have hNegPhase (r : ℝ) : finiteDysonPhase t (dysonGraphEdge t x u v) x (S (-r))=
          finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
            ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ) := by simpa only [neg_sq] using hPhase (-r)
      exact dysonRadialPhaseBranch_properties x hv (fun r => S (-r))
        (hS.comp continuous_neg) (fun r => hUpper (-r)) hNegPhase
  refine ⟨hV.1,hV.2,?_⟩
  cases left
  · simpa only [V, radialFarArmPhaseBranch, Bool.false_eq_true, if_false, hZero] using dysonRadialPhaseBranch_endpoint S hS ‖dysonSaddleHessian x u v‖
  · simpa only [V, radialFarArmPhaseBranch, ↓reduceIte, neg_zero,hZero] using dysonRadialPhaseBranch_endpoint (fun r => S (-r))
      (hS.comp continuous_neg) ‖dysonSaddleHessian x u v‖

end
end AggarwalHuang
