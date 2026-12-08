import AggarwalHuang.AffineIntervalNativeMass
import AggarwalHuang.DysonContourSubarcs

/-! # True absolute kernel mass transfers to an arc from its affine path formula -/
namespace AggarwalHuang
open Complex Set MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 1600000

theorem DysonContourArc.integrable_and_mass_eq_of_affine_path
    {a b c d : ℝ} (hab : a ≠ b) (hcd : c < d) (U : DysonContourArc c d)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hPath : ∀ q ∈ Icc c d,U.path q=S (affineIntervalParameter a b c d q))
    (F : ℂ → ℂ) (hF : IntervalIntegrable (fun y => deriv S y*F (S y)) volume a b) :
    IntervalIntegrable (fun q => U.velocity q*F (U.path q)) volume c d ∧
      (∫ q in c..d,‖U.velocity q*F (U.path q)‖)=
        ∫ y in min a b..max a b,‖deriv S y*F (S y)‖ := by
  let V := orientedAffineDysonContourArc S hS hSD a b c d hcd
  let k := (b-a)/(d-c)
  let J := fun y => deriv S y*F (S y)
  have hPath' : EqOn V.path U.path (Icc c d) := fun q hq => (hPath q hq).symm
  have hNoEnd : ∀ᵐ q : ℝ ∂volume,q ≠ d := ae_iff.mpr (by simp)
  have hAE : (fun q => U.velocity q*F (U.path q)) =ᵐ[volume.restrict (Set.uIoc c d)]
      (fun q => (k:ℂ)*J (affineIntervalParameter a b c d q)) := by
    filter_upwards [ae_restrict_of_ae hNoEnd,ae_restrict_mem measurableSet_uIoc] with q hqNe hq
    rw [uIoc_of_le hcd.le] at hq
    have hqC : q ∈ Icc c d := ⟨hq.1.le,hq.2⟩
    have hqI : q ∈ Ioo c d := ⟨hq.1,lt_of_le_of_ne hq.2 hqNe⟩
    have hVel := U.velocity_eq_of_path_eqOn V hPath' hqI
    rw [←hVel,←hPath' hqC]
    change (((b-a)/(d-c):ℝ):ℂ)*deriv S (affineIntervalParameter a b c d q)*
      F (S (affineIntervalParameter a b c d q))=(k:ℂ)*J (affineIntervalParameter a b c d q)
    dsimp only [k,J]
    ring
  have hI := intervalIntegrable_affineInterval_native_pullback hab hcd J hF
  refine ⟨hI.congr_ae hAE.symm,?_⟩
  rw [intervalIntegral.integral_of_le hcd.le]
  have hAENorm := hAE.mono (fun _ h => congrArg norm h)
  rw [uIoc_of_le hcd.le] at hAENorm
  rw [integral_congr_ae hAENorm,←intervalIntegral.integral_of_le hcd.le]
  exact integral_norm_affineInterval_native_pullback hab hcd J

end
end AggarwalHuang
