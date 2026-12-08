import AggarwalHuang.DysonNativeNinePieceIntegral
import AggarwalHuang.DysonDoubleEnclosingConjugation

/-! # Genuine upper product integrability supplies both conjugate lower sectors -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

theorem DysonContourArc.integrable_product_conjugates_of_joint_conj
    {a b c d : ℝ} (γ : DysonContourArc a b) (η : DysonContourArc c d)
    (K : ℂ → ℂ → ℂ) (hK : ∀ z w,K (conj z) (conj w)=conj (K z w))
    (hI : Integrable (dysonNativeProductKernel γ η K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    Integrable (dysonNativeProductKernel γ.conjugate η.conjugate K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
  have h := Complex.conjCLE.toContinuousLinearMap.integrable_comp hI
  apply h.congr
  exact ae_of_all _ fun p => by
    change conj (γ.velocity p.1*η.velocity p.2*K (γ.path p.1) (η.path p.2))=
      conj (γ.velocity p.1)*conj (η.velocity p.2)*K (conj (γ.path p.1)) (conj (η.path p.2))
    rw [hK]
    simp only [map_mul]

theorem DysonContourArc.integrable_product_left_conjugate_of_joint_conj
    {a b c d : ℝ} (γ : DysonContourArc a b) (η : DysonContourArc c d)
    (K : ℂ → ℂ → ℂ) (hK : ∀ z w,K (conj z) (conj w)=conj (K z w))
    (hI : Integrable (dysonNativeProductKernel γ η.conjugate K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    Integrable (dysonNativeProductKernel γ.conjugate η K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
  have h := Complex.conjCLE.toContinuousLinearMap.integrable_comp hI
  apply h.congr
  exact ae_of_all _ fun p => by
    change conj (γ.velocity p.1*conj (η.velocity p.2)*K (γ.path p.1) (conj (η.path p.2)))=
      conj (γ.velocity p.1)*η.velocity p.2*K (conj (γ.path p.1)) (η.path p.2)
    have hPoint := hK (γ.path p.1) (conj (η.path p.2))
    simp only [Complex.conj_conj] at hPoint
    rw [hPoint]
    simp only [map_mul,Complex.conj_conj]

theorem DysonEnclosingContour.integral_integral_eq_two_real_sectors_of_upper_product_integrable
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (Γ : DysonEnclosingContour a b) (Δ : DysonEnclosingContour c d)
    (hΓ : Γ.lower=Γ.upper.conjugate) (hΔ : Δ.lower=Δ.upper.conjugate)
    (K : ℂ → ℂ → ℂ) (hK : ∀ z w,K (conj z) (conj w)=conj (K z w))
    (hUU : Integrable (dysonNativeProductKernel Γ.upper Δ.upper K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))))
    (hUL : Integrable (dysonNativeProductKernel Γ.upper Δ.upper.conjugate K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    Γ.integral (fun z => Δ.integral (K z))=
      (((2:ℝ)*((Γ.upper.integral (fun z => Δ.upper.integral (K z))-
        Γ.upper.integral (fun z => Δ.lower.integral (K z)))).re:ℝ):ℂ) := by
  have hLL := Γ.upper.integrable_product_conjugates_of_joint_conj Δ.upper K hK hUU
  have hLU := Γ.upper.integrable_product_left_conjugate_of_joint_conj Δ.upper K hK hUL
  rw [←hΓ,←hΔ] at hLL
  rw [←hΓ] at hLU
  have hUL' := hUL
  rw [←hΔ] at hUL'
  exact Γ.integral_integral_eq_two_real_sectors Δ hΓ hΔ K hK
    (Γ.lower.intervalIntegrable_outer_of_product_integrable hab hcd Δ.lower K hLL)
    (Γ.lower.intervalIntegrable_outer_of_product_integrable hab hcd Δ.upper K hLU)
    (Γ.upper.intervalIntegrable_outer_of_product_integrable hab hcd Δ.lower K hUL')
    (Γ.upper.intervalIntegrable_outer_of_product_integrable hab hcd Δ.upper K hUU)

end
end AggarwalHuang
