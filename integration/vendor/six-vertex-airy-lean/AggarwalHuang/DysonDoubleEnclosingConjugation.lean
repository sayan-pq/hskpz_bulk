import AggarwalHuang.DysonEnclosingProductFubini
import AggarwalHuang.DysonNativeEnclosingTransfer

/-! # Two real sectors of a pair of conjugation-symmetric enclosing contours -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

set_option maxHeartbeats 700000

theorem DysonContourArc.integral_integral_conjugate_of_joint_conj {a b c d : ℝ}
    (γ : DysonContourArc a b) (δ : DysonContourArc c d) (K : ℂ → ℂ → ℂ)
    (hK : ∀ z w,K (conj z) (conj w)=conj (K z w)) :
    γ.conjugate.integral (fun z => δ.conjugate.integral (fun w => K z w))=
      conj (γ.integral (fun z => δ.integral (fun w => K z w))) := by
  rw [γ.integral_conjugate_eq]
  have hEq : (fun z => conj (δ.conjugate.integral (fun w => K (conj z) w)))=
      (fun z => δ.integral (fun w => K z w)) := by
    funext z
    rw [δ.integral_conjugate_eq,Complex.conj_conj]
    apply congrArg δ.integral
    funext w
    rw [hK z w,Complex.conj_conj]
  rw [hEq]

theorem DysonContourArc.integral_integral_left_conjugate_of_joint_conj {a b c d : ℝ}
    (γ : DysonContourArc a b) (δ : DysonContourArc c d) (K : ℂ → ℂ → ℂ)
    (hK : ∀ z w,K (conj z) (conj w)=conj (K z w)) :
    γ.conjugate.integral (fun z => δ.integral (fun w => K z w))=
      conj (γ.integral (fun z => δ.conjugate.integral (fun w => K z w))) := by
  rw [γ.integral_conjugate_eq]
  have hEq : (fun z => conj (δ.integral (fun w => K (conj z) w)))=
      (fun z => δ.conjugate.integral (fun w => K z w)) := by
    funext z
    rw [δ.integral_conjugate_eq]
    apply congrArg conj
    apply congrArg δ.integral
    funext w
    have h := hK (conj z) w
    simp only [Complex.conj_conj] at h
    rw [h,Complex.conj_conj]
  rw [hEq]

theorem DysonEnclosingContour.integral_integral_eq_two_real_sectors {a b c d : ℝ}
    (Γ : DysonEnclosingContour a b) (Δ : DysonEnclosingContour c d)
    (hΓ : Γ.lower=Γ.upper.conjugate) (hΔ : Δ.lower=Δ.upper.conjugate) (K : ℂ → ℂ → ℂ)
    (hK : ∀ z w,K (conj z) (conj w)=conj (K z w))
    (hLL : IntervalIntegrable (fun r => Γ.lower.velocity r*Δ.lower.integral (fun w => K (Γ.lower.path r) w)) volume a b)
    (hLU : IntervalIntegrable (fun r => Γ.lower.velocity r*Δ.upper.integral (fun w => K (Γ.lower.path r) w)) volume a b)
    (hUL : IntervalIntegrable (fun r => Γ.upper.velocity r*Δ.lower.integral (fun w => K (Γ.upper.path r) w)) volume a b)
    (hUU : IntervalIntegrable (fun r => Γ.upper.velocity r*Δ.upper.integral (fun w => K (Γ.upper.path r) w)) volume a b) :
    Γ.integral (fun z => Δ.integral (fun w => K z w))=
      ((2*(Γ.upper.integral (fun z => Δ.upper.integral (fun w => K z w))-
        Γ.upper.integral (fun z => Δ.lower.integral (fun w => K z w))).re:ℝ):ℂ) := by
  have hBoth : Γ.lower.integral (fun z => Δ.lower.integral (fun w => K z w))=
      conj (Γ.upper.integral (fun z => Δ.upper.integral (fun w => K z w))) := by
    rw [hΓ,hΔ]
    exact Γ.upper.integral_integral_conjugate_of_joint_conj Δ.upper K hK
  have hCross : Γ.lower.integral (fun z => Δ.upper.integral (fun w => K z w))=
      conj (Γ.upper.integral (fun z => Δ.lower.integral (fun w => K z w))) := by
    rw [hΓ,hΔ]
    exact Γ.upper.integral_integral_left_conjugate_of_joint_conj Δ.upper K hK
  rw [Γ.integral_integral_expand Δ K hLL hLU hUL hUU,hBoth,hCross]
  calc
    _ = (Γ.upper.integral (fun z => Δ.upper.integral (fun w => K z w))-
          Γ.upper.integral (fun z => Δ.lower.integral (fun w => K z w)))+
        conj (Γ.upper.integral (fun z => Δ.upper.integral (fun w => K z w))-
          Γ.upper.integral (fun z => Δ.lower.integral (fun w => K z w))) := by rw [map_sub];ring
    _ = _ := by rw [Complex.add_conj]

end
end AggarwalHuang
