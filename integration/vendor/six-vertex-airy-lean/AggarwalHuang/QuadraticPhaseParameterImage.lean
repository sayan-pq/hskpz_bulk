import AggarwalHuang.DysonSignedRadialCurve
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The positive phase interval is the exact image of either signed physical interval -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

def morseSignedOpenInterval (R : ℝ) (e : Bool) : Set ℝ := if e then Ioo 0 R else Ioo (-R) 0

theorem measurableSet_morseSignedOpenInterval (R : ℝ) (e : Bool) :
    MeasurableSet (morseSignedOpenInterval R e) := by cases e <;> exact measurableSet_Ioo

theorem injOn_dysonRadialPhaseParameter_signed {κ R : ℝ} (hκ : 0 < κ) (e : Bool) :
    InjOn (dysonRadialPhaseParameter κ) (morseSignedOpenInterval R e) := by
  intro a ha b hb he
  have hSq : a^2=b^2 := by
    apply (mul_left_cancel₀ hκ.ne')
    dsimp only [dysonRadialPhaseParameter] at he
    linarith only [he]
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hSq with h|h
  · exact h
  · cases e
    · change a ∈ Ioo (-R) 0 at ha
      change b ∈ Ioo (-R) 0 at hb
      linarith only [h,ha.2,hb.2]
    · change a ∈ Ioo 0 R at ha
      change b ∈ Ioo 0 R at hb
      linarith only [h,ha.1,hb.1]

theorem image_dysonRadialPhaseParameter_positive {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    dysonRadialPhaseParameter κ '' Ioo 0 R=Ioo 0 (κ*R^2/2) := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨dysonRadialPhaseParameter_pos hκ hp.1.ne',?_⟩
    have hSq : p^2 < R^2 := (sq_lt_sq₀ hp.1.le hR.le).mpr hp.2
    have h := mul_lt_mul_of_pos_left hSq hκ
    dsimp only [dysonRadialPhaseParameter]
    linarith only [h]
  · intro hq
    let p := Real.sqrt (2*q/κ)
    have hArg : 0 < 2*q/κ := div_pos (mul_pos (by norm_num) hq.1) hκ
    have hp : 0 < p := Real.sqrt_pos.mpr hArg
    have hSq : p^2=2*q/κ := Real.sq_sqrt hArg.le
    have hParam : dysonRadialPhaseParameter κ p=q := by
      dsimp only [dysonRadialPhaseParameter]
      rw [hSq]
      field_simp
    have hMul : κ*p^2=2*q := by rw [hSq];field_simp
    have hLt : p^2 < R^2 := by
      apply (mul_lt_mul_iff_left₀ hκ).mp
      linarith only [hMul,hq.2]
    exact ⟨p,⟨hp,(sq_lt_sq₀ hp.le hR.le).mp hLt⟩,hParam⟩

theorem image_dysonRadialPhaseParameter_signed {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (e : Bool) :
    dysonRadialPhaseParameter κ '' morseSignedOpenInterval R e=Ioo 0 (κ*R^2/2) := by
  cases e
  · change dysonRadialPhaseParameter κ '' Ioo (-R) 0=Ioo 0 (κ*R^2/2)
    rw [←image_dysonRadialPhaseParameter_positive hκ hR]
    ext q
    constructor <;> rintro ⟨p,hp,rfl⟩
    · exact ⟨-p,⟨by linarith only [hp.2],by linarith only [hp.1]⟩,by simp [dysonRadialPhaseParameter]⟩
    · exact ⟨-p,⟨by linarith only [hp.2],by linarith only [hp.1]⟩,by simp [dysonRadialPhaseParameter]⟩
  · exact image_dysonRadialPhaseParameter_positive hκ hR

section
variable {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]

theorem quadraticPhase_integrableOn_iff {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (e : Bool) (F : ℝ → 𝔼) :
    IntegrableOn F (Ioo 0 (κ*R^2/2)) ↔
      IntegrableOn (fun p => |κ*p| • F (dysonRadialPhaseParameter κ p)) (morseSignedOpenInterval R e) := by
  rw [←image_dysonRadialPhaseParameter_signed hκ hR e]
  exact integrableOn_image_iff_integrableOn_abs_deriv_smul (measurableSet_morseSignedOpenInterval R e)
    (fun p _ => (hasDerivAt_dysonRadialPhaseParameter κ p).hasDerivWithinAt)
    (injOn_dysonRadialPhaseParameter_signed hκ e) F

theorem quadraticPhase_integral_eq {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (e : Bool) (F : ℝ → 𝔼) :
    (∫ q in Ioo 0 (κ*R^2/2),F q)=
      ∫ p in morseSignedOpenInterval R e,|κ*p| • F (dysonRadialPhaseParameter κ p) := by
  rw [←image_dysonRadialPhaseParameter_signed hκ hR e]
  exact integral_image_eq_integral_abs_deriv_smul (measurableSet_morseSignedOpenInterval R e)
    (fun p _ => (hasDerivAt_dysonRadialPhaseParameter κ p).hasDerivWithinAt)
    (injOn_dysonRadialPhaseParameter_signed hκ e) F

end
end
end AggarwalHuang
