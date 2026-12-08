import AggarwalHuang.DysonJoinedArc
import AggarwalHuang.PositiveCurveExtension
import AggarwalHuang.DysonPhaseMorseRay

/-!
# A signed radial parameter joins the two global phase branches
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

def dysonRadialPhaseParameter (h r : ℝ) : ℝ := h*r^2/2

def dysonSignedRadialCurve (W Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ) (h r : ℝ) : ℂ :=
  joinedContourPath 0
    (fun r => positiveCurveExtension Z s (dysonRadialPhaseParameter h r))
    (fun r => positiveCurveExtension W s (dysonRadialPhaseParameter h r)) r

@[simp] theorem dysonSignedRadialCurve_zero (W Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ) (h : ℝ) :
    dysonSignedRadialCurve W Z s h 0=s := by
  simp only [dysonSignedRadialCurve,joinedContourPath,le_refl,if_true,
    dysonRadialPhaseParameter,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_div,positiveCurveExtension_zero]

theorem hasDerivAt_dysonRadialPhaseParameter (h r : ℝ) :
    HasDerivAt (dysonRadialPhaseParameter h) (h*r) r := by
  have hd := (((hasDerivAt_id r).pow 2).const_mul h).div_const 2
  convert hd using 1
  · rfl
  · simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    ring

theorem dysonRadialPhaseParameter_pos {h r : ℝ} (hh : 0 < h) (hr : r ≠ 0) :
    0 < dysonRadialPhaseParameter h r := div_pos (mul_pos hh (sq_pos_of_ne_zero hr)) (by norm_num)

theorem dysonSignedRadialCurve_upper (W Z : C(Ioi (0:ℝ),ℂ)) {s : ℂ} (hs : 0 < s.im)
    {h : ℝ} (hh : 0 < h) (hW : ∀ q,0 < (W q).im) (hZ : ∀ q,0 < (Z q).im) (r : ℝ) :
    0 < (dysonSignedRadialCurve W Z s h r).im := by
  by_cases hr : r=0
  · simpa only [hr,dysonSignedRadialCurve_zero] using hs
  · have hQ := dysonRadialPhaseParameter_pos hh hr
    by_cases hLe : r ≤ 0
    · rw [dysonSignedRadialCurve,joinedContourPath,if_pos hLe,positiveCurveExtension_of_pos Z s hQ]
      exact hZ _
    · rw [dysonSignedRadialCurve,joinedContourPath,if_neg hLe,positiveCurveExtension_of_pos W s hQ]
      exact hW _

theorem dysonSignedRadialCurve_phase {m : ℕ} (x : Fin (m+1) → ℝ) (t E : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ) {h : ℝ} (hh : 0 < h)
    (hW : ∀ q,finiteDysonPhase t E x (W q)=finiteDysonPhase t E x s+(q.val:ℂ))
    (hZ : ∀ q,finiteDysonPhase t E x (Z q)=finiteDysonPhase t E x s+(q.val:ℂ)) (r : ℝ) :
    finiteDysonPhase t E x (dysonSignedRadialCurve W Z s h r)=
      finiteDysonPhase t E x s+(dysonRadialPhaseParameter h r:ℂ) := by
  by_cases hr : r=0
  · subst r
    simp only [dysonSignedRadialCurve_zero,dysonRadialPhaseParameter,
      zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_div,Complex.ofReal_zero,add_zero]
  · have hQ := dysonRadialPhaseParameter_pos hh hr
    by_cases hLe : r ≤ 0
    · rw [dysonSignedRadialCurve,joinedContourPath,if_pos hLe,positiveCurveExtension_of_pos Z s hQ]
      exact hZ _
    · rw [dysonSignedRadialCurve,joinedContourPath,if_neg hLe,positiveCurveExtension_of_pos W s hQ]
      exact hW _

theorem continuous_dysonSignedRadialCurve (W Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ)
    {h : ℝ} (hh : 0 ≤ h)
    (hW : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s))
    (hZ : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s)) :
    Continuous (dysonSignedRadialCurve W Z s h) := by
  have hQ : Continuous (dysonRadialPhaseParameter h) := by unfold dysonRadialPhaseParameter;fun_prop
  have hNonneg (r : ℝ) : dysonRadialPhaseParameter h r ∈ Ici (0:ℝ) := by
    unfold dysonRadialPhaseParameter
    exact div_nonneg (mul_nonneg hh (sq_nonneg r)) (by norm_num)
  have hLeft := (continuousOn_positiveCurveExtension_Ici Z s hZ).comp_continuous hQ hNonneg
  have hRight := (continuousOn_positiveCurveExtension_Ici W s hW).comp_continuous hQ hNonneg
  apply continuous_joinedContourPath 0 hLeft hRight
  simp only [Function.comp_apply,dysonRadialPhaseParameter,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_div,
    positiveCurveExtension_zero]

theorem dysonSignedRadialCurve_eq_morse_near {h R r : ℝ} (hh : 0 < h) (hR : 0 < R)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ) (G : OpenPartialHomeomorph ℂ ℂ) (d : ℂ)
    (hZero : G.symm 0=s)
    (hWNear : ∀ q (hq : q ∈ Ioo 0 (h*R^2/2)),W ⟨q,hq.1⟩=dysonPhaseMorseRay G d h q)
    (hZNear : ∀ q (hq : q ∈ Ioo 0 (h*R^2/2)),Z ⟨q,hq.1⟩=dysonPhaseMorseRay G (-d) h q)
    (hr : |r| < R) : dysonSignedRadialCurve W Z s h r=G.symm ((r:ℂ)*d) := by
  have hSmall : dysonRadialPhaseParameter h r < h*R^2/2 := by
    have hSq := (sq_lt_sq₀ (abs_nonneg r) hR.le).mpr hr
    rw [sq_abs] at hSq
    have hMul := mul_lt_mul_of_pos_left hSq hh
    dsimp only [dysonRadialPhaseParameter]
    linarith only [hMul]
  have hParam : 2*dysonRadialPhaseParameter h r/h=r^2 := by
    unfold dysonRadialPhaseParameter
    field_simp [hh.ne']
  by_cases hrZero : r=0
  · subst r
    simp only [dysonSignedRadialCurve,joinedContourPath,le_refl,if_true,dysonRadialPhaseParameter,
      zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_div,positiveCurveExtension_zero,Complex.ofReal_zero,zero_mul,hZero]
  · have hPositive := dysonRadialPhaseParameter_pos hh hrZero
    by_cases hrNeg : r ≤ 0
    · rw [dysonSignedRadialCurve,joinedContourPath,if_pos hrNeg,
        positiveCurveExtension_of_pos Z s hPositive,hZNear _ ⟨hPositive,hSmall⟩]
      unfold dysonPhaseMorseRay
      rw [hParam,Real.sqrt_sq_eq_abs,abs_of_nonpos hrNeg]
      congr 1
      push_cast
      ring
    · rw [dysonSignedRadialCurve,joinedContourPath,if_neg hrNeg,
        positiveCurveExtension_of_pos W s hPositive,hWNear _ ⟨hPositive,hSmall⟩]
      unfold dysonPhaseMorseRay
      rw [hParam,Real.sqrt_sq_eq_abs,abs_of_pos (lt_of_not_ge hrNeg)]

end

end AggarwalHuang
