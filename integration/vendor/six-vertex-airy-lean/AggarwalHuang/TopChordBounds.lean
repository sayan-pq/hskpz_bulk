import AggarwalHuang.ExteriorOnScale
import AggarwalHuang.TopBridgeComparison

/-!
# Deterministic chord bounds in the three-point estimate

The endpoint errors and change in parabolic height are estimated in
units of `A² ε r²`, where `r = k^(1/3)`.
-/

namespace AggarwalHuang

open Set SixVertexJams.Brownian SixVertexJams.LineEnsemble

noncomputable section

def parabolicHeight (t : ℝ) : ℝ := -t^2 / Real.sqrt 2

def shiftedParabolicPath (b : ℝ) : SixVertexJams.Probe.ContinuousPath :=
  ⟨fun t => parabolicHeight t + b, ((continuous_id.pow 2).neg.div_const _).add continuous_const⟩

theorem parabolicResidual_eq_sub (L : Ensemble) (t : ℝ) :
    parabolicResidual 0 t L = L 0 t - parabolicHeight t := by
  simp [parabolicResidual, parabolicHeight, neg_div, sub_neg_eq_add]

private theorem timeSq_le {A r x : ℝ} {c : ℝ}
    (hx : |x| ≤ c*A*r) : x^2 ≤ c^2*A^2*r^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at h
  simpa only [mul_pow] using h

private theorem parabolicHeight_sub_abs_le {A ε r s t : ℝ}
    (hA : 1 ≤ A) (hε : 0 < ε) (hr : 0 < r) (hs : |s| ≤ 15*A*r)
    (ht : |t| ≤ 12*A*r) (hst : |s-t| ≤ 4*(ε*r)) :
    |parabolicHeight s - parabolicHeight t| ≤ 108*(A^2*ε*r^2) := by
  have hSqrt : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hsqrt₀ := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
  have hsum : |s+t| ≤ 27*A*r := (abs_add_le _ _).trans (by linarith only [hs, ht])
  have hmul := mul_le_mul hst hsum (abs_nonneg _) (by positivity : 0 ≤ 4*(ε*r))
  rw [show parabolicHeight s - parabolicHeight t = -((s-t)*(s+t))/Real.sqrt 2 by
    simp only [parabolicHeight]; ring, abs_div, abs_neg, abs_mul, abs_of_pos hsqrt₀]
  refine (div_le_self (by positivity) hSqrt).trans (hmul.trans ?_)
  have hh := mul_le_mul_of_nonneg_right hA (show 0 ≤ 108*A*ε*r^2 by positivity)
  nlinarith only [hh]

private theorem tube_le {A ε r c s : ℝ} (hA : 1 ≤ A)
    (hε : 0 < ε) (hr : 0 < r) (hs : |s| ≤ c*A*r) :
    ε*s^2 + ε*r^2 ≤ (c^2+1)*(A^2*ε*r^2) := by
  have hA2 := one_le_pow₀ hA (n := 2)
  have h₁ := mul_le_mul_of_nonneg_left (timeSq_le hs) hε.le
  have h₂ := mul_le_mul_of_nonneg_right hA2 (show 0 ≤ ε*r^2 by positivity)
  nlinarith only [h₁, h₂]

private theorem endpoint_le {L : Ensemble} {A ε r s t : ℝ}
    (hA : 1 ≤ A) (hε : 0 < ε) (hr : 0 < r)
    (hs : |s| ≤ 15*A*r) (ht : |t| ≤ 12*A*r) (hst : |s-t| ≤ 4*(ε*r))
    (h : parabolicHeight s - (ε*s^2 + ε*r^2) ≤ L 0 s) :
    parabolicHeight t - 334*(A^2*ε*r^2) ≤ L 0 s := by
  have h₁ := (abs_le.mp (parabolicHeight_sub_abs_le hA hε hr hs ht hst)).1
  have h₂ := tube_le hA hε hr hs
  linarith only [h₁, h₂, h]

private theorem unitChord_le_of_endpoint_le {u v w : ℝ} (t : UnitTime)
    (hu : w ≤ u) (hv : w ≤ v) : w ≤ unitChord u v t := by
  rw [unitChord_apply, show u+(v-u)*(t : ℝ) = (1-(t:ℝ))*u+(t:ℝ)*v by ring]
  have h₁ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr t.property.2)
  have h₂ := mul_le_mul_of_nonneg_left hv t.property.1
  nlinarith only [h₁, h₂]

private theorem rootMargin_le {A ε r : ℝ} (hA : 1 ≤ A)
    (hε : 0 < ε) (hε' : ε < 1/4) (hr : 0 < r) :
    (ε*r)^2 ≤ A^2*ε*r^2 := by
  have hh : ε ≤ A^2 :=
    (show ε ≤ 1 by linarith only [hε']).trans (one_le_pow₀ hA)
  have h := mul_le_mul_of_nonneg_right hh (show 0 ≤ ε*r^2 by positivity)
  nlinarith only [h]

private theorem shifted_time_le {c A ε r T t : ℝ} (hA : 1 ≤ A)
    (hε' : ε < 1/4) (hr : 0 < r) (hT : |T| ≤ 10*A*r) (hc : 0 ≤ c)
    (h : |t-T| ≤ c*(ε*r)) : |t| ≤ (10+c)*A*r := by
  have hsmall : c*(ε*r) ≤ c*(A*r) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hε',hA]) hr.le) hc
  have h₁ := abs_add_le T (t-T)
  rw [add_sub_cancel] at h₁
  exact h₁.trans (by linarith only [h, hsmall, hT])

/-- Equations (6.5)–(6.9), with a strict margin between the chord and the
upper checkpoint threshold. -/
theorem upper_crossing_chord_bound {A ε r T R : ℝ} (hA : 1 ≤ A)
    (hε : 0 < ε) (hε' : ε < 1/4) (hr : 0 < r) (hT : |T| ≤ 10*A*r)
    (L : Ensemble)
    (hR : R ∈ Icc (T-ε*r) (T+ε*r))
    (h₁ : parabolicHeight (T-5*(ε*r)) - (ε*(T-5*(ε*r))^2 + ε*r^2) ≤ L 0 (T-5*(ε*r)))
    (hHigh : parabolicHeight R + 1000*A^2*ε*r^2 < L 0 R) :
    let S := ε*r
    let a := T-5*S
    let t := T-2*S
    ∀ (hab : a < R) (ht : t ∈ Icc a R),
      parabolicHeight t + ε*t^2 + ε*r^2 + 2*S^2 < unitChord (L 0 a) (L 0 R)
        (normalizedTime hab ⟨t,ht⟩) := by
  intro S a t hab ht
  have hS : 0 < S := mul_pos hε hr
  have habs_a : |a| ≤ 15*A*r := by
    suffices |a| ≤ (10+5)*A*r by norm_num at this; exact this
    apply shifted_time_le (c := 5) hA hε' hr hT (by norm_num)
    dsimp only [a]
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
  have h_t : |t| ≤ 12*A*r := by
    suffices |t| ≤ (10+2)*A*r by norm_num at this; exact this
    apply shifted_time_le (c := 2) hA hε' hr hT (by norm_num)
    dsimp only [t]
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
  have h_R := shifted_time_le (c := 1) hA hε' hr hT (by norm_num)
    (show |R-T| ≤ 1*S from abs_le.mpr ⟨by linarith only [hR.1], by linarith only [hR.2]⟩)
  have habs_R : |R| ≤ 15*A*r := h_R.trans (by nlinarith only [show 0 ≤ A*r by positivity])
  have hd1 : |a-t| ≤ 4*S := abs_le.mpr ⟨by dsimp only [a,t]; linarith only [hS],
    by dsimp only [a,t]; linarith only [hS]⟩
  have hd2 : |R-t| ≤ 4*S := abs_le.mpr ⟨by dsimp only [t]; linarith only [hR.1,hS],
    by dsimp only [t]; linarith only [hR.2,hS]⟩
  let d := A^2*ε*r^2
  have hd : 0 < d := by dsimp only [d]; positivity
  have hu : parabolicHeight t - 334*d ≤ L 0 a :=
    endpoint_le hA hε hr habs_a h_t hd1 h₁
  have hv : parabolicHeight t - 334*d ≤ L 0 R - 1000*d := by
    have hh := (abs_le.mp (parabolicHeight_sub_abs_le hA hε hr habs_R h_t hd2)).1
    dsimp only [d]
    linarith only [hh, hHigh, hd]
  let x := normalizedTime hab ⟨t,ht⟩
  have hx : (1:ℝ)/2 ≤ (x : ℝ) := by
    change (1:ℝ)/2 ≤ (t-a)/(R-a)
    apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
    dsimp only [t, a]
    linarith only [hR.2]
  have hc := unitChord_le_of_endpoint_le x hu hv
  have hc' : unitChord (L 0 a) (L 0 R) x =
      unitChord (L 0 a) (L 0 R - 1000*d) x + 1000*d*(x:ℝ) := by
    simp only [unitChord_apply]
    ring
  have hmul := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1000*d by positivity)
  have hM := rootMargin_le hA hε hε' hr
  have hTube := tube_le hA hε hr h_t
  change parabolicHeight t + ε*t^2 + ε*r^2 + 2*S^2 < unitChord (L 0 a) (L 0 R) x
  rw [hc']
  change S^2 ≤ d at hM
  change ε*t^2 + ε*r^2 ≤ (12^2+1)*d at hTube
  linarith only [hmul, hc, hM, hTube, hd]

/-- The lower chord bound used in (6.10)–(6.13). -/
theorem lower_crossing_chord_bound {A ε r T t : ℝ} (hA : 1 ≤ A)
    (hε : 0 < ε) (hε' : ε < 1/4) (hr : 0 < r) (hT : |T| ≤ 10*A*r)
    (L : Ensemble) (hLocal : t ∈ Icc (T-ε*r) (T+ε*r)) :
    let S := ε*r
    let a := T-2*S
    let b := T+3*S
    ∀ (hab : a < b) (ht : t ∈ Icc a b),
      (parabolicHeight a - (ε*a^2 + ε*r^2) ≤ L 0 a) →
      (parabolicHeight b - (ε*b^2 + ε*r^2) ≤ L 0 b) →
      parabolicHeight t - 1000*A^2*ε*r^2 + S^2 ≤
        unitChord (L 0 a) (L 0 b) (normalizedTime hab ⟨t,ht⟩) := by
  intro S a b hab ht ha hb
  have hS : 0 < S := mul_pos hε hr
  have h_a := shifted_time_le (c := 2) hA hε' hr hT (by norm_num)
    (show |a-T| ≤ 2*S from abs_le.mpr ⟨by dsimp only [a]; linarith only [hS],
      by dsimp only [a]; linarith only [hS]⟩)
  have h_b := shifted_time_le (c := 3) hA hε' hr hT (by norm_num)
    (show |b-T| ≤ 3*S from abs_le.mpr ⟨by dsimp only [b]; linarith only [hS],
      by dsimp only [b]; linarith only [hS]⟩)
  have h_t := shifted_time_le (c := 1) hA hε' hr hT (by norm_num)
    (show |t-T| ≤ 1*S from abs_le.mpr ⟨by linarith only [hLocal.1], by linarith only [hLocal.2]⟩)
  have hAr : 0 ≤ A*r := by positivity
  have h_at : |a-t| ≤ 4*S := abs_le.mpr ⟨by dsimp only [a]; linarith only [hLocal.2,hS],
    by dsimp only [a]; linarith only [hLocal.1,hS]⟩
  have h_bt : |b-t| ≤ 4*S := abs_le.mpr ⟨by dsimp only [b]; linarith only [hLocal.2,hS],
    by dsimp only [b]; linarith only [hLocal.1,hS]⟩
  have h₁ := endpoint_le hA hε hr (h_a.trans (by nlinarith only [hAr]))
    (h_t.trans (by nlinarith only [hAr])) h_at ha
  have h₂ := endpoint_le hA hε hr (h_b.trans (by nlinarith only [hAr]))
    (h_t.trans (by nlinarith only [hAr])) h_bt hb
  have h := unitChord_le_of_endpoint_le (normalizedTime hab ⟨t,ht⟩) h₁ h₂
  have hM := rootMargin_le hA hε hε' hr
  have hd : 0 ≤ A^2*ε*r^2 := by positivity
  linarith only [h,hM,hd]

end

end AggarwalHuang
