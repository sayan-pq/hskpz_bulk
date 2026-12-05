module

public import HalfSpaceKPZ.Polymer.GammaVerticalFractionalShift
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # Uniform two-sided Gamma norm comparison in a real strip -/

public section

open Set Real

namespace HalfSpaceKPZ.Polymer

/-- The ratio of Gamma norms, with its polynomial power removed. -/
@[expose] noncomputable def gammaVerticalPowerNorm (a x y : ℝ) : ℝ :=
  (‖Complex.Gamma ((x:ℂ)+(y:ℂ)*Complex.I)‖/‖Complex.Gamma ((a:ℂ)+(y:ℂ)*Complex.I)‖)^2 *
    (1+y^2/a^2)^(a-x)

private theorem gammaVerticalNorm_pos {a : ℝ} (ha : 0 < a) (y : ℝ) :
    0 < ‖Complex.Gamma ((a:ℂ)+(y:ℂ)*Complex.I)‖ :=
  norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa [Complex.add_re,Complex.mul_re] using ha))

private theorem gammaVerticalPowerNorm_base_bounds {a : ℝ} (ha : 0 < a) {x : ℝ}
    (hx : x ∈ Icc a (a+1)) (y : ℝ) :
    (Real.Gamma x/Real.Gamma a)^2 ≤ gammaVerticalPowerNorm a x y ∧
      gammaVerticalPowerNorm a x y ≤ (Real.Gamma x/Real.Gamma a)^2*(x/a)^2 := by
  have hx₀ := ha.trans_le hx.1
  let δ := x-a
  let c := (Real.Gamma x/Real.Gamma a)^2
  let p := gammaVerticalPowerNorm a x y
  let w := exp (-δ*log (1+y^2/a^2))
  let G (s : ℝ) := ‖Complex.Gamma ((s:ℂ)+(y:ℂ)*Complex.I)‖
  let Q := (G a/Real.Gamma a)/(G x/Real.Gamma x)
  have hδ₀ : 0 ≤ δ := sub_nonneg.mpr hx.1
  have hδ₁ : δ ≤ 1 := by unfold δ; linarith [hx.2]
  have h := gamma_vertical_normalized_ratio_sq_bounds ha hδ₀ hδ₁ y
  have hX : a+δ = x := by unfold δ; ring
  simp only [hX] at h
  have h₁ : (a/x)^2*w ≤ Q^2 := h.1
  have h₂ : Q^2 ≤ w := h.2
  have hGₐ : 0 < G a := gammaVerticalNorm_pos ha y
  have hGₓ : 0 < G x := gammaVerticalNorm_pos hx₀ y
  have hΓₐ : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hΓₓ : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx₀
  have hp : 0 ≤ p := by unfold p gammaVerticalPowerNorm; positivity
  have hw : 0 < w := exp_pos _
  have hW : (1+y^2/a^2)^(a-x) = w := by
    rw [rpow_def_of_pos (by positivity)]
    unfold w δ
    congr 1
    ring
  have hEq : Q^2*p = c*w := by
    unfold p gammaVerticalPowerNorm Q c
    change ((G a/Real.Gamma a)/(G x/Real.Gamma x))^2*((G x/G a)^2*(1+y^2/a^2)^(a-x)) = _
    rw [hW]
    field_simp [hGₐ.ne',hGₓ.ne',hΓₐ.ne',hΓₓ.ne']
  change c ≤ p ∧ p ≤ c*(x/a)^2
  constructor
  · apply (mul_le_mul_iff_left₀ hw).mp
    rw [← hEq]
    simpa only [mul_comm w p] using mul_le_mul_of_nonneg_right h₂ hp
  · have hR := mul_le_mul_of_nonneg_right h₁ hp
    rw [hEq,show (a/x)^2*w*p = (p*(a/x)^2)*w by ring] at hR
    have he := (mul_le_mul_iff_left₀ hw).mp hR
    apply (mul_le_mul_iff_left₀ (show 0 < (a/x)^2 by positivity)).mp
    calc
      _ ≤ c := he
      _ = _ := by field_simp [ha.ne',hx₀.ne']

private theorem gammaVerticalPowerNorm_add_one {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (y : ℝ) :
    gammaVerticalPowerNorm a (x+1) y = gammaVerticalPowerNorm a x y*((x^2+y^2)/(1+y^2/a^2)) := by
  have hz : 0 < ((x:ℂ)+(y:ℂ)*Complex.I).re := by simp [Complex.add_re,Complex.mul_re,hx]
  have hz₀ : (x:ℂ)+(y:ℂ)*Complex.I ≠ 0 := by intro h; rw [h,Complex.zero_re] at hz; exact hz.false
  have hx' : ((x+1:ℝ):ℂ)+(y:ℂ)*Complex.I = ((x:ℂ)+(y:ℂ)*Complex.I)+1 := by push_cast; ring
  have hPow : (1+y^2/a^2)^(a-(x+1)) = (1+y^2/a^2)^(a-x)/(1+y^2/a^2) := by
    rw [show a-(x+1) = a-x-1 by ring,rpow_sub (by positivity),rpow_one]
  unfold gammaVerticalPowerNorm
  rw [hx',Complex.Gamma_add_one _ hz₀,norm_mul,mul_div_assoc,mul_pow,Complex.sq_norm,
    Complex.normSq_add_mul_I,hPow]
  ring

/-- On any compact interval of positive real parts, the polynomial
power removal gives constants independent of the imaginary part. -/
theorem exists_gammaVerticalPowerNorm_bounds (a : ℝ) (ha : 0 < a) (m : ℕ) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ x ∈ Icc a (a+(m:ℝ)), ∀ y : ℝ,
      L ≤ gammaVerticalPowerNorm a x y ∧ gammaVerticalPowerNorm a x y ≤ U := by
  let P (x : ℝ) := (Real.Gamma x/Real.Gamma a)^2
  have hP : ContinuousOn P (Icc a (a+1)) := by
    intro x hx
    have hd : DifferentiableAt ℝ Real.Gamma x := by
      apply Real.differentiableAt_Gamma
      intro j h
      linarith [ha.trans_le hx.1,Nat.cast_nonneg (α := ℝ) j]
    exact ((hd.continuousAt.div_const _).pow 2).continuousWithinAt
  have hP₀ (x : ℝ) (hx : x ∈ Icc a (a+1)) : 0 < P x := by
    unfold P
    exact pow_pos (div_pos (Real.Gamma_pos_of_pos (ha.trans_le hx.1)) (Real.Gamma_pos_of_pos ha)) _
  obtain ⟨xmin,hxmin,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith)) hP
  obtain ⟨xmax,hxmax,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith)) hP
  let L := P xmin
  let U := P xmax*((a+1)/a)^2
  have hL : 0 < L := hP₀ _ hxmin
  have hU : 0 < U := mul_pos (hP₀ _ hxmax) (pow_pos (div_pos (by positivity) ha) _)
  have hBase (x : ℝ) (hx : x ∈ Icc a (a+1)) (y : ℝ) :
      L ≤ gammaVerticalPowerNorm a x y ∧ gammaVerticalPowerNorm a x y ≤ U := by
    have h := gammaVerticalPowerNorm_base_bounds ha hx y
    refine ⟨(hmin hx).trans h.1,h.2.trans ?_⟩
    exact mul_le_mul (hmax hx) (pow_le_pow_left₀ (div_nonneg (ha.le.trans hx.1) ha.le)
      (div_le_div_of_nonneg_right hx.2 ha.le) _)
      (by positivity) (hP₀ _ hxmax).le
  induction m with
  | zero =>
    refine ⟨L,U,hL,hU,fun x hx y ↦ hBase x ⟨hx.1,?_⟩ y⟩
    have h₀ := hx.2
    rw [Nat.cast_zero,add_zero] at h₀
    linarith
  | succ m ih =>
    obtain ⟨l,u,hl,hu,h⟩ := ih
    refine ⟨min L (l*a^2),max U (u*(a+(m:ℝ))^2),lt_min hL (by positivity),
      hU.trans_le (le_max_left _ _),?_⟩
    intro x hx y
    by_cases hx' : x ≤ a+1
    · exact ⟨(min_le_left _ _).trans (hBase x ⟨hx.1,hx'⟩ y).1,
        (hBase x ⟨hx.1,hx'⟩ y).2.trans (le_max_left _ _)⟩
    · let z := x-1
      have hz : z ∈ Icc a (a+(m:ℝ)) := by
        have h₂ := hx.2
        rw [Nat.cast_succ] at h₂
        exact ⟨by unfold z; linarith,by unfold z; linarith⟩
      have he : x = z+1 := by unfold z; ring
      rw [he,gammaVerticalPowerNorm_add_one ha (ha.trans_le hz.1)]
      have hq₁ : a^2 ≤ (z^2+y^2)/(1+y^2/a^2) := by
        apply (le_div_iff₀ (by positivity)).mpr
        field_simp [ha.ne']
        nlinarith [sq_le_sq' (by linarith [hz.1]) hz.1]
      have hq₂ : (z^2+y^2)/(1+y^2/a^2) ≤ (a+(m:ℝ))^2 := by
        apply (div_le_iff₀ (by positivity)).mpr
        have he : 0 ≤ (a+(m:ℝ))^2/a^2-1 := by
          rw [sub_nonneg,le_div_iff₀ (by positivity),one_mul]
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        calc
          _ ≤ (a+(m:ℝ))^2+((a+(m:ℝ))^2/a^2)*y^2 := by
            exact add_le_add (sq_le_sq' (by linarith [hz.1,hz.2, Nat.cast_nonneg (α := ℝ) m]) hz.2)
              (by nlinarith only [mul_nonneg he (sq_nonneg y)])
          _ = _ := by ring
      exact ⟨(min_le_right _ _).trans (mul_le_mul (h z hz y).1 hq₁ (by positivity) (hl.le.trans (h z hz y).1)),
        (mul_le_mul (h z hz y).2 hq₂ (by positivity) hu.le).trans (le_max_right _ _)⟩

end HalfSpaceKPZ.Polymer
