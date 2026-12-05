module

public import HalfSpaceKPZ.Polymer.VerticalCauchyProjection
import Mathlib.Analysis.Analytic.Order

/-! # Replacing a circle about a Laurent pole by two vertical contours -/

public section

open Filter Finset MeasureTheory Set Metric
open scoped Topology Interval

namespace HalfSpaceKPZ.Polymer

private theorem integrable_vertical_inv_pow_add_two (a : ℝ) (ha : a ≠ 0) (m : ℕ) :
    let K (y : ℝ) := (((a:ℂ)+(y:ℂ)*Complex.I)⁻¹)^(m+2)
    Integrable K ∧ (∫ y : ℝ, K y) = 0 := by
  intro K
  have hLeft (b : ℝ) (hb : b < 0) :
      Integrable (fun y : ℝ ↦ (((b:ℂ)+(y:ℂ)*Complex.I)⁻¹)^(m+2)) ∧
        (∫ y : ℝ, (((b:ℂ)+(y:ℂ)*Complex.I)⁻¹)^(m+2)) = 0 := by
    simpa only [Complex.zero_re,sub_zero,pow_succ (n := m+1)] using
      integrable_vertical_principalPart_mul_inv_and_integral_eq_zero 0 0
        (by simpa only [Complex.zero_re] using hb) (by simpa only [Complex.zero_re] using hb) m
  rcases lt_or_gt_of_ne ha with ha | ha
  · exact hLeft _ ha
  let G (y : ℝ) := ((((-a:ℝ):ℂ)+(y:ℂ)*Complex.I)⁻¹)^(m+2)
  have hG := hLeft (-a) (neg_lt_zero.mpr ha)
  have he (y : ℝ) : K y = ((-1:ℂ)^(m+2))*G ((-1:ℝ)*y) := by
    unfold K G
    rw [neg_one_mul,Complex.ofReal_neg,Complex.ofReal_neg,neg_mul,← neg_add,inv_neg]
    rw [show -(↑a + ↑y * Complex.I)⁻¹ = (-1:ℂ)*(↑a + ↑y * Complex.I)⁻¹ by ring,
      mul_pow,← mul_assoc,← mul_pow]
    simp
  rw [show K = _ from funext he]
  refine ⟨(hG.1.comp_mul_left' (neg_ne_zero.mpr one_ne_zero)).const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_mul_left]
  have h0 : (∫ y : ℝ, G y) = 0 := hG.2
  rw [h0]
  simp

private theorem tendsto_horizontal_integral_inv_pow {s : ℕ → ℝ}
    (hs : Tendsto (fun n ↦ |s n|) atTop atTop) (a b : ℝ) (m : ℕ) :
    Tendsto (fun n ↦ ∫ x in a..b, (((x:ℂ)+(s n:ℂ)*Complex.I)⁻¹)^(m+2)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun n ↦ (|s n|⁻¹)^(m+2)*|b-a|) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_succ' (n := m+1),zero_mul] using
      (((tendsto_inv_atTop_zero.comp hs).pow (m+2)).mul_const |b-a|)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
  filter_upwards [hs.eventually_gt_atTop 0] with n hn
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x _
  rw [norm_pow,norm_inv]
  have he := Complex.abs_im_le_norm ((x:ℂ)+(s n:ℂ)*Complex.I)
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_im,Complex.ofReal_re,
    Complex.I_re,mul_one,zero_mul,add_zero,zero_add] at he
  exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hn he) _

/-- A circle integral around an analytic numerator divided by a power of
the coordinate equals the difference of vertical integrals straddling
the pole, provided the two horizontal closing integrals vanish. -/
theorem circleIntegral_div_pow_eq_verticalIntegral_sub (A : ℂ → ℂ) (m : ℕ)
    {a b R : ℝ} (ha : a < 0) (hb : 0 < b) (hR : 0 < R) (hRa : a ≤ -R) (hRb : R ≤ b)
    (hA : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → AnalyticAt ℂ A z)
    (hL : Integrable (fun y : ℝ ↦ A ((a:ℂ)+(y:ℂ)*Complex.I)/((a:ℂ)+(y:ℂ)*Complex.I)^(m+1)))
    (hRgt : Integrable (fun y : ℝ ↦ A ((b:ℂ)+(y:ℂ)*Complex.I)/((b:ℂ)+(y:ℂ)*Complex.I)^(m+1)))
    (hLo : Tendsto (fun n : ℕ ↦ ∫ x in a..b,
      A ((x:ℂ)+(-(n:ℝ):ℂ)*Complex.I)/((x:ℂ)+(-(n:ℝ):ℂ)*Complex.I)^(m+1)) atTop (𝓝 0))
    (hHi : Tendsto (fun n : ℕ ↦ ∫ x in a..b,
      A ((x:ℂ)+(n:ℂ)*Complex.I)/((x:ℂ)+(n:ℂ)*Complex.I)^(m+1)) atTop (𝓝 0)) :
    Complex.I * ((∫ y : ℝ, A ((b:ℂ)+(y:ℂ)*Complex.I)/((b:ℂ)+(y:ℂ)*Complex.I)^(m+1)) -
      (∫ y : ℝ, A ((a:ℂ)+(y:ℂ)*Complex.I)/((a:ℂ)+(y:ℂ)*Complex.I)^(m+1))) =
      ∮ z in C(0,R), A z/z^(m+1) := by
  let f (z : ℂ) := A z/z^(m+1)
  let c (i : ℕ) := iteratedDeriv i A 0/(i.factorial:ℂ)
  let P (z : ℂ) := ∑ i ∈ range m, c i*(z⁻¹)^(m-(i+1)+2)
  obtain ⟨G,hG,hExp⟩ := (hA 0 (by simpa only [Complex.zero_re] using ha.le)
    (by simpa only [Complex.zero_re] using hb.le)).exists_eq_sum_add_pow_mul (m+1)
  have hSplit (z : ℂ) (hz : z ≠ 0) : G z = (f z-P z)-c m*z⁻¹ := by
    have h := hExp z
    simp only [smul_eq_mul,sum_range_succ] at h
    have hPow (i : ℕ) (hi : i ∈ range m) : z^i/z^(m+1) = (z⁻¹)^(m-(i+1)+2) := by
      have he : m+1 = i+(m-(i+1)+2) := by rw [Finset.mem_range] at hi; omega
      conv_lhs => rw [he,pow_add,div_mul_eq_div_div,div_self (pow_ne_zero _ hz),one_div,← inv_pow]
    dsimp only [f,P]
    rw [h,add_div,add_div,sum_div,mul_div_cancel_left₀ _ (pow_ne_zero _ hz)]
    have hSum : (∑ i ∈ range m, z^i/(i.factorial:ℂ)*iteratedDeriv i A 0/z^(m+1)) =
        ∑ i ∈ range m, c i*(z⁻¹)^(m-(i+1)+2) := by
      apply sum_congr rfl
      intro i hi
      rw [← hPow i hi]
      unfold c
      ring
    rw [hSum]
    have hm : z^m/(m.factorial:ℂ)*iteratedDeriv m A 0/z^(m+1) = c m*z⁻¹ := by
      rw [pow_succ]
      unfold c
      field_simp [hz,pow_ne_zero _ hz]
    rw [hm]
    ring
  have hGDiff : DifferentiableOn ℂ G {z | a ≤ z.re ∧ z.re ≤ b} := by
    intro z hz
    by_cases hz₀ : z = 0
    · subst z
      exact hG.differentiableAt.differentiableWithinAt
    · have hA' := (hA z hz.1 hz.2).differentiableAt
      have hD : DifferentiableAt ℂ (fun w ↦ (f w-P w)-c m*w⁻¹) z := by
        unfold f P
        have hPow : DifferentiableAt ℂ (fun w : ℂ ↦ w^(m+1)) z := by fun_prop
        have hInv : DifferentiableAt ℂ (fun w : ℂ ↦ w⁻¹) z := differentiableAt_id.inv hz₀
        have hP : DifferentiableAt ℂ (fun w : ℂ ↦ ∑ i ∈ range m, c i*(w⁻¹)^(m-(i+1)+2)) z := by
          apply DifferentiableAt.fun_sum
          intro i _
          fun_prop
        exact ((hA'.div hPow (pow_ne_zero _ hz₀)).sub hP).sub (hInv.const_mul _)
      apply (hD.congr_of_eventuallyEq ?_).differentiableWithinAt
      exact Filter.Eventually.mono (isOpen_ne.mem_nhds hz₀) hSplit
  have hPInt (x : ℝ) (hx : x ≠ 0) :
      Integrable (fun y : ℝ ↦ P ((x:ℂ)+(y:ℂ)*Complex.I)) ∧
        (∫ y : ℝ, P ((x:ℂ)+(y:ℂ)*Complex.I)) = 0 := by
    constructor
    · apply integrable_finsetSum
      intro i _
      exact (integrable_vertical_inv_pow_add_two x hx (m-(i+1))).1.const_mul _
    · change (∫ y : ℝ, ∑ i ∈ range m, c i*(((x:ℂ)+(y:ℂ)*Complex.I)⁻¹)^(m-(i+1)+2)) = 0
      rw [integral_finsetSum]
      · simp only [integral_const_mul,(integrable_vertical_inv_pow_add_two x hx _).2,mul_zero,sum_const_zero]
      · intro i _
        exact (integrable_vertical_inv_pow_add_two x hx (m-(i+1))).1.const_mul _
  have hPC (y : ℝ) (hy : y ≠ 0) : IntervalIntegrable
      (fun x : ℝ ↦ P ((x:ℂ)+(y:ℂ)*Complex.I)) volume a b := by
    have he (x : ℝ) : (x:ℂ)+(y:ℂ)*Complex.I ≠ 0 := by
      intro h
      exact hy (by simpa [Complex.add_im,Complex.mul_im] using congrArg Complex.im h)
    have hm : Continuous (fun x : ℝ ↦ ((x:ℂ)+(y:ℂ)*Complex.I)⁻¹) := Continuous.inv₀ (by fun_prop) he
    unfold P
    exact (continuous_finsetSum _ (fun i _ ↦ (hm.pow _).const_mul _)).intervalIntegrable _ _
  have hPH {s : ℕ → ℝ} (hs : Tendsto (fun n ↦ |s n|) atTop atTop) :
      Tendsto (fun n ↦ ∫ x in a..b, P ((x:ℂ)+(s n:ℂ)*Complex.I)) atTop (𝓝 0) := by
    have hT := tendsto_finsetSum (range m) (fun i _ ↦
      (tendsto_horizontal_integral_inv_pow hs a b (m-(i+1))).const_mul (c i))
    simp only [mul_zero,sum_const_zero] at hT
    refine hT.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with n hn
    have he (x : ℝ) : (x:ℂ)+(s n:ℂ)*Complex.I ≠ 0 := by
      intro h
      exact (abs_pos.mp hn) (by simpa [Complex.add_im,Complex.mul_im] using congrArg Complex.im h)
    have hm : Continuous (fun x : ℝ ↦ ((x:ℂ)+(s n:ℂ)*Complex.I)⁻¹) := Continuous.inv₀ (by fun_prop) he
    unfold P
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul]
    · intro i _
      exact ((hm.pow _).const_mul _).intervalIntegrable _ _
  have hHor (y : ℝ) (hy : y ≠ 0) : IntervalIntegrable
      (fun x : ℝ ↦ (f-P) ((x:ℂ)+(y:ℂ)*Complex.I)) volume a b := by
    let w (x : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*Complex.I
    have hwre (x : ℝ) : (w x).re = x := by simp [w,Complex.add_re,Complex.mul_re]
    have hw (x : ℝ) : w x ≠ 0 := by
      intro h
      exact hy (by simpa [w,Complex.add_im,Complex.mul_im] using congrArg Complex.im h)
    have hwC : Continuous w := by unfold w; fun_prop
    have hC : ContinuousOn (f ∘ w) (Icc a b) := by
      have hS : ContinuousOn A {z | a ≤ z.re ∧ z.re ≤ b} :=
        fun z hz ↦ (hA z hz.1 hz.2).continuousAt.continuousWithinAt
      have hAC := hS.comp hwC.continuousOn (show MapsTo w (Icc a b) {z | a ≤ z.re ∧ z.re ≤ b} from
        fun x hx ↦ by change a ≤ (w x).re ∧ (w x).re ≤ b; rw [hwre]; exact ⟨hx.1,hx.2⟩)
      exact hAC.div (hwC.pow _).continuousOn (fun x _ ↦ pow_ne_zero _ (hw x))
    have hfI : IntervalIntegrable (fun x : ℝ ↦ f (w x)) volume a b :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le (ha.le.trans hb.le)]; exact hC)
    exact hfI.sub (hPC y hy)
  have hNat : Tendsto (fun n : ℕ ↦ |(n:ℝ)|) atTop atTop := by
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have hNeg : Tendsto (fun n : ℕ ↦ |-(n:ℝ)|) atTop atTop := by simpa only [abs_neg] using hNat
  have hHSub {s : ℕ → ℝ} (hs : Tendsto (fun n ↦ |s n|) atTop atTop)
      (hF : Tendsto (fun n ↦ ∫ x in a..b, f ((x:ℂ)+(s n:ℂ)*Complex.I)) atTop (𝓝 0)) :
      Tendsto (fun n ↦ ∫ x in a..b, (f-P) ((x:ℂ)+(s n:ℂ)*Complex.I)) atTop (𝓝 0) := by
    have hT := hF.sub (hPH hs)
    simp only [sub_self] at hT
    refine hT.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with n hn
    have hy : s n ≠ 0 := abs_pos.mp hn
    have hI := (hHor (s n) hy).add (hPC (s n) hy)
    have hff : IntervalIntegrable (fun x : ℝ ↦ f ((x:ℂ)+(s n:ℂ)*Complex.I)) volume a b := by
      convert hI using 1
      ext x
      simp
    exact (intervalIntegral.integral_sub hff (hPC (s n) hy)).symm
  have hSplit' (z : ℂ) (hz : z ≠ ((0:ℝ):ℂ)) : G z = (f-P) z-c m*(z-((0:ℝ):ℂ))⁻¹ := by
    simpa using hSplit z (by simpa using hz)
  let sNeg : ℕ → ℝ := fun n ↦ -(n:ℝ)
  have hlo : Tendsto (fun n : ℕ ↦ ∫ x in a..b, f ((x:ℂ)+(sNeg n:ℂ)*Complex.I)) atTop (𝓝 0) := by
    simpa only [f,sNeg,Complex.ofReal_neg] using hLo
  have hShift := verticalIntegral_sub_eq_of_single_real_pole (f := f-P) (g := G) ha hb (c m)
    hSplit' hGDiff (hL.sub (hPInt a ha.ne).1) (hRgt.sub (hPInt b hb.ne').1) hHor
    (by simpa only [sNeg,Complex.ofReal_neg] using (hHSub (s := sNeg) hNeg hlo))
    (by simpa only [Complex.ofReal_natCast] using (hHSub (s := fun n : ℕ ↦ (n:ℝ)) hNat hHi))
  have hAOn : DifferentiableOn ℂ A (closedBall 0 R) := by
    intro z hz
    have h := Complex.abs_re_le_norm z
    rw [mem_closedBall,dist_zero_right] at hz
    have hZ := abs_le.mp (h.trans hz)
    exact (hA z (hRa.trans hZ.1) (hZ.2.trans hRb)).differentiableAt.differentiableWithinAt
  have hCirc := hAOn.circleIntegral_one_div_sub_center_pow_smul hR m
  simp only [sub_zero,smul_eq_mul] at hCirc
  have hInt (x : ℝ) (hx : x ≠ 0) (hI : Integrable (fun y : ℝ ↦ f ((x:ℂ)+(y:ℂ)*Complex.I))) :
      (∫ y : ℝ, (f-P) ((x:ℂ)+(y:ℂ)*Complex.I)) = ∫ y : ℝ, f ((x:ℂ)+(y:ℂ)*Complex.I) := by
    change (∫ y : ℝ, f ((x:ℂ)+(y:ℂ)*Complex.I)-P ((x:ℂ)+(y:ℂ)*Complex.I)) = _
    rw [integral_sub hI (hPInt x hx).1,(hPInt x hx).2,sub_zero]
  rw [hInt b hb.ne' hRgt,hInt a ha.ne hL] at hShift
  have hCirc' : (∮ z in C(0,R), A z/z^(m+1)) = 2*(Real.pi:ℂ)*Complex.I*c m := by
    simpa only [div_eq_mul_inv,one_mul,mul_assoc,mul_left_comm,mul_comm,c] using hCirc
  rw [hCirc']
  change Complex.I*((∫ y : ℝ, f ((b:ℂ)+(y:ℂ)*Complex.I))-
    ∫ y : ℝ, f ((a:ℂ)+(y:ℂ)*Complex.I)) = _
  rw [hShift]
  push_cast
  ring

end HalfSpaceKPZ.Polymer
