import AggarwalHuang.DysonPhaseRayLimits
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ascending phase rays leave every vertical strip

In a bounded real-coordinate strip, the negative imaginary quadratic
term dominates the logarithms. Every upper phase superlevel in that
strip is bounded. Consequently an ascending ray escaping complex
infinity also has real-coordinate magnitude tending to infinity.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem isBounded_upper_finiteDysonPhase_superlevel_vertical_strip {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E a B : ℝ) (hB : 0 ≤ B) :
    Bornology.IsBounded {w : ℂ | 0 ≤ w.im ∧ |w.re| ≤ B ∧ a ≤ (finiteDysonPhase t E x w).re} := by
  let A := ∑ i,|x i|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hx (i : Fin n) : |x i| ≤ A := Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
  let N := (n:ℝ)
  let C := (B+|E|)^2+2*t*N*(B+A)+2*t*|a|
  let D := 2*t*N
  have hN : 0 ≤ N := Nat.cast_nonneg n
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  apply (Metric.isBounded_closedBall (x := (0:ℂ)) (r := B+D+C+1)).subset
  intro w hw
  have hNormW : ‖w‖ ≤ B+w.im := by
    have h := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_nonneg hw.1] at h
    linarith only [h,hw.2.1]
  have hLog : (∑ i,Real.log ‖w-(x i:ℂ)‖) ≤ N*(B+w.im+A) := by
    calc
      _ ≤ ∑ _i : Fin n,(B+w.im+A) := Finset.sum_le_sum fun i _ =>
        (Real.log_le_self (norm_nonneg _)).trans ((norm_sub_le w (x i:ℂ)).trans
          (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith only [hNormW,hx i]))
      _ = _ := by simp [N,nsmul_eq_mul]; ring
  have hRe : (finiteDysonPhase t E x w).re=
      ((w.re-E)^2-w.im^2)/(2*t)+∑ i,Real.log ‖w-(x i:ℂ)‖ := by
    unfold finiteDysonPhase
    have hReSum : (∑ i,Complex.log (w-(x i:ℂ))).re=∑ i,Real.log ‖w-(x i:ℂ)‖ := by
      change Complex.reCLM (∑ i,Complex.log (w-(x i:ℂ)))=_
      rw [map_sum]
      simp only [Complex.reCLM_apply,Complex.log_re]
    rw [Complex.add_re,Complex.div_ofReal_re,hReSum]
    simp only [pow_two,Complex.mul_re,Complex.sub_re,
      Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
  have hRealDist : |w.re-E| ≤ B+|E| :=
    (abs_sub w.re E).trans (add_le_add_left hw.2.1 _)
  have hSq : (w.re-E)^2 ≤ (B+|E|)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hRealDist 2
  have hPhaseBound : a ≤ ((B+|E|)^2-w.im^2)/(2*t)+N*(B+w.im+A) := by
    refine hw.2.2.trans ?_
    rw [hRe]
    exact add_le_add (div_le_div_of_nonneg_right (sub_le_sub_right hSq _) (by positivity)) hLog
  have hQuad : w.im^2 ≤ D*w.im+C := by
    have h := (le_div_iff₀ (by positivity : 0<2*t)).mp
      (show a-N*(B+w.im+A) ≤ ((B+|E|)^2-w.im^2)/(2*t) by linarith only [hPhaseBound])
    have hAbs := mul_le_mul_of_nonneg_left (neg_le_abs a) (by positivity : 0≤2*t)
    dsimp only [C,D]
    nlinarith only [h,hAbs]
  have hHeight : w.im ≤ D+C+1 := by
    by_cases hOne : w.im ≤ 1
    · linarith only [hOne,hD,hC]
    · have hPos : 0 < w.im := zero_lt_one.trans (lt_of_not_ge hOne)
      have hCMul : C ≤ C*w.im := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_of_not_ge hOne) hC
      have hSq' : w.im*w.im ≤ (D+C)*w.im := by nlinarith only [hQuad,hCMul]
      have h' : w.im ≤ D+C := (mul_le_mul_iff_left₀ hPos).mp (by simpa only [mul_comm] using hSq')
      linarith only [h']
  rw [Metric.mem_closedBall,dist_zero_right]
  linarith only [hNormW,hHeight]

theorem tendsto_abs_re_atTop_of_norm_atTop_and_phase_re_lower
    {α : Type*} {l : Filter α} {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (E a : ℝ) (W : α → ℂ) (hNorm : Tendsto (fun q => ‖W q‖) l atTop)
    (hUpper : ∀ᶠ q in l,0 ≤ (W q).im)
    (hLower : ∀ᶠ q in l,a ≤ (finiteDysonPhase t E x (W q)).re) :
    Tendsto (fun q => |(W q).re|) l atTop := by
  apply tendsto_atTop.mpr
  intro B
  by_cases hB : B ≤ 0
  · exact Eventually.of_forall fun q => hB.trans (abs_nonneg _)
  · obtain ⟨R,hR⟩ := (isBounded_upper_finiteDysonPhase_superlevel_vertical_strip x ht E a B
      (le_of_not_ge hB)).exists_norm_le
    filter_upwards [hNorm.eventually_ge_atTop (R+1),hUpper,hLower] with q hq hU hL
    by_contra hSmall
    have hBound := hR (W q) ⟨hU,(le_of_not_ge hSmall),hL⟩
    linarith only [hq,hBound]

theorem tendsto_abs_re_phaseRay_atTop {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E θ : ℝ) {A : ℝ} (W : Ioi A → ℂ)
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (W q)=(q.val:ℂ)+(θ:ℂ)*Complex.I) :
    Tendsto (fun q => |(W q).re|) atTop atTop := by
  apply tendsto_abs_re_atTop_of_norm_atTop_and_phase_re_lower x ht E A W
    (tendsto_norm_phaseRay_atTop x t E θ W hUpper hPhase)
    (Eventually.of_forall fun q => (hUpper q).le)
  exact Eventually.of_forall fun q => by
    rw [hPhase q]
    simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero] using q.prop.le

theorem tendsto_atTop_or_atBot_of_continuous_abs_atTop {A : ℝ} (f : Ioi A → ℝ)
    (hCont : Continuous f) (hAbs : Tendsto (fun q => |f q|) atTop atTop) :
    Tendsto f atTop atTop ∨ Tendsto f atTop atBot := by
  obtain ⟨q₀,hBound⟩ := eventually_atTop.mp (hAbs.eventually_ge_atTop 1)
  let g := fun r : ℝ => if hr : A < r then f ⟨r,hr⟩ else 0
  have hG (q : Ioi A) : g q.val=f q := dif_pos q.prop
  have hGCont : ContinuousOn g (Ioi A) := by
    rw [continuousOn_iff_continuous_restrict]
    change Continuous (fun q : Ioi A => g q.val)
    exact hCont.congr (fun q => (hG q).symm)
  have hIntervalCont (q : Ioi A) : ContinuousOn g (Icc q₀.val q.val) :=
    hGCont.mono (fun r hr => q₀.prop.trans_le hr.1)
  have hNoZero (q : Ioi A) (hq : q₀ ≤ q) : f q ≠ 0 := by
    intro he
    have h := hBound q hq
    rw [he,abs_zero] at h
    exact (by norm_num : ¬(1:ℝ) ≤ 0) h
  by_cases hStart : 0 ≤ f q₀
  · have hNonneg (q : Ioi A) (hq : q₀ ≤ q) : 0 ≤ f q := by
      by_contra hNeg
      obtain ⟨r,hr,hrZero⟩ := intermediate_value_Icc' (show q₀.val ≤ q.val from hq) (hIntervalCont q)
        (show (0:ℝ) ∈ Icc (g q.val) (g q₀.val) from by rw [hG,hG]; exact ⟨le_of_not_ge hNeg,hStart⟩)
      let r' : Ioi A := ⟨r,q₀.prop.trans_le hr.1⟩
      exact hNoZero r' hr.1 (by rw [←hG r']; exact hrZero)
    left
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [eventually_ge_atTop q₀,hAbs.eventually_ge_atTop B] with q hq hB
    rwa [abs_of_nonneg (hNonneg q hq)] at hB
  · have hNonpos (q : Ioi A) (hq : q₀ ≤ q) : f q ≤ 0 := by
      by_contra hPos
      obtain ⟨r,hr,hrZero⟩ := intermediate_value_Icc (show q₀.val ≤ q.val from hq) (hIntervalCont q)
        (show (0:ℝ) ∈ Icc (g q₀.val) (g q.val) from by rw [hG,hG]; exact ⟨le_of_not_ge hStart,le_of_not_ge hPos⟩)
      let r' : Ioi A := ⟨r,q₀.prop.trans_le hr.1⟩
      exact hNoZero r' hr.1 (by rw [←hG r']; exact hrZero)
    right
    apply tendsto_atBot.mpr
    intro B
    filter_upwards [eventually_ge_atTop q₀,hAbs.eventually_ge_atTop (-B)] with q hq hB
    rw [abs_of_nonpos (hNonpos q hq)] at hB
    linarith only [hB]

theorem tendsto_re_phaseRay_atTop_or_atBot {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E θ : ℝ) {A : ℝ} (W : C(Ioi A,ℂ))
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (W q)=(q.val:ℂ)+(θ:ℂ)*Complex.I) :
    Tendsto (fun q => (W q).re) atTop atTop ∨ Tendsto (fun q => (W q).re) atTop atBot :=
  tendsto_atTop_or_atBot_of_continuous_abs_atTop (fun q => (W q).re)
    (Complex.continuous_re.comp W.continuous) (tendsto_abs_re_phaseRay_atTop x ht E θ W hUpper hPhase)

theorem tendsto_norm_shifted_ascent_atTop {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (offset : ℂ) (W : Ioi (0:ℝ) → ℂ)
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (W q)=offset+(q.val:ℂ)) :
    Tendsto (fun q => ‖W q‖) atTop atTop := by
  have hQ : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ) atTop atTop :=
    tendsto_comp_val_Ioi_atTop.mpr tendsto_id
  have hParam : Tendsto (fun q : Ioi (0:ℝ) => offset.re+q.val) atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [hQ.eventually_ge_atTop (B-offset.re)] with q hq
    linarith only [hq]
  have hNorm (q : Ioi (0:ℝ)) :
      ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (W q)‖=Real.exp (offset.re+q.val) := by
    rw [norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t E (hUpper q),hPhase q]
    simp only [Complex.add_re,Complex.ofReal_re]
  apply tendsto_norm_atTop_of_continuous_image_norm_atTop
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E)
    (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous W
  simpa only [hNorm,Function.comp_def] using Real.tendsto_exp_atTop.comp hParam

theorem tendsto_abs_re_shifted_ascent_atTop {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (offset : ℂ) (W : Ioi (0:ℝ) → ℂ)
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (W q)=offset+(q.val:ℂ)) :
    Tendsto (fun q => |(W q).re|) atTop atTop := by
  apply tendsto_abs_re_atTop_of_norm_atTop_and_phase_re_lower x ht E offset.re W
    (tendsto_norm_shifted_ascent_atTop x t E offset W hUpper hPhase)
    (Eventually.of_forall fun q => (hUpper q).le)
  exact Eventually.of_forall fun q => by
    rw [hPhase q]
    simp only [Complex.add_re,Complex.ofReal_re]
    linarith only [show (0:ℝ) < q.val from q.prop]

theorem tendsto_re_shifted_ascent_atTop_or_atBot {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (offset : ℂ) (W : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (W q)=offset+(q.val:ℂ)) :
    Tendsto (fun q => (W q).re) atTop atTop ∨ Tendsto (fun q => (W q).re) atTop atBot :=
  tendsto_atTop_or_atBot_of_continuous_abs_atTop (fun q => (W q).re)
    (Complex.continuous_re.comp W.continuous) (tendsto_abs_re_shifted_ascent_atTop x ht E offset W hUpper hPhase)

end
end AggarwalHuang
