import AggarwalHuang.DysonMidquantileSharpHeight
import AggarwalHuang.DysonHalfPhaseArctanRemainder

/-!
# The Gaussian Morse scale at arbitrary half-integer Dyson phase saddles
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory

noncomputable section

theorem dysonSaddleWeightedResolvent_re {n : ℕ} (x : Fin n → ℝ) (u v : ℝ) :
    (dysonSaddleWeightedResolvent x u v ((u:ℂ)+(v:ℂ)*I)).re =
      ∑ i,(u-x i)/(dysonDistanceSq (u-x i) v)^2 := by
  unfold dysonSaddleWeightedResolvent
  rw [←Complex.reCLM_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let D := dysonDistanceSq (u-x i) v
  have hNorm : Complex.normSq ((u:ℂ)+(v:ℂ)*I-(x i:ℂ))=D := by
    simp [D,dysonDistanceSq,Complex.normSq_apply,pow_two]
  rw [Complex.reCLM_apply,mul_inv_rev,Complex.mul_re,←Complex.ofReal_inv,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.inv_re,hNorm]
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
  dsimp only [D]
  simp only [div_eq_mul_inv,←inv_pow]
  ring

theorem dysonSaddleHessian_im {n : ℕ} (x : Fin n → ℝ) (u v : ℝ) :
    (dysonSaddleHessian x u v).im =
      2*v*∑ i,(u-x i)/(dysonDistanceSq (u-x i) v)^2 := by
  simp only [dysonSaddleHessian,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    mul_one,sub_self,add_zero,zero_add,dysonSaddleWeightedResolvent_re]

theorem abs_arg_upper_sub_real_sub_hessian_drift_le (d : ℝ) {v : ℝ} (hv : 0 < v) :
    |Complex.arg ((d:ℂ)+(v:ℂ)*I)-Complex.arg (d:ℂ)-v*d/(d^2+v^2)-
      (2/3:ℝ)*v^3*d/(d^2+v^2)^2| ≤ 8*v^4/(d^2+v^2)^2 := by
  by_cases hd : d=0
  · subst d
    have hArg : Complex.arg ((0:ℂ)+(v:ℂ)*I)=Real.pi/2 := by
      apply Complex.arg_eq_pi_div_two_iff.mpr
      constructor
      · simp
      · simpa using hv
    simp only [Complex.ofReal_zero]
    rw [hArg]
    simp only [Complex.arg_zero,sub_zero,mul_zero,zero_div]
    have hRem : 8*v^4/((0:ℝ)^2+v^2)^2=(8:ℝ) := by
      norm_num
      field_simp
    rw [hRem,abs_of_nonneg (by positivity : 0 ≤ Real.pi/2)]
    linarith only [Real.pi_le_four]
  · rw [arg_upper_sub_real_eq_arctan hd hv]
    have hDrift : v*d/(d^2+v^2)=(v/d)/(1+(v/d)^2) := by field_simp
    have hCorr : (2/3:ℝ)*v^3*d/(d^2+v^2)^2 = (2/3:ℝ)*(v/d)^3/(1+(v/d)^2)^2 := by
      field_simp
    have hRem : 8*v^4/(d^2+v^2)^2 = 8*(v/d)^4/(1+(v/d)^2)^2 := by
      field_simp
    rw [hDrift,hCorr,hRem]
    exact abs_arctan_cubic_drift_remainder_le (v/d)

theorem dysonSaddlePhase_defect_bound_of_source_remainders {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (u v : ℝ)
    (hSource : ∀ i : Fin n,
      |Complex.arg (((u-x i:ℝ):ℂ)+(v:ℂ)*I)-Complex.arg ((u-x i:ℝ):ℂ)-
        v*(u-x i)/(dysonDistanceSq (u-x i) v)-
        (2/3:ℝ)*v^3*(u-x i)/(dysonDistanceSq (u-x i) v)^2| ≤
          8*v^4/(dysonDistanceSq (u-x i) v)^2) :
    |(finiteDysonPhase t (dysonGraphEdge t x u v) x ((u:ℂ)+(v:ℂ)*I)).im-
      Real.pi*(gueCountAbove u x:ℝ)-(v^2/3)*(dysonSaddleHessian x u v).im| ≤
        4*v^2*(dysonSaddleHessian x u v).re := by
  have hCorr : (v^2/3)*(dysonSaddleHessian x u v).im =
      ∑ i,(2/3:ℝ)*v^3*(u-x i)/(dysonDistanceSq (u-x i) v)^2 := by
    rw [dysonSaddleHessian_im,←mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [im_dysonSaddlePhase_sub_count_eq_arg_drift_sum x ht u v,hCorr,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hEach (i : Fin n) :
      |Complex.arg ((u:ℂ)+(v:ℂ)*I-(x i:ℂ))-Complex.arg ((u-x i:ℝ):ℂ)-
        v*(u-x i)/(dysonDistanceSq (u-x i) v)-
        (2/3:ℝ)*v^3*(u-x i)/(dysonDistanceSq (u-x i) v)^2| ≤
          8*v^4/(dysonDistanceSq (u-x i) v)^2 := by
    have he : (u:ℂ)+(v:ℂ)*I-(x i:ℂ) = ((u-x i:ℝ):ℂ)+(v:ℂ)*I := by push_cast; ring
    rw [he]
    exact hSource i
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEach i)).trans_eq
  rw [dysonSaddleHessian_re,dysonHeightMassSq]
  simp only [div_eq_mul_inv,←Finset.mul_sum]
  ring

theorem abs_dysonSaddlePhase_hessian_defect_le {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    |(finiteDysonPhase t (dysonGraphEdge t x u v) x ((u:ℂ)+(v:ℂ)*I)).im-
      Real.pi*(gueCountAbove u x:ℝ)-(v^2/3)*(dysonSaddleHessian x u v).im| ≤
        4*v^2*(dysonSaddleHessian x u v).re :=
  dysonSaddlePhase_defect_bound_of_source_remainders x ht u v
    (fun i => abs_arg_upper_sub_real_sub_hessian_drift_le (u-x i) hv)

theorem half_phase_morse_scale_of_defect_bound {n : ℕ} (x : Fin n → ℝ)
    (t u v : ℝ) (k : ℕ)
    (hPhase : (finiteDysonPhase t (dysonGraphEdge t x u v) x
      ((u:ℂ)+(v:ℂ)*I)).im=Real.pi*((k:ℝ)+1/2))
    (hDefect : |(finiteDysonPhase t (dysonGraphEdge t x u v) x
      ((u:ℂ)+(v:ℂ)*I)).im-Real.pi*(gueCountAbove u x:ℝ)-
      (v^2/3)*(dysonSaddleHessian x u v).im| ≤ 4*v^2*(dysonSaddleHessian x u v).re) :
    1 ≤ 5*v^2*‖dysonSaddleHessian x u v‖ := by
  let H := dysonSaddleHessian x u v
  let A := (finiteDysonPhase t (dysonGraphEdge t x u v) x ((u:ℂ)+(v:ℂ)*I)).im-
    Real.pi*(gueCountAbove u x:ℝ)
  have hA : |A| ≤ 4*v^2*H.re+(v^2/3)*|H.im| := by
    have h := abs_add_le (A-(v^2/3)*H.im) ((v^2/3)*H.im)
    rw [sub_add_cancel,abs_mul,abs_of_nonneg (by positivity : 0 ≤ v^2/3)] at h
    exact h.trans (add_le_add_left hDefect _)
  have hNorm : |A| ≤ 5*v^2*‖H‖ := by
    have hR := mul_le_mul_of_nonneg_left (Complex.re_le_norm H) (show 0 ≤ 4*v^2 by positivity)
    have hI := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm H) (show 0 ≤ v^2/3 by positivity)
    have hV : 0 ≤ v^2*‖H‖ := by positivity
    nlinarith only [hA,hR,hI,hV]
  let c := gueCountAbove u x
  have hGap : 1/2 ≤ |(k:ℝ)+1/2-(c:ℝ)| := by
    rcases le_or_gt c k with h | h
    · have hc : (c:ℝ) ≤ k := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith only [hc])]
      linarith only [hc]
    · have hc : (k:ℝ)+1 ≤ c := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith only [hc])]
      linarith only [hc]
  have hPiGap := mul_le_mul_of_nonneg_left hGap Real.pi_pos.le
  have hPi := Real.two_le_pi
  have hOne : 1 ≤ |A| := by
    dsimp only [A]
    rw [hPhase,←mul_sub,abs_mul,abs_of_pos Real.pi_pos]
    change 1 ≤ Real.pi*|(k:ℝ)+1/2-(c:ℝ)|
    nlinarith only [hPiGap,hPi]
  exact hOne.trans hNorm

/-- The natural Gaussian saddle width is universally bounded by a constant
times the saddle height at every half-integer phase, for arbitrary sources. -/
theorem one_le_five_sq_height_mul_norm_dysonSaddleHessian {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (k : ℕ)
    (hPhase : (finiteDysonPhase t (dysonGraphEdge t x u v) x
      ((u:ℂ)+(v:ℂ)*I)).im=Real.pi*((k:ℝ)+1/2)) :
    1 ≤ 5*v^2*‖dysonSaddleHessian x u v‖ :=
  half_phase_morse_scale_of_defect_bound x t u v k hPhase
    (abs_dysonSaddlePhase_hessian_defect_le x ht hv)

theorem dysonSaddle_height_sq_le_count_mul_time {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) :
    v^2 ≤ (n:ℝ)*t := by
  have hEach (i : Fin n) : (dysonDistanceSq (u-x i) v)⁻¹ ≤ (v^2)⁻¹ := by
    apply inv_anti₀ (sq_pos_of_pos hv)
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hSum : t⁻¹ ≤ (n:ℝ)*(v^2)⁻¹ := by
    rw [←hMass]
    unfold dysonHeightMass
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEach i)
  have hDiv : 1/t ≤ (n:ℝ)/v^2 := by simpa only [one_div,div_eq_mul_inv,one_mul] using hSum
  simpa only [one_mul] using (div_le_div_iff₀ ht (sq_pos_of_pos hv)).mp hDiv

theorem sq_height_mul_norm_dysonSaddleHessian_le_two_count {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) :
    v^2*‖dysonSaddleHessian x u v‖ ≤ 2*(n:ℝ) := by
  have hV : v^2/t ≤ (n:ℝ) := (div_le_iff₀ ht).mpr
    (dysonSaddle_height_sq_le_count_mul_time x ht hv hMass)
  calc
    _ ≤ v^2*(2/t) := mul_le_mul_of_nonneg_left (norm_dysonSaddleHessian_le x ht hv hMass) (sq_nonneg _)
    _ = 2*(v^2/t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hV (by norm_num)

/-- The number of logarithmic scales between the Gaussian width and the saddle
height depends only on the particle count, even for arbitrarily spread sources. -/
theorem log_one_add_five_morseScale_le_five_log_count {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (hN : (2:ℝ) ≤ n) :
    Real.log (1+5*v^2*‖dysonSaddleHessian x u v‖) ≤ 5*Real.log (n:ℝ) := by
  have hScale := sq_height_mul_norm_dysonSaddleHessian_le_two_count x ht hv hMass
  have hFourth : (16:ℝ) ≤ (n:ℝ)^4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hN 4
    norm_num at h
    exact h
  have hFifth : 16*(n:ℝ) ≤ (n:ℝ)^5 := by
    have h := mul_le_mul_of_nonneg_right hFourth (Nat.cast_nonneg n)
    nlinarith only [h]
  have hUpper : 1+5*v^2*‖dysonSaddleHessian x u v‖ ≤ (n:ℝ)^5 := by
    linarith only [hScale,hN,hFifth]
  have h := Real.log_le_log (by positivity : 0 < 1+5*v^2*‖dysonSaddleHessian x u v‖) hUpper
  simpa only [Real.log_pow,Nat.cast_ofNat] using h

/-- The actual saddle at every empirical mid-quantile, with all conditions proved
from the finite source and positive time. No source bound is an input. -/
theorem dyson_midquantile_saddle_data {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (i : Fin (m+1)) :
    let μ : Measure ℝ := dysonEmpiricalLaw x
    let hμ := dysonEmpiricalLaw_ne_zero x
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    let q := upperTailQuantile (fun s => ν.real (Ici s)) (((i.val:ℝ)+1/2)/criticalCount m)
    let w := stieltjesSubordination μ hμ hτ (q:ℂ)
    0 < w.im ∧ dysonHeightMass x w.re w.im=t⁻¹ ∧ dysonGraphEdge t x w.re w.im=q ∧
      (finiteDysonPhase t (dysonGraphEdge t x w.re w.im) x
        ((w.re:ℂ)+(w.im:ℂ)*I)).im=Real.pi*((i.val:ℝ)+1/2) := by
  intro μ hμ hτ ν q w
  let R := ∑ j, |x j|
  have hR (j : Fin (m+1)) : |x j| ≤ R :=
    Finset.single_le_sum (fun k _ => abs_nonneg (x k)) (Finset.mem_univ j)
  have hN := criticalCount_pos m
  have hPos := dyson_midquantile_subordination_im_pos x ht hR i
  change 0 < w.im at hPos
  obtain ⟨hMass,hEdge⟩ := dysonSaddle_of_subordination_im_pos x ht q hPos
  change dysonHeightMass x w.re w.im = t⁻¹ at hMass
  change dysonGraphEdge t x w.re w.im = q at hEdge
  have hSupport := ae_bound_dysonEmpiricalLaw hR
  letI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hSupport
  letI : NullSingletonClass ν := noAtoms_semicircleFreeConvolutionMeasure μ hμ hτ
  have hLevel : ((i.val:ℝ)+1/2)/criticalCount m < μ.real univ := by
    rw [show μ.real univ = 1 by simp [μ]]
    apply (div_lt_one hN).mpr
    have hi : (i.val:ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    dsimp only [criticalCount]
    linarith only [hi]
  have hTail := semicircleFreeConvolutionMeasure_quantile_tail μ hμ hτ hSupport
    (div_pos (by positivity : 0 < (i.val:ℝ)+1/2) hN) hLevel
  change ν.real (Ici q) = ((i.val:ℝ)+1/2)/criticalCount m at hTail
  have hTail' : ν.real (Ioi q) = ((i.val:ℝ)+1/2)/criticalCount m := by
    rw [← hTail]
    change (ν (Ioi q)).toReal = (ν (Ici q)).toReal
    rw [measure_congr (Ioi_ae_eq_Ici (μ := ν) (a := q))]
  have hPhase := im_finiteDysonPhase_eq_semicircleConvolution_tail x ht hR q
  change (finiteDysonPhase t q x w).im = Real.pi*criticalCount m*ν.real (Ioi q) at hPhase
  rw [hTail',mul_assoc,mul_div_cancel₀ _ hN.ne'] at hPhase
  have hW : (w.re:ℂ)+(w.im:ℂ)*I = w := by simp
  have hP : (finiteDysonPhase t (dysonGraphEdge t x w.re w.im) x
      ((w.re:ℂ)+(w.im:ℂ)*I)).im = Real.pi*((i.val:ℝ)+1/2) := by
    rw [hEdge,hW]
    exact hPhase
  exact ⟨hPos,hMass,hEdge,hP⟩

/-- All quantitative saddle controls hold at the actual empirical mid-quantile,
without a diameter, gap, monotonicity, or strictness hypothesis on the source. -/
theorem dyson_midquantile_saddle_controls {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (i : Fin (m+1)) :
    let μ : Measure ℝ := dysonEmpiricalLaw x
    let hμ := dysonEmpiricalLaw_ne_zero x
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    let q := upperTailQuantile (fun s => ν.real (Ici s)) (((i.val:ℝ)+1/2)/criticalCount m)
    let w := stieltjesSubordination μ hμ hτ (q:ℂ)
    Real.sqrt t/2 < w.im ∧
      1 ≤ 5*w.im^2*‖dysonSaddleHessian x w.re w.im‖ ∧
      ‖dysonSaddleHessian x w.re w.im‖ ≤
        4*criticalCount m*(dysonSaddleHessian x w.re w.im).re := by
  intro μ hμ hτ ν q w
  obtain ⟨hPos,hMass,-,hPhase⟩ := dyson_midquantile_saddle_data x ht i
  refine ⟨sqrt_time_div_two_lt_dysonSaddle_height x ht hPos hMass i.val hPhase,
    one_le_five_sq_height_mul_norm_dysonSaddleHessian x ht hPos i.val hPhase,?_⟩
  simpa only [w,q,ν,μ,criticalCount,Nat.cast_add,Nat.cast_one] using
    norm_dysonSaddleHessian_le_four_count_re x ht hPos hMass i.val hPhase

end
end AggarwalHuang
