import AggarwalHuang.DysonMidquantileHeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A quantitative saddle-height bound at empirical mid-quantiles

A half-integer phase cannot approach its integer real-axis value unless the
saddle has height at least a constant times `sqrt(t)/n`. This is independent of
the diameter and separation of the starting points.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory

noncomputable section

theorem abs_arg_sub_arg_real_le {z : ℂ} (hz : 0 ≤ z.im) {d : ℝ}
    (hd : 0 < d) (hDist : d ≤ ‖z‖) :
    |Complex.arg z-Complex.arg (z.re:ℂ)| ≤ Real.pi/2*z.im/d := by
  let r := z.im/‖z‖
  have hNorm : 0 < ‖z‖ := hd.trans_le hDist
  have hr : 0 ≤ r := div_nonneg hz hNorm.le
  have hr1 : r ≤ 1 := (div_le_one hNorm).mpr (Complex.im_le_norm z)
  have hA : 0 ≤ Real.arcsin r := Real.arcsin_nonneg.mpr hr
  have hJordan := Real.mul_le_sin hA (Real.arcsin_le_pi_div_two r)
  rw [Real.sin_arcsin (by linarith only [hr]) hr1] at hJordan
  have hB : Real.arcsin r ≤ Real.pi/2*r := by
    have h := (div_le_iff₀ Real.pi_pos).mp (show 2*Real.arcsin r/Real.pi ≤ r by
      convert hJordan using 1
      ring)
    linarith only [h]
  have hEq : |Complex.arg z-Complex.arg (z.re:ℂ)| = Real.arcsin r := by
    rcases lt_or_ge z.re 0 with hNeg | hPos
    · rw [Complex.arg_of_re_neg_of_im_nonneg hNeg hz,
        Complex.arg_ofReal_of_neg hNeg]
      simp only [Complex.neg_im,neg_div,Real.arcsin_neg,add_sub_cancel_right,abs_neg]
      exact abs_of_nonneg hA
    · rw [Complex.arg_of_re_nonneg hPos,Complex.arg_ofReal_of_nonneg hPos,sub_zero,
        abs_of_nonneg hA]
  rw [hEq]
  apply hB.trans
  dsimp only [r]
  have h := div_le_div_of_nonneg_left hz hd hDist
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ Real.pi/2 by positivity)
  convert h' using 1
  ring

/-- Every source is at least `sqrt(t)` away from a positive mass saddle. -/
theorem sqrt_time_le_norm_sub_dysonSaddle {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (i : Fin n) :
    Real.sqrt t ≤ ‖(u:ℂ)+(v:ℂ)*I-(x i:ℂ)‖ := by
  let D (j : Fin n) := dysonDistanceSq (u-x j) v
  have hD (j : Fin n) : 0 < D j :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hEach : (D i)⁻¹ ≤ t⁻¹ := by
    rw [← hMass]
    exact Finset.single_le_sum (fun j _ => inv_nonneg.mpr (hD j).le) (Finset.mem_univ i)
  have htD : t ≤ D i := (inv_le_inv₀ (hD i) ht).mp hEach
  have hNorm : ‖(u:ℂ)+(v:ℂ)*I-(x i:ℂ)‖^2 = D i := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [D,dysonDistanceSq,pow_two]
  have hs := Real.sq_sqrt ht.le
  nlinarith only [hs,htD,hNorm,Real.sqrt_nonneg t,
    norm_nonneg ((u:ℂ)+(v:ℂ)*I-(x i:ℂ))]

/-- The imaginary phase differs from its integer source-count value by at most
a universal constant times `n*v/sqrt(t)`. -/
theorem abs_im_finiteDysonPhase_sub_source_count_le {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) :
    let y := dysonGraphEdge t x u v
    |(finiteDysonPhase t y x ((u:ℂ)+(v:ℂ)*I)).im-
      Real.pi*(gueCountAbove u x:ℝ)| ≤ 3*(n:ℝ)*v/Real.sqrt t := by
  intro y
  let s := (u:ℂ)+(v:ℂ)*I
  let d := Real.sqrt t
  have hd : 0 < d := Real.sqrt_pos.mpr ht
  have hdsq : d^2 = t := Real.sq_sqrt ht.le
  have hDist := sqrt_time_le_norm_sub_dysonSaddle x ht hv hMass
  have hQuad : (((s-(y:ℂ))^2/((2*t:ℝ):ℂ)).im) = (u-y)*v/t := by
    simp [s,pow_two,Complex.div_im,Complex.normSq_ofReal]
    field_simp
    ring
  have hPhase : (finiteDysonPhase t y x s).im-Real.pi*(gueCountAbove u x:ℝ) =
      (u-y)*v/t+∑ i, (Complex.arg (s-(x i:ℂ))-Complex.arg ((u-x i:ℝ):ℂ)) := by
    have hReal := im_finiteDysonPhase_ofReal_eq_count x t y u
    have hRealQuad : ((((u:ℂ)-(y:ℂ))^2/((2*t:ℝ):ℂ)).im) = 0 := by
      have he : ((u:ℂ)-(y:ℂ))^2/((2*t:ℝ):ℂ) = (((u-y)^2/(2*t):ℝ):ℂ) := by push_cast; rfl
      rw [he,Complex.ofReal_im]
    unfold finiteDysonPhase at hReal ⊢
    rw [Complex.add_im,hQuad,← Complex.imCLM_apply,map_sum]
    rw [Complex.add_im,hRealQuad,zero_add,← Complex.imCLM_apply,map_sum] at hReal
    rw [← hReal,add_sub_assoc,← Finset.sum_sub_distrib]
    simp only [Complex.imCLM_apply,Complex.log_im,← Complex.ofReal_sub]
  have hArg (i : Fin n) :
      |Complex.arg (s-(x i:ℂ))-Complex.arg ((u-x i:ℝ):ℂ)| ≤ Real.pi/2*v/d := by
    simpa only [s,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,sub_zero,add_zero,zero_add] using
      abs_arg_sub_arg_real_le (z := s-(x i:ℂ))
        (by simpa [s] using hv.le) hd (hDist i)
  have hArgSum : |∑ i, (Complex.arg (s-(x i:ℂ))-Complex.arg ((u-x i:ℝ):ℂ))| ≤
      (n:ℝ)*(Real.pi/2*v/d) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hArg i)
  have hDriftEach (i : Fin n) :
      |u-x i|/(dysonDistanceSq (u-x i) v) ≤ d⁻¹ := by
    have hNorm := hDist i
    have hSq : ‖s-(x i:ℂ)‖^2 = dysonDistanceSq (u-x i) v := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp [s,dysonDistanceSq,pow_two]
    have hAbs : |u-x i| ≤ ‖s-(x i:ℂ)‖ := by
      simpa [s] using Complex.abs_re_le_norm (s-(x i:ℂ))
    have hPos : 0 < ‖s-(x i:ℂ)‖ := hd.trans_le hNorm
    have hMul : d*|u-x i| ≤ dysonDistanceSq (u-x i) v := by
      have h := mul_le_mul hNorm hAbs (abs_nonneg _) hPos.le
      nlinarith only [h,hSq]
    rw [inv_eq_one_div]
    exact (div_le_div_iff₀ (by dsimp [dysonDistanceSq]; positivity) hd).mpr (by
      nlinarith only [hMul])
  have hDrift : |u-y|/t ≤ (n:ℝ)/d := by
    have he : (u-y)/t = -∑ i, (u-x i)/(dysonDistanceSq (u-x i) v) := by
      dsimp only [y,dysonGraphEdge,dysonHeightFirst]
      field_simp
      ring
    rw [show |u-y|/t = |(u-y)/t| by rw [abs_div,abs_of_pos ht],he,abs_neg]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hEach (i : Fin n) : |(u-x i)/(dysonDistanceSq (u-x i) v)| ≤ d⁻¹ := by
      rw [abs_div,abs_of_pos (show 0 < dysonDistanceSq (u-x i) v from
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv))]
      exact hDriftEach i
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      div_eq_mul_inv] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEach i)
  rw [hPhase]
  apply (abs_add_le _ _).trans
  have hQuadBound : |(u-y)*v/t| ≤ (n:ℝ)*v/d := by
    rw [abs_div,abs_mul,abs_of_pos hv,abs_of_pos ht]
    have h := mul_le_mul_of_nonneg_right hDrift hv.le
    convert h using 1 <;> ring
  have hPi := Real.pi_le_four
  have hBase : 0 ≤ (n:ℝ)*v/d := by positivity
  change _ ≤ 3*(n:ℝ)*v/d
  calc
    _ ≤ (n:ℝ)*v/d+(n:ℝ)*(Real.pi/2*v/d) := add_le_add hQuadBound hArgSum
    _ = (1+Real.pi/2)*((n:ℝ)*v/d) := by ring
    _ ≤ 3*((n:ℝ)*v/d) := mul_le_mul_of_nonneg_right (by linarith only [hPi]) hBase
    _ = _ := by ring

/-- A half-integer phase level keeps the saddle a definite distance above the
real line, with no condition on the starting configuration. -/
theorem sqrt_time_div_count_le_dysonSaddle_height {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (k : ℕ)
    (hPhase : (finiteDysonPhase t (dysonGraphEdge t x u v) x
      ((u:ℂ)+(v:ℂ)*I)).im = Real.pi*((k:ℝ)+1/2)) :
    Real.sqrt t/(3*(n:ℝ)) ≤ v := by
  have hN : 0 < (n:ℝ) := by
    have hNat : 0 < n := by simpa only [Fintype.card_fin] using (Fintype.card_pos (α := Fin n))
    exact_mod_cast hNat
  let c := gueCountAbove u x
  have hGap : 1/2 ≤ |(k:ℝ)+1/2-(c:ℝ)| := by
    rcases le_or_gt c k with h | h
    · have hc : (c:ℝ) ≤ k := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith only [hc])]
      linarith only [hc]
    · have hc : (k:ℝ)+1 ≤ c := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith only [hc])]
      linarith only [hc]
  have hBound := abs_im_finiteDysonPhase_sub_source_count_le x ht hv hMass
  dsimp only at hBound
  rw [hPhase,← mul_sub,abs_mul,abs_of_pos Real.pi_pos] at hBound
  have hPiGap := mul_le_mul_of_nonneg_left hGap Real.pi_pos.le
  have hOne : 1 ≤ Real.pi*|(k:ℝ)+1/2-(c:ℝ)| := by
    have hPi := Real.two_le_pi
    nlinarith only [hPiGap,hPi]
  have hRoot : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hRootBound : Real.sqrt t ≤ 3*(n:ℝ)*v := by
    have h := (le_div_iff₀ hRoot).mp (hOne.trans hBound)
    simpa only [one_mul] using h
  exact (div_le_iff₀ (by positivity : 0 < 3*(n:ℝ))).mpr (by simpa only [mul_comm] using hRootBound)

/-- A positive boundary subordination point is the actual finite Dyson saddle
for its observation coordinate. -/
theorem dysonSaddle_of_subordination_im_pos {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (y : ℝ)
    (hPos : 0 < (stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) (y:ℂ)).im) :
    let w := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) (y:ℂ)
    dysonHeightMass x w.re w.im = t⁻¹ ∧ dysonGraphEdge t x w.re w.im = y := by
  intro w
  let μ : Measure ℝ := dysonEmpiricalLaw x
  let hμ := dysonEmpiricalLaw_ne_zero x
  let hτ := mul_pos ht (criticalCount_pos m)
  let u := stieltjesSubordinationReal μ hμ hτ (y:ℂ)
  have hW : w = stieltjesBoundaryPoint μ (t*criticalCount m) u := by
    rw [show w = stieltjesSubordination μ hμ hτ (y:ℂ) from rfl,
      stieltjesSubordination,if_neg (by simp)]
  have hRe : w.re = u := by rw [hW]; simp only [stieltjesBoundaryPoint,stieltjesSpectralPoint_re]
  have hIm : w.im = stieltjesVerticalRoot μ (t*criticalCount m)⁻¹ u := by
    rw [hW]; simp only [stieltjesBoundaryPoint,stieltjesSpectralPoint_im]
  have hJ := stieltjesHeightIntegral_verticalRoot_eq
    (show 0 < stieltjesVerticalRoot μ (t*criticalCount m)⁻¹ u by rw [← hIm]; exact hPos)
  rw [← hIm,show μ = (dysonEmpiricalLaw x : Measure ℝ) from rfl,
    stieltjesHeightIntegral_dysonEmpiricalLaw] at hJ
  have hMass : dysonHeightMass x w.re w.im = t⁻¹ := by
    rw [hRe]
    have hC := criticalCount_pos m
    have h := congrArg (fun r : ℝ => r*criticalCount m) hJ
    rw [div_mul_cancel₀ _ hC.ne'] at h
    calc
      _ = (t*criticalCount m)⁻¹*criticalCount m := h
      _ = _ := by field_simp
  refine ⟨hMass,?_⟩
  have hD (i : Fin (m+1)) : 0 < dysonDistanceSq (w.re-x i) w.im :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hPos)
  rw [← dysonGraphEdge_eq_stieltjesBoundaryCoordinate x hPos.le hD hMass,hRe]
  change (stieltjesBoundaryOrderIso μ hμ hτ) u = y
  dsimp only [u,stieltjesSubordinationReal]
  rw [dif_neg (by simp),Complex.ofReal_re]
  exact (stieltjesBoundaryOrderIso μ hμ hτ).apply_symm_apply y

/-- Quantitative height of the actual saddle at every empirical mid-quantile. -/
theorem dyson_midquantile_subordination_im_ge {m : ℕ} (x : Fin (m+1) → ℝ)
    {t R : ℝ} (ht : 0 < t) (hR : ∀ i, |x i| ≤ R) (i : Fin (m+1)) :
    let μ : Measure ℝ := dysonEmpiricalLaw x
    let hμ := dysonEmpiricalLaw_ne_zero x
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    let q := upperTailQuantile (fun s => ν.real (Ici s)) (((i.val:ℝ)+1/2)/criticalCount m)
    Real.sqrt t/(3*criticalCount m) ≤ (stieltjesSubordination μ hμ hτ (q:ℂ)).im := by
  intro μ hμ hτ ν q
  let w := stieltjesSubordination μ hμ hτ (q:ℂ)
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
  simpa only [criticalCount,Nat.cast_add,Nat.cast_one,w] using
    sqrt_time_div_count_le_dysonSaddle_height x ht hPos hMass i.val hP

end
end AggarwalHuang
