import AggarwalHuang.DysonSaddleCondition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Cubic phase cancellation at arbitrary empirical Dyson saddles

The argument and saddle drift cancel to third order near the real axis. This
removes the particle-count factor in the lower bound for half-integer saddles.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory

noncomputable section

theorem arctan_sub_div_one_add_sq_bounds {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ Real.arctan r-r/(1+r^2) ∧ Real.arctan r-r/(1+r^2) ≤ r^3 := by
  let f := fun q : ℝ => Real.arctan q-q/(1+q^2)
  have hD (q : ℝ) : HasDerivAt f (2*q^2/(1+q^2)^2) q := by
    have hDen : 1+q^2 ≠ 0 := ne_of_gt (by positivity)
    have h := (Real.hasDerivAt_arctan q).sub
      ((hasDerivAt_id q).div ((hasDerivAt_const q (1:ℝ)).add ((hasDerivAt_id q).pow 2)) hDen)
    simp only [Pi.add_apply,Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,
      mul_one,zero_add,one_mul] at h
    convert h using 1
    · rfl
    · field_simp
      ring
  have hMono : MonotoneOn f (Ici (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun q _ => (hD q).continuousAt.continuousWithinAt)
      (fun q _ => (hD q).differentiableAt.differentiableWithinAt)
    intro q _
    rw [(hD q).deriv]
    positivity
  have hLow := hMono (show (0:ℝ) ∈ Ici 0 by simp) hr hr
  have hNonneg : 0 ≤ f r := by simpa only [f,Real.arctan_zero,zero_div,sub_self] using hLow
  have hDG (q : ℝ) : HasDerivAt (fun a : ℝ => a-Real.arctan a) (1-1/(1+q^2)) q :=
    (hasDerivAt_id q).sub (Real.hasDerivAt_arctan q)
  have hMonoG : MonotoneOn (fun a : ℝ => a-Real.arctan a) (Ici (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun q _ => (hDG q).continuousAt.continuousWithinAt)
      (fun q _ => (hDG q).differentiableAt.differentiableWithinAt)
    intro q _
    rw [(hDG q).deriv]
    exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < 1+q^2)).mpr (by nlinarith only [sq_nonneg q]))
  have hUpper : Real.arctan r ≤ r := by
    have h := hMonoG (show (0:ℝ) ∈ Ici 0 by simp) hr hr
    simpa only [Real.arctan_zero,sub_self,sub_nonneg] using h
  refine ⟨hNonneg,?_⟩
  calc
    _ ≤ r-r/(1+r^2) := sub_le_sub_right hUpper _
    _ = r^3/(1+r^2) := by field_simp; ring
    _ ≤ r^3 := div_le_self (by positivity) (by nlinarith only [sq_nonneg r])

theorem abs_arctan_sub_div_one_add_sq_le_cube (r : ℝ) :
    |Real.arctan r-r/(1+r^2)| ≤ |r|^3 := by
  rcases le_or_gt 0 r with hr | hr
  · obtain ⟨hLow,hUpper⟩ := arctan_sub_div_one_add_sq_bounds hr
    rwa [abs_of_nonneg hLow,abs_of_nonneg hr]
  · obtain ⟨hLow,hUpper⟩ := arctan_sub_div_one_add_sq_bounds (neg_nonneg.mpr hr.le)
    have hEq : Real.arctan (-r)-(-r)/(1+(-r)^2) = -(Real.arctan r-r/(1+r^2)) := by
      rw [Real.arctan_neg]
      ring
    rw [hEq] at hLow hUpper
    rw [abs_of_nonpos (by linarith only [hLow]),abs_of_nonpos hr.le]
    exact hUpper

theorem arg_upper_sub_real_eq_arctan {d v : ℝ} (hd : d ≠ 0) (hv : 0 < v) :
    Complex.arg ((d:ℂ)+(v:ℂ)*I)-Complex.arg (d:ℂ) = Real.arctan (v/d) := by
  let z := (d:ℂ)+(v:ℂ)*I
  have hRe : z.re=d := by simp [z]
  have hIm : z.im=v := by simp [z]
  rcases lt_or_gt_of_ne hd with hd | hd
  · have hRe' : 0 < (-z).re := by simpa only [Complex.neg_re,hRe] using neg_pos.mpr hd
    have hRange := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hRe'))
    have hTan : Real.tan (Complex.arg (-z)) = v/d := by
      rw [Complex.tan_arg]
      simp only [Complex.neg_im,Complex.neg_re,hIm,hRe]
      simp
    change Complex.arg z-Complex.arg (d:ℂ) = _
    rw [Complex.arg_ofReal_of_neg hd,← Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by rwa [hIm]),
      ←hTan,Real.arctan_tan hRange.1 hRange.2]
  · have hRange := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rwa [hRe])))
    have hTan : Real.tan (Complex.arg z) = v/d := by rw [Complex.tan_arg,hIm,hRe]
    change Complex.arg z-Complex.arg (d:ℂ) = _
    rw [Complex.arg_ofReal_of_nonneg hd.le,sub_zero,←hTan,Real.arctan_tan hRange.1 hRange.2]

/-- A single source's argument minus its saddle drift has a cubic remainder. -/
theorem abs_arg_upper_sub_real_sub_drift_le {d v : ℝ} (hd : d ≠ 0) (hv : 0 < v) :
    |Complex.arg ((d:ℂ)+(v:ℂ)*I)-Complex.arg (d:ℂ)-v*d/(d^2+v^2)| ≤ v^3/|d|^3 := by
  rw [arg_upper_sub_real_eq_arctan hd hv]
  have hDrift : v*d/(d^2+v^2) = (v/d)/(1+(v/d)^2) := by
    field_simp
  rw [hDrift]
  simpa only [abs_div,abs_of_pos hv,div_pow] using abs_arctan_sub_div_one_add_sq_le_cube (v/d)

theorem im_dysonSaddlePhase_sub_count_eq_arg_drift_sum {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    let y := dysonGraphEdge t x u v
    let s := (u:ℂ)+(v:ℂ)*I
    (finiteDysonPhase t y x s).im-Real.pi*(gueCountAbove u x:ℝ) =
      ∑ i, (Complex.arg (s-(x i:ℂ))-Complex.arg ((u-x i:ℝ):ℂ)-
        v*(u-x i)/(dysonDistanceSq (u-x i) v)) := by
  intro y s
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
    rw [←hReal,add_sub_assoc,←Finset.sum_sub_distrib]
    simp only [Complex.imCLM_apply,Complex.log_im,←Complex.ofReal_sub]
  have hDrift : (u-y)*v/t = -∑ i, v*(u-x i)/(dysonDistanceSq (u-x i) v) := by
    dsimp only [y,dysonGraphEdge,dysonHeightFirst]
    simp_rw [mul_div_assoc]
    rw [←Finset.mul_sum]
    field_simp
    ring
  rw [hPhase,hDrift]
  conv_rhs => rw [Finset.sum_sub_distrib]
  ring

/-- At heights below `sqrt(t)/2` the phase's distance from its integer real-axis
value is cubic in `v/sqrt(t)`, independently of the number of particles. -/
theorem abs_im_dysonSaddlePhase_sub_count_le_cubic {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hSmall : v ≤ Real.sqrt t/2) :
    let s := (u:ℂ)+(v:ℂ)*I
    |(finiteDysonPhase t (dysonGraphEdge t x u v) x s).im-
      Real.pi*(gueCountAbove u x:ℝ)| ≤ 4*v^3/(t*Real.sqrt t) := by
  intro s
  let r := Real.sqrt t
  let D (i : Fin n) := dysonDistanceSq (u-x i) v
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hSq : r^2=t := Real.sq_sqrt ht.le
  have hVSq : v^2 ≤ t/4 := by
    have h := (sq_le_sq₀ hv.le (show 0 ≤ Real.sqrt t/2 by positivity)).mpr hSmall
    rw [div_pow,Real.sq_sqrt ht.le] at h
    norm_num at h ⊢
    exact h
  have hD (i : Fin n) : 0 < D i :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hTime (i : Fin n) : t ≤ D i := by
    have hInv : (D i)⁻¹ ≤ t⁻¹ := by
      rw [←hMass]
      exact Finset.single_le_sum (fun j _ => inv_nonneg.mpr (hD j).le) (Finset.mem_univ i)
    exact (inv_le_inv₀ (hD i) ht).mp hInv
  have hAbs (i : Fin n) : r/2 ≤ |u-x i| := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ r/2) (abs_nonneg _)).mp
    have h := hTime i
    dsimp only [D,dysonDistanceSq] at h
    rw [div_pow,sq_abs]
    norm_num
    nlinarith only [h,hVSq,hSq]
  have hUpper (i : Fin n) : D i ≤ 2*|u-x i|^2 := by
    have h := hTime i
    dsimp only [D,dysonDistanceSq] at h ⊢
    rw [sq_abs]
    nlinarith only [h,hVSq]
  have hEach (i : Fin n) :
      |Complex.arg (s-(x i:ℂ))-Complex.arg ((u-x i:ℝ):ℂ)-v*(u-x i)/(D i)| ≤
        (4*v^3/r)*(D i)⁻¹ := by
    have ha : 0 < |u-x i| := (half_pos hr).trans_le (hAbs i)
    have hne : u-x i ≠ 0 := abs_pos.mp ha
    have hArg := abs_arg_upper_sub_real_sub_drift_le hne hv
    have he : s-(x i:ℂ) = ((u-x i:ℝ):ℂ)+(v:ℂ)*I := by dsimp only [s]; push_cast; ring
    rw [he]
    apply hArg.trans
    have hInv : 1/|u-x i|^3 ≤ 4/(r*D i) := by
      apply (div_le_div_iff₀ (pow_pos ha 3) (mul_pos hr (hD i))).mpr
      have hR : r ≤ 2*|u-x i| := by linarith only [hAbs i]
      have h := mul_le_mul hR (hUpper i) (hD i).le (by positivity : 0 ≤ 2*|u-x i|)
      nlinarith only [h]
    calc
      _ = v^3*(1/|u-x i|^3) := by ring
      _ ≤ v^3*(4/(r*D i)) := mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = _ := by field_simp
  rw [im_dysonSaddlePhase_sub_count_eq_arg_drift_sum x ht u v]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEach i)).trans_eq
  rw [←Finset.mul_sum]
  have hSum : ∑ i, (D i)⁻¹=t⁻¹ := hMass
  rw [hSum]
  dsimp only [r]
  field_simp

/-- Every half-integer phase saddle has height at least a fixed multiple of
`sqrt(t)`. The estimate is uniform in the number and positions of the sources. -/
theorem sqrt_time_div_two_lt_dysonSaddle_height {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hPhase : (finiteDysonPhase t (dysonGraphEdge t x u v) x
      ((u:ℂ)+(v:ℂ)*I)).im=Real.pi*((k:ℝ)+1/2)) :
    Real.sqrt t/2 < v := by
  by_contra! hSmall
  have hBound := abs_im_dysonSaddlePhase_sub_count_le_cubic x ht hv hMass hSmall
  dsimp only at hBound
  have hr : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hCube : 8*v^3 ≤ t*Real.sqrt t := by
    have h := pow_le_pow_left₀ hv.le hSmall 3
    have he : (Real.sqrt t)^3=t*Real.sqrt t := by
      calc
        _ = (Real.sqrt t)^2*Real.sqrt t := by ring
        _ = _ := by rw [Real.sq_sqrt ht.le]
    rw [div_pow,he] at h
    norm_num at h
    linarith only [h]
  have hError : 4*v^3/(t*Real.sqrt t) ≤ 1/2 :=
    (div_le_iff₀ (mul_pos ht hr)).mpr (by linarith only [hCube])
  let c := gueCountAbove u x
  have hGap : 1/2 ≤ |(k:ℝ)+1/2-(c:ℝ)| := by
    rcases le_or_gt c k with h | h
    · have hc : (c:ℝ) ≤ k := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith only [hc])]
      linarith only [hc]
    · have hc : (k:ℝ)+1 ≤ c := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith only [hc])]
      linarith only [hc]
  rw [hPhase,←mul_sub,abs_mul,abs_of_pos Real.pi_pos] at hBound
  have hPiGap := mul_le_mul_of_nonneg_left hGap Real.pi_pos.le
  have hPi := Real.two_le_pi
  change Real.pi*|(k:ℝ)+1/2-(c:ℝ)| ≤ _ at hBound
  nlinarith only [hBound,hError,hPiGap,hPi]

/-- Cubic phase cancellation reduces the universal Hessian condition-number
bound at mid-quantiles from cubic to linear in the particle count. -/
theorem norm_dysonSaddleHessian_le_four_count_re {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hPhase : (finiteDysonPhase t (dysonGraphEdge t x u v) x
      ((u:ℂ)+(v:ℂ)*I)).im=Real.pi*((k:ℝ)+1/2)) :
    ‖dysonSaddleHessian x u v‖ ≤ 4*(n:ℝ)*(dysonSaddleHessian x u v).re := by
  have hHeight := sqrt_time_div_two_lt_dysonSaddle_height x ht hv hMass k hPhase
  have hSq : t ≤ 4*v^2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg t) (show 0 ≤ 2*v by positivity)).mpr
      (by linarith only [hHeight] : Real.sqrt t ≤ 2*v)
    rw [Real.sq_sqrt ht.le] at h
    nlinarith only [h]
  have hRe := count_time_sq_mul_re_dysonSaddleHessian_ge x ht hv hMass
  have hLower : 2 ≤ 4*(n:ℝ)*t*(dysonSaddleHessian x u v).re := by
    apply (mul_le_mul_iff_left₀ ht).mp
    nlinarith only [hSq,hRe]
  have hUpper := norm_dysonSaddleHessian_le x ht hv hMass
  apply (mul_le_mul_iff_left₀ ht).mp
  have h := (le_div_iff₀ ht).mp hUpper
  nlinarith only [h,hLower]

/-- A source-independent height lower bound for every actual empirical mid-quantile. -/
theorem dyson_midquantile_subordination_im_gt_sqrt_time_div_two {m : ℕ} (x : Fin (m+1) → ℝ)
    {t R : ℝ} (ht : 0 < t) (hR : ∀ i, |x i| ≤ R) (i : Fin (m+1)) :
    let μ : Measure ℝ := dysonEmpiricalLaw x
    let hμ := dysonEmpiricalLaw_ne_zero x
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    let q := upperTailQuantile (fun s => ν.real (Ici s)) (((i.val:ℝ)+1/2)/criticalCount m)
    Real.sqrt t/2 < (stieltjesSubordination μ hμ hτ (q:ℂ)).im := by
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
  exact sqrt_time_div_two_lt_dysonSaddle_height x ht hPos hMass i.val hP

end
end AggarwalHuang
