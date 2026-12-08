import AggarwalHuang.VerticalGraphPole

/-!
# The limiting simple-pole integral on a bounded vertical graph
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section

theorem VerticalGraph.tendsto_log_end_difference (γ : VerticalGraph)
    {B : ℝ} (hB : ∀ a : ℝ, |(γ.path a).re| ≤ B) (z : ℂ) :
    Tendsto (fun n : ℕ =>
      Complex.log ((-I)*(γ.path (z.im+(n:ℝ))-z))-
        Complex.log (I*(γ.path (z.im-(n:ℝ))-z))) atTop (𝓝 0) := by
  let d (sgn : ℝ) (n : ℕ) := ((γ.path (z.im+sgn*(n:ℝ))).re-z.re)/(n:ℝ)
  have hInv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hD (sgn : ℝ) : Tendsto (d sgn) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => (B+|z.re|)*(n:ℝ)⁻¹) ?_
      (by simpa only [mul_zero] using hInv.const_mul (B+|z.re|))
    intro n
    change ‖d sgn n‖ ≤ (B+|z.re|)*(n:ℝ)⁻¹
    rw [Real.norm_eq_abs,show (B+|z.re|)*(n:ℝ)⁻¹ = (B+|z.re|)/(n:ℝ) by ring]
    dsimp only [d]
    rw [abs_div,abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ) from Nat.cast_nonneg n)]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hB _) le_rfl)) (Nat.cast_nonneg n)
  let P (n : ℕ) : ℂ := 1-I*((d 1 n:ℝ):ℂ)
  let Q (n : ℕ) : ℂ := 1+I*((d (-1) n:ℝ):ℂ)
  have hP : Tendsto P atTop (𝓝 (1:ℂ)) := by
    simpa only [P,mul_zero,sub_zero,ofReal_zero] using
      tendsto_const_nhds.sub (((hD 1).ofReal).const_mul I)
  have hQ : Tendsto Q atTop (𝓝 (1:ℂ)) := by
    simpa only [Q,mul_zero,add_zero,ofReal_zero] using
      tendsto_const_nhds.add (((hD (-1)).ofReal).const_mul I)
  have hLog : ContinuousAt Complex.log (1:ℂ) :=
    continuousAt_clog (by apply Complex.mem_slitPlane_iff.mpr; left; norm_num)
  have h := (hLog.tendsto.comp hP).sub (hLog.tendsto.comp hQ)
  have hP₀ (n : ℕ) : P n ≠ 0 := by
    intro hn
    have hRe := congrArg Complex.re hn
    simp [P,Complex.sub_re,Complex.mul_re] at hRe
  have hQ₀ (n : ℕ) : Q n ≠ 0 := by
    intro hn
    have hRe := congrArg Complex.re hn
    simp [Q,Complex.add_re,Complex.mul_re] at hRe
  have hEq : ∀ᶠ n : ℕ in atTop,
      Complex.log ((-I)*(γ.path (z.im+(n:ℝ))-z))-
          Complex.log (I*(γ.path (z.im-(n:ℝ))-z)) =
        Complex.log (P n)-Complex.log (Q n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hN : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hP' : (-I)*(γ.path (z.im+(n:ℝ))-z) = ((n:ℝ):ℂ)*P n := by
      apply Complex.ext <;>
        simp only [P,d,one_mul,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
          Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
          Complex.one_re,Complex.one_im,γ.im_path,zero_mul,mul_zero,one_mul,mul_one,neg_zero,
          sub_zero,zero_sub,add_zero,zero_add]
      · ring
      · field_simp [hN.ne']
    have hQ' : I*(γ.path (z.im-(n:ℝ))-z) = ((n:ℝ):ℂ)*Q n := by
      apply Complex.ext <;>
        simp only [Q,d,neg_one_mul,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
          Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
          Complex.one_re,Complex.one_im,γ.im_path,zero_mul,mul_zero,one_mul,mul_one,sub_zero,
          zero_sub,add_zero,zero_add]
      · ring
      · field_simp [hN.ne']
        ring
    rw [hP',hQ',Complex.log_ofReal_mul hN (hP₀ n),Complex.log_ofReal_mul hN (hQ₀ n)]
    ring
  simpa only [sub_self] using h.congr' (hEq.mono fun _ hn => hn.symm)

theorem VerticalGraph.tendsto_centered_inv_integral (γ : VerticalGraph)
    {B : ℝ} (hB : ∀ a : ℝ, |(γ.path a).re| ≤ B) (z : ℂ)
    (hz : (γ.path z.im).re ≠ z.re) :
    Tendsto (fun n : ℕ => ∫ a in z.im-(n:ℝ)..z.im+(n:ℝ),
      γ.velocity a*(γ.path a-z)⁻¹) atTop
      (𝓝 (if z.re < (γ.path z.im).re then (Real.pi:ℂ)*I else -((Real.pi:ℂ)*I))) := by
  have h := (γ.tendsto_log_end_difference hB z).const_add
    (if z.re < (γ.path z.im).re then (Real.pi:ℂ)*I else -((Real.pi:ℂ)*I))
  simpa only [add_zero] using h.congr (fun n => (γ.integral_inv_eq_sign_and_logs z hz
    (by linarith only [Nat.cast_nonneg (α := ℝ) n])
    (by linarith only [Nat.cast_nonneg (α := ℝ) n])).symm)

end

end AggarwalHuang
