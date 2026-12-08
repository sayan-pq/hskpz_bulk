import AggarwalHuang.VerticalGraphEntire

/-!
# Second-order poles on vertical graphs
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section

def VerticalGraph.vertical (c : ℝ) : VerticalGraph where
  path := verticalLinePoint c
  velocity := fun _ => I
  continuous_path := by unfold verticalLinePoint; fun_prop
  im_path := verticalLinePoint_im c
  hasDerivWithinAt_path := fun a => by
    have H := ((hasDerivAt_id a).ofReal_comp.mul_const I).const_add (c:ℂ)
    have h : HasDerivAt (verticalLinePoint c) I a := by
      unfold verticalLinePoint
      simpa only [id_eq, Complex.ofReal_one, one_mul] using H
    exact h.hasDerivWithinAt
  intervalIntegrable_velocity := fun _ _ => intervalIntegrable_const

set_option maxHeartbeats 700000 in
theorem VerticalGraph.integral_inv_sq_eq_endpoints (γ : VerticalGraph) (z : ℂ)
    (hz : (γ.path z.im).re ≠ z.re) {lo hi : ℝ} (hab : lo ≤ hi) :
    (∫ a in lo..hi, γ.velocity a*((γ.path a-z)^2)⁻¹) =
      (γ.path lo-z)⁻¹-(γ.path hi-z)⁻¹ := by
  have H := (γ.arc lo hi).integral_eq_sub_of_primitive hab
    (F := fun w => -(w-z)⁻¹) (f := fun w => ((w-z)^2)⁻¹) (by
      rintro w ⟨a,ha,rfl⟩
      have hD := (((hasDerivAt_id (γ.path a)).sub_const z).inv
        (sub_ne_zero.mpr (γ.path_ne hz a))).neg
      convert hD using 1
      · rfl
      · simp only [VerticalGraph.arc, id_eq, neg_div, one_div, neg_neg]
      · rfl)
    (by
      have hC : ContinuousOn (fun w : ℂ => (w-z)^2) (γ.path '' Icc lo hi) :=
        (continuousOn_id.sub continuousOn_const).pow 2
      exact hC.inv₀ (by
        rintro _ ⟨a,_,rfl⟩
        exact pow_ne_zero 2 (sub_ne_zero.mpr (γ.path_ne hz a))))
  change _ = -(γ.path hi-z)⁻¹ - -(γ.path lo-z)⁻¹ at H
  exact H.trans (by abel)

theorem VerticalGraph.tendsto_centered_inv_sq_integral (γ : VerticalGraph) (z : ℂ)
    (hz : (γ.path z.im).re ≠ z.re) :
    Tendsto (fun n : ℕ => ∫ a in z.im-(n:ℝ)..z.im+(n:ℝ),
      γ.velocity a*((γ.path a-z)^2)⁻¹) atTop (𝓝 0) := by
  have hInv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply squeeze_zero_norm' (a := fun n : ℕ => 2*(n:ℝ)⁻¹) ?_
    (by simpa only [mul_zero] using hInv.const_mul 2)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hN : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [γ.integral_inv_sq_eq_endpoints z hz (by linarith only [hN])]
  have hBound (sgn : ℝ) (hSign : sgn = 1 ∨ sgn = -1) :
      ‖(γ.path (z.im+sgn*(n:ℝ))-z)⁻¹‖ ≤ (n:ℝ)⁻¹ := by
    rw [norm_inv]
    apply inv_anti₀ hN
    have H := Complex.abs_im_le_norm (γ.path (z.im+sgn*(n:ℝ))-z)
    simp only [Complex.sub_im,γ.im_path,add_sub_cancel_left,abs_mul,abs_of_pos hN] at H
    rcases hSign with rfl | rfl <;> simpa using H
  have hLo := hBound (-1) (Or.inr rfl)
  have hHi := hBound 1 (Or.inl rfl)
  simpa only [neg_one_mul,one_mul,← sub_eq_add_neg,two_mul] using
    (norm_sub_le _ _).trans (add_le_add hLo hHi)

theorem norm_second_dslope_strip_le {f : ℂ → ℂ} (z : ℂ) (u a g : ℝ)
    (hFar : 1 ≤ |a-z.im|) (hf : ‖f (verticalLinePoint u a)‖ ≤ g) :
    ‖dslope (dslope f z) z (verticalLinePoint u a)‖ ≤
      g+‖deriv f z‖*|a-z.im|⁻¹+‖f z‖*(|a-z.im|⁻¹)^2 := by
  let w := verticalLinePoint u a
  have hN : |a-z.im| ≤ ‖w-z‖ := by
    simpa only [w,Complex.sub_im,verticalLinePoint_im] using Complex.abs_im_le_norm (w-z)
  have hPos : 0 < |a-z.im| := zero_lt_one.trans_le hFar
  have hNe : w ≠ z := by intro h; rw [h,sub_self,norm_zero] at hN; linarith only [hN,hPos]
  have hInv : ‖w-z‖⁻¹ ≤ |a-z.im|⁻¹ := inv_anti₀ hPos hN
  have hG : 0 ≤ g := (norm_nonneg _).trans hf
  have hF : ‖f w/(w-z)^2‖ ≤ g := by
    rw [norm_div,norm_pow]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ (hFar.trans hN))).trans hf
  have hF1 : ‖deriv f z*(w-z)⁻¹‖ ≤ ‖deriv f z‖*|a-z.im|⁻¹ := by
    rw [norm_mul,norm_inv]
    exact mul_le_mul_of_nonneg_left hInv (norm_nonneg _)
  have hF0 : ‖f z*((w-z)^2)⁻¹‖ ≤ ‖f z‖*(|a-z.im|⁻¹)^2 := by
    rw [norm_mul,norm_inv,norm_pow,← inv_pow]
    gcongr
  have hEq := second_dslope_decomposition f z w hNe
  have hG0 : dslope (dslope f z) z w =
      f w/(w-z)^2-deriv f z*(w-z)⁻¹-f z*((w-z)^2)⁻¹ := by linear_combination -hEq
  rw [hG0]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hF hF1)) hF0)

end

end AggarwalHuang
