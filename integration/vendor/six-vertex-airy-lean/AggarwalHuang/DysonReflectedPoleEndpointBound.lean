import AggarwalHuang.DysonReflectedPoleEndpointTransport

/-! # Bounds for the reflected pole integral on source contour subarcs -/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped ComplexConjugate

noncomputable section
set_option maxHeartbeats 1600000

theorem DysonContourArc.reflectedPoleIntegral_eq_endpoint_logs_of_graph_side
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b) (G : VerticalGraph)
    (hReflect : ∀ y, G.path (-y)=conj (G.path y)) {z : ℂ}
    (hRight : (G.path z.im).re ≤ z.re)
    (hLeft : ∀ p ∈ Icc a b, (U.path p).re < (G.path (U.path p).im).re)
    (hReal : conj (U.path a)=U.path a) :
    nativeReflectedPoleIntegral U z = Complex.log (z-U.path b)-Complex.log (z-conj (U.path b)) := by
  have hLeft' (p : ℝ) (hp : p ∈ Icc a b) :
      (U.conjugate.path p).re < (G.path (U.conjugate.path p).im).re := by
    change (conj (U.path p)).re < (G.path (conj (U.path p)).im).re
    rw [Complex.conj_im,hReflect,Complex.conj_re,Complex.conj_re]
    exact hLeft p hp
  have hU := U.integral_simplePole_of_slit hab z (-1) (by norm_num) (fun p hp => by
    simpa only [neg_one_mul,neg_sub] using
      sub_mem_slitPlane_of_graph_weak_right_strict_left G hRight (hLeft p hp))
  have hC := U.conjugate.integral_simplePole_of_slit hab z (-1) (by norm_num) (fun p hp => by
    simpa only [neg_one_mul,neg_sub] using
      sub_mem_slitPlane_of_graph_weak_right_strict_left G hRight (hLeft' p hp))
  unfold nativeReflectedPoleIntegral
  rw [hU,hC]
  simp only [neg_one_mul,neg_sub]
  change Complex.log (z-U.path b)-Complex.log (z-U.path a)-
      (Complex.log (z-conj (U.path b))-Complex.log (z-conj (U.path a))) = _
  rw [hReal]
  ring

theorem DysonContourArc.norm_reflectedPoleIntegral_sub_cauchy_difference_le
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b) {z : ℂ} (hz : 0 < z.im)
    (hUpper : ∀ p ∈ Icc a b, 0 ≤ (U.path p).im)
    (hAvoid : z ∉ U.path '' Icc a b) :
    ‖nativeReflectedPoleIntegral U z-U.integral (fun w => (w-z)⁻¹-(w-conj z)⁻¹)‖ ≤ 4*Real.pi := by
  let A : ℂ → ℂ := fun w => (w-z)⁻¹
  let B : ℂ → ℂ := fun w => (w-conj z)⁻¹
  have hContA : ContinuousOn A (U.path '' Icc a b) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun _ hw => sub_ne_zero.mpr fun he => hAvoid (he ▸ hw))
  have hSlit (p : ℝ) (hp : p ∈ Icc a b) : U.path p-conj z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    simp only [Complex.sub_im,Complex.conj_im,sub_neg_eq_add]
    exact (add_pos_of_nonneg_of_pos (hUpper p hp) hz).ne'
  have hContB : ContinuousOn B (U.path '' Icc a b) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (by
      rintro _ ⟨p,hp,rfl⟩
      exact Complex.slitPlane_ne_zero (hSlit p hp))
  have hSub : U.integral (fun w => A w-B w) = U.integral A-U.integral B := by
    unfold DysonContourArc.integral
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub (U.intervalIntegrable_integrand hab hContA)
      (U.intervalIntegrable_integrand hab hContB)
  have hConj : U.conjugate.integral A = conj (U.integral B) := by
    have hTerm : (fun p => U.conjugate.velocity p*A (U.conjugate.path p)) =
        fun p => conj (U.velocity p*B (U.path p)) := by
      funext p
      change conj (U.velocity p)*(conj (U.path p)-z)⁻¹ =
        conj (U.velocity p*(U.path p-conj z)⁻¹)
      rw [map_mul,Complex.conj_inv,map_sub,Complex.conj_conj]
    unfold DysonContourArc.integral
    rw [hTerm]
    simp only [intervalIntegral,integral_conj,map_sub]
  have hLogs : U.integral B=Complex.log (U.path b-conj z)-Complex.log (U.path a-conj z) := by
    have h := U.integral_simplePole_of_slit hab (conj z) 1 one_ne_zero (fun p hp => by
      simpa only [one_mul] using hSlit p hp)
    simpa only [B,one_mul] using h
  have hNorm (w : ℂ) : ‖Complex.log w-conj (Complex.log w)‖ ≤ 2*Real.pi := by
    rw [Complex.sub_conj,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),Complex.log_im]
    exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi w) (by norm_num)
  have hL : ‖U.integral B-conj (U.integral B)‖ ≤ 4*Real.pi := by
    rw [hLogs,map_sub]
    set X := Complex.log (U.path b-conj z)
    set Y := Complex.log (U.path a-conj z)
    rw [show X-Y-(conj X-conj Y)=(X-conj X)-(Y-conj Y) by ring]
    exact (norm_sub_le _ _).trans (by linarith only [hNorm (U.path b-conj z),hNorm (U.path a-conj z)])
  unfold nativeReflectedPoleIntegral
  rw [show (fun w => (w-z)⁻¹)=A from rfl,hConj]
  convert hL using 2
  rw [hSub]
  ring

theorem DysonContourArc.norm_reflectedPoleIntegral_le_cauchy_difference
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b) {z : ℂ} (hz : 0 < z.im)
    (hUpper : ∀ p ∈ Icc a b, 0 ≤ (U.path p).im)
    (hAvoid : z ∉ U.path '' Icc a b) :
    ‖nativeReflectedPoleIntegral U z‖ ≤
      ‖U.integral (fun w => (w-z)⁻¹-(w-conj z)⁻¹)‖+4*Real.pi := by
  let A := nativeReflectedPoleIntegral U z
  let B := U.integral (fun w => (w-z)⁻¹-(w-conj z)⁻¹)
  have h := U.norm_reflectedPoleIntegral_sub_cauchy_difference_le hab hz hUpper hAvoid
  change ‖A-B‖ ≤ _ at h
  change ‖A‖ ≤ ‖B‖+_
  calc
    ‖A‖ = ‖B+(A-B)‖ := by congr 1; ring
    _ ≤ ‖B‖+‖A-B‖ := norm_add_le _ _
    _ ≤ ‖B‖+4*Real.pi := add_le_add_right h _

end

end AggarwalHuang
