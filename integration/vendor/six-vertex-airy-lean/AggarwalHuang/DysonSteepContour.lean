import AggarwalHuang.DysonContourArcs
import AggarwalHuang.DysonHeightGraphVelocity
import AggarwalHuang.DysonPhaseRay
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A contour equal to the outgoing rays near the right saddle
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section

def dysonSteepCutoff (b r s : ℝ) : ℝ := Real.smoothTransition ((b-r-s)/r)

def dysonSteepHeight (b r : ℝ) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  dysonSteepCutoff b r s*v s+(1-dysonSteepCutoff b r s)*(Real.sqrt 3*(b-s))

theorem dysonSteepCutoff_eq_one {b r s : ℝ} (hr : 0 < r) (hs : s ≤ b-2*r) :
    dysonSteepCutoff b r s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ hr,one_mul]
  linarith

theorem dysonSteepCutoff_eq_zero {b r s : ℝ} (hr : 0 < r) (hs : b-r ≤ s) :
    dysonSteepCutoff b r s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hr.le)

theorem dysonSteepHeight_eq_graph {b r s : ℝ} (hr : 0 < r) (hs : s ≤ b-2*r) (v : ℝ → ℝ) :
    dysonSteepHeight b r v s = v s := by
  simp [dysonSteepHeight,dysonSteepCutoff_eq_one hr hs]

theorem dysonSteepHeight_eq_ray {b r s : ℝ} (hr : 0 < r) (hs : b-r ≤ s) (v : ℝ → ℝ) :
    dysonSteepHeight b r v s = Real.sqrt 3*(b-s) := by
  simp [dysonSteepHeight,dysonSteepCutoff_eq_zero hr hs]

private theorem contDiff_dysonSteepCutoff (b r : ℝ) :
    ContDiff ℝ 1 (dysonSteepCutoff b r) := by
  unfold dysonSteepCutoff
  apply Real.smoothTransition.contDiff.comp
  fun_prop

theorem exists_abs_deriv_dysonSteepCutoff_le {r : ℝ} (hr : 0 < r) :
    ∃ C ≥ 0, ∀ b s : ℝ, |deriv (dysonSteepCutoff b r) s| ≤ C := by
  have hC : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).image hC.abs).bddAbove
  let D := max 0 M
  have hD : 0 ≤ D := le_max_left _ _
  have hBound (u : ℝ) : |deriv Real.smoothTransition u| ≤ D := by
    by_cases h0 : u < 0
    · have hNear : ∀ᶠ v in 𝓝 u, v < 0 := Iio_mem_nhds h0
      have h := (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
        (hNear.mono fun v hv => Real.smoothTransition.zero_of_nonpos hv.le)
      rw [h.deriv,abs_zero]
      exact hD
    by_cases h1 : 1 < u
    · have hNear : ∀ᶠ v in 𝓝 u, 1 < v := Ioi_mem_nhds h1
      have h := (hasDerivAt_const u (1:ℝ)).congr_of_eventuallyEq
        (hNear.mono fun v hv => Real.smoothTransition.one_of_one_le hv.le)
      rw [h.deriv,abs_zero]
      exact hD
    exact (hM (mem_image_of_mem (fun s => |deriv Real.smoothTransition s|)
      (show u ∈ Icc (0:ℝ) 1 from ⟨le_of_not_gt h0,le_of_not_gt h1⟩))).trans (le_max_right _ _)
  refine ⟨D/r,div_nonneg hD hr.le,fun b s => ?_⟩
  let u := (b-r-s)/r
  have hLinear := (((hasDerivAt_id s).const_sub (b-r)).div_const r)
  have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) u).hasDerivAt
  have hDer : HasDerivAt (dysonSteepCutoff b r) (deriv Real.smoothTransition u*(-1/r)) s :=
    h.comp s hLinear
  rw [hDer.deriv,abs_mul,abs_div,abs_neg,abs_one,abs_of_pos hr]
  simpa only [div_eq_mul_inv,one_mul] using
    mul_le_mul_of_nonneg_right (hBound u) (inv_nonneg.mpr hr.le)

def dysonSteepHeightVelocity (b r : ℝ) (v d : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv (dysonSteepCutoff b r) s*(v s-Real.sqrt 3*(b-s))+
    dysonSteepCutoff b r s*d s-(1-dysonSteepCutoff b r s)*Real.sqrt 3

private theorem hasDerivAt_dysonSteepHeight {b r s : ℝ} {v d : ℝ → ℝ}
    (hv : HasDerivAt v (d s) s) :
    HasDerivAt (dysonSteepHeight b r v) (dysonSteepHeightVelocity b r v d s) s := by
  let f := dysonSteepCutoff b r
  have hf := ((contDiff_dysonSteepCutoff b r).differentiable (by norm_num) s).hasDerivAt
  have hG := ((hasDerivAt_id s).const_sub b).const_mul (Real.sqrt 3)
  have h := (hf.mul hv).add ((hf.const_sub 1).mul hG)
  convert h using 1
  · rfl
  change deriv f s*(v s-Real.sqrt 3*(b-s))+f s*d s-(1-f s)*Real.sqrt 3 =
    deriv f s*v s+f s*d s+(-(deriv f s)*(Real.sqrt 3*(b-s))+(1-f s)*(Real.sqrt 3*(-1)))
  ring

theorem dysonSteepHeightVelocity_eq_ray {b r s : ℝ} (hr : 0 < r) (hs : b-r < s)
    (v d : ℝ → ℝ) :
    dysonSteepHeightVelocity b r v d s = -Real.sqrt 3 := by
  have hNear : ∀ᶠ t in 𝓝 s, b-r < t := Ioi_mem_nhds hs
  have hDer : HasDerivAt (dysonSteepCutoff b r) 0 s :=
    (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
      (hNear.mono fun t ht => dysonSteepCutoff_eq_zero hr ht.le)
  simp [dysonSteepHeightVelocity,hDer.deriv,dysonSteepCutoff_eq_zero hr hs.le]

theorem intervalIntegrable_dysonSteepHeightVelocity {a b r : ℝ} (hab : a ≤ b)
    {v d : ℝ → ℝ} (hv : Continuous v) (hd : IntervalIntegrable d volume a b) :
    IntervalIntegrable (dysonSteepHeightVelocity b r v d) volume a b := by
  let f := dysonSteepCutoff b r
  have hC : Continuous f := (contDiff_dysonSteepCutoff b r).continuous
  have hD : Continuous (deriv f) := (contDiff_dysonSteepCutoff b r).continuous_deriv_one
  have hG : Continuous (fun s : ℝ => Real.sqrt 3*(b-s)) := by fun_prop
  have hLeft := (hD.mul (hv.sub hG)).intervalIntegrable (μ := (volume : Measure ℝ)) a b
  have hRight := (((continuous_const.sub hC).mul continuous_const) :
    Continuous (fun s : ℝ => (1-f s)*Real.sqrt 3)).intervalIntegrable (μ := (volume : Measure ℝ)) a b
  have hMid : IntervalIntegrable (fun s => f s*d s) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top]
    have hD' := (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mp hd
    simpa only [mul_comm] using hD'.mul_continuousOn hC.continuousOn isCompact_Icc
  exact (hLeft.add hMid).sub hRight

theorem integral_abs_dysonSteepHeightVelocity_le {a b r C V W L : ℝ}
    (hab : a ≤ b) (hWidth : b-a ≤ W) (hC : 0 ≤ C)
    (hDeriv : ∀ s : ℝ, |deriv (dysonSteepCutoff b r) s| ≤ C)
    {v d : ℝ → ℝ} (hv : Continuous v) (hvB : ∀ s ∈ Icc a b, 0 ≤ v s ∧ v s ≤ V)
    (hd : IntervalIntegrable d volume a b) (hD : (∫ s in a..b, |d s|) ≤ L) :
    (∫ s in a..b, |dysonSteepHeightVelocity b r v d s|) ≤
      (C*(V+Real.sqrt 3*W)+Real.sqrt 3)*W+L := by
  let D := C*(V+Real.sqrt 3*W)+Real.sqrt 3
  have hW : 0 ≤ W := (sub_nonneg.mpr hab).trans hWidth
  have hV : 0 ≤ V := (hvB a (left_mem_Icc.mpr hab)).1.trans (hvB a (left_mem_Icc.mpr hab)).2
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  have hBound (s : ℝ) (hs : s ∈ Icc a b) :
      |dysonSteepHeightVelocity b r v d s| ≤ D+|d s| := by
    let f := dysonSteepCutoff b r
    have hf0 : 0 ≤ f s := Real.smoothTransition.nonneg _
    have hf1 : f s ≤ 1 := Real.smoothTransition.le_one _
    have hG0 : 0 ≤ Real.sqrt 3*(b-s) := mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hs.2)
    have hG1 : Real.sqrt 3*(b-s) ≤ Real.sqrt 3*W :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 _ |>.trans hWidth) (Real.sqrt_nonneg _)
    have hDiff : |v s-Real.sqrt 3*(b-s)| ≤ V+Real.sqrt 3*W := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (hvB s hs).1,abs_of_nonneg hG0]
      exact add_le_add (hvB s hs).2 hG1
    have hFirst : |deriv f s*(v s-Real.sqrt 3*(b-s))| ≤ C*(V+Real.sqrt 3*W) := by
      rw [abs_mul]
      exact mul_le_mul (hDeriv s) hDiff (abs_nonneg _) hC
    have hMiddle : |f s*d s| ≤ |d s| := by
      rw [abs_mul,abs_of_nonneg hf0]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hf1 (abs_nonneg (d s))
    have hLast : |(1-f s)*Real.sqrt 3| ≤ Real.sqrt 3 := by
      rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hf1) (Real.sqrt_nonneg _))]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith : 1-f s ≤ 1)
        (Real.sqrt_nonneg 3)
    have hTri := (abs_sub (deriv f s*(v s-Real.sqrt 3*(b-s))+f s*d s)
      ((1-f s)*Real.sqrt 3)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    dsimp only [dysonSteepHeightVelocity,D]
    linarith only [hFirst,hMiddle,hLast,hTri]
  have hInt := (intervalIntegrable_dysonSteepHeightVelocity (r := r) hab hv hd).abs
  have hBound' := intervalIntegral.integral_mono_on hab hInt
    ((intervalIntegrable_const (c := D)).add hd.abs) hBound
  rw [intervalIntegral.integral_add (intervalIntegrable_const (c := D)) hd.abs,
    intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a)] at hBound'
  exact hBound'.trans (add_le_add (mul_le_mul_of_nonneg_left hWidth hD₀) hD)

private def dysonGraphArc {a b : ℝ} (g d : ℝ → ℝ) (C : ℂ)
    (hg : Continuous g) (hd : ∀ u ∈ Ioo a b, HasDerivAt g (d u) u)
    (hInt : IntervalIntegrable d volume a b) : DysonContourArc a b where
  path := fun s => (s:ℂ)+C*(g s:ℂ)
  velocity := fun s => 1+C*(d s:ℂ)
  continuousOn_path := (Complex.continuous_ofReal.add
    (continuous_const.mul (Complex.continuous_ofReal.comp hg))).continuousOn
  hasDerivWithinAt_path := fun s hs => ((hasDerivAt_id s).ofReal_comp.add
    (((hd s hs).ofReal_comp).const_mul C)).hasDerivWithinAt
  intervalIntegrable_velocity := by
    have hC : IntervalIntegrable (fun s => (d s:ℂ)) volume a b := by
      constructor
      · exact Complex.ofRealCLM.integrable_comp hInt.1
      · exact Complex.ofRealCLM.integrable_comp hInt.2
    exact (intervalIntegrable_const (c := (1:ℂ))).add (hC.const_mul C)

theorem exists_dysonSteepContour {n : ℕ} [Nonempty (Fin n)] {x : Fin n → ℝ}
    {a b p q t r : ℝ} (hap : a < p) (hpq : p ≤ q) (hqb : q < b) (hr : 0 < r)
    (hLeft : a ≤ b-2*r) (hx : ∀ i, x i ∈ Icc p q) {v : ℝ → ℝ}
    (hv : Continuous v) (hva : v a = 0) (hMass : ∀ s ∈ Ioo a b,
      0 < v s ∧ dysonHeightMass x s (v s) = t⁻¹) :
    ∃ Γ : DysonEnclosingContour a b,
      Γ.upper.path = (fun s : ℝ => (s:ℂ)+I*(dysonSteepHeight b r v s:ℂ)) ∧
      Γ.lower.path = (fun s : ℝ => (s:ℂ)-I*(dysonSteepHeight b r v s:ℂ)) ∧
      Γ.upper.velocity = (fun s : ℝ => 1+I*(dysonSteepHeightVelocity b r v
        (dysonHeightGraphVelocity x v) s:ℂ)) ∧
      Γ.lower.velocity = (fun s : ℝ => 1-I*(dysonSteepHeightVelocity b r v
        (dysonHeightGraphVelocity x v) s:ℂ)) := by
  let h := dysonSteepHeight b r v
  let d := dysonHeightGraphVelocity x v
  let H := dysonSteepHeightVelocity b r v d
  have hab : a ≤ b := (hap.trans_le hpq).le.trans hqb.le
  have hC : Continuous h := by
    let f := dysonSteepCutoff b r
    have hf : Continuous f := (contDiff_dysonSteepCutoff b r).continuous
    have hG : Continuous (fun s : ℝ => Real.sqrt 3*(b-s)) := by fun_prop
    exact (hf.mul hv).add ((continuous_const.sub hf).mul hG)
  have hD (u : ℝ) (hu : u ∈ Ioo a b) : HasDerivAt h (H u) u :=
    hasDerivAt_dysonSteepHeight (hasDerivAt_dysonHeightGraph hu hMass)
  have hInt := intervalIntegrable_dysonSteepHeightVelocity (r := r) hab hv
    (intervalIntegrable_dysonHeightGraphVelocity x hap hpq hqb hx hv hMass)
  let U := dysonGraphArc h H I hC hD hInt
  let L := dysonGraphArc h H (-I) hC hD hInt
  have hA : h a = 0 := (dysonSteepHeight_eq_graph hr hLeft v).trans hva
  have hB : h b = 0 := by
    change dysonSteepHeight b r v b = 0
    rw [dysonSteepHeight_eq_ray hr (sub_le_self _ hr.le) v,sub_self,mul_zero]
  have hP (s : ℝ) (hs : s ∈ Ioo a b) : 0 < h s := by
    let w := dysonSteepCutoff b r s
    have hw0 : 0 ≤ w := Real.smoothTransition.nonneg _
    have hw1 : w ≤ 1 := Real.smoothTransition.le_one _
    have hV := (hMass s hs).1
    have hR := mul_pos (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)) (sub_pos.mpr hs.2)
    change 0 < w*v s+(1-w)*(Real.sqrt 3*(b-s))
    rcases hw0.eq_or_lt with he | hp
    · rw [← he,zero_mul,sub_zero,one_mul,zero_add]
      exact hR
    · exact add_pos_of_pos_of_nonneg (mul_pos hp hV)
        (mul_nonneg (sub_nonneg.mpr hw1) hR.le)
  have hAtL (C : ℂ) : (dysonGraphArc h H C hC hD hInt).path a = (a:ℂ) := by
    change (a:ℂ)+C*(h a:ℂ) = (a:ℂ)
    simp [hA]
  have hAtR (C : ℂ) : (dysonGraphArc h H C hC hD hInt).path b = (b:ℂ) := by
    change (b:ℂ)+C*(h b:ℂ) = (b:ℂ)
    simp [hB]
  refine ⟨⟨L,U,hAtL (-I),hAtL I,hAtR (-I),hAtR I,?_,?_,?_,?_⟩,rfl,?_,rfl,?_⟩
  · intro s hs
    simpa [L,dysonGraphArc,Complex.add_im,Complex.mul_im] using (neg_lt_zero.mpr (hP s hs))
  · intro s hs
    simpa [U,dysonGraphArc,Complex.add_im,Complex.mul_im] using hP s hs
  · intro s hs
    simpa [L,dysonGraphArc,Complex.add_re,Complex.mul_re] using hs.2
  · intro s hs
    simpa [U,dysonGraphArc,Complex.add_re,Complex.mul_re] using hs.2
  · funext s
    change (s:ℂ)+(-I)*(h s:ℂ) = (s:ℂ)-I*(h s:ℂ)
    ring
  · funext s
    change 1+(-I)*(H s:ℂ) = 1-I*(H s:ℂ)
    ring

theorem dysonSteepHeight_phase_lower {n : ℕ} [Nonempty (Fin n)] {x : Fin n → ℝ}
    {a b d t r : ℝ} (ht : 0 < t) (hd : 0 < d) (hx : ∀ i, x i ∈ Ioo a b)
    (hDist : ∀ i, d ≤ b-x i) (hMass : finiteDysonReciprocalMoment x b 2 = t⁻¹)
    (hr : 0 < r) (hSmall : 24*r ≤ d) (hAB : a < b-2*r)
    {v : ℝ → ℝ} (hv : Continuous v) (hvb : v b = 0)
    (hV : ∀ s ∈ Ioo a b, 0 < v s ∧ dysonHeightMass x s (v s) = t⁻¹)
    {s : ℝ} (hs : s ∈ Icc a b) :
    let E := b+t*finiteDysonReciprocalMoment x b 1
    dysonHeightPhase t E x b 0+2*(min r (b-s))^3*finiteDysonReciprocalMoment x b 3 ≤
      dysonHeightPhase t E x s (dysonSteepHeight b r v s) := by
  intro E
  have hR : 12*r ≤ d := by linarith
  have hB : a < b-r := hAB.trans (by linarith)
  have hM₃ : 0 ≤ finiteDysonReciprocalMoment x b 3 :=
    Finset.sum_nonneg fun i _ => inv_nonneg.mpr (pow_nonneg (hd.le.trans (hDist i)) _)
  by_cases hL : s ≤ b-2*r
  · rw [dysonSteepHeight_eq_graph hr hL v,min_eq_left (by linarith)]
    exact (dysonHeightPhase_graph_tail_of_ray ht hd hx hDist hMass hr hR hB hv hvb hV).2.2
      s ⟨hs.1,by linarith⟩
  · by_cases hRt : b-r ≤ s
    · have hρ : 0 ≤ b-s := sub_nonneg.mpr hs.2
      have hρR : b-s ≤ r := by linarith
      have hρD : 12*(b-s) ≤ d := by linarith
      have hRay := dysonHeightPhase_ray_growth ht hd hDist hMass hρ hρD
      rw [min_eq_right hρR,dysonSteepHeight_eq_ray hr hRt v]
      rw [sub_sub_cancel] at hRay
      linarith only [hRay]
    · let ρ := b-s
      have hρ : 0 < ρ := by dsimp [ρ]; linarith
      have hρR : r ≤ ρ := by dsimp [ρ]; linarith
      have hρD : 12*ρ ≤ d := by dsimp [ρ]; linarith
      have hp : a < b-ρ := by dsimp [ρ]; linarith
      have hTail := dysonHeightPhase_graph_tail_of_ray ht hd hx hDist hMass hρ hρD hp hv hvb hV
      have hP : b-ρ = s := by dsimp [ρ]; ring
      rw [hP] at hTail
      let w := dysonSteepCutoff b r s
      have hw0 : 0 ≤ w := Real.smoothTransition.nonneg _
      have hw1 : w ≤ 1 := Real.smoothTransition.le_one _
      have hHeight : dysonSteepHeight b r v s ∈ Icc (Real.sqrt 3*ρ) (v s) := by
        change Real.sqrt 3*ρ ≤ w*v s+(1-w)*(Real.sqrt 3*ρ) ∧
          w*v s+(1-w)*(Real.sqrt 3*ρ) ≤ v s
        have hLo := mul_nonneg hw0 (sub_nonneg.mpr hTail.1.le)
        have hHi := mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hTail.1.le)
        exact ⟨by nlinarith only [hLo],by nlinarith only [hHi]⟩
      rw [min_eq_left hρR]
      have hBound := hTail.2.1 _ hHeight
      have hPow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hρR 3) hM₃
      dsimp only [E]
      linarith only [hBound,hPow]

end

end AggarwalHuang
