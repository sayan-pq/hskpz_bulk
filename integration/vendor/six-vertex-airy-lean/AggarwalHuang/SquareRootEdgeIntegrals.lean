import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The two integrals in the small-time Dyson edge scale

Section 19.2 of Aggarwal–Huang, arXiv:2308.11908v2.
The square-root edge density becomes a rational function under the
change of variables s = z w².
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open scoped Interval Topology

noncomputable section

def squareRootEdgeIntegral (C z : ℝ) (k : ℕ) : ℝ :=
  ∫ s : ℝ in 0..C, Real.sqrt s/(z+s)^k

def dysonEdgeRadius (C z : ℝ) : ℝ := Real.sqrt (C/z)

def rationalEdgePrimitive2 (w : ℝ) : ℝ :=
  Real.arctan w - w/(1+w^2)

def rationalEdgePrimitive3 (w : ℝ) : ℝ :=
  (rationalEdgePrimitive2 w)/4 + w^3/(2*(1+w^2)^2)

private theorem hasDerivAt_rationalEdgePrimitive2 (w : ℝ) :
    HasDerivAt rationalEdgePrimitive2 (2*w^2/(1+w^2)^2) w := by
  unfold rationalEdgePrimitive2
  have hP := (hasDerivAt_id w).pow 2
  have hDen := hP.const_add (1:ℝ)
  have hn : (1:ℝ)+w^2 ≠ 0 := by positivity
  convert (Real.hasDerivAt_arctan w).sub ((hasDerivAt_id w).div hDen hn) using 1
  · rfl
  · norm_num [Pi.pow_apply, id_eq]
    field_simp [hn]
    ring

private theorem hasDerivAt_rationalEdgePrimitive3 (w : ℝ) :
    HasDerivAt rationalEdgePrimitive3 (2*w^2/(1+w^2)^3) w := by
  unfold rationalEdgePrimitive3
  have h := (hasDerivAt_rationalEdgePrimitive2 w).div_const 4
  have hDen := (((hasDerivAt_id w).pow 2).const_add (1:ℝ)).pow 2
  have hn : (1:ℝ)+w^2 ≠ 0 := by positivity
  have hd := ((hasDerivAt_id w).pow 3).div (hDen.const_mul 2) (by change 2*(1+w^2)^2 ≠ 0; positivity)
  convert h.add hd using 1
  · rfl
  · norm_num [Pi.pow_apply, id_eq]
    field_simp [hn]
    ring

private theorem continuous_rationalEdgeIntegrand (k : ℕ) :
    Continuous (fun w : ℝ => 2*w^2/(1+w^2)^k) := by
  have hnum : Continuous (fun w : ℝ => 2*w^2) := by fun_prop
  have hden : Continuous (fun w : ℝ => (1+w^2)^k) := by fun_prop
  exact hnum.div hden (fun w => by change (1+w^2)^k ≠ 0; positivity)

theorem integral_rationalEdge2 (b : ℝ) :
    (∫ w : ℝ in 0..b, 2*w^2/(1+w^2)^2) = rationalEdgePrimitive2 b := by
  have hC := continuous_rationalEdgeIntegrand 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun w _ => hasDerivAt_rationalEdgePrimitive2 w) (hC.intervalIntegrable 0 b)]
  simp [rationalEdgePrimitive2]

theorem integral_rationalEdge3 (b : ℝ) :
    (∫ w : ℝ in 0..b, 2*w^2/(1+w^2)^3) = rationalEdgePrimitive3 b := by
  have hC := continuous_rationalEdgeIntegrand 3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun w _ => hasDerivAt_rationalEdgePrimitive3 w) (hC.intervalIntegrable 0 b)]
  simp [rationalEdgePrimitive3,rationalEdgePrimitive2]

theorem squareRootEdgeIntegral_substitution {C z : ℝ} (hC : 0 ≤ C) (hz : 0 < z) (k : ℕ) :
    squareRootEdgeIntegral C z k =
      (z*Real.sqrt z/z^k) * (∫ w : ℝ in 0..dysonEdgeRadius C z, 2*w^2/(1+w^2)^k) := by
  let g (s : ℝ) := Real.sqrt s/(z+s)^k
  let f (w : ℝ) := z*w^2
  let b := dysonEdgeRadius C z
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hf₀ : f 0 = 0 := by simp [f]
  have hfB : f b = C := by
    dsimp only [f,b,dysonEdgeRadius]
    rw [Real.sq_sqrt (div_nonneg hC hz.le)]
    exact mul_div_cancel₀ _ hz.ne'
  have hdf (w : ℝ) : HasDerivAt f (2*z*w) w := by
    convert ((hasDerivAt_id w).pow 2).const_mul z using 1
    · rfl
    · norm_num [id_eq]
      ring
  have hCg : ContinuousOn g (f '' uIcc 0 b) := by
    have hDen : Continuous (fun s : ℝ => (z+s)^k) := by fun_prop
    apply Real.continuous_sqrt.continuousOn.div hDen.continuousOn
    rintro _ ⟨w,hw,rfl⟩
    change (z+z*w^2)^k ≠ 0
    positivity
  have h := intervalIntegral.integral_comp_mul_deriv'
    (a := (0:ℝ)) (b := b) (fun w _ => hdf w)
    ((continuous_const.mul continuous_id).continuousOn) hCg
  rw [hf₀,hfB] at h
  change squareRootEdgeIntegral C z k = _
  rw [squareRootEdgeIntegral, ← h, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro w hw
  have hw₀ : 0 ≤ w := by
    rw [uIcc_of_le hb] at hw
    exact hw.1
  have hn : (1:ℝ)+w^2 ≠ 0 := by positivity
  simp only [Function.comp_apply,g,f,Real.sqrt_mul hz.le, Real.sqrt_sq hw₀]
  rw [show z+z*w^2 = z*(1+w^2) by ring, mul_pow]
  field_simp [hz.ne',hn]

theorem squareRootEdgeIntegral_two {C z : ℝ} (hC : 0 ≤ C) (hz : 0 < z) :
    Real.sqrt z*squareRootEdgeIntegral C z 2 = rationalEdgePrimitive2 (dysonEdgeRadius C z) := by
  rw [squareRootEdgeIntegral_substitution hC hz, integral_rationalEdge2]
  have h := Real.sq_sqrt hz.le
  field_simp [hz.ne']
  rw [h]

theorem squareRootEdgeIntegral_three {C z : ℝ} (hC : 0 ≤ C) (hz : 0 < z) :
    (z*Real.sqrt z)*squareRootEdgeIntegral C z 3 = rationalEdgePrimitive3 (dysonEdgeRadius C z) := by
  rw [squareRootEdgeIntegral_substitution hC hz, integral_rationalEdge3]
  have h := Real.sq_sqrt hz.le
  field_simp [hz.ne']
  rw [h]

private theorem arctan_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hC : Continuous (fun s : ℝ => 1/(1+s^2)) :=
    continuous_const.div (show Continuous (fun s : ℝ => 1+s^2) by fun_prop)
      (fun s => by change 1+s^2 ≠ 0; positivity)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => Real.hasDerivAt_arctan s) (hC.intervalIntegrable 0 x)
  rw [Real.arctan_zero,sub_zero] at h
  rw [← h]
  have hle := intervalIntegral.integral_mono_on hx
    (hC.intervalIntegrable 0 x) (continuous_const.intervalIntegrable (μ := volume) 0 x)
    (fun s _ => (div_le_one (show (0:ℝ)<1+s^2 by positivity)).mpr (by linarith only [sq_nonneg s]))
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using hle

/-- First edge integral with an explicit finite-cutoff error. -/
theorem rationalEdgePrimitive2_bounds {w : ℝ} (hw : 0 < w) :
    0 < rationalEdgePrimitive2 w ∧
      rationalEdgePrimitive2 w ≤ Real.pi/2 ∧
      Real.pi/2-rationalEdgePrimitive2 w ≤ 2/w := by
  have hn : (0:ℝ) < 1+w^2 := by positivity
  have hRat : w/(1+w^2) ≤ w⁻¹ := by
    apply (div_le_iff₀ hn).mpr
    have h := inv_pos.mpr hw
    calc
      _ = w⁻¹*w^2 := by field_simp [hw.ne']
      _ ≤ _ := by nlinarith only [h]
  have hTan := arctan_le_of_nonneg (inv_pos.mpr hw).le
  have he := Real.arctan_inv_of_pos hw
  refine ⟨?_,?_,?_⟩
  · rw [← integral_rationalEdge2]
    apply intervalIntegral.integral_pos hw
    · exact (continuous_rationalEdgeIntegrand 2).continuousOn
    · intro x hx
      positivity
    · exact ⟨w,⟨hw.le,le_rfl⟩, div_pos (by positivity) (by positivity)⟩
  · dsimp only [rationalEdgePrimitive2]
    exact (sub_le_self _ (div_nonneg hw.le hn.le)).trans (Real.arctan_lt_pi_div_two _).le
  · dsimp only [rationalEdgePrimitive2]
    rw [show 2/w = 2*w⁻¹ by ring]
    linarith only [hRat,hTan,he]

theorem rationalEdgePrimitive3_monotoneOn : MonotoneOn rationalEdgePrimitive3 (Ici 0) := by
  intro a ha b hb hab
  have hC := continuous_rationalEdgeIntegrand 3
  rw [← integral_rationalEdge3, ← integral_rationalEdge3]
  exact intervalIntegral.integral_mono_interval le_rfl ha hab
    (ae_of_all _ fun s => by positivity) (hC.intervalIntegrable 0 b)

/-- The second edge integral approaches π/8. A simple explicit bound
is sufficient for the first-order edge expansion. -/
theorem rationalEdgePrimitive3_bounds {w : ℝ} (hw : 0 < w) :
    0 < rationalEdgePrimitive3 w ∧
      rationalEdgePrimitive3 w ≤ Real.pi/8 ∧
      Real.pi/8-rationalEdgePrimitive3 w ≤ 1/w := by
  have h₂ := rationalEdgePrimitive2_bounds hw
  have hPos : 0 < rationalEdgePrimitive3 w := by
    dsimp only [rationalEdgePrimitive3]
    exact add_pos_of_pos_of_nonneg (div_pos h₂.1 (by norm_num)) (by positivity)
  have hLim : Tendsto rationalEdgePrimitive3 atTop (𝓝 (Real.pi/8)) := by
    have hInv : Tendsto (fun w : ℝ => w⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hPart : Tendsto (fun w : ℝ => w/(1+w^2)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hInv
      · filter_upwards [eventually_ge_atTop (0:ℝ)] with w hw
        exact div_nonneg hw (by positivity)
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
        apply (div_le_iff₀ (by positivity : (0:ℝ)<1+w^2)).mpr
        have he : w⁻¹*w = 1 := inv_mul_cancel₀ hw.ne'
        have h : w⁻¹*(1+w^2) = w⁻¹+w := by
          calc
            _ = w⁻¹+(w⁻¹*w)*w := by ring
            _ = _ := by rw [he,one_mul]
        rw [h]
        exact le_add_of_nonneg_left (inv_nonneg.mpr hw.le)
    have hPart' : Tendsto (fun w : ℝ => w^3/(2*(1+w^2)^2)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun w : ℝ => w⁻¹/2) atTop (𝓝 0) from by simpa using hInv.div_const 2)
      · filter_upwards [eventually_ge_atTop (0:ℝ)] with w hw
        positivity
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
        apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*(1+w^2)^2)).mpr
        have hwInv : w*w⁻¹ = 1 := mul_inv_cancel₀ hw.ne'
        have hP := mul_nonneg (inv_nonneg.mpr hw.le) (show 0 ≤ 1+2*w^2 by positivity)
        have he : w^3 = w⁻¹*(w^2)^2 := by
          calc
            _ = w^3*(w*w⁻¹) := by rw [hwInv,mul_one]
            _ = _ := by ring
        rw [he]
        nlinarith only [hP]
    have hTan := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have h := ((hTan.sub hPart).div_const 4).add hPart'
    simpa only [rationalEdgePrimitive3,rationalEdgePrimitive2,sub_zero,add_zero,
      Pi.add_apply, Pi.sub_apply, show (Real.pi/2)/4 = Real.pi/8 by ring] using! h
  refine ⟨hPos,?_ ,?_⟩
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds hLim
    filter_upwards [eventually_ge_atTop w] with x hx
    exact rationalEdgePrimitive3_monotoneOn hw.le (hw.le.trans hx) hx
  · dsimp only [rationalEdgePrimitive3]
    have hRat : 0 ≤ w^3/(2*(1+w^2)^2) := by positivity
    have h := h₂.2.2
    simp only [div_eq_mul_inv] at h hRat ⊢
    norm_num at h hRat ⊢
    nlinarith only [hRat,h,inv_nonneg.mpr hw.le]

end

end AggarwalHuang
