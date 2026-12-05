module

public import HalfSpaceKPZ.Polymer.LandscapeSpatialModulus
import Mathlib.MeasureTheory.Measure.Continuity

/-! # Pointwise tightness of the landscape-scaled narrow-wedge height -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A fixed landscape endpoint inherits the centered origin upper and
lower bounds after the exact parabolic correction. -/
theorem exists_measure_landscapeSHEHeight_abs_gt_le_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    (e : SHEEndpointDomain univ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ {T : ℝ} (hT : 0 < T), 4 ≤ (T*(e.val.2.2-e.val.1.2)/2)^(1/3:ℝ) →
      whiteNoiseLaw {ω | B < |landscapeSHEHeight Z hT e ω|} ≤ ε := by
  obtain ⟨C,c,hC,hc,hTail⟩ := exists_fullSHE_origin_height_exp_tails_of_crossoverLaw Z mZ hLaw
  rcases e with ⟨⟨⟨a,s⟩,⟨b,t⟩⟩,ha,hb,hst⟩
  let d := t-s
  have hd : 0 < d := sub_pos.mpr hst
  let γ := (2:ℝ)^(1/3:ℝ)
  have hγ : 0 < γ := rpow_pos_of_pos two_pos _
  let scale := γ*d^(1/3:ℝ)
  have hscale : 0 < scale := by unfold scale; positivity
  let z := γ*(b-a)/d^(2/3:ℝ)
  have hExp : Tendsto (fun r : ℝ => ENNReal.ofReal (C*exp (-c*r))) atTop (𝓝 0) := by
    have h := (tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hc)).mpr
      tendsto_id)).const_mul C
    simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa only [mul_zero,Function.comp_def,id_eq] using h)
  obtain ⟨r,hr,hp⟩ := ((eventually_ge_atTop (0:ℝ)).and (hExp.eventually_lt_const hε)).exists
  refine ⟨scale*(r+z^2/2),?_⟩
  intro T hT hκ
  let D := T*d
  let S := D^(1/3:ℝ)
  let σ := landscapeSHESpatialScale T
  let β := landscapeSHEInverseTemperature T
  have hD : 0 < D := mul_pos hT hd
  have hσ : 0 < σ := landscapeSHESpatialScale_pos hT
  have hPos : 0 < d^(2/3:ℝ) := rpow_pos_of_pos hd _
  let e : SHEEndpointDomain univ := ⟨((a,s),(b,t)),ha,hb,hst⟩
  have hLoc : a+S^2*z/σ = b := by
    have hS : S^2 = T^(2/3:ℝ)*d^(2/3:ℝ) := by
      unfold S D
      rw [← rpow_mul_natCast (by positivity),show (1/3:ℝ)*↑(2:ℕ)=2/3 by norm_num,
        mul_rpow hT.le hd.le]
    rw [hS]
    unfold z
    change a+_/(γ*T^(2/3:ℝ)) = b
    field_simp [hγ.ne',hPos.ne',(rpow_pos_of_pos hT (2/3:ℝ)).ne']
    ring
  have hScale : S/β = scale := by
    unfold S D
    rw [mul_rpow hT.le hd.le]
    change _/(T^(1/3:ℝ)/γ) = _
    unfold scale
    field_simp [(rpow_pos_of_pos hT (1/3:ℝ)).ne']
  obtain ⟨ψ,hψ,hψEq⟩ := exists_measurePreserving_landscapeSHE_spatial_recenter Z hT a s t hst
  obtain ⟨φ,hφ,hφEq⟩ := exists_measurePreserving_fullSHEParabolicSpatialHeight_shift hD Z z
  let H := fullSHEFixedTimeSpatialHeight hD Z
  have hEq : ∀ᵐ ω ∂whiteNoiseLaw,
      landscapeSHEHeight Z hT e (ψ (φ ω)) = scale*(H 0 ω-z^2/2) := by
    filter_upwards [hφ.quasiMeasurePreserving.ae hψEq,hφEq] with ω hw hv
    have h₁ := hw z
    have he : (⟨((a,s),(a+S^2*z/σ,t)),mem_univ _,mem_univ _,hst⟩ : SHEEndpointDomain univ) = e := by
      apply Subtype.ext
      change ((a,s),(a+S^2*z/σ,t)) = ((a,s),(b,t))
      rw [hLoc]
    change landscapeSHEHeight Z hT _ (ψ (φ ω)) = S/β*H z (φ ω) at h₁
    rw [he,hScale] at h₁
    have h₂ := hv 0
    simp only [zero_add,fullSHEParabolicSpatialHeight,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_div,add_zero] at h₂
    have h₃ : H z (φ ω) = H 0 ω-z^2/2 := by
      change H z (φ ω)+z^2/2 = H 0 ω at h₂
      linarith
    rw [h₁,h₃]
  let A := {ω | scale*(r+z^2/2) < |landscapeSHEHeight Z hT e ω|}
  let U := {ω | r < |H 0 ω|}
  have mH : Measurable (landscapeSHEHeight Z hT e) := by
    unfold landscapeSHEHeight
    exact (((mZ.comp (measurable_const.prodMk measurable_id)).log).add_const _).div_const _
  have mA : MeasurableSet A := measurableSet_lt measurable_const (continuous_abs.measurable.comp mH)
  have hInc : ∀ᵐ ω ∂whiteNoiseLaw, ω ∈ (ψ ∘ φ) ⁻¹' A → ω ∈ U := by
    filter_upwards [hEq] with ω hw hω
    change scale*(r+z^2/2) < |landscapeSHEHeight Z hT e (ψ (φ ω))| at hω
    rw [hw,abs_mul,abs_of_pos hscale] at hω
    have h := (mul_lt_mul_iff_of_pos_left hscale).mp hω
    have ht := abs_sub_le (H 0 ω) 0 (z^2/2)
    rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity : 0 ≤ z^2/2)] at ht
    change r < |H 0 ω|
    linarith
  change whiteNoiseLaw A ≤ ε
  rw [← (hψ.comp hφ).measure_preimage mA.nullMeasurableSet]
  refine (measure_mono_ae hInc).trans ?_
  have hB := hTail D hD hκ r hr
  refine le_trans ?_ hp.le
  simpa only [U,H,fullSHEFixedTimeSpatialHeight,mul_zero] using hB

end HalfSpaceKPZ.Polymer
