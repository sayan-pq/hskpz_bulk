module

public import HalfSpaceKPZ.Polymer.BulkRescaledEndpoints
public import HalfSpaceKPZ.Polymer.CompactLaplacePrinciple
public import HalfSpaceKPZ.Probability.SHEJointComposition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Exact positive-temperature composition in the landscape scaling -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The inverse temperature for the (1:2:3) scaling in the manuscript. -/
@[expose] def landscapeSHEInverseTemperature (T : ℝ) : ℝ := T^(1/3:ℝ)/2^(1/3:ℝ)

/-- The spatial Jacobian for the (1:2:3) scaling. -/
@[expose] def landscapeSHESpatialScale (T : ℝ) : ℝ := 2^(1/3:ℝ)*T^(2/3:ℝ)

theorem landscapeSHEInverseTemperature_pos {T : ℝ} (hT : 0 < T) :
    0 < landscapeSHEInverseTemperature T :=
  div_pos (Real.rpow_pos_of_pos hT _) (Real.rpow_pos_of_pos two_pos _)

theorem landscapeSHESpatialScale_pos {T : ℝ} (hT : 0 < T) :
    0 < landscapeSHESpatialScale T :=
  mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hT _)

/-- The unshifted full-space height with the exact scaling used in the manuscript. -/
@[expose] def landscapeSHEHeight (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    {T : ℝ} (hT : 0 < T) (e : SHEEndpointDomain univ) (ω : NoiseTests → ℝ) : ℝ :=
  (Real.log (Z.kernel (bulkRescaledEndpoints hT 0 e) ω) + T*(e.val.2.2-e.val.1.2)/24) /
    landscapeSHEInverseTemperature T

/-- Exponentiating the scaled height recovers the centered positive partition kernel. -/
theorem landscapeSHEHeight_exp (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    {T : ℝ} (hT : 0 < T) (e : SHEEndpointDomain univ) {ω : NoiseTests → ℝ}
    (hp : 0 < Z.kernel (bulkRescaledEndpoints hT 0 e) ω) :
    Real.exp (landscapeSHEInverseTemperature T * landscapeSHEHeight Z hT e ω) =
      Real.exp (T*(e.val.2.2-e.val.1.2)/24) * Z.kernel (bulkRescaledEndpoints hT 0 e) ω := by
  rw [landscapeSHEHeight, mul_div_cancel₀ _ (landscapeSHEInverseTemperature_pos hT).ne',
    Real.exp_add,Real.exp_log hp,mul_comm]

/-- On one event, the exact scaled Chapman–Kolmogorov identity holds for every scale and
cut. The time centering cancels and the only spatial prefactor is the positive Jacobian. -/
theorem ae_landscapeSHE_exp_compose (Z : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (T : ℝ) (hT : 0 < T) (a b : SpaceTime) (s : ℝ)
      (has : a.2 < s) (hsb : s < b.2),
      let e : SHEEndpointDomain univ := ⟨(a,b),mem_univ _,mem_univ _,has.trans hsb⟩
      let eL (z : ℝ) : SHEEndpointDomain univ := ⟨(a,(z,s)),mem_univ _,mem_univ _,has⟩
      let eR (z : ℝ) : SHEEndpointDomain univ := ⟨((z,s),b),mem_univ _,mem_univ _,hsb⟩
      Real.exp (landscapeSHEInverseTemperature T*landscapeSHEHeight Z hT e ω) =
        landscapeSHESpatialScale T * ∫ z : ℝ,
          Real.exp (landscapeSHEInverseTemperature T *
            (landscapeSHEHeight Z hT (eL z) ω+landscapeSHEHeight Z hT (eR z) ω)) := by
  filter_upwards [Z.ae_pos_full,Z.ae_compose_full_apply] with ω hpos hcomp
  intro T hT a b s has hsb e eL eR
  let A := (bulkRescaledPosition T 0 a.1,T*a.2)
  let B := (bulkRescaledPosition T 0 b.1,T*b.2)
  have hAs : A.2 < T*s := mul_lt_mul_of_pos_left has hT
  have hsB : T*s < B.2 := mul_lt_mul_of_pos_left hsb hT
  let p (w : ℝ) := Z.kernel ⟨(A,(w,T*s)),mem_univ _,mem_univ _,hAs⟩ ω *
    Z.kernel ⟨((w,T*s),B),mem_univ _,mem_univ _,hsB⟩ ω
  let σ := landscapeSHESpatialScale T
  let c := Real.exp (T*(b.2-a.2)/24)
  have hpoint (z : ℝ) :
      Real.exp (landscapeSHEInverseTemperature T *
        (landscapeSHEHeight Z hT (eL z) ω+landscapeSHEHeight Z hT (eR z) ω)) = c*p (σ*z) := by
    rw [mul_add,Real.exp_add,landscapeSHEHeight_exp Z hT _ (hpos _),
      landscapeSHEHeight_exp Z hT _ (hpos _)]
    have hz : bulkRescaledPosition T 0 z = σ*z := by
      unfold σ landscapeSHESpatialScale bulkRescaledPosition
      ring
    have hleft : bulkRescaledEndpoints hT 0 (eL z) =
        ⟨(A,(σ*z,T*s)),mem_univ _,mem_univ _,hAs⟩ := by
      apply Subtype.ext
      simp [bulkRescaledEndpoints,eL,A,hz]
    have hright : bulkRescaledEndpoints hT 0 (eR z) =
        ⟨((σ*z,T*s),B),mem_univ _,mem_univ _,hsB⟩ := by
      apply Subtype.ext
      simp [bulkRescaledEndpoints,eR,B,hz]
    rw [hleft,hright]
    change (Real.exp (T*(s-a.2)/24)*_) * (Real.exp (T*(b.2-s)/24)*_) = _
    unfold c p
    rw [show T*(b.2-a.2)/24 = T*(s-a.2)/24+T*(b.2-s)/24 by ring,Real.exp_add]
    ring
  have hAB : bulkRescaledEndpoints hT 0 e =
      ⟨(A,B),mem_univ _,mem_univ _,hAs.trans hsB⟩ := rfl
  have hσ := landscapeSHESpatialScale_pos hT
  simp_rw [hpoint,integral_const_mul]
  rw [landscapeSHEHeight_exp Z hT _ (hpos _),hAB,Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr hσ),smul_eq_mul]
  change c*Z.kernel ⟨(A,B),mem_univ _,mem_univ _,hAs.trans hsB⟩ ω =
      σ*(c*(σ⁻¹*(∫ z, p z)))
  rw [← hcomp A B (T*s) hAs hsB]
  change c*(∫ z, p z) = _
  rw [show σ*(c*(σ⁻¹*(∫ z, p z))) = c*((σ*σ⁻¹)*(∫ z, p z)) by ring,
    mul_inv_cancel₀ hσ.ne',one_mul]

/-- The deterministic inverse temperature diverges in the large-time limit. -/
theorem tendsto_landscapeSHEInverseTemperature :
    Tendsto landscapeSHEInverseTemperature atTop atTop := by
  exact (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).atTop_div_const
    (Real.rpow_pos_of_pos two_pos _)

/-- The logarithmic correction from the spatial change of variables vanishes on the height scale. -/
theorem tendsto_landscapeSHE_logSpatialScale_div_inverseTemperature :
    Tendsto (fun T => Real.log (landscapeSHESpatialScale T)/landscapeSHEInverseTemperature T) atTop (𝓝 0) := by
  let k : ℝ := 2^(1/3:ℝ)
  have hk : 0 < k := Real.rpow_pos_of_pos two_pos _
  have h₁ := (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ)))).const_mul
    (Real.log k)
  have h₂ := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).tendsto_div_nhds_zero
  have h := (h₁.add (h₂.const_mul (2/3:ℝ))).const_mul k
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  unfold landscapeSHESpatialScale landscapeSHEInverseTemperature
  change k*(Real.log k * (T^(1/3:ℝ))⁻¹ + (2/3:ℝ)*(Real.log T / T^(1/3:ℝ))) =
    Real.log (k*T^(2/3:ℝ))/(T^(1/3:ℝ)/k)
  rw [Real.log_mul hk.ne' (Real.rpow_pos_of_pos hT _).ne',Real.log_rpow hT]
  field_simp [(Real.rpow_pos_of_pos hT (1/3:ℝ)).ne',hk.ne']

/-- If the compact window retains half of the composition mass, its log contribution
with the spatial Jacobian is within `log 2 / β` of the full height. -/
theorem sub_compactLaplaceValue_add_logJacobian_mem_Icc {β σ H a b : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    {f : ℝ → ℝ} (hComposition : Real.exp (β*H) = σ*(∫ z, Real.exp (β*f z)))
    (hF : Integrable (fun z => Real.exp (β*f z)))
    (hMass : (∫ z, Real.exp (β*f z))/2 ≤ ∫ z in Icc a b, Real.exp (β*f z)) :
    H-(compactLaplaceValue β a b f + Real.log σ/β) ∈ Icc 0 (Real.log 2/β) := by
  let g (z : ℝ) := Real.exp (β*f z)
  let I := ∫ z, g z
  let J := ∫ z in Icc a b, g z
  have hI : 0 < I := (mul_pos_iff_of_pos_left hσ).mp (hComposition ▸ Real.exp_pos (β*H))
  have hJ : 0 < J := (half_pos hI).trans_le hMass
  have hJI : J ≤ I := setIntegral_le_integral hF (ae_of_all _ fun z => Real.exp_nonneg _)
  have hLogI : β*H = Real.log σ + Real.log I := by
    change Real.exp (β*H) = σ*I at hComposition
    have h := congrArg Real.log hComposition
    rwa [Real.log_exp,Real.log_mul hσ.ne' hI.ne'] at h
  have hLogJI := Real.log_le_log hJ hJI
  have hLogIJ : Real.log (I/2) ≤ Real.log J := Real.log_le_log (half_pos hI) hMass
  rw [Real.log_div hI.ne' (by norm_num : (2:ℝ) ≠ 0)] at hLogIJ
  constructor
  · change 0 ≤ H-(Real.log J/β+Real.log σ/β)
    rw [sub_nonneg,← add_div]
    apply (div_le_iff₀ hβ).mpr
    linarith only [hLogI,hLogJI]
  · change H-(Real.log J/β+Real.log σ/β) ≤ Real.log 2/β
    rw [← add_div,sub_le_iff_le_add,← add_div]
    apply (le_div_iff₀ hβ).mpr
    linarith only [hLogI,hLogIJ]

end HalfSpaceKPZ.Polymer
