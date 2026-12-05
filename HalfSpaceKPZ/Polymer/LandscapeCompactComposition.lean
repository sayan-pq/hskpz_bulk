module

public import HalfSpaceKPZ.Polymer.LandscapeSHEComposition
public import HalfSpaceKPZ.Polymer.LandscapeCutMass
import Mathlib.Algebra.Order.Field.Pointwise

/-! # Exact compact composition error in the landscape scaling -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology Pointwise

namespace HalfSpaceKPZ.Polymer

/-- The compact composition error is exactly minus the log of the retained
quenched mass fraction divided by the inverse temperature. -/
theorem ae_landscapeSHE_compactComposition_error_eq_log_ratio (Z : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (T : ℝ) (hT : 0 < T) (a b : SpaceTime) (r u v : ℝ)
      (har : a.2 < r) (hrb : r < b.2),
      let σ := landscapeSHESpatialScale T
      let β := landscapeSHEInverseTemperature T
      let A : SpaceTime := (σ*a.1,T*a.2)
      let B : SpaceTime := (σ*b.1,T*b.2)
      let e : SHEEndpointDomain univ := ⟨(a,b),mem_univ _,mem_univ _,har.trans hrb⟩
      let f (z : ℝ) := landscapeSHEHeight Z hT ⟨(a,(z,r)),mem_univ _,mem_univ _,har⟩ ω +
        landscapeSHEHeight Z hT ⟨((z,r),b),mem_univ _,mem_univ _,hrb⟩ ω
      let q := fullSHECutMassRatio Z A B (T*r)
        (mul_lt_mul_of_pos_left har hT) (mul_lt_mul_of_pos_left hrb hT) (Icc (σ*u) (σ*v)) ω
      0 < q →
      landscapeSHEHeight Z hT e ω-(compactLaplaceValue β u v f+Real.log σ/β) = -Real.log q/β ∧ q ≤ 1 := by
  filter_upwards [Z.ae_pos_full,Z.ae_compose_full_apply] with ω hpos hC
  intro T hT a b r u v har hrb σ β A B e f q hM
  have hσ : 0 < σ := landscapeSHESpatialScale_pos hT
  have hAr : A.2 < T*r := mul_lt_mul_of_pos_left har hT
  have hrB : T*r < B.2 := mul_lt_mul_of_pos_left hrb hT
  let p (w : ℝ) := Z.kernel ⟨(A,(w,T*r)),mem_univ _,mem_univ _,hAr⟩ ω *
    Z.kernel ⟨((w,T*r),B),mem_univ _,mem_univ _,hrB⟩ ω
  let Q := Z.kernel ⟨(A,B),mem_univ _,mem_univ _,hAr.trans hrB⟩ ω
  have hQ : 0 < Q := hpos _
  have hQint : (∫ w, p w) = Q := hC A B (T*r) hAr hrB
  let c := Real.exp (T*(b.2-a.2)/24)
  have hc : 0 < c := Real.exp_pos _
  have hscale (z : ℝ) : bulkRescaledPosition T 0 z = σ*z := by
    unfold bulkRescaledPosition σ landscapeSHESpatialScale
    ring
  have hpoint (z : ℝ) : Real.exp (β*f z) = c*p (σ*z) := by
    unfold f β
    rw [mul_add, Real.exp_add, landscapeSHEHeight_exp Z hT _ (hpos _),
      landscapeSHEHeight_exp Z hT _ (hpos _)]
    have hL : bulkRescaledEndpoints hT 0 ⟨(a,(z,r)),mem_univ _,mem_univ _,har⟩ =
        ⟨(A,(σ*z,T*r)),mem_univ _,mem_univ _,hAr⟩ := by
      apply Subtype.ext
      simp [bulkRescaledEndpoints,A,hscale]
    have hR : bulkRescaledEndpoints hT 0 ⟨((z,r),b),mem_univ _,mem_univ _,hrb⟩ =
        ⟨((σ*z,T*r),B),mem_univ _,mem_univ _,hrB⟩ := by
      apply Subtype.ext
      simp [bulkRescaledEndpoints,B,hscale]
    rw [hL,hR]
    unfold c p
    rw [show T*(b.2-a.2)/24 = T*(r-a.2)/24+T*(b.2-r)/24 by ring,Real.exp_add]
    ring
  have hpart : (∫ z in Icc u v, Real.exp (β*f z)) =
      c*(σ⁻¹*∫ w in Icc (σ*u) (σ*v), p w) := by
    simp_rw [hpoint]
    rw [integral_const_mul]
    change c*(∫ z in Icc u v, p (σ • z)) = _
    rw [Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ) p (Icc u v) hσ,
      Module.finrank_self,pow_one,smul_eq_mul,LinearOrderedField.smul_Icc hσ]
  let J := ∫ w in Icc (σ*u) (σ*v), p w
  have hq : q = J/Q := rfl
  have hJ : 0 < J := (div_pos_iff_of_pos_right hQ).mp (hq ▸ hM)
  have hI : Integrable p := Integrable.of_integral_ne_zero (hQint.trans_ne hQ.ne')
  have hJQ : J ≤ Q := hQint ▸ setIntegral_le_integral hI
    (ae_of_all _ fun w => mul_nonneg (hpos _).le (hpos _).le)
  refine ⟨?_,hq ▸ (div_le_one hQ).mpr hJQ⟩
  have hAB : bulkRescaledEndpoints hT 0 e = ⟨(A,B),mem_univ _,mem_univ _,hAr.trans hrB⟩ := by
    apply Subtype.ext
    simp [bulkRescaledEndpoints,e,A,B,hscale]
  change (Real.log (Z.kernel (bulkRescaledEndpoints hT 0 e) ω)+T*(b.2-a.2)/24)/β -
    (compactLaplaceValue β u v f+Real.log σ/β) = -Real.log q/β
  rw [hAB,compactLaplaceValue,hpart,hq]
  change (Real.log Q+T*(b.2-a.2)/24)/β -
    (Real.log (c*(σ⁻¹*J))/β+Real.log σ/β) = -Real.log (J/Q)/β
  rw [Real.log_mul hc.ne' (mul_pos (inv_pos.mpr hσ) hJ).ne',
    Real.log_mul (inv_pos.mpr hσ).ne' hJ.ne',Real.log_inv,Real.log_div hJ.ne' hQ.ne']
  unfold c
  rw [Real.log_exp]
  ring

/-- If a compact window retains half of the actual quenched composition mass,
its scaled log composition and the spatial Jacobian approximate the full scaled height. -/
theorem ae_landscapeSHE_compactComposition_error (Z : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (T : ℝ) (hT : 0 < T) (a b : SpaceTime) (r u v : ℝ)
      (har : a.2 < r) (hrb : r < b.2),
      let σ := landscapeSHESpatialScale T
      let β := landscapeSHEInverseTemperature T
      let A : SpaceTime := (σ*a.1,T*a.2)
      let B : SpaceTime := (σ*b.1,T*b.2)
      let e : SHEEndpointDomain univ := ⟨(a,b),mem_univ _,mem_univ _,har.trans hrb⟩
      let f (z : ℝ) := landscapeSHEHeight Z hT ⟨(a,(z,r)),mem_univ _,mem_univ _,har⟩ ω +
        landscapeSHEHeight Z hT ⟨((z,r),b),mem_univ _,mem_univ _,hrb⟩ ω
      1/2 ≤ fullSHECutMassRatio Z A B (T*r)
        (mul_lt_mul_of_pos_left har hT) (mul_lt_mul_of_pos_left hrb hT) (Icc (σ*u) (σ*v)) ω →
      landscapeSHEHeight Z hT e ω-(compactLaplaceValue β u v f+Real.log σ/β) ∈
        Icc 0 (Real.log 2/β) := by
  filter_upwards [ae_landscapeSHE_compactComposition_error_eq_log_ratio Z] with ω hω
  intro T hT a b r u v har hrb σ β A B e f hM
  let q := fullSHECutMassRatio Z A B (T*r) (mul_lt_mul_of_pos_left har hT)
    (mul_lt_mul_of_pos_left hrb hT) (Icc (σ*u) (σ*v)) ω
  have hq : 0 < q := (by norm_num : (0:ℝ)<1/2).trans_le hM
  have h := hω T hT a b r u v har hrb hq
  change landscapeSHEHeight Z hT e ω-(compactLaplaceValue β u v f+Real.log σ/β) =
    -Real.log q/β ∧ q ≤ 1 at h
  rw [h.1]
  have hβ : 0 < β := landscapeSHEInverseTemperature_pos hT
  refine ⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos hq.le h.2)) hβ.le,?_⟩
  apply div_le_div_of_nonneg_right _ hβ.le
  calc
    -Real.log q ≤ -Real.log ((1:ℝ)/2) := neg_le_neg (Real.log_le_log (by norm_num) hM)
    _ = Real.log 2 := by rw [Real.log_div one_ne_zero two_ne_zero,Real.log_one,zero_sub,neg_neg]

end HalfSpaceKPZ.Polymer
