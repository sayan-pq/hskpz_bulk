module

public import HalfSpaceKPZ.Polymer.OConnellYorFixedPinSheetLimit

/-! # Explicit common pins for all finite sheet queries in a bounded source window -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Downward shift of the common strip to allow every source `x ≥ -R`
a nonnegative entrance clock. -/
@[expose] def oyFixedPinWindowOffset (N : ℕ) (R : ℝ) : ℕ := ⌈R*√(N:ℝ)⌉₊

/-- Common terminal lattice rank for all queries in the fixed source window. -/
@[expose] def oyFixedPinWindowBase (N : ℕ) (t R : ℝ) : ℕ :=
  oyFixedPinReferenceBase N t-oyFixedPinWindowOffset N R

/-- Moving entrance clock, indexed by the continuum spatial source. -/
@[expose] def oyFixedPinWindowClock (N : ℕ) (R x : ℝ) : ℝ :=
  ((oyFixedPinWindowOffset N R:ℝ)+√(N:ℝ)*x)/(N:ℝ)

private theorem eventually_oyFixedPinWindowOffset_le_base {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) :
    ∀ᶠ N : ℕ in atTop, oyFixedPinWindowOffset N R ≤ oyFixedPinReferenceBase N t := by
  have hN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (R+t+3)
  filter_upwards [hN] with N hN
  have hN₁ : 1 ≤ (N:ℝ) := by linarith
  have hN₀ : 0 ≤ (N:ℝ) := by positivity
  have hS : √(N:ℝ) ≤ (N:ℝ) := sqrt_le_self_iff.mpr (Or.inr hN₁)
  have hF : (N:ℝ)^2-(N:ℝ)*t-1 < (oyDiffusiveRank N 0 t:ℝ) := by
    have h := Int.lt_floor_add_one ((N:ℝ)^2-(N:ℝ)*t)
    unfold oyDiffusiveRank oyDiffusivePoint
    simp only [mul_zero,add_zero]
    linarith
  have hQ : (oyFixedPinWindowOffset N R:ℝ) < R*√(N:ℝ)+1 :=
    Nat.ceil_lt_add_one (mul_nonneg hR (sqrt_nonneg _))
  have hM : R*√(N:ℝ) ≤ R*(N:ℝ) := mul_le_mul_of_nonneg_left hS hR
  have hG : R*(N:ℝ)+1 ≤ (N:ℝ)^2-(N:ℝ)*t-1 := by
    have := mul_le_mul_of_nonneg_right hN hN₀
    nlinarith
  have hI : (oyFixedPinWindowOffset N R:ℤ) ≤ oyDiffusiveRank N 0 t := by
    have hB : (oyFixedPinWindowOffset N R:ℝ) ≤ (oyDiffusiveRank N 0 t:ℝ) := by
      linarith only [hQ,hM,hG,hF]
    exact_mod_cast hB
  simpa only [Int.toNat_natCast,oyFixedPinReferenceBase] using Int.toNat_le_toNat hI

private theorem tendsto_oyFixedPinWindowClock {R x : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun N ↦ oyFixedPinWindowClock N R x) atTop (𝓝 0) := by
  have hCast : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun N : ℕ ↦ (√(N:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hCast)
  have hRatio : Tendsto (fun N : ℕ ↦ √(N:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
    refine hInv.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
    field_simp [(sqrt_pos.mpr hN').ne']
    rw [sq_sqrt hN'.le]
  have hOffset : Tendsto (fun N : ℕ ↦ (oyFixedPinWindowOffset N R:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
    have hInvN : Tendsto (fun N : ℕ ↦ (N:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hCast
    have h := (hRatio.const_mul R).add hInvN
    refine squeeze_zero' (Eventually.of_forall fun N ↦ by positivity) ?_ (by simpa only [mul_zero,add_zero] using h)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
    calc
      _ ≤ (R*√(N:ℝ)+1)/(N:ℝ) := div_le_div_of_nonneg_right
        (Nat.ceil_lt_add_one (mul_nonneg hR (sqrt_nonneg _))).le hN'.le
      _ = _ := by ring
  simpa only [oyFixedPinWindowClock,add_div,mul_div_right_comm,zero_mul,add_zero] using
    hOffset.add (hRatio.mul_const x)

private def oyFixedPinWindowRatio (N : ℕ) (t x y : ℝ) : ℝ :=
  max (1/2) (1+(y-x)/(t*√(N:ℝ)))

private theorem oyFixedPinWindowRatio_pos (N : ℕ) (t x y : ℝ) : 0 < oyFixedPinWindowRatio N t x y :=
  (by norm_num : (0:ℝ) < 1/2).trans_le (le_max_left _ _)

private theorem tendsto_oyFixedPinWindowRatio_unclamped (t x y : ℝ) :
    Tendsto (fun N : ℕ ↦ 1+(y-x)/(t*√(N:ℝ))) atTop (𝓝 1) := by
  have hCast : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun N : ℕ ↦ (√(N:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hCast)
  have h := (hInv.const_mul ((y-x)/t)).const_add 1
  refine (show Tendsto (fun N : ℕ ↦ 1+(y-x)/t*(√(N:ℝ))⁻¹) atTop (𝓝 1) from by simpa using h).congr ?_
  intro N
  rw [div_eq_mul_inv,div_eq_mul_inv, mul_inv_rev]
  ring

/-- All source and target queries in a fixed lower-bounded source window
share a single pair of lattice pins and converge on the actual white noise. -/
theorem tendsto_oyFixedPinWindowWickTest {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (x y : ℝ) (hx : -R ≤ x) :
    Tendsto (fun N ↦ oyFixedPinWickTest N (oyFixedPinWindowBase N t R) (oyFixedPinReferenceCount N t)
      (oyFixedPinWindowClock N R x) (t+oyFixedPinWindowClock N R y)) atTop (𝓝 (fullSHEKernel 0 x t y ht)) := by
  let s (N : ℕ) := oyFixedPinWindowClock N R x
  let a (N : ℕ) := oyFixedPinWindowRatio N t x y
  let b (N : ℕ) := oyFixedPinWindowBase N t R
  have hs₀ : ∀ᶠ N in atTop, 0 ≤ s N := by
    apply Eventually.of_forall
    intro N
    unfold s oyFixedPinWindowClock
    have h : R*√(N:ℝ) ≤ (oyFixedPinWindowOffset N R:ℝ) := Nat.le_ceil _
    have h' := mul_le_mul_of_nonneg_left hx (sqrt_nonneg (N:ℝ))
    exact div_nonneg (by nlinarith) (Nat.cast_nonneg _)
  have hUnclamped : ∀ᶠ N in atTop, a N = 1+(y-x)/(t*√(N:ℝ)) :=
    ((tendsto_oyFixedPinWindowRatio_unclamped t x y).eventually_const_lt (by norm_num : (1/2:ℝ) < 1)).mono
      (fun _ h ↦ max_eq_right h.le)
  have hA : Tendsto a atTop (𝓝 1) :=
    (tendsto_oyFixedPinWindowRatio_unclamped t x y).congr' (hUnclamped.mono fun _ h ↦ h.symm)
  have hC : Tendsto (fun N : ℕ ↦ √(N:ℝ)*(a N-1)) atTop (𝓝 ((y-x)/t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hUnclamped,eventually_gt_atTop (0:ℕ)] with N ha hN
    rw [ha,add_sub_cancel_left]
    field_simp [ht.ne',(sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne']
  have hPin : ∀ᶠ N in atTop, (b N:ℝ)-(oyFixedPinReferenceBase N t:ℝ)+(N:ℝ)*s N = √(N:ℝ)*x := by
    filter_upwards [eventually_oyFixedPinWindowOffset_le_base ht hR,eventually_gt_atTop (0:ℕ)] with N hQ hN
    have hN' : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [b,oyFixedPinWindowBase,Nat.cast_sub hQ,s,oyFixedPinWindowClock]
    field_simp [hN']
    ring
  have h := tendsto_oyFixedPinWickTest_sheet ht x y hs₀ (tendsto_oyFixedPinWindowClock hR)
    (fun N ↦ oyFixedPinWindowRatio_pos N t x y) hA hC hPin
  refine h.congr' ?_
  filter_upwards [hUnclamped,eventually_gt_atTop (0:ℕ)] with N hA hN
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hS := (sqrt_pos.mpr hN').ne'
  have hEnd : s N+a N*t = t+oyFixedPinWindowClock N R y := by
    rw [hA]
    unfold s oyFixedPinWindowClock
    field_simp [hS,hN'.ne']
    linear_combination (x-y) * (sq_sqrt hN'.le)
  rw [hEnd]

/-- A finite table of actual fixed-pin OY values converges in probability to
the same table of the continuous SHE version, on the one common noise. -/
theorem tendstoInMeasure_oyFixedPinWindowWickTest_finite {m : ℕ} {t R : ℝ}
    (ht : 0 < t) (hR : 0 ≤ R) (x y : Fin m → ℝ) (hx : ∀ i, -R ≤ x i)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) :
    TendstoInMeasure whiteNoiseLaw
      (fun N ω i ↦ oyFixedPinWickTest N (oyFixedPinWindowBase N t R) (oyFixedPinReferenceCount N t)
        (oyFixedPinWindowClock N R (x i)) (t+oyFixedPinWindowClock N R (y i)) ω)
      atTop (fun ω i ↦ F.kernel ⟨((x i,0),(y i,t)),mem_univ _,mem_univ _,ht⟩ ω) := by
  apply tendstoInMeasure_oyFiniteEndpoints
  intro i
  refine TendstoInMeasure.congr' ?_ ?_ (tendstoInMeasure_of_tendsto_Lp
    (tendsto_oyFixedPinWindowWickTest ht hR (x i) (y i) (hx i)))
  · exact Eventually.of_forall fun _ ↦ EventuallyEq.rfl
  · exact F.ae_eq ⟨((x i,0),(y i,t)),mem_univ _,mem_univ _,ht⟩

end HalfSpaceKPZ.Polymer
