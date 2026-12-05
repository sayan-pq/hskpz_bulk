module

public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Vertical contour deformations with a simple real pole -/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A complex function on the vertical line of real part `a` integrated
over the symmetric segment with height `R`. -/
@[expose] noncomputable def symmetricVerticalIntegral (f : ℂ → ℂ) (a R : ℝ) : ℂ :=
  ∫ v in (-R)..R, f ((a:ℂ)+(v:ℂ)*Complex.I)

/-- An entire-strip deformation from two-sided Cauchy–Goursat. -/
theorem verticalIntegral_limits_eq_of_horizontal_decay {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hD : DifferentiableOn ℂ f {z | a ≤ z.re ∧ z.re ≤ b}) {A B : ℂ}
    (hA : Tendsto (fun n : ℕ ↦ symmetricVerticalIntegral f a n) atTop (𝓝 A))
    (hB : Tendsto (fun n : ℕ ↦ symmetricVerticalIntegral f b n) atTop (𝓝 B))
    (hLo : Tendsto (fun n : ℕ ↦ ∫ u in a..b, f ((u:ℂ)+(-(n:ℝ):ℂ)*Complex.I)) atTop (𝓝 0))
    (hHi : Tendsto (fun n : ℕ ↦ ∫ u in a..b, f ((u:ℂ)+(n:ℂ)*Complex.I)) atTop (𝓝 0)) :
    B = A := by
  have hlim := ((hLo.sub hHi).add ((continuous_const_smul Complex.I).continuousAt.tendsto.comp hB)).sub
    ((continuous_const_smul Complex.I).continuousAt.tendsto.comp hA)
  simp only [Function.comp_apply,sub_self,zero_add] at hlim
  have he (n : ℕ) : (∫ u in a..b, f ((u:ℂ)+(-(n:ℝ):ℂ)*Complex.I)) -
      (∫ u in a..b, f ((u:ℂ)+(n:ℂ)*Complex.I)) +
      Complex.I • symmetricVerticalIntegral f b n -
      Complex.I • symmetricVerticalIntegral f a n = 0 := by
    simpa only [symmetricVerticalIntegral,Complex.ofReal_neg,Complex.ofReal_natCast] using
      (Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,-(n:ℝ)⟩ ⟨b,n⟩
        (hD.mono (by
          intro z hz
          simp only [Complex.mem_reProdIm,Set.uIcc_of_le hab,Set.mem_Icc] at hz
          exact hz.1)))
  have h0 : Complex.I • B-Complex.I • A = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (he n).symm))
  exact mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp h0)

private theorem vertical_inv_ne_zero {a : ℝ} (ha : a ≠ 0) (v : ℝ) :
    (a:ℂ)+(v:ℂ)*Complex.I ≠ 0 := by
  intro h
  exact ha (by simpa [Complex.add_re,Complex.mul_re] using congrArg Complex.re h)

private theorem symmetricVerticalIntegral_inv {a : ℝ} (ha : a ≠ 0) (R : ℝ) :
    symmetricVerticalIntegral (fun z ↦ z⁻¹) a R = (2*arctan (R/a):ℝ) := by
  let f (v : ℝ) := ((a:ℂ)+(v:ℂ)*Complex.I)⁻¹
  have m : Continuous f := by
    apply Continuous.inv₀ (by fun_prop)
    exact vertical_inv_ne_zero ha
  have hi : IntervalIntegrable f volume (-R) R := m.intervalIntegrable _ _
  have hRe (v : ℝ) : (f v).re = a*(a^2+v^2)⁻¹ := by
    unfold f
    rw [Complex.inv_re,Complex.normSq_add_mul_I]
    simp [Complex.add_re,Complex.mul_re,div_eq_mul_inv]
  have hIm (v : ℝ) : (f (-v)).im = -(f v).im := by
    unfold f
    simp only [Complex.inv_im,Complex.normSq_add_mul_I,Complex.add_im,Complex.ofReal_im,
      Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add,
      neg_sq,neg_neg,neg_div]
  apply Complex.ext
  · have h := intervalIntegral.intervalIntegral_re hi
    rw [RCLike.re_eq_complex_re] at h
    change (∫ v in (-R)..R, f v).re = _
    rw [← h]
    simp_rw [hRe]
    rw [intervalIntegral.integral_const_mul,integral_inv_sq_add_sq ha,← mul_assoc,mul_inv_cancel₀ ha,one_mul,
      neg_div,arctan_neg,sub_neg_eq_add]
    simp [two_mul]
  · have h₀ := intervalIntegral.intervalIntegral_im hi
    rw [RCLike.im_eq_complex_im] at h₀
    change (∫ v in (-R)..R, f v).im = _
    rw [← h₀]
    simp only [Complex.ofReal_im]
    have h := intervalIntegral.integral_comp_neg (fun v ↦ (f v).im) (a := -R) (b := R)
    simp only [neg_neg] at h
    simp_rw [hIm,intervalIntegral.integral_neg] at h
    exact (neg_eq_self.mp h)

private theorem tendsto_symmetricVerticalIntegral_inv_pos {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ symmetricVerticalIntegral (fun z ↦ z⁻¹) a n) atTop (𝓝 (π:ℂ)) := by
  simp_rw [symmetricVerticalIntegral_inv ha.ne']
  have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)/a) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const ha
  have hL := ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hN).const_mul (2:ℝ)
  rw [show 2*(π/2) = π by ring] at hL
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp hL

private theorem tendsto_symmetricVerticalIntegral_inv_neg {a : ℝ} (ha : a < 0) :
    Tendsto (fun n : ℕ ↦ symmetricVerticalIntegral (fun z ↦ z⁻¹) a n) atTop (𝓝 (-π:ℂ)) := by
  simp_rw [symmetricVerticalIntegral_inv ha.ne]
  have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)/a) atTop atBot := by
    have hA := tendsto_natCast_atTop_atTop.atTop_div_const (neg_pos.mpr ha)
    simpa only [div_neg,Function.comp_def,neg_neg] using tendsto_neg_atTop_atBot.comp hA
  have hL := ((tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hN).const_mul (2:ℝ)
  rw [show 2*(-(π/2)) = -π by ring] at hL
  simpa only [Complex.ofReal_neg,Function.comp_def] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp hL

private theorem tendsto_horizontal_integral_sub_inv {a b c : ℝ} (k : ℝ) (hk : |k| = 1) :
    Tendsto (fun n : ℕ ↦ ∫ u in a..b, (((u:ℂ)+((k*n:ℝ):ℂ)*Complex.I)-(c:ℂ))⁻¹)
      atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h0 : Tendsto (fun n : ℕ ↦ (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hb : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹*|b-a|) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const |b-a|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hb
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u _
  rw [norm_inv]
  apply inv_anti₀ (Nat.cast_pos.mpr hn)
  have h := Complex.abs_im_le_norm (((u:ℂ)+((k*n:ℝ):ℂ)*Complex.I)-(c:ℂ))
  simpa [Complex.sub_im,Complex.add_im,Complex.mul_im,abs_mul,hk] using h

/-- Move a vertical contour from the left to the right of one simple
real pole. The residue coefficient is for the complex differential.
The real-coordinate integrals therefore differ by `2π` times that coefficient. -/
theorem verticalIntegral_sub_eq_of_single_real_pole {f g : ℂ → ℂ} {a b c : ℝ}
    (ha : a < c) (hb : c < b) (r : ℂ)
    (hfg : ∀ z, z ≠ (c:ℂ) → g z = f z-r*(z-(c:ℂ))⁻¹)
    (hD : DifferentiableOn ℂ g {z | a ≤ z.re ∧ z.re ≤ b})
    (hA : Integrable (fun v : ℝ ↦ f ((a:ℂ)+(v:ℂ)*Complex.I)))
    (hB : Integrable (fun v : ℝ ↦ f ((b:ℂ)+(v:ℂ)*Complex.I)))
    (hI : ∀ t : ℝ, t ≠ 0 → IntervalIntegrable (fun u : ℝ ↦ f ((u:ℂ)+(t:ℂ)*Complex.I)) volume a b)
    (hLo : Tendsto (fun n : ℕ ↦ ∫ u in a..b, f ((u:ℂ)+(-(n:ℝ):ℂ)*Complex.I)) atTop (𝓝 0))
    (hHi : Tendsto (fun n : ℕ ↦ ∫ u in a..b, f ((u:ℂ)+(n:ℂ)*Complex.I)) atTop (𝓝 0)) :
    (∫ v : ℝ, f ((b:ℂ)+(v:ℂ)*Complex.I)) - (∫ v : ℝ, f ((a:ℂ)+(v:ℂ)*Complex.I)) =
      (2*π:ℝ)*r := by
  let J (a : ℝ) : ℂ := ∫ v : ℝ, f ((a:ℂ)+(v:ℂ)*Complex.I)
  have hSide {s : ℝ} (hs : s ≠ c)
      (hS : Integrable (fun v : ℝ ↦ f ((s:ℂ)+(v:ℂ)*Complex.I))) :
      symmetricVerticalIntegral g s = fun R ↦
        symmetricVerticalIntegral f s R-r*symmetricVerticalIntegral (fun z ↦ z⁻¹) (s-c) R := by
    funext R
    unfold symmetricVerticalIntegral
    have hz (v : ℝ) : ((s:ℂ)+(v:ℂ)*Complex.I)-(c:ℂ) = ((s-c:ℝ):ℂ)+(v:ℂ)*Complex.I := by
      rw [Complex.ofReal_sub]; ring
    have hC : Continuous (fun v : ℝ ↦ (((s-c:ℝ):ℂ)+(v:ℂ)*Complex.I)⁻¹) :=
      Continuous.inv₀ (by fun_prop) (vertical_inv_ne_zero (sub_ne_zero.mpr hs))
    have hp (v : ℝ) : (s:ℂ)+(v:ℂ)*Complex.I ≠ (c:ℂ) := by
      intro he
      exact hs (by simpa [Complex.add_re,Complex.mul_re] using congrArg Complex.re he)
    simp_rw [hfg _ (hp _),hz]
    rw [intervalIntegral.integral_sub hS.intervalIntegrable
      ((hC.intervalIntegrable _ _).const_mul r),intervalIntegral.integral_const_mul]
  have hF (s : ℝ) (hs : Integrable (fun v : ℝ ↦ f ((s:ℂ)+(v:ℂ)*Complex.I))) :
      Tendsto (fun n : ℕ ↦ symmetricVerticalIntegral f s n) atTop (𝓝 (J s)) :=
    intervalIntegral_tendsto_integral hs (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  have hLeft : Tendsto (fun n : ℕ ↦ symmetricVerticalIntegral g a n) atTop (𝓝 (J a-r*(-π:ℂ))) := by
    simp_rw [hSide ha.ne hA]
    exact (hF a hA).sub ((tendsto_symmetricVerticalIntegral_inv_neg (sub_neg.mpr ha)).const_mul r)
  have hRight : Tendsto (fun n : ℕ ↦ symmetricVerticalIntegral g b n) atTop (𝓝 (J b-r*(π:ℂ))) := by
    simp_rw [hSide hb.ne' hB]
    exact (hF b hB).sub ((tendsto_symmetricVerticalIntegral_inv_pos (sub_pos.mpr hb)).const_mul r)
  have hHorizontal (k : ℝ) (hk : |k| = 1)
      (hf : Tendsto (fun n : ℕ ↦ ∫ u in a..b, f ((u:ℂ)+((k*n:ℝ):ℂ)*Complex.I)) atTop (𝓝 0)) :
      Tendsto (fun n : ℕ ↦ ∫ u in a..b, g ((u:ℂ)+((k*n:ℝ):ℂ)*Complex.I)) atTop (𝓝 0) := by
    have hlim := hf.sub ((tendsto_horizontal_integral_sub_inv (a := a) (b := b) (c := c) k hk).const_mul r)
    simp only [mul_zero,sub_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have ht : k*(n:ℝ) ≠ 0 := mul_ne_zero (by intro h; simp [h] at hk) (Nat.cast_ne_zero.mpr hn.ne')
    have hz (u : ℝ) : ((u:ℂ)+((k*n:ℝ):ℂ)*Complex.I) ≠ (c:ℂ) := by
      intro he
      exact ht (by simpa [Complex.add_im,Complex.mul_im] using congrArg Complex.im he)
    have hm : Continuous (fun u : ℝ ↦ (((u:ℂ)+((k*n:ℝ):ℂ)*Complex.I)-(c:ℂ))⁻¹) := by
      exact Continuous.inv₀ (by fun_prop) (fun u ↦ sub_ne_zero.mpr (hz u))
    simp_rw [hfg _ (hz _)]
    rw [intervalIntegral.integral_sub (hI _ ht)
      ((hm.intervalIntegrable _ _).const_mul r),intervalIntegral.integral_const_mul]
  have hL := hHorizontal (-1) (by norm_num) (by simpa using hLo)
  have hR := hHorizontal 1 (by norm_num) (by simpa using hHi)
  have h := verticalIntegral_limits_eq_of_horizontal_decay (ha.trans hb).le hD hLeft hRight
    (by simpa using hL) (by simpa using hR)
  change J b-J a = _
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat]
  linear_combination h

end HalfSpaceKPZ.Polymer
