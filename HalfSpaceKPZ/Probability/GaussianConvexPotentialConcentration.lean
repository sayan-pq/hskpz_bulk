module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import HalfSpaceKPZ.Probability.BrownianSoftBridgeDilation

/-! # Gaussian tail comparison around the mode of a convex tilt -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ

/-- The unnormalized density of an exponential potential on a scalar Gaussian. -/
@[expose] def gaussianPotentialMeasure (a : ℝ) (v : ℝ≥0) (φ : ℝ → ℝ) : Measure ℝ :=
  (gaussianReal a v).withDensity (fun x ↦ ENNReal.ofReal (exp (-φ x)))

private theorem convexPotential_le_shiftSlope {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    {m β x d : ℝ} (hStationary : HasDerivAt φ β m) (hx : m ≤ x) (hd : 0 ≤ d) :
    φ x+β*d ≤ φ (x+d) := by
  rcases hd.eq_or_lt with hd|hd
  · simp [← hd]
  have hxx : x < x+d := lt_add_of_pos_right _ hd
  have hSlope : β ≤ slope φ x (x+d) := by
    rcases hx.eq_or_lt with h|h
    · subst x
      exact hφ.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) hxx hStationary
    · exact (hφ.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) h hStationary).trans
        (by simpa only [slope_def_field] using hφ.slope_mono_adjacent (mem_univ _) (mem_univ _) h hxx)
  rw [slope_def_field,show x+d-x = d by ring] at hSlope
  have h := (le_div_iff₀ hd).mp hSlope
  linarith only [h]

/-- Moving farther into the right tail costs at least the Gaussian
quadratic rate at the stationary point of the tilted density. -/
theorem gaussianPotentialMeasure_Ici_add_le {a m : ℝ} {v : ℝ≥0} (hv : 0 < v)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) (mφ : Measurable φ)
    (hMode : HasDerivAt φ ((a-m)/(v:ℝ)) m) {d : ℝ} (hd : 0 ≤ d) :
    gaussianPotentialMeasure a v φ (Ici (m+d)) ≤
      ENNReal.ofReal (exp (-d^2/(2*(v:ℝ)))) * gaussianPotentialMeasure a v φ (Ici m) := by
  let w (x : ℝ) := ENNReal.ofReal (exp (-φ x))
  let F (x : ℝ) := x-d
  let κ := ENNReal.ofReal (exp (-d^2/(2*(v:ℝ))))
  have mw : Measurable w := mφ.neg.exp.ennreal_ofReal
  have mw' : Measurable (fun x : ℝ ↦ w (x+d)) := mw.comp (measurable_id.add_const _)
  have mF : Measurable F := measurable_id.sub_const _
  have hPre : F ⁻¹' Ici m = Ici (m+d) := by
    ext x
    change m ≤ x-d ↔ m+d ≤ x
    exact le_sub_iff_add_le
  have hMap : (gaussianReal a v).map F = gaussianReal (a-d) v := by
    simpa only [F,sub_eq_add_neg] using (gaussianReal_map_add_const (μ := a) (v := v) (-d))
  have hShift : ∫⁻ x in Ici (m+d), w x ∂gaussianReal a v =
      ∫⁻ x in Ici m, w (x+d) ∂gaussianReal (a-d) v := by
    rw [← hMap,Measure.restrict_map mF measurableSet_Ici,hPre,lintegral_map mw' mF]
    apply lintegral_congr
    intro x
    change w x = w (x-d+d)
    rw [sub_add_cancel]
  change (gaussianReal a v).withDensity w (Ici (m+d)) ≤ κ*(gaussianReal a v).withDensity w (Ici m)
  rw [withDensity_apply _ measurableSet_Ici,withDensity_apply _ measurableSet_Ici,hShift,
    gaussianReal_of_var_ne_zero _ hv.ne',gaussianReal_of_var_ne_zero _ hv.ne',
    restrict_withDensity measurableSet_Ici,restrict_withDensity measurableSet_Ici,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) mw',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) mw,
    ← lintegral_const_mul κ ((measurable_gaussianPDF _ _).mul mw)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := m))] with x hx
  have hX : m ≤ x := hx
  have hP := convexPotential_le_shiftSlope hφ hMode hX hd
  have hExponent : -(x-(a-d))^2/(2*(v:ℝ))-φ (x+d) ≤
      -d^2/(2*(v:ℝ))-(x-a)^2/(2*(v:ℝ))-φ x := by
    calc
      _ ≤ -(x-(a-d))^2/(2*(v:ℝ))-(φ x+((a-m)/(v:ℝ))*d) := sub_le_sub_left hP _
      _ = -d^2/(2*(v:ℝ))-(x-a)^2/(2*(v:ℝ))-φ x-(x-m)*d/(v:ℝ) := by ring
      _ ≤ _ := sub_le_self _ (div_nonneg (mul_nonneg (sub_nonneg.mpr hX) hd) (NNReal.coe_nonneg _))
  simp only [Pi.mul_apply,gaussianPDF_def,gaussianPDFReal_def,w,κ]
  let c := (√(2*π*(v:ℝ)))⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (sqrt_nonneg _)
  let u := -(x-(a-d))^2/(2*(v:ℝ))
  let z := -(x-a)^2/(2*(v:ℝ))
  let L := -d^2/(2*(v:ℝ))
  change ENNReal.ofReal (c*exp u)*ENNReal.ofReal (exp (-φ (x+d))) ≤
    ENNReal.ofReal (exp L)*(ENNReal.ofReal (c*exp z)*ENNReal.ofReal (exp (-φ x)))
  rw [← ENNReal.ofReal_mul (mul_nonneg hc (exp_nonneg u)),
    ← ENNReal.ofReal_mul (mul_nonneg hc (exp_nonneg z)),← ENNReal.ofReal_mul (exp_nonneg L)]
  apply ENNReal.ofReal_le_ofReal
  have hMul (u z : ℝ) : c*exp u*exp z = c*exp (u+z) := by rw [mul_assoc,← exp_add]
  rw [hMul,hMul,mul_left_comm (exp _) c,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hc
  apply exp_le_exp.mpr
  convert hExponent using 1; ring

/-- Moving farther into the left tail has the same Gaussian comparison. -/
theorem gaussianPotentialMeasure_Iic_sub_le {a m : ℝ} {v : ℝ≥0} (hv : 0 < v)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) (mφ : Measurable φ)
    (hMode : HasDerivAt φ ((a-m)/(v:ℝ)) m) {d : ℝ} (hd : 0 ≤ d) :
    gaussianPotentialMeasure a v φ (Iic (m-d)) ≤
      ENNReal.ofReal (exp (-d^2/(2*(v:ℝ)))) * gaussianPotentialMeasure a v φ (Iic m) := by
  let N (x : ℝ) := -x
  let ψ := φ ∘ N
  have mN : Measurable N := measurable_id.neg
  have mψ : Measurable ψ := mφ.comp mN
  have hψ : ConvexOn ℝ univ ψ := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ b c hb hc hbc
    change φ (-(b*x+c*y)) ≤ b*φ (-x)+c*φ (-y)
    rw [show -(b*x+c*y) = b*(-x)+c*(-y) by ring]
    exact hφ.2 (mem_univ _) (mem_univ _) hb hc hbc
  have hD : HasDerivAt ψ ((-a-(-m))/(v:ℝ)) (-m) := by
    have h := (show HasDerivAt φ ((a-m)/(v:ℝ)) (-(-m)) by simpa only [neg_neg] using hMode).comp
      (-m) (hasDerivAt_neg' (-m))
    rw [show (a-m)/(v:ℝ)*(-1:ℝ) = (-a-(-m))/(v:ℝ) by ring] at h
    exact h
  have hMap : (gaussianPotentialMeasure a v φ).map N = gaussianPotentialMeasure (-a) v ψ := by
    unfold gaussianPotentialMeasure
    exact map_withDensity_comp_eq mN gaussianReal_map_neg mψ.neg.exp.ennreal_ofReal
      (fun x ↦ by simp [ψ,N])
  have hEvent (d : ℝ) : N ⁻¹' Ici (-m+d) = Iic (m-d) := by
    ext x
    change -m+d ≤ -x ↔ x ≤ m-d
    constructor <;> intro h <;> linarith only [h]
  have hMeasure (d : ℝ) : gaussianPotentialMeasure (-a) v ψ (Ici (-m+d)) =
      gaussianPotentialMeasure a v φ (Iic (m-d)) := by
    rw [← hMap,Measure.map_apply mN measurableSet_Ici,hEvent]
  have h := gaussianPotentialMeasure_Ici_add_le hv hψ mψ hD hd
  have h₀ := hMeasure 0
  rw [add_zero,sub_zero] at h₀
  rw [hMeasure d,h₀] at h
  exact h

/-- After normalization, fluctuations around the scalar conditional mode
have an explicit Gaussian tail independent of the Gibbs normalizer. -/
theorem gaussianPotentialProbability_abs_sub_mode_le {a m : ℝ} {v : ℝ≥0} (hv : 0 < v)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) (mφ : Measurable φ) (hφ₀ : ∀ x, 0 ≤ φ x)
    (hMode : HasDerivAt φ ((a-m)/(v:ℝ)) m) {d : ℝ} (hd : 0 ≤ d) :
    let ν := gaussianPotentialMeasure a v φ
    ((ν univ)⁻¹ • ν) {x | d ≤ |x-m|} ≤ 2*ENNReal.ofReal (exp (-d^2/(2*(v:ℝ)))) := by
  intro ν
  let K := ENNReal.ofReal (exp (-d^2/(2*(v:ℝ))))
  have hEvent : {x | d ≤ |x-m|} ⊆ Iic (m-d) ∪ Ici (m+d) := by
    intro x hx
    change d ≤ |x-m| at hx
    rcases le_abs.mp hx with h|h
    · right
      change m+d ≤ x
      linarith only [h]
    · left
      change x ≤ m-d
      linarith only [h]
  have hFin : ν univ ≠ ∞ := by
    unfold ν gaussianPotentialMeasure
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      _ ≤ ∫⁻ _ : ℝ, (1:ℝ≥0∞) ∂gaussianReal a v :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (hφ₀ x)))
      _ = 1 := by simp
  have hPos : ν univ ≠ 0 := by
    unfold ν gaussianPotentialMeasure
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    apply ne_of_gt ((lintegral_pos_iff_support mφ.neg.exp.ennreal_ofReal).2 ?_)
    have hSupport : Function.support (fun x : ℝ ↦ ENNReal.ofReal (exp (-φ x))) = univ := by
      ext x
      simp [(ENNReal.ofReal_pos.mpr (exp_pos (-φ x))).ne']
    simpa only [Pi.neg_apply,hSupport,measure_univ] using (zero_lt_one : (0:ℝ≥0∞) < 1)
  rw [smul_apply,smul_eq_mul]
  calc
    _ ≤ (ν univ)⁻¹ * (ν (Iic (m-d))+ν (Ici (m+d))) := by
      gcongr
      exact (measure_mono hEvent).trans (measure_union_le _ _)
    _ ≤ (ν univ)⁻¹ * (K*ν (Iic m)+K*ν (Ici m)) := by
      gcongr
      · exact gaussianPotentialMeasure_Iic_sub_le hv hφ mφ hMode hd
      · exact gaussianPotentialMeasure_Ici_add_le hv hφ mφ hMode hd
    _ ≤ (ν univ)⁻¹ * (K*ν univ+K*ν univ) := by
      gcongr <;> exact subset_univ _
    _ = 2*K := by rw [mul_add,mul_left_comm (ν univ)⁻¹ K,ENNReal.inv_mul_cancel hPos hFin,
      mul_one,two_mul]

/-- The scalar density of a nonnegative differentiable potential against
a nondegenerate Gaussian has a stationary mode. -/
theorem exists_gaussianPotentialMode (a : ℝ) {v : ℝ≥0} (hv : 0 < v)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (hφ₀ : ∀ x, 0 ≤ φ x) :
    ∃ m, HasDerivAt φ ((a-m)/(v:ℝ)) m := by
  let V (x : ℝ) := (x-a)^2/(2*(v:ℝ))+φ x
  let r := √(2*(v:ℝ)*φ a)+1
  have hr : 0 < r := by unfold r; positivity
  have ha : a ∈ Icc (a-r) (a+r) := ⟨by linarith only [hr],by linarith only [hr]⟩
  have cV : Continuous V := (((continuous_id.sub continuous_const).pow 2).div_const _).add hφ.continuous
  obtain ⟨m,_,hm⟩ := isCompact_Icc.exists_isMinOn ⟨a,ha⟩ cV.continuousOn
  have hVa : V a = φ a := by simp [V]
  have hG : IsMinOn V univ m := by
    intro x _
    by_cases hx : x ∈ Icc (a-r) (a+r)
    · exact hm hx
    have hDist : √(2*(v:ℝ)*φ a) ≤ |x-a| := by
      by_contra! h
      have ha' := abs_lt.mp h
      apply hx
      constructor <;> unfold r <;> linarith only [ha'.1,ha'.2]
    have hSq := pow_le_pow_left₀ (sqrt_nonneg _) hDist 2
    rw [sq_sqrt (by positivity [NNReal.coe_nonneg v,hφ₀ a]),sq_abs] at hSq
    have hV : (0:ℝ) < v := hv
    have hBound : φ a ≤ (x-a)^2/(2*(v:ℝ)) := (le_div_iff₀ (by positivity)).2 (by
      nlinarith only [hSq])
    exact (hm ha).trans (hVa.trans_le (hBound.trans (le_add_of_nonneg_right (hφ₀ x))))
  have hD := ((((hasDerivAt_id m).sub_const a).pow 2).div_const (2*(v:ℝ))).add
    (hφ m).hasDerivAt
  have hZ := (hG.isLocalMin (Filter.univ_mem : (univ : Set ℝ) ∈ nhds m)).hasDerivAt_eq_zero hD
  have hV : (0:ℝ) < v := hv
  have hDeriv : deriv φ m = (a-m)/(v:ℝ) := by
    simp only [id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one] at hZ
    have hs : 2*(m-a)/(2*(v:ℝ)) = (m-a)/(v:ℝ) := by field_simp
    rw [hs] at hZ
    rw [← neg_sub m a,neg_div]
    linarith only [hZ]
  exact ⟨m,hDeriv ▸ (hφ m).hasDerivAt⟩

end HalfSpaceKPZ
