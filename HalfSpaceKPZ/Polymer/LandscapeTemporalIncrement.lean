module

public import HalfSpaceKPZ.Polymer.LandscapeCompactComposition

/-! # Temporal increments from compact composition -/

noncomputable section

public section

open Filter MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- A spatially almost constant factor changes a compact log integral by its
value, within its maximum deviation on the integration interval. -/
theorem abs_compactLaplaceValue_add_sub_le {β u v L η : ℝ} (hβ : 0 < β) (huv : u < v)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc u v)) (hg : ContinuousOn g (Icc u v))
    (hη : ∀ z ∈ Icc u v, |f z-L| ≤ η) :
    |compactLaplaceValue β u v (fun z => f z+g z) -
      (L+compactLaplaceValue β u v g)| ≤ η := by
  let I (q : ℝ → ℝ) := ∫ z in Icc u v, Real.exp (β*q z)
  have hInt {q : ℝ → ℝ} (hq : ContinuousOn q (Icc u v)) :
      IntegrableOn (fun z => Real.exp (β*q z)) (Icc u v) :=
    (Real.continuous_exp.comp_continuousOn (hq.const_mul β)).integrableOn_compact isCompact_Icc
  have hPos {q : ℝ → ℝ} (hq : ContinuousOn q (Icc u v)) : 0 < I q := by
    unfold I
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z => Real.exp_nonneg _) (hInt hq)]
    have hSupport : Function.support (fun z => Real.exp (β*q z)) = univ :=
      eq_univ_of_forall fun z => (Real.exp_pos _).ne'
    rw [hSupport,univ_inter,Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  have hmono {q r : ℝ → ℝ} (hq : ContinuousOn q (Icc u v)) (hr : ContinuousOn r (Icc u v))
      (hqr : ∀ z ∈ Icc u v, q z ≤ r z) : Real.log (I q) ≤ Real.log (I r) := by
    refine Real.log_le_log (hPos hq) (setIntegral_mono_on (hInt hq) (hInt hr) measurableSet_Icc ?_)
    intro z hz
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hqr z hz) hβ.le)
  have hshift (c : ℝ) : Real.log (I (fun z => c+g z)) = β*c+Real.log (I g) := by
    have hI : I (fun z => c+g z) = Real.exp (β*c)*I g := by
      unfold I
      simp_rw [mul_add,Real.exp_add,integral_const_mul]
    rw [hI,Real.log_mul (Real.exp_pos _).ne' (hPos hg).ne',Real.log_exp]
  have hLower := hmono (continuousOn_const.add hg : ContinuousOn (fun z => (L-η)+g z) (Icc u v))
      (hf.add hg) (by
    intro z hz
    change L-η+g z ≤ f z+g z
    linarith only [(abs_le.mp (hη z hz)).1])
  have hUpper := hmono (hf.add hg)
      (continuousOn_const.add hg : ContinuousOn (fun z => (L+η)+g z) (Icc u v)) (by
    intro z hz
    change f z+g z ≤ L+η+g z
    linarith only [(abs_le.mp (hη z hz)).2])
  change Real.log (I (fun z => L-η+g z)) ≤ Real.log (I (fun z => f z+g z)) at hLower
  change Real.log (I (fun z => f z+g z)) ≤ Real.log (I (fun z => L+η+g z)) at hUpper
  rw [hshift] at hLower hUpper
  change |Real.log (I (fun z => f z+g z))/β-(L+Real.log (I g)/β)| ≤ η
  have hlo : L-η+Real.log (I g)/β ≤ Real.log (I (fun z => f z+g z))/β := by
    apply (le_div_iff₀ hβ).mpr
    rw [add_mul,div_mul_cancel₀ _ hβ.ne',mul_comm (L-η)]
    exact hLower
  have hhi : Real.log (I (fun z => f z+g z))/β ≤ L+η+Real.log (I g)/β := by
    apply (div_le_iff₀ hβ).mpr
    rw [add_mul,div_mul_cancel₀ _ hβ.ne',mul_comm (L+η)]
    exact hUpper
  exact abs_le.mpr ⟨by linarith only [hlo],by linarith only [hhi]⟩

private theorem ae_abs_landscapeSHE_terminal_increment_le_of_retained
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (T : ℝ) (hT : 0 < T) (a b : SpaceTime) (r u v η : ℝ)
      (har : a.2 < r) (hrb : r < b.2), u < v →
      let σ := landscapeSHESpatialScale T
      let β := landscapeSHEInverseTemperature T
      let A : SpaceTime := (σ*a.1,T*a.2)
      let B : SpaceTime := (σ*b.1,T*b.2)
      let H := landscapeSHEHeight Z hT ⟨(a,b),mem_univ _,mem_univ _,har.trans hrb⟩ ω
      let F (z : ℝ) := landscapeSHEHeight Z hT ⟨(a,(z,r)),mem_univ _,mem_univ _,har⟩ ω
      let G (z : ℝ) := landscapeSHEHeight Z hT ⟨((z,r),b),mem_univ _,mem_univ _,hrb⟩ ω
      let q := fullSHECutMassRatio Z A B (T*r)
        (mul_lt_mul_of_pos_left har hT) (mul_lt_mul_of_pos_left hrb hT) (Icc (σ*u) (σ*v)) ω
      0 < q →
      (∀ z ∈ Icc u v, |F z-F b.1| ≤ η) →
      |H-F b.1-(compactLaplaceValue β u v G+Real.log σ/β)| ≤ η+(-Real.log q)/β := by
  filter_upwards [Z.ae_pos_full,Z.ae_continuous_and_holder,ae_landscapeSHE_compactComposition_error_eq_log_ratio Z]
    with ω hp hZ hC
  intro T hT a b r u v η har hrb huv σ β A B H F G q hMass hOsc
  have hCont : Continuous fun e : SHEEndpointDomain univ => landscapeSHEHeight Z hT e ω := by
    have hK := hZ.1.comp (continuous_bulkRescaledEndpoints hT 0)
    have hCenter : Continuous (fun e : SHEEndpointDomain univ => T*(e.val.2.2-e.val.1.2)/24) := by
      fun_prop
    unfold landscapeSHEHeight
    exact ((hK.log fun e => (hp (bulkRescaledEndpoints hT 0 e)).ne').add hCenter).div_const _
  have hF : Continuous F := hCont.comp ((continuous_const.prodMk
    (continuous_id.prodMk continuous_const)).subtype_mk fun _ => ⟨mem_univ _,mem_univ _,har⟩)
  have hG : Continuous G := hCont.comp (((continuous_id.prodMk continuous_const).prodMk
    continuous_const).subtype_mk fun _ => ⟨mem_univ _,mem_univ _,hrb⟩)
  have hLap := abs_compactLaplaceValue_add_sub_le (landscapeSHEInverseTemperature_pos hT) huv
    hF.continuousOn hG.continuousOn hOsc
  have hTrunc := hC T hT a b r u v har hrb hMass
  let K := compactLaplaceValue β u v (fun z => F z+G z)
  have hβ : 0 < β := landscapeSHEInverseTemperature_pos hT
  have hA : |H-(K+Real.log σ/β)| = (-Real.log q)/β := by
    change H-(K+Real.log σ/β) = (-Real.log q)/β ∧ q ≤ 1 at hTrunc
    rw [hTrunc.1,abs_of_nonneg (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hMass.le hTrunc.2)) hβ.le)]
  rw [show H-F b.1-(compactLaplaceValue β u v G+Real.log σ/β) =
    (H-(K+Real.log σ/β))+(K-(F b.1+compactLaplaceValue β u v G)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hA.le hLap).trans_eq (add_comm _ _))

/-- If a cut window contains half the bridge mass, the forward terminal-time
increment differs from the compact centered short-slab log mass by at most the
earlier spatial oscillation and the height-scale truncation error. -/
theorem ae_abs_landscapeSHE_terminal_increment_sub_compact_short_mass_le
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (T : ℝ) (hT : 0 < T) (a b : SpaceTime) (r u v η : ℝ)
      (har : a.2 < r) (hrb : r < b.2), u < v →
      let σ := landscapeSHESpatialScale T
      let β := landscapeSHEInverseTemperature T
      let A : SpaceTime := (σ*a.1,T*a.2)
      let B : SpaceTime := (σ*b.1,T*b.2)
      let H := landscapeSHEHeight Z hT ⟨(a,b),mem_univ _,mem_univ _,har.trans hrb⟩ ω
      let F (z : ℝ) := landscapeSHEHeight Z hT ⟨(a,(z,r)),mem_univ _,mem_univ _,har⟩ ω
      let G (z : ℝ) := landscapeSHEHeight Z hT ⟨((z,r),b),mem_univ _,mem_univ _,hrb⟩ ω
      1/2 ≤ fullSHECutMassRatio Z A B (T*r)
        (mul_lt_mul_of_pos_left har hT) (mul_lt_mul_of_pos_left hrb hT) (Icc (σ*u) (σ*v)) ω →
      (∀ z ∈ Icc u v, |F z-F b.1| ≤ η) →
      |H-F b.1-(compactLaplaceValue β u v G+Real.log σ/β)| ≤ η+Real.log 2/β := by
  filter_upwards [ae_abs_landscapeSHE_terminal_increment_le_of_retained Z] with ω hω
  intro T hT a b r u v η har hrb huv σ β A B H F G hMass hOsc
  let q := fullSHECutMassRatio Z A B (T*r) (mul_lt_mul_of_pos_left har hT)
    (mul_lt_mul_of_pos_left hrb hT) (Icc (σ*u) (σ*v)) ω
  have hq : 0 < q := (by norm_num : (0:ℝ)<1/2).trans_le hMass
  refine (hω T hT a b r u v η har hrb huv hq hOsc).trans (add_le_add (le_refl η) ?_)
  apply div_le_div_of_nonneg_right _ (landscapeSHEInverseTemperature_pos hT).le
  calc
    -Real.log q ≤ -Real.log ((1:ℝ)/2) := neg_le_neg (Real.log_le_log (by norm_num) hMass)
    _ = Real.log 2 := by rw [Real.log_div one_ne_zero two_ne_zero,Real.log_one,zero_sub,neg_neg]

/-- Retaining mass at least `1-ε` makes the terminal-time truncation error
at most `2ε/β` in addition to the long-slab spatial oscillation. -/
theorem ae_abs_landscapeSHE_terminal_increment_sub_compact_short_mass_le_of_retention
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (T : ℝ) (hT : 0 < T) (a b : SpaceTime) (r u v η ε : ℝ)
      (har : a.2 < r) (hrb : r < b.2), u < v →
      let σ := landscapeSHESpatialScale T
      let β := landscapeSHEInverseTemperature T
      let A : SpaceTime := (σ*a.1,T*a.2)
      let B : SpaceTime := (σ*b.1,T*b.2)
      let H := landscapeSHEHeight Z hT ⟨(a,b),mem_univ _,mem_univ _,har.trans hrb⟩ ω
      let F (z : ℝ) := landscapeSHEHeight Z hT ⟨(a,(z,r)),mem_univ _,mem_univ _,har⟩ ω
      let G (z : ℝ) := landscapeSHEHeight Z hT ⟨((z,r),b),mem_univ _,mem_univ _,hrb⟩ ω
      let q := fullSHECutMassRatio Z A B (T*r)
        (mul_lt_mul_of_pos_left har hT) (mul_lt_mul_of_pos_left hrb hT) (Icc (σ*u) (σ*v)) ω
      0 ≤ ε → ε ≤ 1/2 → 1-ε ≤ q →
      (∀ z ∈ Icc u v, |F z-F b.1| ≤ η) →
      |H-F b.1-(compactLaplaceValue β u v G+Real.log σ/β)| ≤ η+2*ε/β := by
  filter_upwards [ae_abs_landscapeSHE_terminal_increment_le_of_retained Z] with ω hω
  intro T hT a b r u v η ε har hrb huv σ β A B H F G q hε hε₁ hMass hOsc
  have hq₀ : 1/2 ≤ q := by linarith
  have hq : 0 < q := (by norm_num : (0:ℝ)<1/2).trans_le hq₀
  refine (hω T hT a b r u v η har hrb huv hq hOsc).trans (add_le_add (le_refl η) ?_)
  apply div_le_div_of_nonneg_right _ (landscapeSHEInverseTemperature_pos hT).le
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv] at h
  refine h.trans ?_
  rw [show q⁻¹-1 = (1-q)/q by field_simp]
  apply (div_le_iff₀ hq).mpr
  calc
    1-q ≤ ε := by linarith
    _ = 2*ε*(1/2) := by ring
    _ ≤ 2*ε*q := mul_le_mul_of_nonneg_left hq₀ (by positivity)

end HalfSpaceKPZ.Polymer
