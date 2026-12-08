import AggarwalHuang.StieltjesConvolutionDensity

/-!
# Sharp support expansion under semicircle convolution

Cauchy--Schwarz gives the square-root mass bound on the boundary
resolvent and subordination displacement. Combining it with the height
equation confines the convolution to the source interval expanded by
twice the square root of the variance times its mass.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

/-- Cauchy--Schwarz gives the sharp mass dependence of the resolvent
bound from its square integral. -/
theorem norm_stieltjesTransform_le_sqrt_mass_mul_square_bound
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w : ℂ} {C : ℝ}
    (hI : Integrable (fun x : ℝ => ‖((x:ℂ)-w)⁻¹‖^2) μ)
    (hJ : (∫ x,‖((x:ℂ)-w)⁻¹‖^2 ∂μ) ≤ C) :
    ‖stieltjesTransform μ w‖ ≤ Real.sqrt (μ.real univ*C) := by
  let a (x : ℝ) : ℂ := ((x:ℂ)-w)⁻¹
  have ha : MemLp a 2 μ := (memLp_two_iff_integrable_sq_norm
    ((Complex.continuous_ofReal.sub continuous_const).measurable.inv).aestronglyMeasurable).mpr hI
  have hA : MemLp a (ENNReal.ofReal (2:ℝ)) μ := by simpa using ha
  have hOne : MemLp (fun _ : ℝ => (1:ℂ)) (ENNReal.ofReal (2:ℝ)) μ := by
    simpa using (memLp_const (1:ℂ) : MemLp (fun _ : ℝ => (1:ℂ)) 2 μ)
  have hHolder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hOne hA
  have hCS : (∫ x,‖a x‖ ∂μ) ≤ Real.sqrt (μ.real univ)*Real.sqrt (∫ x,‖a x‖^2 ∂μ) := by
    simpa only [norm_one,Real.one_rpow,one_pow,one_mul,integral_const,smul_eq_mul,mul_one,
      Real.rpow_two,Real.sqrt_eq_rpow] using hHolder
  have hBound : Real.sqrt (μ.real univ)*Real.sqrt (∫ x,‖a x‖^2 ∂μ) ≤
      Real.sqrt (μ.real univ*C) := by
    rw [← Real.sqrt_mul (measureReal_nonneg (μ := μ) (s := univ))]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hJ measureReal_nonneg)
  change ‖∫ x,stieltjesPowerIntegrand 1 w x ∂μ‖ ≤ _
  simpa only [stieltjesPowerIntegrand,pow_one] using
    (norm_integral_le_integral_norm a).trans (hCS.trans hBound)

/-- The subordinated Stieltjes transform obeys the sharp square-root
mass bound throughout the closed characteristic region. -/
theorem norm_semicircleSubordinationTransform_le_sqrt_mass
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (z : ℂ) :
    ‖semicircleSubordinationTransform μ hμ hτ z‖ ≤ Real.sqrt (μ.real univ*τ⁻¹) := by
  obtain ⟨_,hI,hJ⟩ := admissible_stieltjesClosedPoint μ hμ hτ
    (stieltjesSubordinationReal μ hμ hτ z) z.im
  unfold semicircleSubordinationTransform
  rw [Function.comp_apply,stieltjesSubordination_eq_closedPoint μ hμ hτ z]
  exact norm_stieltjesTransform_le_sqrt_mass_mul_square_bound μ hI hJ

/-- The sharp subordination displacement is the square root of variance
times mass. -/
theorem norm_stieltjesSubordination_sub_le_sqrt_mass
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {z : ℂ} (hz : 0 ≤ z.im) :
    ‖stieltjesSubordination μ hμ hτ z-z‖ ≤ Real.sqrt (τ*μ.real univ) := by
  have hScale : τ*Real.sqrt (μ.real univ*τ⁻¹)=Real.sqrt (τ*μ.real univ) := by
    calc
      _ = Real.sqrt (τ^2)*Real.sqrt (μ.real univ*τ⁻¹) := by rw [Real.sqrt_sq hτ.le]
      _ = Real.sqrt (τ^2*(μ.real univ*τ⁻¹)) := (Real.sqrt_mul (sq_nonneg τ) _).symm
      _ = _ := by congr 1; field_simp
  rw [stieltjesSubordination_sub_eq μ hμ hτ hz,norm_mul,Complex.norm_real,Real.norm_of_nonneg hτ.le]
  exact (mul_le_mul_of_nonneg_left (norm_semicircleSubordinationTransform_le_sqrt_mass μ hμ hτ z)
    hτ.le).trans_eq hScale

/-- In particular the real inverse boundary coordinate lies within one
square-root mass scale of the target spectral coordinate. -/
theorem abs_stieltjesSubordinationReal_sub_le_sqrt_mass
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    |stieltjesSubordinationReal μ hμ hτ (x:ℂ)-x| ≤ Real.sqrt (τ*μ.real univ) := by
  have hW : (stieltjesSubordination μ hμ hτ (x:ℂ)).re=
      stieltjesSubordinationReal μ hμ hτ (x:ℂ) := by
    rw [stieltjesSubordination_eq_closedPoint]
    exact stieltjesSpectralPoint_re _ _
  have h := Complex.abs_re_le_norm (stieltjesSubordination μ hμ hτ (x:ℂ)-(x:ℂ))
  simp only [Complex.sub_re,Complex.ofReal_re,hW] at h
  exact h.trans (norm_stieltjesSubordination_sub_le_sqrt_mass μ hμ hτ (by simp))

/-- A positive distance from every source point excludes a positive
height root whenever its square exceeds variance times total mass. -/
theorem stieltjesVerticalRoot_zero_of_distance
    (μ : Measure ℝ) [IsFiniteMeasure μ] {τ E d : ℝ} (hτ : 0 < τ) (hd : 0 < d)
    (hDistance : ∀ᵐ x ∂μ,d ≤ |x-E|) (hMass : τ*μ.real univ < d^2) :
    stieltjesVerticalRoot μ τ⁻¹ E=0 := by
  by_contra hn
  let v := stieltjesVerticalRoot μ τ⁻¹ E
  have hv : 0 < v := lt_of_le_of_ne (stieltjesVerticalRoot_nonneg μ τ⁻¹ E) (Ne.symm hn)
  have hEq := stieltjesHeightIntegral_verticalRoot_eq hv
  have hJ : stieltjesHeightIntegral μ E v ≤ μ.real univ*(d^2)⁻¹ := by
    calc
      _ ≤ ∫ _ : ℝ,(d^2)⁻¹ ∂μ := by
        apply integral_mono_ae (integrable_stieltjesHeightKernel μ E hv) (integrable_const _)
        filter_upwards [hDistance] with x hx
        have hSquare : d^2 ≤ (x-E)^2 := by
          rw [← sq_abs (x-E)]
          exact pow_le_pow_left₀ hd.le hx 2
        unfold stieltjesQuadraticDenominator
        rw [stieltjesSpectralPoint_re,stieltjesSpectralPoint_im]
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
          (by linarith only [hSquare,sq_nonneg v])
      _ = _ := by rw [integral_const,smul_eq_mul]
  have hC : μ.real univ*(d^2)⁻¹ < τ⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_lt_div_iff₀ (by positivity) hτ,one_mul,mul_comm]
    exact hMass
  rw [hEq] at hJ
  exact (not_lt_of_ge hJ) hC

/-- Outside the source interval expanded by one square-root mass scale,
the characteristic boundary has zero height. -/
theorem stieltjesVerticalRoot_zero_of_not_mem_support_expansion
    (μ : Measure ℝ) [IsFiniteMeasure μ] {τ a b E : ℝ} (hτ : 0 < τ)
    (hSource : ∀ᵐ x ∂μ,x ∈ Icc a b)
    (hE : E ∉ Icc (a-Real.sqrt (τ*μ.real univ)) (b+Real.sqrt (τ*μ.real univ))) :
    stieltjesVerticalRoot μ τ⁻¹ E=0 := by
  let s := Real.sqrt (τ*μ.real univ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hMass (d : ℝ) (hd : s < d) : τ*μ.real univ < d^2 := by
    have h := pow_lt_pow_left₀ hd hs (by decide : (2:ℕ) ≠ 0)
    change (Real.sqrt (τ*μ.real univ))^2 < d^2 at h
    rwa [Real.sq_sqrt (mul_nonneg hτ.le measureReal_nonneg)] at h
  by_cases hLeft : E < a-s
  · have hd : s < a-E := by linarith only [hLeft]
    have hDistance : ∀ᵐ x ∂μ,a-E ≤ |x-E| := hSource.mono fun x hx =>
      (sub_le_sub_right hx.1 E).trans (le_abs_self _)
    exact stieltjesVerticalRoot_zero_of_distance μ hτ (hs.trans_lt hd) hDistance (hMass _ hd)
  · have hRight : b+s < E := lt_of_not_ge fun h => hE ⟨le_of_not_gt hLeft,h⟩
    have hd : s < E-b := by linarith only [hRight]
    have hDistance : ∀ᵐ x ∂μ,E-b ≤ |x-E| := by
      filter_upwards [hSource] with x hx
      rw [abs_sub_comm]
      exact (sub_le_sub_left hx.2 E).trans (le_abs_self _)
    exact stieltjesVerticalRoot_zero_of_distance μ hτ (hs.trans_lt hd) hDistance (hMass _ hd)

/-- The actual semicircle-convolution density vanishes outside the source
interval expanded by twice the square root of variance times mass. -/
theorem semicircleConvolutionDensity_eq_zero_of_not_mem_sharpSupport
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ a b x : ℝ} (hτ : 0 < τ)
    (hSource : ∀ᵐ y ∂μ,y ∈ Icc a b)
    (hx : x ∉ Icc (a-2*Real.sqrt (τ*μ.real univ)) (b+2*Real.sqrt (τ*μ.real univ))) :
    semicircleConvolutionDensity μ hμ hτ x=0 := by
  let E := stieltjesSubordinationReal μ hμ hτ (x:ℂ)
  have hDisplacement := abs_le.mp (abs_stieltjesSubordinationReal_sub_le_sqrt_mass μ hμ hτ x)
  change -Real.sqrt (τ*μ.real univ) ≤ E-x ∧ E-x ≤ Real.sqrt (τ*μ.real univ) at hDisplacement
  have hE : E ∉ Icc (a-Real.sqrt (τ*μ.real univ)) (b+Real.sqrt (τ*μ.real univ)) := by
    intro hE
    apply hx
    constructor
    · linarith only [hE.1,hDisplacement.2]
    · linarith only [hE.2,hDisplacement.1]
  rw [semicircleConvolutionDensity_eq_verticalRoot,
    stieltjesVerticalRoot_zero_of_not_mem_support_expansion μ hτ hSource hE,zero_div]

theorem support_semicircleConvolutionDensity_subset_sharpSupport
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ a b : ℝ} (hτ : 0 < τ)
    (hSource : ∀ᵐ y ∂μ,y ∈ Icc a b) :
    Function.support (semicircleConvolutionDensity μ hμ hτ) ⊆
      Icc (a-2*Real.sqrt (τ*μ.real univ)) (b+2*Real.sqrt (τ*μ.real univ)) := by
  intro x hx
  by_contra hOutside
  exact hx (semicircleConvolutionDensity_eq_zero_of_not_mem_sharpSupport μ hμ hτ hSource hOutside)

theorem tsupport_semicircleConvolutionDensity_subset_sharpSupport
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ a b : ℝ} (hτ : 0 < τ)
    (hSource : ∀ᵐ y ∂μ,y ∈ Icc a b) :
    tsupport (semicircleConvolutionDensity μ hμ hτ) ⊆
      Icc (a-2*Real.sqrt (τ*μ.real univ)) (b+2*Real.sqrt (τ*μ.real univ)) :=
  closure_minimal (support_semicircleConvolutionDensity_subset_sharpSupport μ hμ hτ hSource) isClosed_Icc

/-- The actual convolution measure is supported on the same sharp
expanded interval. -/
theorem semicircleFreeConvolutionMeasure_sharpSupport
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ a b : ℝ} (hτ : 0 < τ)
    (hSource : ∀ᵐ y ∂μ,y ∈ Icc a b) :
    semicircleFreeConvolutionMeasure μ hμ hτ
      (Icc (a-2*Real.sqrt (τ*μ.real univ)) (b+2*Real.sqrt (τ*μ.real univ)))ᶜ=0 := by
  unfold semicircleFreeConvolutionMeasure
  rw [withDensity_apply _ measurableSet_Icc.compl]
  calc
    _ = ∫⁻ _x : ℝ,(0:ℝ≥0∞) ∂volume.restrict
        (Icc (a-2*Real.sqrt (τ*μ.real univ)) (b+2*Real.sqrt (τ*μ.real univ)))ᶜ :=
      lintegral_congr_ae ((ae_restrict_mem measurableSet_Icc.compl).mono fun x hx => by
        rw [semicircleConvolutionDensity_eq_zero_of_not_mem_sharpSupport μ hμ hτ hSource hx,
          ENNReal.ofReal_zero])
    _ = 0 := lintegral_zero

/-- The sharp support interval has the anisotropic scale used in
Proposition 9.3 when the source mass is `L^(3/2)`. -/
theorem sharpSupportInterval_subset_prop93
    {mass τ T B L : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hL : 1 ≤ L)
    (hMass : mass=L^(3/2:ℝ)) :
    Icc (-4*B*L-2*Real.sqrt (τ*mass)) (0+2*Real.sqrt (τ*mass)) ⊆
      Icc (-(4*B+2*Real.sqrt T)*L) (2*Real.sqrt T*L^(3/4:ℝ)) := by
  have hLNon : 0 ≤ L := zero_le_one.trans hL
  have hSqrtMass : Real.sqrt (L^(3/2:ℝ))=L^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hLNon]
    norm_num
  have hSqrt : Real.sqrt (τ*mass) ≤ Real.sqrt T*L^(3/4:ℝ) := by
    rw [hMass,Real.sqrt_mul hτ,hSqrtMass]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hτT) (Real.rpow_nonneg hLNon _)
  have hPow : L^(3/4:ℝ) ≤ L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3/4:ℝ) ≤ 1)
  have hCoarse : Real.sqrt (τ*mass) ≤ Real.sqrt T*L := hSqrt.trans
    (mul_le_mul_of_nonneg_left hPow (Real.sqrt_nonneg T))
  intro y hy
  exact ⟨by linarith only [hy.1,hCoarse],by linarith only [hy.2,hSqrt]⟩

/-- The actual density obeys the lower `L` and upper `L^(3/4)` support
scales of Proposition 9.3 from its source interval and total mass. -/
theorem semicircleConvolutionDensity_eq_zero_of_not_mem_prop93_support
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ T B L x : ℝ} (hτ : 0 < τ)
    (hτT : τ ≤ T) (hL : 1 ≤ L) (hMass : μ.real univ=L^(3/2:ℝ))
    (hSource : ∀ᵐ y ∂μ,y ∈ Icc (-4*B*L) 0)
    (hx : x ∉ Icc (-(4*B+2*Real.sqrt T)*L) (2*Real.sqrt T*L^(3/4:ℝ))) :
    semicircleConvolutionDensity μ hμ hτ x=0 :=
  semicircleConvolutionDensity_eq_zero_of_not_mem_sharpSupport μ hμ hτ hSource
    (fun h => hx (sharpSupportInterval_subset_prop93 hτ.le hτT hL hMass h))

/-- The corresponding actual convolution measure is supported in the
same anisotropic interval, with fully explicit constants. -/
theorem semicircleFreeConvolutionMeasure_prop93_support
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ T B L : ℝ} (hτ : 0 < τ)
    (hτT : τ ≤ T) (hL : 1 ≤ L) (hMass : μ.real univ=L^(3/2:ℝ))
    (hSource : ∀ᵐ y ∂μ,y ∈ Icc (-4*B*L) 0) :
    semicircleFreeConvolutionMeasure μ hμ hτ
      (Icc (-(4*B+2*Real.sqrt T)*L) (2*Real.sqrt T*L^(3/4:ℝ)))ᶜ=0 :=
  measure_mono_null (compl_subset_compl.mpr
    (sharpSupportInterval_subset_prop93 hτ.le hτT hL hMass))
      (semicircleFreeConvolutionMeasure_sharpSupport μ hμ hτ hSource)

end
end AggarwalHuang
