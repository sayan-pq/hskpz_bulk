import AggarwalHuang.GaussianVerticalGraphCrossing

/-!
# Moving a simple-pole Gaussian integral onto a bounded vertical graph
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section

theorem norm_first_dslope_strip_le {f : ℂ → ℂ} (z : ℂ) (u a g : ℝ)
    (hFar : 1 ≤ |a-z.im|) (hf : ‖f (verticalLinePoint u a)‖ ≤ g) :
    ‖dslope f z (verticalLinePoint u a)‖ ≤ g+‖f z‖*|a-z.im|⁻¹ := by
  let w := verticalLinePoint u a
  have hN : |a-z.im| ≤ ‖w-z‖ := by
    simpa only [w,Complex.sub_im,verticalLinePoint_im] using Complex.abs_im_le_norm (w-z)
  have hPos : 0 < |a-z.im| := zero_lt_one.trans_le hFar
  have hNe : w ≠ z := by intro h; rw [h,sub_self,norm_zero] at hN; linarith only [hN,hPos]
  have hInv : ‖w-z‖⁻¹ ≤ |a-z.im|⁻¹ := inv_anti₀ hPos hN
  have hF : ‖f w/(w-z)‖ ≤ g := by
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) (hFar.trans hN)).trans hf
  have hF0 : ‖f z*(w-z)⁻¹‖ ≤ ‖f z‖*|a-z.im|⁻¹ := by
    rw [norm_mul,norm_inv]
    exact mul_le_mul_of_nonneg_left hInv (norm_nonneg _)
  have he : dslope f z w = f w/(w-z)-f z*(w-z)⁻¹ := by
    rw [dslope_of_ne f hNe,slope_def_field]
    ring
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add hF hF0)

theorem VerticalGraph.tendsto_first_dslope_integral_sub_zero (γ : VerticalGraph)
    {B : ℝ} (hB : ∀ a : ℝ, |(γ.path a).re| ≤ B)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℝ) (z : ℂ)
    {g : ℝ → ℝ} (hNeg : Tendsto g atBot (𝓝 0)) (hPos : Tendsto g atTop (𝓝 0))
    (hBound : ∀ u ∈ Icc (-(max B |c|)) (max B |c|), ∀ a : ℝ,
      ‖f (verticalLinePoint u a)‖ ≤ g a) :
    Tendsto (fun n : ℕ =>
      (∫ a in z.im-(n:ℝ)..z.im+(n:ℝ), γ.velocity a*dslope f z (γ.path a))-
        I*(∫ a in z.im-(n:ℝ)..z.im+(n:ℝ), dslope f z (verticalLinePoint c a))) atTop (𝓝 0) := by
  let H := dslope f z
  have hH : Differentiable ℂ H := differentiable_dslope_entire hf z
  have hInv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hCap (q : ℕ → ℝ) (hq : ∀ n, |q n-z.im| = (n:ℝ))
      (hLim : Tendsto (fun n => g (q n)) atTop (𝓝 0)) :
      Tendsto (fun n => ∫ u in (γ.path (q n)).re..c, H (verticalLinePoint u (q n)))
        atTop (𝓝 0) := by
    let M (n : ℕ) := g (q n)+‖f z‖*(n:ℝ)⁻¹
    have hM : Tendsto M atTop (𝓝 0) := by
      simpa only [M,mul_zero,zero_add] using hLim.add (hInv.const_mul ‖f z‖)
    apply squeeze_zero_norm' (a := fun n => (B+|c|)*M n) ?_
      (by simpa only [mul_zero] using hM.const_mul (B+|c|))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hN : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    apply γ.norm_horizontal_cap_le hB c (q n)
    intro u hu
    simpa only [hq n,M,H] using norm_first_dslope_strip_le z u (q n) (g (q n))
      (by rw [hq n]; exact hN) (hBound u hu (q n))
  have hLow := hCap (fun n => z.im-(n:ℝ))
    (fun n => by rw [show z.im-(n:ℝ)-z.im = -(n:ℝ) by ring,abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n)]) (hNeg.comp (tendsto_vertical_coord_neg z.im))
  have hHigh := hCap (fun n => z.im+(n:ℝ))
    (fun n => by rw [show z.im+(n:ℝ)-z.im = (n:ℝ) by ring,abs_of_nonneg (Nat.cast_nonneg n)])
    (hPos.comp (tendsto_vertical_coord_pos z.im))
  have h := hLow.sub hHigh
  simpa only [sub_self] using h.congr (fun n =>
    (γ.integral_entire_sub_eq_caps hH (by linarith only [Nat.cast_nonneg (α := ℝ) n]) c).symm)

theorem VerticalGraph.integral_simplePole_decomposition (γ : VerticalGraph)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ)
    (hz : (γ.path z.im).re ≠ z.re) {lo hi : ℝ} (hab : lo ≤ hi) :
    (∫ a in lo..hi, γ.velocity a*(f (γ.path a)/(γ.path a-z))) =
      (∫ a in lo..hi, γ.velocity a*dslope f z (γ.path a))+
        f z*(∫ a in lo..hi, γ.velocity a*(γ.path a-z)⁻¹) := by
  have hH : Differentiable ℂ (dslope f z) := differentiable_dslope_entire hf z
  have hP : ContinuousOn (fun w : ℂ => (w-z)⁻¹) (γ.path '' Icc lo hi) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (by
      rintro w ⟨a,ha,rfl⟩
      exact sub_ne_zero.mpr (γ.path_ne hz a))
  have hHI := (γ.arc lo hi).intervalIntegrable_integrand hab hH.continuous.continuousOn
  have hPI := (γ.arc lo hi).intervalIntegrable_integrand hab hP
  change IntervalIntegrable (fun a => γ.velocity a*dslope f z (γ.path a)) volume lo hi at hHI
  change IntervalIntegrable (fun a => γ.velocity a*(γ.path a-z)⁻¹) volume lo hi at hPI
  have hPoint (a : ℝ) : γ.velocity a*(f (γ.path a)/(γ.path a-z)) =
      γ.velocity a*dslope f z (γ.path a)+f z*(γ.velocity a*(γ.path a-z)⁻¹) := by
    rw [dslope_of_ne f (γ.path_ne hz a),slope_def_field]
    ring
  simp_rw [hPoint]
  rw [intervalIntegral.integral_add hHI (hPI.const_mul (f z)),intervalIntegral.integral_const_mul]

theorem integral_verticalGraph_simplePole_sub_eq (γ : VerticalGraph)
    {B : ℝ} (hB : ∀ a : ℝ, |(γ.path a).re| ≤ B)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℝ) (z : ℂ)
    (hz : (γ.path z.im).re ≠ z.re) (hc : z.re < c)
    (hVertical : Integrable (fun a : ℝ => f (verticalLinePoint c a)/(verticalLinePoint c a-z)))
    (hGraph : Integrable (fun a : ℝ => γ.velocity a*(f (γ.path a)/(γ.path a-z))))
    {g : ℝ → ℝ} (hNeg : Tendsto g atBot (𝓝 0)) (hPos : Tendsto g atTop (𝓝 0))
    (hBound : ∀ u ∈ Icc (-(max B |c|)) (max B |c|), ∀ a : ℝ,
      ‖f (verticalLinePoint u a)‖ ≤ g a) :
    I*(∫ a : ℝ, f (verticalLinePoint c a)/(verticalLinePoint c a-z))-
      (∫ a : ℝ, γ.velocity a*(f (γ.path a)/(γ.path a-z))) =
        if (γ.path z.im).re < z.re then (2*Real.pi*I:ℂ)*f z else 0 := by
  let V := VerticalGraph.vertical c
  let H := dslope f z
  let lo (n : ℕ) := z.im-(n:ℝ)
  let hi (n : ℕ) := z.im+(n:ℝ)
  let J (q : VerticalGraph) (h : ℂ → ℂ) (n : ℕ) := ∫ a in lo n..hi n, q.velocity a*h (q.path a)
  let F (w : ℂ) := f w/(w-z)
  let P (w : ℂ) := (w-z)⁻¹
  have hV : (V.path z.im).re ≠ z.re := by simpa only [V,VerticalGraph.vertical,verticalLinePoint_re] using hc.ne'
  have hVR (a : ℝ) : |(V.path a).re| ≤ |c| := by simp [V,VerticalGraph.vertical]
  have hRaw : Tendsto (fun n => J V F n-J γ F n) atTop
      (𝓝 (I*(∫ a : ℝ, f (verticalLinePoint c a)/(verticalLinePoint c a-z))-
        (∫ a : ℝ, γ.velocity a*(f (γ.path a)/(γ.path a-z))))) := by
    have hVInt : Integrable (fun a => V.velocity a*F (V.path a)) := hVertical.const_mul I
    have h := (intervalIntegral_tendsto_integral hVInt (tendsto_vertical_coord_neg z.im)
      (tendsto_vertical_coord_pos z.im)).sub
      (intervalIntegral_tendsto_integral hGraph (tendsto_vertical_coord_neg z.im) (tendsto_vertical_coord_pos z.im))
    simpa only [J,V,VerticalGraph.vertical,F,integral_const_mul,lo,hi] using h
  have hH : Tendsto (fun n => J V H n-J γ H n) atTop (𝓝 0) := by
    have h := (γ.tendsto_first_dslope_integral_sub_zero hB hf c z hNeg hPos hBound).neg
    simp only [neg_zero] at h
    apply h.congr
    intro n
    simp only [J,V,VerticalGraph.vertical,intervalIntegral.integral_const_mul,H,lo,hi]
    ring
  have hPP : Tendsto (fun n => J V P n-J γ P n) atTop
      (𝓝 ((Real.pi:ℂ)*I-(if z.re < (γ.path z.im).re then (Real.pi:ℂ)*I else -((Real.pi:ℂ)*I)))) := by
    have hVL := V.tendsto_centered_inv_integral hVR z hV
    have hGL := γ.tendsto_centered_inv_integral hB z hz
    have hVc : z.re < (V.path z.im).re := by simpa only [V,VerticalGraph.vertical,verticalLinePoint_re] using hc
    simpa only [if_pos hVc,J,P,lo,hi] using hVL.sub hGL
  have hFinite (n : ℕ) : J V F n-J γ F n = (J V H n-J γ H n)+f z*(J V P n-J γ P n) := by
    have hab : lo n ≤ hi n := by dsimp only [lo,hi]; linarith only [Nat.cast_nonneg (α := ℝ) n]
    have hVD := V.integral_simplePole_decomposition hf z hV hab
    have hGD := γ.integral_simplePole_decomposition hf z hz hab
    change J V F n = J V H n+f z*J V P n at hVD
    change J γ F n = J γ H n+f z*J γ P n at hGD
    rw [hVD,hGD]
    ring
  have hSum := hH.add (hPP.const_mul (f z))
  have hValue : (0+f z*((Real.pi:ℂ)*I-
      (if z.re < (γ.path z.im).re then (Real.pi:ℂ)*I else -((Real.pi:ℂ)*I)))) =
        if (γ.path z.im).re < z.re then (2*Real.pi*I:ℂ)*f z else 0 := by
    by_cases h : (γ.path z.im).re < z.re
    · rw [if_pos h,if_neg h.not_gt]
      ring
    · have h' : z.re < (γ.path z.im).re := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hz)
      rw [if_neg h,if_pos h']
      ring
  rw [hValue] at hSum
  exact tendsto_nhds_unique hRaw (hSum.congr fun n => (hFinite n).symm)

theorem integral_gaussian_verticalGraph_simplePole_sub_eq (γ : VerticalGraph)
    {B M : ℝ} (hB : ∀ a : ℝ, |(γ.path a).re| ≤ B)
    (hVel : AEStronglyMeasurable γ.velocity volume) (hM : ∀ a : ℝ, ‖γ.velocity a‖ ≤ M)
    (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (y c : ℝ) (z : ℂ)
    (hz : (γ.path z.im).re ≠ z.re) (hc : z.re < c) :
    I*(∫ a : ℝ, gaussianInverseHeatIntegrand p t y (verticalLinePoint c a)/(verticalLinePoint c a-z))-
      (∫ a : ℝ, γ.velocity a*(gaussianInverseHeatIntegrand p t y (γ.path a)/(γ.path a-z))) =
        if (γ.path z.im).re < z.re then (2*Real.pi*I:ℂ)*gaussianInverseHeatIntegrand p t y z else 0 := by
  let R := max B |c|
  obtain ⟨g,hgi,hNeg,hPos,hBound⟩ := exists_gaussianInverseHeatIntegrand_strip_bound p ht y (-R) R
  apply integral_verticalGraph_simplePole_sub_eq γ hB
    (differentiable_gaussianInverseHeatIntegrand p t y) c z hz hc
    (by simpa only [pow_one,verticalLinePoint] using integrable_gaussianInverseHeatIntegrand_div_vertical p ht y c z hc.ne' 1)
    (by simpa only [pow_one] using γ.integrable_gaussian_div_pole hB hVel hM p ht y z hz 1) hNeg hPos
  intro u hu a
  apply hBound u _ a
  rw [uIcc_of_le (by dsimp only [R]; exact neg_le_self ((abs_nonneg c).trans (le_max_right _ _))) ]
  exact hu

end
end AggarwalHuang
