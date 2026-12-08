import AggarwalHuang.DysonFreeConvolutionPhase
import AggarwalHuang.DysonCircularPhaseResidue
import AggarwalHuang.StieltjesSubordinationSlope

/-!
# Global phase descent on the arbitrary-support Dyson height contour
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

theorem stieltjesSubordination_dyson_ne_node {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (z : ℂ) (i : Fin (m+1)) :
    stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) z ≠ (x i:ℂ) := by
  let μ : Measure ℝ := dysonEmpiricalLaw x
  have hA := (admissible_stieltjesClosedPoint μ (dysonEmpiricalLaw_ne_zero x)
    (mul_pos ht (criticalCount_pos m))
    (stieltjesSubordinationReal μ (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) z) z.im).1
  rw [← stieltjesSubordination_eq_closedPoint] at hA
  change ∀ᵐ y : ℝ ∂((Measure.uniformOfFinset Finset.univ).map x),
    (y:ℂ)-stieltjesSubordination μ (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) z ≠ 0 at hA
  have hSet : MeasurableSet {y : ℝ | (y:ℂ)-stieltjesSubordination μ
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) z ≠ 0} :=
    (isClosed_eq (Complex.continuous_ofReal.sub continuous_const) continuous_const).measurableSet.compl
  rw [ae_map_iff (Measurable.of_discrete (f := x)).aemeasurable hSet,ae_iff_of_countable] at hA
  have hi := hA i (by simp [Measure.uniformOfFinset_apply_singleton])
  exact Ne.symm (sub_ne_zero.mp hi)

theorem finiteDysonPhaseDeriv_at_subordination {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) {z : ℂ} (hz : 0 ≤ z.im) :
    let w := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) z
    (w-(E:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹ = (z-(E:ℂ))/(t:ℂ) := by
  intro w
  have h := stieltjesCharacteristic_subordination_eq (dysonEmpiricalLaw x : Measure ℝ)
    (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) hz
  have hS : stieltjesTransform (dysonEmpiricalLaw x : Measure ℝ) w =
      -(∑ i, (w-(x i:ℂ))⁻¹)/(criticalCount m:ℂ) := by
    rw [stieltjesTransform_dysonEmpiricalLaw]
    simp_rw [← neg_sub w,inv_neg,Finset.sum_neg_distrib]
  change w-((t*criticalCount m:ℝ):ℂ)*stieltjesTransform (dysonEmpiricalLaw x : Measure ℝ) w = z at h
  rw [hS] at h
  push_cast at h
  have hn : (criticalCount m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (criticalCount_pos m).ne'
  have ht₀ : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp [hn] at h
  field_simp [ht₀]
  linear_combination h

theorem hasDerivAt_re_finiteDysonPhase_subordination {m : ℕ} (x : Fin (m+1) → ℝ)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) (E y : ℝ) :
    let μ : Measure ℝ := dysonEmpiricalLaw x
    let hμ := dysonEmpiricalLaw_ne_zero x
    let hτ := mul_pos ht (criticalCount_pos m)
    let W (r : ℝ) := stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint r η)
    let d := (1-(t*criticalCount m:ℝ)*stieltjesInverseSquareIntegral μ (W y))⁻¹
    HasDerivAt (fun r : ℝ => (finiteDysonPhase t E x (W r)).re+η/t*(W r).im)
      ((y-E)/t*d.re) y := by
  intro μ hμ hτ W d
  have hW : HasDerivAt W d y := hasDerivAt_stieltjesSubordination_horizontal μ hμ hτ hη y
  have hPos : 0 < (W y).im := stieltjesSubordination_im_pos μ hμ hτ (by simpa using hη)
  have hSlit (i : Fin (m+1)) : W y-(x i:ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hPos.ne'))
  have hPhase := (hasDerivAt_finiteDysonPhase x ht E (W y) hSlit).scomp y hW
  have hChar := finiteDysonPhaseDeriv_at_subordination x ht E
    (z := stieltjesSpectralPoint y η) (by simpa using hη.le)
  change (W y-(E:ℂ))/(t:ℂ)+∑ i, (W y-(x i:ℂ))⁻¹ = _ at hChar
  rw [hChar] at hPhase
  have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hPhase
  have hIm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hW
  have h := hRe.add (hIm.const_mul (η/t))
  change HasDerivAt (fun r => (finiteDysonPhase t E x (W r)).re+η/t*(W r).im)
    ((d*((stieltjesSpectralPoint y η-(E:ℂ))/(t:ℂ))).re+η/t*d.im) y at h
  convert h using 1
  simp only [Complex.mul_re,Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
    stieltjesSpectralPoint_re,stieltjesSpectralPoint_im]
  ring

theorem re_finiteDysonPhase_subordination_min_at {m : ℕ} (x : Fin (m+1) → ℝ)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) (E y : ℝ) :
    let W (r : ℝ) := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) (stieltjesSpectralPoint r η)
    (finiteDysonPhase t E x (W E)).re+η/t*(W E).im ≤
      (finiteDysonPhase t E x (W y)).re+η/t*(W y).im := by
  intro W
  let G (r : ℝ) := (finiteDysonPhase t E x (W r)).re+η/t*(W r).im
  let d (r : ℝ) := (1-(t*criticalCount m:ℝ)*stieltjesInverseSquareIntegral
    (dysonEmpiricalLaw x : Measure ℝ) (W r))⁻¹
  have hD (r : ℝ) : HasDerivAt G ((r-E)/t*(d r).re) r :=
    hasDerivAt_re_finiteDysonPhase_subordination x ht hη E r
  have hNonneg (r : ℝ) : 0 ≤ (d r).re :=
    re_stieltjesSubordination_derivative_nonneg (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) hη r
  have hC : Continuous G := continuous_iff_continuousAt.mpr fun r => (hD r).continuousAt
  have hLeft : AntitoneOn G (Iic E) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _) hC.continuousOn
      (f' := fun r => (r-E)/t*(d r).re)
    · exact fun r _ => (hD r).hasDerivWithinAt
    · rw [interior_Iic]
      intro r hr
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.le) ht.le) (hNonneg r)
  have hRight : MonotoneOn G (Ici E) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) hC.continuousOn
      (f' := fun r => (r-E)/t*(d r).re)
    · exact fun r _ => (hD r).hasDerivWithinAt
    · rw [interior_Ici]
      intro r hr
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr hr.le) ht.le) (hNonneg r)
  rcases le_total y E with h | h
  · exact hLeft h (mem_Iic.mpr (le_refl E)) h
  · exact hRight (mem_Ici.mpr (le_refl E)) h h

theorem continuousAt_re_finiteDysonPhase {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    {w : ℂ} (hw : ∀ i, w ≠ (x i:ℂ)) :
    ContinuousAt (fun z : ℂ => (finiteDysonPhase t E x z).re) w := by
  have hQ : ContinuousAt (fun z : ℂ => ((z-(E:ℂ))^2/((2*t:ℝ):ℂ)).re) w := by fun_prop
  have hL (i : Fin n) : ContinuousAt (fun z : ℂ => Real.log ‖z-(x i:ℂ)‖) w :=
    (continuous_id.sub continuous_const).norm.continuousAt.log
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hw i)))
  have hS : ContinuousAt (fun z : ℂ => ∑ i, Real.log ‖z-(x i:ℂ)‖) w :=
    tendsto_finsetSum _ (fun i _ => hL i)
  simp only [finiteDysonPhase, Complex.add_re, Complex.re_sum, Complex.log_re]
  exact hQ.add hS

/-- The true semicircle-convolution height contour minimizes the real phase at its
characteristic observation point, including every gap between spectral bands. -/
theorem re_finiteDysonPhase_boundary_subordination_min_at {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (E y : ℝ) :
    let W (r : ℝ) := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) (r:ℂ)
    (finiteDysonPhase t E x (W E)).re ≤ (finiteDysonPhase t E x (W y)).re := by
  intro W
  let η (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  let V (r q : ℝ) := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) (stieltjesSpectralPoint r q)
  have hη : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hV (r : ℝ) : Tendsto (fun j => V r (η j)) atTop (𝓝 (W r)) := by
    have hZ : Tendsto (fun j => stieltjesSpectralPoint r (η j)) atTop (𝓝 (r:ℂ)) := by
      simpa only [stieltjesSpectralPoint, Complex.ofReal_zero, zero_mul, add_zero, Function.comp_def] using
        tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp hη |>.mul_const Complex.I)
    exact (continuous_stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m))).continuousAt.tendsto.comp hZ
  have hG (r : ℝ) : Tendsto (fun j => (finiteDysonPhase t E x (V r (η j))).re+η j/t*(V r (η j)).im)
      atTop (𝓝 (finiteDysonPhase t E x (W r)).re) := by
    have hF := (continuousAt_re_finiteDysonPhase x t E
      (fun i => stieltjesSubordination_dyson_ne_node x ht (r:ℂ) i)).tendsto.comp (hV r)
    have hIm := Complex.continuous_im.continuousAt.tendsto.comp (hV r)
    simpa only [zero_div, zero_mul, add_zero, Function.comp_def] using hF.add ((hη.div_const t).mul hIm)
  apply le_of_tendsto_of_tendsto (hG E) (hG y)
  apply Eventually.of_forall
  intro j
  exact re_finiteDysonPhase_subordination_min_at x ht
    (one_div_pos.mpr (by positivity : 0 < (j:ℝ)+1)) E y

theorem re_finiteDysonPhase_on_heightGraph_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (s : ℝ) :
    let μ : Measure ℝ := dysonEmpiricalLaw x
    let τ := t*criticalCount m
    (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesBoundaryPoint μ τ s)).re := by
  intro μ τ
  have h := re_finiteDysonPhase_boundary_subordination_min_at x ht (dysonGraphEdge t x u v)
    (stieltjesBoundaryCoordinate μ τ s)
  dsimp only at h
  rw [stieltjesSubordination_at_dysonSaddle x ht hv hMass] at h
  have he : stieltjesSubordination μ (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) (stieltjesBoundaryCoordinate μ τ s:ℂ) =
        stieltjesBoundaryPoint μ τ s := by
    rw [stieltjesSubordination,if_neg (by simp),stieltjesSubordinationReal,dif_neg (by simp),Complex.ofReal_re]
    congr 1
    exact (stieltjesBoundaryOrderIso μ (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m))).symm_apply_apply s
  rwa [he] at h

end
end AggarwalHuang
