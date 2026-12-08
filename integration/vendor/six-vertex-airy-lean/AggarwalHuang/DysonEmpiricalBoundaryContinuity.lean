import AggarwalHuang.DysonEmpiricalVerticalRootContinuity

/-!
# Empirical-source continuity at the characteristic boundary

Each empirical atom has positive mass. Boundary admissibility therefore
keeps every finite resolvent denominator nonzero, including at zero
height. The finite sum is jointly continuous in the source and real
spectral coordinate. Strict order then gives joint continuity of its
inverse and of the semicircle-convolution density.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

/-- Every empirical atom avoids the characteristic boundary point. -/
theorem empirical_stieltjesBoundaryPoint_sub_ne_zero {m : ℕ}
    (x : Fin (m+1) → ℝ) {τ : ℝ} (hτ : 0 < τ) (E : ℝ) (i : Fin (m+1)) :
    (x i:ℂ)-stieltjesBoundaryPoint (dysonEmpiricalLaw x : Measure ℝ) τ E ≠ 0 := by
  let w := stieltjesBoundaryPoint (dysonEmpiricalLaw x : Measure ℝ) τ E
  have hAvoid := (admissible_stieltjesBoundaryPoint
    (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x) hτ E).1
  have hSet : MeasurableSet {y : ℝ | (y:ℂ)-w ≠ 0} :=
    (isClosed_eq (Complex.continuous_ofReal.sub continuous_const) continuous_const).measurableSet.compl
  change ∀ᵐ y : ℝ ∂((Measure.uniformOfFinset Finset.univ).map x),(y:ℂ)-w ≠ 0 at hAvoid
  rw [ae_map_iff (Measurable.of_discrete (f := x)).aemeasurable hSet] at hAvoid
  exact (ae_iff_of_countable.mp hAvoid) i (by
    simp [Measure.uniformOfFinset_apply_singleton])

/-- The boundary point is jointly continuous in the empirical source
configuration and in the real spectral coordinate. -/
theorem continuous_empirical_stieltjesBoundaryPoint {m : ℕ}
    {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fun p : (Fin (m+1) → ℝ) × ℝ =>
      stieltjesBoundaryPoint (dysonEmpiricalLaw p.1 : Measure ℝ) τ p.2) := by
  unfold stieltjesBoundaryPoint stieltjesSpectralPoint
  exact (Complex.continuous_ofReal.comp continuous_snd).add
    ((Complex.continuous_ofReal.comp
      (continuous_empirical_stieltjesVerticalRoot (inv_pos.mpr hτ))).mul continuous_const)

/-- The finite empirical resolvent sum is jointly continuous along the
characteristic boundary, including its zero-height part. -/
theorem continuous_empirical_stieltjesTransform_boundaryPoint {m : ℕ}
    {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fun p : (Fin (m+1) → ℝ) × ℝ =>
      stieltjesTransform (dysonEmpiricalLaw p.1 : Measure ℝ)
        (stieltjesBoundaryPoint (dysonEmpiricalLaw p.1 : Measure ℝ) τ p.2)) := by
  simp_rw [stieltjesTransform_dysonEmpiricalLaw]
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  exact ((Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).sub
    (continuous_empirical_stieltjesBoundaryPoint hτ)).inv₀
      (fun p => empirical_stieltjesBoundaryPoint_sub_ne_zero p.1 hτ p.2 i)

/-- The real characteristic coordinate is jointly continuous in all
empirical source points and in its real boundary parameter. -/
theorem continuous_empirical_stieltjesBoundaryCoordinate {m : ℕ}
    {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fun p : (Fin (m+1) → ℝ) × ℝ =>
      stieltjesBoundaryCoordinate (dysonEmpiricalLaw p.1 : Measure ℝ) τ p.2) := by
  unfold stieltjesBoundaryCoordinate stieltjesCharacteristic
  exact Complex.continuous_re.comp ((continuous_empirical_stieltjesBoundaryPoint hτ).sub
    (continuous_const.mul (continuous_empirical_stieltjesTransform_boundaryPoint hτ)))

attribute [local irreducible] stieltjesBoundaryCoordinate stieltjesBoundaryPoint

set_option maxHeartbeats 1000000 in
/-- Strict monotonicity of the characteristic coordinate transfers its
joint source continuity to the inverse real boundary coordinate. -/
theorem continuous_empirical_stieltjesSubordinationReal_ofReal {m : ℕ}
    {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fun p : (Fin (m+1) → ℝ) × ℝ =>
      stieltjesSubordinationReal (dysonEmpiricalLaw p.1 : Measure ℝ)
        (dysonEmpiricalLaw_ne_zero p.1) hτ (p.2:ℂ)) := by
  let S (p : (Fin (m+1) → ℝ) × ℝ) :=
    stieltjesSubordinationReal (dysonEmpiricalLaw p.1 : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero p.1) hτ (p.2:ℂ)
  have hEq (p : (Fin (m+1) → ℝ) × ℝ) :
      stieltjesBoundaryCoordinate (dysonEmpiricalLaw p.1 : Measure ℝ) τ (S p)=p.2 := by
    dsimp only [S]
    rw [stieltjesSubordinationReal,dif_neg (by simp),Complex.ofReal_re]
    exact (stieltjesBoundaryOrderIso (dysonEmpiricalLaw p.1 : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero p.1) hτ).apply_symm_apply p.2
  have hCont (E : ℝ) : Continuous (fun p : (Fin (m+1) → ℝ) × ℝ =>
      stieltjesBoundaryCoordinate (dysonEmpiricalLaw p.1 : Measure ℝ) τ E) := by
    have hPair : Continuous (fun p : (Fin (m+1) → ℝ) × ℝ => (p.1, E)) :=
      continuous_fst.prodMk continuous_const
    exact (continuous_empirical_stieltjesBoundaryCoordinate (m := m) hτ).comp' hPair
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let x := S p
  let a := x-ε
  let b := x+ε
  have hMono := strictMono_stieltjesBoundaryCoordinate (dysonEmpiricalLaw p.1 : Measure ℝ)
    (dysonEmpiricalLaw_ne_zero p.1) hτ
  have hA : stieltjesBoundaryCoordinate (dysonEmpiricalLaw p.1 : Measure ℝ) τ a < p.2 :=
    (hMono (sub_lt_self x hε)).trans_eq (hEq p)
  have hB : p.2 < stieltjesBoundaryCoordinate (dysonEmpiricalLaw p.1 : Measure ℝ) τ b :=
    (hEq p).symm.trans_lt (hMono (lt_add_of_pos_right x hε))
  have hNA := (hCont a).continuousAt.eventually_lt continuous_snd.continuousAt hA
  have hNB := continuous_snd.continuousAt.eventually_lt (hCont b).continuousAt hB
  filter_upwards [hNA,hNB] with q hQA hQB
  let y := S q
  have he : stieltjesBoundaryCoordinate (dysonEmpiricalLaw q.1 : Measure ℝ) τ y=q.2 := hEq q
  have hMonoQ := strictMono_stieltjesBoundaryCoordinate (dysonEmpiricalLaw q.1 : Measure ℝ)
    (dysonEmpiricalLaw_ne_zero q.1) hτ
  have hLa : a < y := hMonoQ.lt_iff_lt.mp (hQA.trans_eq he.symm)
  have hLb : y < b := hMonoQ.lt_iff_lt.mp (he.trans_lt hQB)
  change dist y x < ε
  rw [Real.dist_eq,abs_lt]
  exact ⟨by dsimp only [a] at hLa; linarith only [hLa],
    by dsimp only [b] at hLb; linarith only [hLb]⟩

set_option maxHeartbeats 1000000 in
/-- The full complex subordination boundary point is jointly continuous
in the empirical source and real target coordinate. -/
theorem continuous_empirical_stieltjesSubordination_ofReal {m : ℕ}
    {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fun p : (Fin (m+1) → ℝ) × ℝ =>
      stieltjesSubordination (dysonEmpiricalLaw p.1 : Measure ℝ)
        (dysonEmpiricalLaw_ne_zero p.1) hτ (p.2:ℂ)) := by
  simp only [stieltjesSubordination, Complex.ofReal_im, lt_self_iff_false, if_false]
  let S (p : (Fin (m+1) → ℝ) × ℝ) :=
    stieltjesSubordinationReal (dysonEmpiricalLaw p.1 : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero p.1) hτ (p.2:ℂ)
  have hS : Continuous S := continuous_empirical_stieltjesSubordinationReal_ofReal hτ
  have hPair : Continuous (fun p : (Fin (m+1) → ℝ) × ℝ => (p.1, S p)) :=
    continuous_fst.prodMk hS
  exact (continuous_empirical_stieltjesBoundaryPoint (m := m) hτ).comp' hPair

/-- The actual semicircle-convolution density of the empirical source is
jointly continuous in its source and spatial argument. -/
theorem continuous_empirical_semicircleConvolutionDensity {m : ℕ}
    {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fun p : (Fin (m+1) → ℝ) × ℝ =>
      semicircleConvolutionDensity (dysonEmpiricalLaw p.1 : Measure ℝ)
        (dysonEmpiricalLaw_ne_zero p.1) hτ p.2) := by
  simp_rw [semicircleConvolutionDensity_eq_verticalRoot]
  exact ((continuous_empirical_stieltjesVerticalRoot (inv_pos.mpr hτ)).comp
    (continuous_fst.prodMk (continuous_empirical_stieltjesSubordinationReal_ofReal hτ))).div_const _

/-- The density used for the coupled random profiles is jointly Borel
measurable without a measurable-selection hypothesis. -/
theorem measurable_empirical_semicircleConvolutionDensity {m : ℕ}
    {τ : ℝ} (hτ : 0 < τ) :
    Measurable (fun p : (Fin (m+1) → ℝ) × ℝ =>
      semicircleConvolutionDensity (dysonEmpiricalLaw p.1 : Measure ℝ)
        (dysonEmpiricalLaw_ne_zero p.1) hτ p.2) :=
  (continuous_empirical_semicircleConvolutionDensity hτ).measurable

end
end AggarwalHuang
