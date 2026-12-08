import AggarwalHuang.StieltjesSourceTailComparison

/-!
# Local source population bounds from the convolved tail envelope
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- The source tail bound at a boundary coordinate, in its forward
real parameterization. -/
theorem source_tail_le_two_boundaryCoordinate_tail
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ,|x| ≤ R) (E : ℝ) :
    μ.real (Ici E) ≤ 2*(semicircleFreeConvolutionMeasure μ hμ hτ).real
      (Ioi (stieltjesBoundaryCoordinate μ τ E)) := by
  let Y := stieltjesBoundaryCoordinate μ τ
  have hInv : stieltjesSubordinationReal μ hμ hτ ((Y E):ℂ)=E := by
    simp only [stieltjesSubordinationReal,Complex.ofReal_im,lt_self_iff_false]
    exact (stieltjesBoundaryOrderIso μ hμ hτ).symm_apply_apply E
  have hRe : (stieltjesSubordination μ hμ hτ ((Y E):ℂ)).re=E := by
    simp only [stieltjesSubordination,Complex.ofReal_im,lt_self_iff_false,if_false,
      hInv,stieltjesBoundaryPoint,stieltjesSpectralPoint_re]
  have h := source_tail_le_two_semicircleConvolution_tail μ hμ hτ hR (Y E)
  dsimp only at h
  rw [hRe] at h
  exact h

/-- The convolution's square-root tail envelope controls the source
mass in every sufficiently large interval about its subordination point.
The cutoff is the target depth, not the source's absolute position. -/
theorem source_local_mass_le_of_convolution_tail_envelope
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R B : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ,|x| ≤ R) (hB : 0 ≤ B)
    (hTail : ∀ y : ℝ,(semicircleFreeConvolutionMeasure μ hμ hτ).real (Ioi y) ≤
      B*(max 1 (-y))^(3/2:ℝ)) (E r : ℝ)
    (hr : max 1 (-stieltjesBoundaryCoordinate μ τ E) ≤ r) :
    μ.real (Icc (E-r) (E+r)) ≤ 16*B*r^(3/2:ℝ) := by
  let Y := stieltjesBoundaryCoordinate μ τ
  let ν := semicircleFreeConvolutionMeasure μ hμ hτ
  haveI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hR
  have hrOne : 1 ≤ r := (le_max_left _ _).trans hr
  have hrNon : 0 ≤ r := zero_le_one.trans hrOne
  have hDepth : -(Y E) ≤ r := (le_max_right _ _).trans hr
  have hLip := (lipschitz_stieltjesBoundaryCoordinate μ hμ hτ).dist_le_mul E (E-r)
  rw [Real.dist_eq,Real.dist_eq,show E-(E-r)=r by ring,abs_of_nonneg hrNon] at hLip
  have hLower : Y E-2*r ≤ Y (E-r) := by
    have h := (abs_le.mp hLip).2
    change Y E-Y (E-r) ≤ 2*r at h
    linarith only [h]
  have hMax : max 1 (-(Y E-2*r)) ≤ 3*r := max_le
    (by linarith only [hrOne]) (by linarith only [hDepth])
  have hPow := Real.rpow_le_rpow (zero_le_one.trans (le_max_left (1:ℝ) (-(Y E-2*r))))
    hMax (show (0:ℝ) ≤ 3/2 by norm_num)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hrNon] at hPow
  have hFour : (4:ℝ)^(3/2:ℝ)=8 := by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num),show ((2:ℕ):ℝ)*(3/2:ℝ)=(3:ℕ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hThree : (3:ℝ)^(3/2:ℝ) ≤ 8 := by
    rw [← hFour]
    exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have hPowBound : (max 1 (-(Y E-2*r)))^(3/2:ℝ) ≤ 8*r^(3/2:ℝ) :=
    hPow.trans (mul_le_mul_of_nonneg_right hThree (Real.rpow_nonneg hrNon _))
  calc
    μ.real (Icc (E-r) (E+r)) ≤ μ.real (Ici (E-r)) :=
      measureReal_mono (fun _ h => h.1)
    _ ≤ 2*ν.real (Ioi (Y (E-r))) := source_tail_le_two_boundaryCoordinate_tail μ hμ hτ hR (E-r)
    _ ≤ 2*ν.real (Ioi (Y E-2*r)) := mul_le_mul_of_nonneg_left
      (measureReal_mono (μ := ν) (Ioi_subset_Ioi hLower)) (by norm_num)
    _ ≤ 2*(B*(max 1 (-(Y E-2*r)))^(3/2:ℝ)) := mul_le_mul_of_nonneg_left (hTail (Y E-2*r)) (by norm_num)
    _ ≤ 2*(B*(8*r^(3/2:ℝ))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hPowBound hB) (by norm_num)
    _ = 16*B*r^(3/2:ℝ) := by ring

end
end AggarwalHuang
