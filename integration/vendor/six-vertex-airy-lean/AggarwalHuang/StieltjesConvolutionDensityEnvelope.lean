import AggarwalHuang.StieltjesConvolutionLocalMass
import AggarwalHuang.StieltjesLocalDensityBound
import AggarwalHuang.StieltjesConvolutionMass

/-!
# The three-quarter-power density envelope

The convolved tail controls local source populations. Choosing a large
radius at the target depth absorbs the weighted outside population and
gives the actual convolution density bound of Proposition 9.3.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- A global square-root tail envelope for the actual convolution gives
the three-quarter-power density envelope, with explicit constants. -/
theorem semicircleConvolutionDensity_le_of_tail_envelope
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R B : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ,|x| ≤ R) (hB : 0 ≤ B)
    (hTail : ∀ y : ℝ,(semicircleFreeConvolutionMeasure μ hμ hτ).real (Ioi y) ≤
      B*(max 1 (-y))^(3/2:ℝ)) (y : ℝ) :
    semicircleConvolutionDensity μ hμ hτ y ≤
      ((32*τ*B+1)*(2048*B*τ+1)^2/(τ*Real.pi))*(max 1 (-y))^(3/4:ℝ) := by
  let E := stieltjesSubordinationReal μ hμ hτ (y:ℂ)
  let d := max 1 (-y)
  let K := 2048*B*τ+1
  let D := K^2*d
  let A := 32*τ*B
  have hd : 1 ≤ d := le_max_left _ _
  have hdNon : 0 ≤ d := zero_le_one.trans hd
  have hK : 1 ≤ K := by
    have hNon : 0 ≤ 2048*B*τ := by positivity
    dsimp only [K]
    linarith only [hNon]
  have hKNon : 0 ≤ K := zero_le_one.trans hK
  have hKSq : 1 ≤ K^2 := by nlinarith only [hK,sq_nonneg (K-1)]
  have hdD : d ≤ D := le_mul_of_one_le_left hdNon hKSq
  have hD : 1 ≤ D := hd.trans hdD
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hY : stieltjesBoundaryCoordinate μ τ E=y := by
    dsimp only [E]
    rw [stieltjesSubordinationReal,dif_neg (by simp),Complex.ofReal_re]
    exact (stieltjesBoundaryOrderIso μ hμ hτ).apply_symm_apply y
  have hMass (r : ℝ) (hr : D ≤ r) : μ.real (Icc (E-r) (E+r)) ≤ 16*B*r^(3/2:ℝ) := by
    apply source_local_mass_le_of_convolution_tail_envelope μ hμ hτ hR hB hTail E r
    rw [hY]
    exact hdD.trans hr
  have hRootD : K ≤ Real.sqrt D := by
    dsimp only [D]
    rw [Real.sqrt_mul (sq_nonneg K),Real.sqrt_sq hKNon]
    exact le_mul_of_one_le_right hKNon (Real.one_le_sqrt.mpr hd)
  have hCutoff : 128*(16*B)*τ ≤ Real.sqrt D := by
    dsimp only [K] at hRootD
    nlinarith only [hRootD]
  have hDensity := semicircleConvolutionDensity_le_of_large_radius_mass μ hμ hτ
    (show 0 ≤ 16*B by positivity) hD y hMass hCutoff
  have hAeq : 2*τ*(16*B)=A := by dsimp only [A]; ring
  rw [hAeq] at hDensity
  have hKPow : (K^2)^(3/2:ℝ) ≤ K^4 := by
    calc
      _ ≤ (K^2)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hKSq (by norm_num)
      _ = K^4 := by rw [Real.rpow_two]; ring
  have hDPow : D^(3/2:ℝ) ≤ K^4*d^(3/2:ℝ) := by
    dsimp only [D]
    rw [Real.mul_rpow (sq_nonneg K) hdNon]
    exact mul_le_mul_of_nonneg_right hKPow (Real.rpow_nonneg hdNon _)
  have hRootA : Real.sqrt A ≤ A+1 := Real.sqrt_le_iff.mpr
    ⟨by positivity,by nlinarith only [hA,sq_nonneg A]⟩
  have hRootK : Real.sqrt (K^4)=K^2 := by
    rw [show K^4=(K^2)^2 by ring,Real.sqrt_sq (sq_nonneg K)]
  have hRootd : Real.sqrt (d^(3/2:ℝ))=d^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hdNon]
    norm_num
  have hRootBound : Real.sqrt (A*D^(3/2:ℝ)) ≤ (A+1)*K^2*d^(3/4:ℝ) := by
    calc
      _ ≤ Real.sqrt (A*(K^4*d^(3/2:ℝ))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hDPow hA)
      _ = Real.sqrt A*K^2*d^(3/4:ℝ) := by
        rw [Real.sqrt_mul hA,Real.sqrt_mul (pow_nonneg hKNon 4),hRootK,hRootd]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hRootA (sq_nonneg K)) (Real.rpow_nonneg hdNon _)
  calc
    _ ≤ Real.sqrt (A*D^(3/2:ℝ))/(τ*Real.pi) := hDensity
    _ ≤ ((A+1)*K^2*d^(3/4:ℝ))/(τ*Real.pi) :=
      div_le_div_of_nonneg_right hRootBound (mul_pos hτ Real.pi_pos).le
    _ = ((A+1)*K^2/(τ*Real.pi))*d^(3/4:ℝ) := by ring

/-- The density constant is uniform when the tail constant is at least
one and the convolution variance lies in its reciprocal interval. -/
theorem semicircleConvolutionDensity_le_uniform_tail_envelope
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R B : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ,|x| ≤ R) (hB : 1 ≤ B)
    (hτLower : B⁻¹ ≤ τ) (hτUpper : τ ≤ B)
    (hTail : ∀ y : ℝ,(semicircleFreeConvolutionMeasure μ hμ hτ).real (Ioi y) ≤
      B*(max 1 (-y))^(3/2:ℝ)) (y : ℝ) :
    semicircleConvolutionDensity μ hμ hτ y ≤
      ((32*B^2+1)*(2048*B^2+1)^2*B+1)*(max 1 (-y))^(3/4:ℝ) := by
  have hBPos : 0 < B := zero_lt_one.trans_le hB
  have hOne : 1 ≤ B*τ := by
    have h := mul_le_mul_of_nonneg_left hτLower hBPos.le
    rwa [mul_inv_cancel₀ hBPos.ne'] at h
  have hPi : 1 ≤ Real.pi := (by norm_num : (1:ℝ) ≤ 2).trans Real.two_le_pi
  have hScale : 1 ≤ B*(τ*Real.pi) := by
    simpa only [mul_assoc] using one_le_mul_of_one_le_of_one_le hOne hPi
  have hBT : B*τ ≤ B^2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hτUpper hBPos.le
  have hA : 32*τ*B+1 ≤ 32*B^2+1 := by nlinarith only [hBT]
  have hK : 2048*B*τ+1 ≤ 2048*B^2+1 := by linarith only [hBT]
  have hKNon : 0 ≤ 2048*B*τ+1 := by positivity
  have hKSq := pow_le_pow_left₀ hKNon hK 2
  let P := (32*B^2+1)*(2048*B^2+1)^2
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hNumerator : (32*τ*B+1)*(2048*B*τ+1)^2 ≤ P :=
    mul_le_mul hA hKSq (sq_nonneg _) (by positivity)
  have hCoefficient : (32*τ*B+1)*(2048*B*τ+1)^2/(τ*Real.pi) ≤ P*B := by
    apply (div_le_iff₀ (mul_pos hτ Real.pi_pos)).mpr
    calc
      _ ≤ P := hNumerator
      _ ≤ P*(B*(τ*Real.pi)) := le_mul_of_one_le_right hP hScale
      _ = _ := by ring
  exact (semicircleConvolutionDensity_le_of_tail_envelope μ hμ hτ hR hBPos.le hTail y).trans
    (mul_le_mul_of_nonneg_right (hCoefficient.trans (le_add_of_nonneg_right zero_le_one))
      (Real.rpow_nonneg (zero_le_one.trans (le_max_left (1:ℝ) (-y))) _))

/-- Negative upper-tail bounds extend to the whole real axis by tail
monotonicity at minus one. -/
theorem tail_envelope_of_negative_tail
    (ν : Measure ℝ) [IsFiniteMeasure ν] {B : ℝ}
    (hNegative : ∀ y : ℝ,y ≤ -1 → ν.real (Ioi y) ≤ B*|y|^(3/2:ℝ)) :
    ∀ y : ℝ,ν.real (Ioi y) ≤ B*(max 1 (-y))^(3/2:ℝ) := by
  intro y
  by_cases hy : y ≤ -1
  · have hMax : max 1 (-y)= -y := max_eq_right (by linarith only [hy])
    have hAbs : |y|= -y := abs_of_nonpos (by linarith only [hy])
    simpa only [hMax,hAbs] using hNegative y hy
  · have hMax : max 1 (-y)=1 := max_eq_left (by linarith only [lt_of_not_ge hy])
    have hAt : ν.real (Ioi (-1)) ≤ B := by
      simpa only [abs_neg,abs_one,Real.one_rpow,mul_one] using hNegative (-1) le_rfl
    simpa only [hMax,Real.one_rpow,mul_one] using
      (measureReal_mono (μ := ν) (Ioi_subset_Ioi (by linarith only [lt_of_not_ge hy]))).trans hAt

/-- The paper's closed-tail convention supplies the same global open
tail envelope without any assumption at individual atoms. -/
theorem tail_envelope_of_negative_Ici_tail
    (ν : Measure ℝ) [IsFiniteMeasure ν] {B : ℝ}
    (hNegative : ∀ y : ℝ,y ≤ -1 → ν.real (Ici y) ≤ B*|y|^(3/2:ℝ)) :
    ∀ y : ℝ,ν.real (Ioi y) ≤ B*(max 1 (-y))^(3/2:ℝ) :=
  tail_envelope_of_negative_tail ν (fun y hy =>
    (measureReal_mono Ioi_subset_Ici_self).trans (hNegative y hy))

/-- A negative-tail bound only on the paper's finite source scale
extends below that scale using the known total mass. -/
theorem tail_envelope_of_truncated_negative_tail
    (ν : Measure ℝ) [IsFiniteMeasure ν] {B L : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ L)
    (hMass : ν.real univ=L^(3/2:ℝ))
    (hNegative : ∀ y ∈ Icc (-B*L) (-1),ν.real (Ici y) ≤ B*|y|^(3/2:ℝ)) :
    ∀ y : ℝ,ν.real (Ioi y) ≤ B*(max 1 (-y))^(3/2:ℝ) := by
  apply tail_envelope_of_negative_Ici_tail ν
  intro y hy
  by_cases hLower : -B*L ≤ y
  · exact hNegative y ⟨hLower,hy⟩
  · have hyNeg : y ≤ 0 := by linarith only [hy]
    have hBL : L ≤ B*L := le_mul_of_one_le_left (zero_le_one.trans hL) hB
    have hAbs : L ≤ |y| := by
      rw [abs_of_nonpos hyNeg]
      linarith only [lt_of_not_ge hLower,hBL]
    calc
      ν.real (Ici y) ≤ ν.real univ := measureReal_mono (subset_univ _)
      _ = L^(3/2:ℝ) := hMass
      _ ≤ |y|^(3/2:ℝ) := Real.rpow_le_rpow (zero_le_one.trans hL) hAbs (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg y) _) hB

/-- Negative-only bounds on the actual convolved tails already imply
the uniform density envelope. -/
theorem semicircleConvolutionDensity_le_of_negative_tail
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R B : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ,|x| ≤ R) (hB : 1 ≤ B)
    (hτLower : B⁻¹ ≤ τ) (hτUpper : τ ≤ B)
    (hNegative : ∀ y : ℝ,y ≤ -1 →
      (semicircleFreeConvolutionMeasure μ hμ hτ).real (Ici y) ≤ B*|y|^(3/2:ℝ)) (y : ℝ) :
    semicircleConvolutionDensity μ hμ hτ y ≤
      ((32*B^2+1)*(2048*B^2+1)^2*B+1)*(max 1 (-y))^(3/4:ℝ) := by
  haveI : IsFiniteMeasure (semicircleFreeConvolutionMeasure μ hμ hτ) :=
    isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hR
  exact semicircleConvolutionDensity_le_uniform_tail_envelope μ hμ hτ hR hB hτLower hτUpper
    (tail_envelope_of_negative_Ici_tail _ hNegative) y

/-- The finite-range negative tail hypothesis and the source mass of
Assumption 9.2 give the actual density estimate in Proposition 9.3(2). -/
theorem semicircleConvolutionDensity_le_of_truncated_negative_tail
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R B L : ℝ} (hτ : 0 < τ)
    (hR : ∀ᵐ x : ℝ ∂μ,|x| ≤ R) (hB : 1 ≤ B) (hL : 1 ≤ L)
    (hτLower : B⁻¹ ≤ τ) (hτUpper : τ ≤ B) (hMass : μ.real univ=L^(3/2:ℝ))
    (hNegative : ∀ y ∈ Icc (-B*L) (-1),
      (semicircleFreeConvolutionMeasure μ hμ hτ).real (Ici y) ≤ B*|y|^(3/2:ℝ)) (y : ℝ) :
    semicircleConvolutionDensity μ hμ hτ y ≤
      ((32*B^2+1)*(2048*B^2+1)^2*B+1)*(max 1 (-y))^(3/4:ℝ) := by
  let ν := semicircleFreeConvolutionMeasure μ hμ hτ
  haveI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hR
  have hConvMass : ν.real univ=L^(3/2:ℝ) := by
    rw [measureReal_def,show ν=semicircleFreeConvolutionMeasure μ hμ hτ from rfl,
      semicircleFreeConvolutionMeasure_univ μ hμ hτ hR]
    exact hMass
  exact semicircleConvolutionDensity_le_uniform_tail_envelope μ hμ hτ hR hB hτLower hτUpper
    (tail_envelope_of_truncated_negative_tail ν hB hL hConvMass hNegative) y

end
end AggarwalHuang
