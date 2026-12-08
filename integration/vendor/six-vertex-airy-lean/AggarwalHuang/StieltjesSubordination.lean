import AggarwalHuang.StieltjesInteriorCoordinates

/-!
# The holomorphic inverse of the semicircle Stieltjes characteristic
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

def stieltjesSubordinationReal
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (z : ℂ) : ℝ :=
  if h : 0 < z.im then (stieltjesInteriorOrderIso μ hμ hτ h).symm z.re
  else (stieltjesBoundaryOrderIso μ hμ hτ).symm z.re

def stieltjesSubordination
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (z : ℂ) : ℂ :=
  if 0 < z.im then stieltjesInteriorPoint μ τ (stieltjesSubordinationReal μ hμ hτ z) z.im
  else stieltjesBoundaryPoint μ τ (stieltjesSubordinationReal μ hμ hτ z)

theorem stieltjesInteriorCoordinate_subordinationReal_eq
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {z : ℂ} (hz : 0 < z.im) :
    stieltjesInteriorCoordinate μ τ (stieltjesSubordinationReal μ hμ hτ z) z.im = z.re := by
  unfold stieltjesSubordinationReal
  rw [dif_pos hz]
  exact (stieltjesInteriorOrderIso μ hμ hτ hz).apply_symm_apply _

theorem stieltjesCharacteristic_subordination_eq
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {z : ℂ} (hz : 0 ≤ z.im) :
    stieltjesCharacteristic μ τ (stieltjesSubordination μ hμ hτ z) = z := by
  by_cases hp : 0 < z.im
  · unfold stieltjesSubordination
    rw [if_pos hp]
    exact Complex.ext (stieltjesInteriorCoordinate_subordinationReal_eq μ hμ hτ hp)
      (stieltjesCharacteristic_interiorPoint_im μ hμ hτ _ hp)
  · unfold stieltjesSubordination stieltjesSubordinationReal
    rw [if_neg hp,dif_neg hp]
    have h : z.im = 0 := le_antisymm (le_of_not_gt hp) hz
    have he := stieltjesCharacteristic_boundaryInverse_eq μ hμ hτ z.re
    exact he.trans (Complex.ext (Complex.ofReal_re _) (by rw [h,Complex.ofReal_im]))

set_option maxHeartbeats 900000 in
theorem continuousAt_stieltjesSubordinationReal
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {z : ℂ} (hp : 0 < z.im) :
    ContinuousAt (stieltjesSubordinationReal μ hμ hτ) z := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let Y (E η : ℝ) := stieltjesInteriorCoordinate μ τ E η
  let x := stieltjesSubordinationReal μ hμ hτ z
  let a := x-ε
  let b := x+ε
  have hEq : Y x z.im = z.re := stieltjesInteriorCoordinate_subordinationReal_eq μ hμ hτ hp
  have hM := strictMono_stieltjesInteriorCoordinate μ hμ hτ hp
  have hA : Y a z.im < z.re := (hM (sub_lt_self x hε)).trans_eq hEq
  have hB : z.re < Y b z.im := hEq.symm.trans_lt (hM (lt_add_of_pos_right x hε))
  have hCont (E : ℝ) : ContinuousAt (fun ζ : ℂ => Y E ζ.im) z := by
    have hF : ContinuousAt (fun w : ℂ => (E,w.im)) z :=
      (continuous_const.prodMk Complex.continuous_im).continuousAt
    exact ContinuousAt.comp_of_eq (f := fun w : ℂ => (E,w.im))
      (continuousAt_stieltjesInteriorCoordinate μ hμ hτ E hp) hF rfl
  have hNA : ∀ᶠ ζ in 𝓝 z, Y a ζ.im < ζ.re :=
    (hCont a).eventually_lt Complex.continuous_re.continuousAt hA
  have hNB : ∀ᶠ ζ in 𝓝 z, ζ.re < Y b ζ.im :=
    Complex.continuous_re.continuousAt.eventually_lt (hCont b) hB
  have hPos : ∀ᶠ ζ in 𝓝 z, 0 < ζ.im :=
    Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hp)
  filter_upwards [hNA,hNB,hPos] with ζ hZA hZB hZ
  let y := stieltjesSubordinationReal μ hμ hτ ζ
  have he : Y y ζ.im = ζ.re := stieltjesInteriorCoordinate_subordinationReal_eq μ hμ hτ hZ
  have hMono := strictMono_stieltjesInteriorCoordinate μ hμ hτ hZ
  have hLa : a < y := hMono.lt_iff_lt.mp (hZA.trans_eq he.symm)
  have hLb : y < b := hMono.lt_iff_lt.mp (he.trans_lt hZB)
  change dist y x < ε
  rw [Real.dist_eq,abs_lt]
  exact ⟨by dsimp only [a] at hLa; linarith only [hLa],by dsimp only [b] at hLb; linarith only [hLb]⟩

theorem continuousAt_stieltjesSubordination
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {z : ℂ} (hp : 0 < z.im) :
    ContinuousAt (stieltjesSubordination μ hμ hτ) z := by
  let x := stieltjesSubordinationReal μ hμ hτ
  have hX : ContinuousAt (fun ζ : ℂ => (x ζ,ζ.im)) z :=
    (continuousAt_stieltjesSubordinationReal μ hμ hτ hp).prodMk Complex.continuous_im.continuousAt
  have hF : ContinuousAt (fun ζ : ℂ => stieltjesInteriorPoint μ τ (x ζ) ζ.im) z :=
    ContinuousAt.comp_of_eq (f := fun ζ : ℂ => (x ζ,ζ.im))
      (continuousAt_stieltjesInteriorPoint μ hμ hτ (x z) hp) hX rfl
  have hPos : ∀ᶠ ζ in 𝓝 z, 0 < ζ.im :=
    Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hp)
  apply hF.congr
  filter_upwards [hPos] with ζ hζ
  simp only [stieltjesSubordination,if_pos hζ,x]

theorem hasDerivAt_stieltjesSubordination
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (stieltjesSubordination μ hμ hτ)
      (1-(τ:ℂ)*stieltjesInverseSquareIntegral μ (stieltjesSubordination μ hμ hτ z))⁻¹ z := by
  let w := stieltjesSubordination μ hμ hτ z
  have hW : w = stieltjesInteriorPoint μ τ (stieltjesSubordinationReal μ hμ hτ z) z.im := if_pos hz
  obtain ⟨hw,_,hIntegrable,hI⟩ := admissible_stieltjesInteriorPoint μ hμ hτ
    (stieltjesSubordinationReal μ hμ hτ z) hz
  rw [← hW] at hw hIntegrable hI
  have hInv : ‖stieltjesInverseSquareIntegral μ w‖ ≤ ∫ x : ℝ, ‖((x:ℂ)-w)⁻¹‖^2 ∂μ := by
    unfold stieltjesInverseSquareIntegral
    have h := norm_integral_le_integral_norm (μ := μ) (fun x : ℝ => (((x:ℂ)-w)⁻¹)^2)
    simp_rw [norm_pow] at h
    exact h
  have hNorm : ‖(τ:ℂ)*stieltjesInverseSquareIntegral μ w‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hτ.le]
    exact ((mul_le_mul_of_nonneg_left hInv hτ.le).trans_lt
      (mul_lt_mul_of_pos_left hI hτ)).trans_eq (mul_inv_cancel₀ hτ.ne')
  have hNZ : 1-(τ:ℂ)*stieltjesInverseSquareIntegral μ w ≠ 0 := by
    intro hZ
    rw [(sub_eq_zero.mp hZ).symm,norm_one] at hNorm
    exact (lt_irrefl _ hNorm)
  refine (hasDerivAt_stieltjesCharacteristic μ τ hw).of_local_left_inverse
    (continuousAt_stieltjesSubordination μ hμ hτ hz) hNZ ?_
  have hE : ∀ᶠ ζ in 𝓝 z, 0 < ζ.im :=
    Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hz)
  exact hE.mono fun ζ hζ => stieltjesCharacteristic_subordination_eq μ hμ hτ hζ.le

end

end AggarwalHuang
