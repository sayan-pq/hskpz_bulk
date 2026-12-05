module

public import HalfSpaceKPZ.Polymer.ACQInitialContourBounds
public import HalfSpaceKPZ.Polymer.ACQHomogeneousPairSplit

/-! # The signed vertical pairing of the finite square Fredholm series -/

public section

open Finset MeasureTheory Set Real

namespace HalfSpaceKPZ.Polymer

/-- The kernel on the unchanged Mellin line after replacing the closed
homogeneous contour by its two vertical sides. -/
@[expose] noncomputable def initialHomogeneousSplitKernel (n : ℕ) (γ r : ℝ) (y y' : ℝ) : ℂ :=
  let w (u : ℝ) : ℂ := ((1/2:ℝ):ℂ)+(u:ℂ)*Complex.I
  let H := logGammaContourPair (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ γ) r (w y') (w y)
  (2*(π:ℂ))⁻¹^2 * ((∫ x : ℝ, H (((1/4:ℝ):ℂ)+(x:ℂ)*Complex.I)) -
    (∫ x : ℝ, H (((-(1/4:ℝ)):ℂ)+(x:ℂ)*Complex.I)))

/-- The left subtraction is present in every Fredholm coefficient of
the initial finite-square formula. -/
theorem fredholmPlusTerm_homogeneousCircle_eq_initialSplit (n : ℕ) {γ : ℝ} (hγ : 3/2 ≤ γ)
    (r : ℝ) (k : ℕ) :
    fredholmPlusTerm (volume.restrict (Set.Ioc 0 (2*π)))
      (circleLogGammaKernel (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ γ) r (1/2) 0 (1/4)) k =
    fredholmPlusTerm volume (initialHomogeneousSplitKernel n γ r) k := by
  let α : Fin (n+1) → ℝ := fun _ ↦ 0
  let ν : Fin (n+1) → ℝ := fun _ ↦ γ
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2*π))
  let A := circleLogGammaFactorA α ν r (1/2) 0 (1/4)
  let B := circleLogGammaFactorB (1/2) 0 (1/4)
  let w (y : ℝ) : ℂ := ((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I
  have hw (y : ℝ) : (w y).re = 1/2 := by simp [w,Complex.add_re,Complex.mul_re]
  obtain ⟨mA,D,hD,hD₀,hA⟩ := circleLogGammaFactorA_measurable_and_envelope n α ν r
    (a := -(1/4)) (b := 1/2) (l := 1/4) (u := γ+2) (by norm_num) (fun _ ↦ by norm_num [α])
    (by norm_num) (fun _ ↦ by norm_num [α])
    (fun _ ↦ by constructor <;> dsimp [ν] <;> linarith)
    (fun _ ↦ by constructor <;> dsimp [α] <;> linarith)
    (c := 0) (R := 1/4) (by norm_num)
    (fun _ ↦ by norm_num [α,Metric.mem_ball]) (by norm_num) (by norm_num) (fun _ ↦ by norm_num [α])
  have mB : Measurable (Function.uncurry B) := by
    unfold B circleLogGammaFactorB Function.uncurry
    have hQ : Continuous (fun p : ℝ × ℝ ↦ circleMap (0:ℂ) (1/4) p.2) :=
      (continuous_circleMap 0 (1/4)).comp continuous_snd
    fun_prop
  have hB (y t : ℝ) : ‖B y t‖ ≤ 4 := by
    have hn := Complex.abs_re_le_norm (w y-circleMap 0 (1/4) t)
    rw [Complex.sub_re,hw] at hn
    have hQ : (circleMap 0 (1/4) t).re ≤ 1/4 := by
      exact (Complex.re_le_norm _).trans_eq (by rw [norm_circleMap_zero]; norm_num)
    have hW : 1/4 ≤ ‖w y-circleMap 0 (1/4) t‖ :=
      (by linarith : (1/4:ℝ) ≤ 1/2-(circleMap 0 (1/4) t).re).trans ((le_abs_self _).trans hn)
    change ‖(w y-circleMap 0 (1/4) t)⁻¹‖ ≤ 4
    rw [norm_inv]
    simpa only [inv_div,div_one] using inv_anti₀ (by norm_num : 0 < (1/4:ℝ)) hW
  change fredholmPlusTerm μ (fun t t' ↦ ∫ y, A t y*B y t') k = _
  rw [fredholmPlusTerm_comp_eq_flip_of_envelope μ volume A B mA mB D hD hD₀
    (by norm_num : (0:ℝ) ≤ 4) hA hB]
  congr 1
  funext y y'
  let H := logGammaContourPair α ν r (w y') (w y)
  let m := (2*(π:ℂ))⁻¹
  let e := (2*(π:ℂ)*Complex.I)⁻¹
  have hEq (t : ℝ) : B y t*A t y' = (m*e)*(deriv (circleMap 0 (1/4)) t*H (circleMap 0 (1/4) t)) := by
    dsimp only [A,B,m,e,H,w,circleLogGammaFactorA,circleLogGammaFactorB,logGammaContourPair]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  unfold μ
  rw [← intervalIntegral.integral_of_le (le_of_lt Real.two_pi_pos)]
  simp_rw [hEq]
  rw [intervalIntegral.integral_const_mul]
  change (m*e)*(∮ v in C(0,1/4), H v) = _
  rw [circleIntegral_homogeneousPair_eq_initial_vertical_sub n hγ r (w y') (w y) (hw y') (hw y)]
  change (m*e)*(Complex.I*((∫ x : ℝ, H (((1/4:ℝ):ℂ)+(x:ℂ)*Complex.I))-
    ∫ x : ℝ, H (((-(1/4:ℝ)):ℂ)+(x:ℂ)*Complex.I))) = _
  unfold initialHomogeneousSplitKernel
  have he : m*e*Complex.I = m^2 := by
    have he' : e = m*Complex.I⁻¹ := by unfold m e; rw [mul_inv]
    calc
      _ = m*m*(Complex.I⁻¹*Complex.I) := by rw [he']; ring
      _ = _ := by rw [inv_mul_cancel₀ Complex.I_ne_zero,mul_one,pow_two]
  rw [← mul_assoc,he]

theorem fredholmPlusDet_homogeneousCircle_eq_initialSplit (n : ℕ) {γ : ℝ} (hγ : 3/2 ≤ γ)
    (r : ℝ) :
    fredholmPlusDet (volume.restrict (Set.Ioc 0 (2*π)))
      (circleLogGammaKernel (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ γ) r (1/2) 0 (1/4)) =
    fredholmPlusDet volume (initialHomogeneousSplitKernel n γ r) := by
  unfold fredholmPlusDet
  simp_rw [fredholmPlusTerm_homogeneousCircle_eq_initialSplit n hγ r]

end HalfSpaceKPZ.Polymer
