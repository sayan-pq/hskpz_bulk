import AggarwalHuang.DysonExteriorCountCoreDividedDifferenceBound
import AggarwalHuang.DysonArcProductIntegrability
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # All four actual radial-core count self-pairs have a constant absolute bound -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem measurable_complex_dslope_kernel {F : ℂ → ℂ} (hF : Measurable F) :
    Measurable (fun p : ℂ × ℂ => dslope F p.1 p.2) := by
  have hEq : (fun p : ℂ × ℂ => dslope F p.1 p.2)=
      (fun p => if p.2=p.1 then deriv F p.1 else (F p.2-F p.1)/(p.2-p.1)) := by
    funext p
    by_cases he : p.2=p.1
    · rw [if_pos he,he,dslope_same]
    · rw [if_neg he,dslope_of_ne _ he,slope_def_field]
  rw [hEq]
  exact ((measurable_deriv F).comp measurable_fst).ite (measurableSet_eq_fun measurable_snd measurable_fst)
    (((hF.comp measurable_snd).sub (hF.comp measurable_fst)).div (measurable_snd.sub measurable_fst))

theorem DysonDescentGraphPhaseData.radial_core_count_self_pair_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P c : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hc : u+4*dysonResidueRadialCutoff x u v P<c) :
    let r := dysonResidueRadialCutoff x u v P
    let C := c1DysonContourArc S hDiff hDeriv (-r) r
    let Q := fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z
    let J := fun (e f : Bool) => ((Icc (-r) r) ×ˢ (Icc (-r) r)).indicator (fun p : ℝ×ℝ =>
      (if e then C.conjugate else C).velocity p.1*(if f then C.conjugate else C).velocity p.2*
        dslope Q ((if e then C.conjugate else C).path p.1) ((if f then C.conjugate else C).path p.2))
    (∀ e f : Bool, Integrable (J e f) (volume.prod volume) ∧
      (∫ p,‖J e f p‖ ∂volume.prod volume) ≤ 1280000 ∧
      ‖nativeDividedDifferencePair (if e then C.conjugate else C) (if f then C.conjugate else C) Q‖ ≤ 1280000) ∧
      ‖nativeReflectedDividedDifferencePair C C Q‖ ≤ 5120000 := by
  intro r C Q J
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹ at hScale
  have hOrder : -r ≤ r := by linarith only [hr]
  have hPoint (p : ℝ) (hp : p ∈ Icc (-r) r) : ‖S p-stieltjesSpectralPoint u v‖ ≤ 2*r :=
    (D.radial_core_vertical_count_point_bound (c := (S p).re+1) k hBand hP S hUpper hPhase
      (abs_le.mpr hp) (lt_add_one _)).1
  have hPhaseSmall (p : ℝ) (hp : p ∈ Icc (-r) r) :
      ‖dysonSaddleHessian x u v‖*p^2/2 ≤ (P^2)⁻¹ := by
    have hSq := pow_le_pow_left₀ (abs_nonneg p) (abs_le.mpr hp) 2
    rw [sq_abs] at hSq
    rw [←hScale]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (norm_nonneg _)) (by norm_num)
  have hVel (p : ℝ) (hp : p ∈ Icc (-r) r) : ‖deriv S p‖ ≤ 2 :=
    norm_deriv_dyson_small_radial_ascent_le_two x ht hv hMass k hBand hP S hDiff hDeriv hUpper hPhase (hPhaseSmall p hp)
  have hLength : (∫ p in (-r)..r,‖deriv S p‖) ≤ 4*r := by
    calc
      _ ≤ ∫ p in (-r)..r,(2:ℝ) := intervalIntegral.integral_mono_on hOrder
        (hDeriv.norm.intervalIntegrable _ _) intervalIntegrable_const hVel
      _ = _ := by rw [intervalIntegral.integral_const];simp only [smul_eq_mul];ring
  let A := fun e : Bool => if e then C.conjugate else C
  have hPath (e : Bool) (p : ℝ) : (A e).path p=dysonConjugateIf e (S p) := by cases e <;> rfl
  have hArcLength (e : Bool) : (∫ p in (-r)..r,‖(A e).velocity p‖) ≤ 4*r := by
    cases e
    · exact hLength
    · change (∫ p in (-r)..r,‖conj (deriv S p)‖) ≤ 4*r
      simpa only [Complex.norm_conj] using hLength
  let K := fun p : ℂ × ℂ => dslope Q p.1 p.2
  have hQM : Measurable Q := measurable_const.mul (measurable_dysonVerticalCountKernel x t _ c)
  have hKM : Measurable K := measurable_complex_dslope_kernel hQM
  have hBound (e f : Bool) (p : ℝ) (hp : p ∈ Icc (-r) r) (q : ℝ) (hq : q ∈ Icc (-r) r) :
      ‖K ((A e).path p,(A f).path q)‖ ≤ 80000/r^2 := by
    dsimp only [K]
    rw [hPath,hPath]
    exact D.norm_dslope_exterior_count_on_core_balls_le k hBand hP hc e f (S p) (S q) (hPoint p hp) (hPoint q hq)
  have hEach (e f : Bool) : Integrable (J e f) (volume.prod volume) ∧
      (∫ p,‖J e f p‖ ∂volume.prod volume) ≤ 1280000 ∧
      ‖nativeDividedDifferencePair (A e) (A f) Q‖ ≤ 1280000 := by
    obtain ⟨hI,hMass⟩ := (A e).integrable_product_of_bounded_kernel hOrder hOrder (A f) K hKM
      (by positivity : 0 ≤ 80000/r^2) (hBound e f)
    change Integrable (J e f) (volume.prod volume) at hI
    change (∫ p,‖J e f p‖ ∂volume.prod volume) ≤
      (80000/r^2)*(∫ p in (-r)..r,‖(A e).velocity p‖)*(∫ p in (-r)..r,‖(A f).velocity p‖) at hMass
    have hMass' : (∫ p,‖J e f p‖ ∂volume.prod volume) ≤ 1280000 := by
      calc
        _ ≤ (80000/r^2)*(4*r)*(4*r) := hMass.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (hArcLength e) (by positivity)) (hArcLength f)
          (intervalIntegral.integral_nonneg hOrder (fun _ _ => norm_nonneg _)) (by positivity))
        _ = _ := by field_simp [hr.ne'];norm_num
    refine ⟨hI,hMass',?_⟩
    have hEq := (A e).integral_integral_eq_rectangle hOrder hOrder (A f) K hI
    change nativeDividedDifferencePair (A e) (A f) Q=∫ p,J e f p ∂volume.prod volume at hEq
    rw [hEq]
    exact (norm_integral_le_integral_norm _).trans hMass'
  refine ⟨hEach,?_⟩
  have h00 := (hEach false false).2.2
  have h01 := (hEach false true).2.2
  have h10 := (hEach true false).2.2
  have h11 := (hEach true true).2.2
  change ‖nativeDividedDifferencePair C C Q‖ ≤ 1280000 at h00
  change ‖nativeDividedDifferencePair C C.conjugate Q‖ ≤ 1280000 at h01
  change ‖nativeDividedDifferencePair C.conjugate C Q‖ ≤ 1280000 at h10
  change ‖nativeDividedDifferencePair C.conjugate C.conjugate Q‖ ≤ 1280000 at h11
  unfold nativeReflectedDividedDifferencePair
  have hTri := (norm_add_le
    (nativeDividedDifferencePair C C Q-nativeDividedDifferencePair C C.conjugate Q-
      nativeDividedDifferencePair C.conjugate C Q) (nativeDividedDifferencePair C.conjugate C.conjugate Q)).trans
    (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)
  linarith only [hTri,h00,h01,h10,h11]

end
end AggarwalHuang
