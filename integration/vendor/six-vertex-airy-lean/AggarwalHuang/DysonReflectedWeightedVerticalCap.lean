import AggarwalHuang.DysonWeightedVerticalAscentCap
import AggarwalHuang.DysonNativeEnclosingTransfer
import AggarwalHuang.DysonSignedSteepPolePair
import AggarwalHuang.DysonCountConjugation

/-! # Reflected actual ascent caps retain the same genuine Gaussian decay -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section

theorem DysonContourArc.dyson_weighted_integral_conjugate_eq {a b : ℝ} (U : DysonContourArc a b)
    {n : ℕ} (x : Fin n → ℝ) (t E : ℝ) (H : ℂ → ℂ) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    U.conjugate.integral (fun z => (F z)⁻¹*H z)=
      conj (U.integral (fun z => (F z)⁻¹*conj (H (conj z)))) := by
  intro F
  rw [U.integral_conjugate_eq]
  have hIntegrand : (fun z => conj ((F (conj z))⁻¹ * H (conj z))) =
      fun z => (F z)⁻¹ * conj (H (conj z)) := by
    funext z
    rw [show F (conj z) = conj (F z) from gaussianInverseHeatIntegrand_dyson_conj x t E z]
    simp only [map_mul,map_inv₀,Complex.conj_conj]
  exact congrArg (fun f => conj (U.integral f)) hIntegrand

theorem norm_dyson_native_reflected_vertical_weighted_cap_le {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E U A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (hFar : A+Real.sqrt ((n:ℝ)*t)+1 ≤ |U|)
    {h C : ℝ} (hh : 0 < h) (H : ℂ → ℂ) (e : Bool)
    (hWeight : ∀ y ∈ Icc (0:ℝ) h,‖H (dysonConjugateIf e (verticalLinePoint U y))‖ ≤ C) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    let γ := (VerticalGraph.vertical U).arc 0 h
    ‖(if e then γ.conjugate else γ).integral (fun z => (F z)⁻¹*H z)‖ ≤
      Real.exp (-(finiteDysonPhase t E x (verticalLinePoint U h)).re)*C*h := by
  intro F γ
  cases e
  · exact norm_dyson_native_vertical_weighted_cap_le x ht E U A hSource hFar hh H hWeight
  · change ‖γ.conjugate.integral (fun z => (F z)⁻¹*H z)‖ ≤ _
    rw [γ.dyson_weighted_integral_conjugate_eq x t E H,Complex.norm_conj]
    exact norm_dyson_native_vertical_weighted_cap_le x ht E U A hSource hFar hh
      (fun z => conj (H (conj z))) (fun y hy => by simpa only [Complex.norm_conj,dysonConjugateIf,↓reduceIte] using hWeight y hy)

theorem tendsto_dyson_native_reflected_vertical_weighted_ascent_cap_zero {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (Z q)=offset+(q.val:ℂ))
    (H : Ioi (0:ℝ) → ℂ → ℂ) (e : Bool)
    (hBound : ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ q in atTop,
      ∀ y ∈ Icc (0:ℝ) (Z q).im,‖H q (dysonConjugateIf e (verticalLinePoint (Z q).re y))‖ ≤ C) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    Tendsto (fun q =>
      let γ := (VerticalGraph.vertical (Z q).re).arc 0 (Z q).im
      (if e then γ.conjugate else γ).integral (fun z => (F z)⁻¹*H q z)) atTop (𝓝 0) := by
  intro F
  cases e
  · exact tendsto_dyson_native_vertical_weighted_ascent_cap_zero x ht E A hSource offset Z hUpper hPhase H hBound
  · obtain ⟨C,hC,hBound⟩ := hBound
    have hBound' : ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ q in atTop,
        ∀ y ∈ Icc (0:ℝ) (Z q).im,‖conj (H q (conj (verticalLinePoint (Z q).re y)))‖ ≤ C := by
      refine ⟨C,hC,?_⟩
      filter_upwards [hBound] with q hq y hy
      simpa only [Complex.norm_conj,dysonConjugateIf,↓reduceIte] using hq y hy
    have h := tendsto_dyson_native_vertical_weighted_ascent_cap_zero x ht E A hSource offset Z hUpper hPhase
      (fun q z => conj (H q (conj z))) hBound'
    have hConj := Complex.continuous_conj.continuousAt.tendsto.comp h
    simpa only [DysonContourArc.dyson_weighted_integral_conjugate_eq,Function.comp_def,map_zero,F,↓reduceIte] using hConj

end
end AggarwalHuang
