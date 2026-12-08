import AggarwalHuang.DysonSourceCappedLeftCoreReciprocity
import AggarwalHuang.DysonRadialCoreVerticalCountBound

/-! # Actual exterior count continuity on the core and the real-ended left tail -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonDescentGraphPhaseData.capped_left_core_exterior_count_continuity
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P A c : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ)) (hX : ∀ i,|x i| ≤ A) :
    let r := dysonResidueRadialCutoff x u v P
    let U := c1DysonContourArc S hS hSD (-r) r
    let Q := fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z
    u+4*r<c → ∀ (T : ℝ) (GA GB : VerticalGraph) (C : DysonRealCappedFarArcPair S GA GB r T),
      (S (-T)).re< -A-1 →
      (∀ p ∈ Icc (-T-1) (-r),(C.leftArc.path p).re<c) →
      ContinuousOn Q (U.path '' Icc (-r) r) ∧
      ContinuousOn Q (C.leftArc.path '' Icc (-T-1) (-r)) ∧
      ContinuousOn Q (U.conjugate.path '' Icc (-r) r) ∧
      ContinuousOn Q (C.leftArc.conjugate.path '' Icc (-T-1) (-r)) := by
  intro r U Q hc T GA GB C hRemote hLeft
  have hr : 0 < r := (dysonResidueRadialCutoff_properties x u hv
    (by linarith only [hP] : 0 < P)).1
  have hCore (p : ℝ) (hp : p ∈ Icc (-r) r) : ‖S p-stieltjesSpectralPoint u v‖ ≤ 2*r :=
    (D.radial_core_vertical_count_point_bound (c:=(S p).re+1) k hBand hP S hUpper hPhase
      (abs_le.mpr hp) (lt_add_one _)).1
  have hCoreRe (p : ℝ) (hp : p ∈ Icc (-r) r) : (S p).re<c := by
    have h := Complex.re_le_norm (S p-stieltjesSpectralPoint u v)
    simp only [Complex.sub_re,stieltjesSpectralPoint_re] at h
    linarith only [h,hCore p hp,hc,hr]
  have hCoreNodes (p : ℝ) (i : Fin (m+1)) : S p ≠ (x i:ℂ) := by
    intro he
    exact (hUpper p).ne' (by rw [he];exact Complex.ofReal_im _)
  have hLeftNodes (p : ℝ) (hp : p ∈ Icc (-T-1) (-r)) (i : Fin (m+1)) : C.leftArc.path p ≠ (x i:ℂ) := by
    by_cases hCap : p ≤ -T
    · rw [C.left_cap p ⟨hp.1,hCap⟩]
      intro he
      have hRe := congrArg Complex.re he
      simp only [verticalLinePoint_re,Complex.ofReal_re] at hRe
      have hLo : -A ≤ x i := by have h := (abs_le.mp (hX i)).1;linarith only [h]
      linarith only [hRemote,hRe,hLo]
    · rw [C.left_radial p ⟨(lt_of_not_ge hCap).le,hp.2⟩]
      exact hCoreNodes p i
  have hConjNodes {z : ℂ} (hz : ∀ i,z ≠ (x i:ℂ)) : ∀ i,conj z ≠ (x i:ℂ) := by
    intro i he
    apply hz i
    have h := congrArg conj he
    simpa only [Complex.conj_conj,Complex.conj_ofReal] using h
  have hAt {z : ℂ} (hz : z.re<c) (hNodes : ∀ i,z ≠ (x i:ℂ)) : ContinuousAt Q z := by
    have hNZ := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t (dysonGraphEdge t x u v) z hNodes
    have hInv := ((differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t
      (dysonGraphEdge t x u v)).continuous.continuousAt).inv₀ hNZ
    exact continuousAt_const.mul (hInv.mul
      (continuousAt_integral_gaussian_vertical_doublePole (dysonStartingPolynomial x) ht
        (dysonGraphEdge t x u v) c hz))
  refine ⟨?_,?_,?_,?_⟩
  · rintro z ⟨p,hp,rfl⟩
    exact (hAt (hCoreRe p hp) (hCoreNodes p)).continuousWithinAt
  · rintro z ⟨p,hp,rfl⟩
    exact (hAt (hLeft p hp) (hLeftNodes p hp)).continuousWithinAt
  · rintro z ⟨p,hp,rfl⟩
    exact (hAt (by simpa only [DysonContourArc.conjugate,Complex.conj_re] using hCoreRe p hp)
      (hConjNodes (hCoreNodes p))).continuousWithinAt
  · rintro z ⟨p,hp,rfl⟩
    exact (hAt (by simpa only [DysonContourArc.conjugate,Complex.conj_re] using hLeft p hp)
      (hConjNodes (hLeftNodes p hp))).continuousWithinAt

end
end AggarwalHuang
