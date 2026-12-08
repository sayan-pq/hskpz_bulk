import AggarwalHuang.DysonStraightCrossCoreGeometry
import AggarwalHuang.DysonNearbyCoreArcCountBound

/-! # The actual straight mixed cutoff core has a bounded complete count-difference self-pair -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 4000000

private theorem dslope_sub_eq_of_differentiableAt {F G : ℂ → ℂ} {z w : ℂ}
    (hF : DifferentiableAt ℂ F z) (hG : DifferentiableAt ℂ G z) :
    dslope (fun p => F p-G p) z w=dslope F z w-dslope G z w := by
  by_cases h : w=z
  · subst w
    simp only [dslope_same]
    exact (hF.hasDerivAt.sub hG.hasDerivAt).deriv
  · rw [dslope_of_ne _ h,dslope_of_ne _ h,dslope_of_ne _ h,slope_def_field,slope_def_field,slope_def_field]
    ring

theorem dyson_straight_cross_core_exterior_difference_self_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 2000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
    (hZero₁ : S₁ 0=stieltjesSpectralPoint u₁ v₁) (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper₁ : ∀ p,0 < (S₁ p).im) (hUpper₂ : ∀ p,0 < (S₂ p).im)
    (hPhase₁ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*p^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*p^2/2:ℝ):ℂ))
    (hOwn₁ : ∀ p,(D₁.graph.path (S₁ p).im).re<(S₁ p).re ↔ 0 < p)
    (hOwn₂ : ∀ p,(D₂.graph.path (S₂ p).im).re<(S₂ p).re ↔ 0 < p)
    {c : ℝ} (hc₁ : u₁+8*dysonResidueRadialCutoff x u₁ v₁ P<c)
    (hc₂ : u₂+8*dysonResidueRadialCutoff x u₂ v₂ P<c) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let K := straightDysonContourArc (S₂ (-r₂)) (S₁ r₁)
    let ΔQ := fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u₁ v₁) c z-
      I*dysonVerticalCountKernel x t (dysonGraphEdge t x u₂ v₂) c z
    ‖nativeReflectedDividedDifferencePair K K ΔQ‖ ≤ 4000000 := by
  intro r₁ r₂ K ΔQ
  have hP' : 1000000 ≤ P := by linarith only [hP]
  have hr₁ : 0 < r₁ := (dysonResidueRadialCutoff_properties x u₁ hv₁ (by linarith only [hP] : 0 < P)).1
  have hr₂ : 0 < r₂ := (dysonResidueRadialCutoff_properties x u₂ hv₂ (by linarith only [hP] : 0 < P)).1
  have hGeo := dyson_straight_cross_core_source_geometry x ht hv₁ hv₂ hMass₁ hMass₂ D₁ D₂ k₁ k₂
    hBand₁ hBand₂ hP' hInv hShift hCenters S₁ S₂ hS₁ hS₂ hZero₁ hZero₂ hUpper₁ hUpper₂
    hPhase₁ hPhase₂ hOwn₁ hOwn₂
  let Q₁ := fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u₁ v₁) c z
  let Q₂ := fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u₂ v₂) c z
  have hLength := straightDysonContourArc_length (S₂ (-r₂)) (S₁ r₁)
  have hOne := D₁.nearby_core_arc_count_self_pair_bound k₁ hBand₁ hP hc₁ K (by norm_num)
    (fun p hp => (hGeo.1 p hp).2.1) (by rw [hLength];exact hGeo.2.1)
  have hTwo := D₂.nearby_core_arc_count_self_pair_bound k₂ hBand₂ hP hc₂ K (by norm_num)
    (fun p hp => (hGeo.1 p hp).2.2) (by rw [hLength];exact hGeo.2.2.1)
  let A := fun e : Bool => if e then K.conjugate else K
  have hPath (e : Bool) (p : ℝ) : (A e).path p=dysonConjugateIf e (K.path p) := by cases e <;> rfl
  let Ω := {z : ℂ | z.im ≠ 0 ∧ z.re<c}
  have hOpen : IsOpen Ω := (isOpen_ne.preimage Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hMeta (e : Bool) (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) : (A e).path p ∈ Ω := by
    have hIm := (hGeo.1 p hp).1
    have hDist := (hGeo.1 p hp).2.1
    change ‖K.path p-stieltjesSpectralPoint u₁ v₁‖ ≤ 3*r₁ at hDist
    have hRe := (Complex.re_le_norm (K.path p-stieltjesSpectralPoint u₁ v₁)).trans hDist
    rw [Complex.sub_re,stieltjesSpectralPoint_re] at hRe
    have hRc : (K.path p).re<c := by change u₁+8*r₁<c at hc₁;linarith only [hRe,hc₁,hr₁]
    cases e
    · exact ⟨hIm.ne',hRc⟩
    · exact ⟨neg_ne_zero.mpr hIm.ne',hRc⟩
  have hDF₁ := differentiableOn_dysonExteriorCount_nonreal_left x ht (dysonGraphEdge t x u₁ v₁) c
  have hDF₂ := differentiableOn_dysonExteriorCount_nonreal_left x ht (dysonGraphEdge t x u₂ v₂) c
  have hSlope (e f : Bool) (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) (q : ℝ) (_hq : q ∈ Icc (0:ℝ) 1) :
      dslope ΔQ ((A e).path p) ((A f).path q)=
      dslope Q₁ ((A e).path p) ((A f).path q)-dslope Q₂ ((A e).path p) ((A f).path q) := by
    exact dslope_sub_eq_of_differentiableAt
      ((hDF₁ _ (hMeta e p hp)).differentiableAt (hOpen.mem_nhds (hMeta e p hp)))
      ((hDF₂ _ (hMeta e p hp)).differentiableAt (hOpen.mem_nhds (hMeta e p hp)))
  let J := fun (F : ℂ → ℂ) (e f : Bool) => ((Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)).indicator
    (fun p : ℝ×ℝ => (A e).velocity p.1*(A f).velocity p.2*dslope F ((A e).path p.1) ((A f).path p.2))
  have hJ (e f : Bool) : J ΔQ e f=(fun p => J Q₁ e f p-J Q₂ e f p) := by
    funext p
    by_cases hp : p ∈ (Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)
    · simp only [J,indicator_of_mem hp]
      rw [hSlope e f p.1 hp.1 p.2 hp.2]
      ring
    · simp only [J,indicator_of_notMem hp,sub_self]
  have hPair (e f : Bool) :
      nativeDividedDifferencePair (A e) (A f) ΔQ=
        nativeDividedDifferencePair (A e) (A f) Q₁-nativeDividedDifferencePair (A e) (A f) Q₂ := by
    have hI₁ := (hOne.1 e f).1
    have hI₂ := (hTwo.1 e f).1
    change Integrable (J Q₁ e f) (volume.prod volume) at hI₁
    change Integrable (J Q₂ e f) (volume.prod volume) at hI₂
    have hID : Integrable (J ΔQ e f) (volume.prod volume) := by rw [hJ];exact hI₁.sub hI₂
    have hD := (A e).integral_integral_eq_rectangle (by norm_num) (by norm_num) (A f)
      (fun p : ℂ × ℂ => dslope ΔQ p.1 p.2) hID
    have h₁ := (A e).integral_integral_eq_rectangle (by norm_num) (by norm_num) (A f)
      (fun p : ℂ × ℂ => dslope Q₁ p.1 p.2) hI₁
    have h₂ := (A e).integral_integral_eq_rectangle (by norm_num) (by norm_num) (A f)
      (fun p : ℂ × ℂ => dslope Q₂ p.1 p.2) hI₂
    change nativeDividedDifferencePair (A e) (A f) ΔQ=∫ p,J ΔQ e f p ∂volume.prod volume at hD
    change nativeDividedDifferencePair (A e) (A f) Q₁=∫ p,J Q₁ e f p ∂volume.prod volume at h₁
    change nativeDividedDifferencePair (A e) (A f) Q₂=∫ p,J Q₂ e f p ∂volume.prod volume at h₂
    rw [hD,h₁,h₂,hJ,integral_sub hI₁ hI₂]
  have hFull : nativeReflectedDividedDifferencePair K K ΔQ=
      nativeReflectedDividedDifferencePair K K Q₁-nativeReflectedDividedDifferencePair K K Q₂ := by
    unfold nativeReflectedDividedDifferencePair
    have h00 := hPair false false
    have h01 := hPair false true
    have h10 := hPair true false
    have h11 := hPair true true
    simp only [A,Bool.false_eq_true,if_false,if_true] at h00 h01 h10 h11
    rw [h00,h01,h10,h11]
    ring
  rw [hFull]
  exact (norm_sub_le _ _).trans (by linarith only [hOne.2,hTwo.2])

end
end AggarwalHuang
