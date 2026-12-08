import AggarwalHuang.DysonSourceCappedResidueEnclosingBound
import AggarwalHuang.DysonRegularPhysicalPiecesInverse

/-! # Actual source residue products are integrable on the full finite radial cores -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem DysonCommonCappedResidueWindow.full_radial_real_bounds {n : ℕ} {x : Fin n → ℝ}
    {S₁ S₂ : ℝ → ℂ} {GA GB : VerticalGraph} {r₁ r₂ T P cL cR : ℝ}
    {C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T} {C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T}
    (W : DysonCommonCappedResidueWindow x S₁ S₂ GA GB r₁ r₂ T P cL cR C₁ C₂) :
    ∀ q ∈ Icc (-T) T,(cL < (S₁ q).re ∧ (S₁ q).re < cR) ∧
      (cL < (S₂ q).re ∧ (S₂ q).re < cR) := by
  have hCover (S : ℝ → ℂ) (G₁ G₂ : VerticalGraph) (r : ℝ)
      (C : DysonRealCappedFarArcPair S G₁ G₂ r T)
      (hCore : ∀ q ∈ Icc (-r) r,cL < (S q).re ∧ (S q).re < cR)
      (hFar : ∀ (left : Bool) (q : ℝ),q ∈ Icc (if left then -T-1 else r) (if left then -r else T+1) →
        cL < ((C.selectArc left).path q).re ∧ ((C.selectArc left).path q).re < cR) :
      ∀ q ∈ Icc (-T) T,cL < (S q).re ∧ (S q).re < cR := by
    intro q hq
    by_cases hLeft : q ≤ -r
    · have h := hFar true q ⟨by change -T-1 ≤ q;linarith only [hq.1],hLeft⟩
      change cL < (C.leftArc.path q).re ∧ (C.leftArc.path q).re < cR at h
      rwa [C.left_radial q ⟨hq.1,hLeft⟩] at h
    · by_cases hRight : r ≤ q
      · have h := hFar false q ⟨hRight,by change q ≤ T+1;linarith only [hq.2]⟩
        change cL < (C.rightArc.path q).re ∧ (C.rightArc.path q).re < cR at h
        rwa [C.right_radial q ⟨hRight,hq.2⟩] at h
      · exact hCore q ⟨(lt_of_not_ge hLeft).le,(lt_of_not_ge hRight).le⟩
  exact fun q hq => ⟨hCover S₁ GB GA r₁ C₁ W.core₁ W.far₁ q hq,
    hCover S₂ GA GB r₂ C₂ W.core₂ W.far₂ q hq⟩

theorem eventually_exists_dyson_source_full_radial_residue_products_integrable {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|= (10000*P^10)⁻¹)
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (GA GB : VerticalGraph) {BA BB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hBB : ∀ y,|(GB.path y).re| ≤ BB)
    (hGA : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GA.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GA.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (hGB : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (GB.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (GB.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re)
    (hRight₁ : Tendsto (fun r => (S₁ r).re) atTop atTop)
    (hLeft₁ : Tendsto (fun r => (S₁ r).re) atBot atBot)
    (hZero₁ : S₁ 0=stieltjesSpectralPoint u₁ v₁)
    (hGASaddle : GA.path v₁=stieltjesSpectralPoint u₁ v₁)
    (hGBSaddle : GB.path v₂=stieltjesSpectralPoint u₂ v₂)
    (hOwnCut₁ : ∀ r,(GA.path (S₁ r).im).re < (S₁ r).re ↔ 0 < r)
    (hOwnCut₂ : ∀ r,(GB.path (S₂ r).im).re < (S₂ r).re ↔ 0 < r)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (hVel₁ : Continuous (deriv S₁))
    (hOrder : dysonGraphEdge t x u₂ v₂ ≤ dysonGraphEdge t x u₁ v₁)
    (hVel₂ : Continuous (deriv S₂))
    (hRight₂ : Tendsto (fun r => (S₂ r).re) atTop atTop)
    (hLeft₂ : Tendsto (fun r => (S₂ r).re) atBot atBot)
    (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    ∀ᶠ T : ℝ in atTop,∃ C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T,
      ∃ C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T,∃ cL cR,
        DysonCommonCappedResidueWindow x S₁ S₂ GA GB r₁ r₂ T P cL cR C₁ C₂ ∧
        r₁ < T ∧ r₂ < T ∧
        (∀ q ∈ Icc (-T) T,(cL < (S₁ q).re ∧ (S₁ q).re < cR) ∧
          (cL < (S₂ q).re ∧ (S₂ q).re < cR)) ∧
        ∀ e f : Bool,
          let U := if e then (c1DysonContourArc S₂ hDiff₂ hVel₂ (-T) T).conjugate else c1DysonContourArc S₂ hDiff₂ hVel₂ (-T) T
          let V := if f then (c1DysonContourArc S₁ hDiff₁ hVel₁ (-T) T).conjugate else c1DysonContourArc S₁ hDiff₁ hVel₁ (-T) T
          IntegrableOn (dysonNativeProductKernel U V (dysonNormalizedFullResidueKernel x GA GB t a b cR cL))
            (Icc (-T) T ×ˢ Icc (-T) T) (volume.prod volume) ∧
          IntegrableOn (dysonNativeProductKernel U V (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL))
            (Icc (-T) T ×ˢ Icc (-T) T) (volume.prod volume) := by
  intro r₁ r₂ a b
  have hSrc := eventually_exists_dyson_source_capped_residue_enclosing_bound x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₂
    hPhase₁ hPhase₂ GA GB hBA hBB hGA hGB hRight₁ hLeft₁ hZero₁ hGASaddle hGBSaddle hOwnCut₁ hOwnCut₂
    hCenters hVel₁ hOrder hVel₂ hRight₂ hLeft₂ hEvenA hEvenB
  filter_upwards [hSrc,eventually_gt_atTop (0:ℝ)] with T hData hTpos
  obtain ⟨C₁,C₂,cL,cR,W,hT₁,hT₂,Γ,Δ,_,_,_,_,hUU,hUL,_,c,d,C,D,hAc,hcd,hdB,hAC,hCD,hDB,hU,hV⟩ := hData
  let K := dysonNormalizedFullResidueKernel x GA GB t a b cR cL
  let Pphys := dysonCappedPhysicalPieces S₂ hDiff₂ hVel₂ (-T) T (S₂ (-T)) (S₂ T)
  let Qphys := dysonCappedPhysicalPieces S₁ hDiff₁ hVel₁ (-T) T (S₁ (-T)) (S₁ T)
  have hK : ∀ z w,K (conj z) (conj w)=conj (K z w) :=
    dysonNormalizedFullResidueKernel_conj x GA GB hEvenA hEvenB t a b cR cL
  have hSigned (e f : Bool) : Integrable
      (dysonNativeProductKernel (if e then Γ.upper.conjugate else Γ.upper)
        (if f then Δ.upper.conjugate else Δ.upper) K)
      ((volume.restrict (Ioc (S₂ (-T)).re (S₂ T).re)).prod
        (volume.restrict (Ioc (S₁ (-T)).re (S₁ T).re))) := by
    cases e <;> cases f
    · exact hUU
    · exact hUL
    · exact Γ.upper.integrable_product_left_conjugate_of_joint_conj Δ.upper K hK hUL
    · exact Γ.upper.integrable_product_conjugates_of_joint_conj Δ.upper K hK hUU
  refine ⟨C₁,C₂,cL,cR,W,hT₁,hT₂,W.full_radial_real_bounds,?_⟩
  intro e f U V
  let Pe := fun i : Fin 3 => (⟨(Pphys i).1,(Pphys i).2.1,if e then (Pphys i).2.2.conjugate else (Pphys i).2.2⟩ : Σ l : ℝ,Σ r : ℝ,DysonContourArc l r)
  let Qf := fun i : Fin 3 => (⟨(Qphys i).1,(Qphys i).2.1,if f then (Qphys i).2.2.conjugate else (Qphys i).2.2⟩ : Σ l : ℝ,Σ r : ℝ,DysonContourArc l r)
  have hPe (i : Fin 3) : Differentiable ℝ (Pe i).2.2.path ∧ Continuous (deriv (Pe i).2.2.path) ∧
      ∀ r,deriv (Pe i).2.2.path r=(Pe i).2.2.velocity r :=
    dysonCappedPhysicalPieces_path_regular S₂ hDiff₂ hVel₂ (-T) T (S₂ (-T)) (S₂ T) e i
  have hQf (i : Fin 3) : Differentiable ℝ (Qf i).2.2.path ∧ Continuous (deriv (Qf i).2.2.path) ∧
      ∀ r,deriv (Qf i).2.2.path r=(Qf i).2.2.velocity r :=
    dysonCappedPhysicalPieces_path_regular S₁ hDiff₁ hVel₁ (-T) T (S₁ (-T)) (S₁ T) f i
  have hPeNe (i : Fin 3) : (Pe i).1 ≠ (Pe i).2.1 := by
    fin_cases i
    · exact (hUpper₂ (-T)).ne
    · exact (show -T < T by linarith only [hTpos]).ne
    · exact (hUpper₂ T).ne'
  have hQfNe (i : Fin 3) : (Qf i).1 ≠ (Qf i).2.1 := by
    fin_cases i
    · exact (hUpper₁ (-T)).ne
    · exact (show -T < T by linarith only [hTpos]).ne
    · exact (hUpper₁ T).ne'
  have hPePath (i : Fin 3) : EqOn (fun q => (Pe i).2.2.path
      (affineIntervalParameter (Pe i).1 (Pe i).2.1 (threePieceIntervalLower (S₂ (-T)).re c d i)
        (threePieceIntervalUpper c d (S₂ T).re i) q))
      (if e then Γ.upper.conjugate else Γ.upper).path
      (Icc (threePieceIntervalLower (S₂ (-T)).re c d i) (threePieceIntervalUpper c d (S₂ T).re i)) := by
    intro q hq
    cases e
    · exact hU i hq
    · exact congrArg conj (hU i hq)
  have hQfPath (i : Fin 3) : EqOn (fun q => (Qf i).2.2.path
      (affineIntervalParameter (Qf i).1 (Qf i).2.1 (threePieceIntervalLower (S₁ (-T)).re C D i)
        (threePieceIntervalUpper C D (S₁ T).re i) q))
      (if f then Δ.upper.conjugate else Δ.upper).path
      (Icc (threePieceIntervalLower (S₁ (-T)).re C D i) (threePieceIntervalUpper C D (S₁ T).re i)) := by
    intro q hq
    cases f
    · exact hV i hq
    · exact congrArg conj (hV i hq)
  have hPhysical := (if e then Γ.upper.conjugate else Γ.upper).regular_piece_products_integrable_of_whole
    (if f then Δ.upper.conjugate else Δ.upper) hAc hcd hdB hAC hCD hDB Pe Qf
    hPe hQf hPeNe hQfNe hPePath hQfPath K (hSigned e f) (1:Fin 3) (1:Fin 3)
  change IntegrableOn (dysonNativeProductKernel U V K)
    (uIcc (-T) T ×ˢ uIcc (-T) T) (volume.prod volume) at hPhysical
  have hNorm : IntegrableOn (dysonNativeProductKernel U V K)
      (Icc (-T) T ×ˢ Icc (-T) T) (volume.prod volume) := by
    simpa only [uIcc_of_le (show -T ≤ T by linarith only [hTpos])] using hPhysical
  refine ⟨hNorm,?_⟩
  have hNodes (S : ℝ → ℂ) (hUpper : ∀ r,0 < (S r).im) (e : Bool) (r : ℝ) :
      ∀ i,dysonConjugateIf e (S r) ≠ (x i:ℂ) := by
    intro i he
    have hIm : (dysonConjugateIf e (S r)).im ≠ 0 := by
      cases e <;> simpa only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,Complex.conj_im,neg_ne_zero] using (hUpper r).ne'
    exact hIm (by rw [he];exact Complex.ofReal_im _)
  have hPU (r : ℝ) : U.path r=dysonConjugateIf e (S₂ r) := by cases e <;> rfl
  have hPV (r : ℝ) : V.path r=dysonConjugateIf f (S₁ r) := by cases f <;> rfl
  have hRawEq : dysonNativeProductKernel U V (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL)=
      fun p => ((2*Real.pi*I:ℂ)^2*(t:ℂ)^2)*dysonNativeProductKernel U V K p := by
    funext p
    dsimp only [dysonNativeProductKernel]
    rw [dysonCovarianceResidueOuterKernel_eq_normalizedFull x GA GB t a b cR cL _ _
      (by rw [hPU];exact hNodes S₂ hUpper₂ e p.1) (by rw [hPV];exact hNodes S₁ hUpper₁ f p.2)]
    ring
  rw [hRawEq]
  exact hNorm.const_mul _

end
end AggarwalHuang
