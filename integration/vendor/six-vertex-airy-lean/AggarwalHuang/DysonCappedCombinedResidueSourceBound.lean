import AggarwalHuang.DysonSourceFullRadialResidueProductIntegrability
import AggarwalHuang.DysonCappedPhysicalKernelTransfer
import AggarwalHuang.DysonResidueInteriorLineTransfer
import AggarwalHuang.DysonCappedResidueNormalization

/-! # The source residue bound transfers to any actual capped covariance contours -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

theorem eventually_dyson_capped_combined_covariance_residue_bound {m : ℕ}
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
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    ∀ᶠ T : ℝ in atTop,∀ cL cR : ℝ,
      ∀ C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T S₂ S₁ hDiff₂ hVel₂ hDiff₁ hVel₁,
      (∀ e f : Bool,Integrable
        (dysonNativeProductKernel (if e then C.first.upper.conjugate else C.first.upper)
          (if f then C.second.upper.conjugate else C.second.upper)
          (dysonNormalizedFullResidueKernel x GA GB t a b cR cL))
        ((volume.restrict (Ioc (S₂ (-T)).re (S₂ T).re)).prod
          (volume.restrict (Ioc (S₁ (-T)).re (S₁ T).re)))) ∧
      |(C.first.integral (fun z => C.second.integral
        (dysonNormalizedFullResidueKernel x GA GB t a b cR cL z))).re| ≤
          1000000000000000000*(Real.log P)^4 := by
  intro a b
  have hSrc := eventually_exists_dyson_source_capped_residue_enclosing_bound x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₂
    hPhase₁ hPhase₂ GA GB hBA hBB hGA hGB hRight₁ hLeft₁ hZero₁ hGASaddle hGBSaddle hOwnCut₁ hOwnCut₂
    hCenters hVel₁ hOrder hVel₂ hRight₂ hLeft₂ hEvenA hEvenB
  filter_upwards [hSrc,eventually_gt_atTop (0:ℝ)] with T hData hTpos cL cR Cnew
  obtain ⟨C₁,C₂,dL,dR,W,hT₁,hT₂,Γ,Δ,hΓ,hΔ,hNodes₂,hNodes₁,hUU,hUL,hBound,
    c,d,C,D,hAc,hcd,hdB,hAC,hCD,hDB,hU,hV⟩ := hData
  let Kold := dysonNormalizedFullResidueKernel x GA GB t a b dR dL
  let Knew := dysonNormalizedFullResidueKernel x GA GB t a b cR cL
  let Pphys := dysonCappedPhysicalPieces S₂ hDiff₂ hVel₂ (-T) T (S₂ (-T)) (S₂ T)
  let Qphys := dysonCappedPhysicalPieces S₁ hDiff₁ hVel₁ (-T) T (S₁ (-T)) (S₁ T)
  let Pe (e : Bool) := fun i : Fin 3 => (⟨(Pphys i).1,(Pphys i).2.1,
    if e then (Pphys i).2.2.conjugate else (Pphys i).2.2⟩ : Σ l : ℝ,Σ r : ℝ,DysonContourArc l r)
  let Qf (f : Bool) := fun i : Fin 3 => (⟨(Qphys i).1,(Qphys i).2.1,
    if f then (Qphys i).2.2.conjugate else (Qphys i).2.2⟩ : Σ l : ℝ,Σ r : ℝ,DysonContourArc l r)
  have hKold : ∀ z w,Kold (conj z) (conj w)=conj (Kold z w) :=
    dysonNormalizedFullResidueKernel_conj x GA GB hEvenA hEvenB t a b dR dL
  have hSigned (e f : Bool) : Integrable
      (dysonNativeProductKernel (if e then Γ.upper.conjugate else Γ.upper)
        (if f then Δ.upper.conjugate else Δ.upper) Kold)
      ((volume.restrict (Ioc (S₂ (-T)).re (S₂ T).re)).prod
        (volume.restrict (Ioc (S₁ (-T)).re (S₁ T).re))) := by
    cases e <;> cases f
    · exact hUU
    · exact hUL
    · exact Γ.upper.integrable_product_left_conjugate_of_joint_conj Δ.upper Kold hKold hUL
    · exact Γ.upper.integrable_product_conjugates_of_joint_conj Δ.upper Kold hKold hUU
  have hPePath (e : Bool) (i : Fin 3) : EqOn (fun q => (Pe e i).2.2.path
      (affineIntervalParameter (Pe e i).1 (Pe e i).2.1 (threePieceIntervalLower (S₂ (-T)).re c d i)
        (threePieceIntervalUpper c d (S₂ T).re i) q))
      (if e then Γ.upper.conjugate else Γ.upper).path
      (Icc (threePieceIntervalLower (S₂ (-T)).re c d i) (threePieceIntervalUpper c d (S₂ T).re i)) := by
    intro q hq
    cases e
    · exact hU i hq
    · exact congrArg conj (hU i hq)
  have hQfPath (f : Bool) (i : Fin 3) : EqOn (fun q => (Qf f i).2.2.path
      (affineIntervalParameter (Qf f i).1 (Qf f i).2.1 (threePieceIntervalLower (S₁ (-T)).re C D i)
        (threePieceIntervalUpper C D (S₁ T).re i) q))
      (if f then Δ.upper.conjugate else Δ.upper).path
      (Icc (threePieceIntervalLower (S₁ (-T)).re C D i) (threePieceIntervalUpper C D (S₁ T).re i)) := by
    intro q hq
    cases f
    · exact hV i hq
    · exact congrArg conj (hV i hq)
  have hPhysicalOld (e f : Bool) : ∀ i j : Fin 3,IntegrableOn
      (dysonNativeProductKernel (Pe e i).2.2 (Qf f j).2.2 Kold)
      (uIcc (Pphys i).1 (Pphys i).2.1 ×ˢ uIcc (Qphys j).1 (Qphys j).2.1) (volume.prod volume) := by
    have hPe (i : Fin 3) : Differentiable ℝ (Pe e i).2.2.path ∧ Continuous (deriv (Pe e i).2.2.path) ∧
        ∀ r,deriv (Pe e i).2.2.path r=(Pe e i).2.2.velocity r :=
      dysonCappedPhysicalPieces_path_regular S₂ hDiff₂ hVel₂ (-T) T (S₂ (-T)) (S₂ T) e i
    have hQf (i : Fin 3) : Differentiable ℝ (Qf f i).2.2.path ∧ Continuous (deriv (Qf f i).2.2.path) ∧
        ∀ r,deriv (Qf f i).2.2.path r=(Qf f i).2.2.velocity r :=
      dysonCappedPhysicalPieces_path_regular S₁ hDiff₁ hVel₁ (-T) T (S₁ (-T)) (S₁ T) f i
    have hPeNe (i : Fin 3) : (Pe e i).1 ≠ (Pe e i).2.1 := by
      fin_cases i
      · exact (hUpper₂ (-T)).ne
      · exact (show -T < T by linarith only [hTpos]).ne
      · exact (hUpper₂ T).ne'
    have hQfNe (i : Fin 3) : (Qf f i).1 ≠ (Qf f i).2.1 := by
      fin_cases i
      · exact (hUpper₁ (-T)).ne
      · exact (show -T < T by linarith only [hTpos]).ne
      · exact (hUpper₁ T).ne'
    exact (if e then Γ.upper.conjugate else Γ.upper).regular_piece_products_integrable_of_whole
      (if f then Δ.upper.conjugate else Δ.upper) hAc hcd hdB hAC hCD hDB (Pe e) (Qf f)
      hPe hQf hPeNe hQfNe (hPePath e) (hQfPath f) Kold (hSigned e f)
  have hOldLines := W.full_radial_real_bounds
  have hNewLines := Cnew.radial_real_window
  have hPhysicalEq (e f : Bool) (i j : Fin 3) (p : ℝ) (hp : p ∈ uIcc (Pphys i).1 (Pphys i).2.1)
      (q : ℝ) (hq : q ∈ uIcc (Qphys j).1 (Qphys j).2.1) :
      Kold ((Pe e i).2.2.path p) ((Qf f j).2.2.path q)=
        Knew ((Pe e i).2.2.path p) ((Qf f j).2.2.path q) := by
    have hPold := dysonCappedPhysicalPieces_real_window S₂ hDiff₂ hVel₂ hTpos.le
      (fun r hr => (hOldLines r hr).2) i p hp
    have hQold := dysonCappedPhysicalPieces_real_window S₁ hDiff₁ hVel₁ hTpos.le
      (fun r hr => (hOldLines r hr).1) j q hq
    have hPnew := dysonCappedPhysicalPieces_real_window S₂ hDiff₂ hVel₂ hTpos.le
      (fun r hr => (hNewLines r hr).1) i p hp
    have hQnew := dysonCappedPhysicalPieces_real_window S₁ hDiff₁ hVel₁ hTpos.le
      (fun r hr => (hNewLines r hr).2) j q hq
    have hPre : ((Pe e i).2.2.path p).re=((Pphys i).2.2.path p).re := by cases e <;> rfl
    have hQre : ((Qf f j).2.2.path q).re=((Qphys j).2.2.path q).re := by cases f <;> rfl
    exact dysonNormalizedFullResidueKernel_eq_of_interior_lines x GA GB t a b dR dL cR cL _ _
      (hPre ▸ hPold) (hQre ▸ hQold) (hPre ▸ hPnew) (hQre ▸ hQnew)
  have hPhysicalNew (e f : Bool) : ∀ i j : Fin 3,IntegrableOn
      (dysonNativeProductKernel (Pe e i).2.2 (Qf f j).2.2 Knew)
      (uIcc (Pphys i).1 (Pphys i).2.1 ×ˢ uIcc (Qphys j).1 (Qphys j).2.1) (volume.prod volume) := by
    intro i j
    exact (Pe e i).2.2.product_integrable_congr_of_eq_on_paths (Qf f j).2.2 Kold Knew
      (hPhysicalEq e f i j) (hPhysicalOld e f i j)
  have hNew (e f : Bool) := Cnew.physical_product_integrable_integral_nine hTpos hUpper₂ hUpper₁ Knew e f (hPhysicalNew e f)
  have hOldNine (e f : Bool) := dyson_capped_native_integral_eq_nine_physical_pieces
    (if e then Γ.upper.conjugate else Γ.upper) (if f then Δ.upper.conjugate else Δ.upper)
    hAc hcd hdB hAC hCD hDB S₂ S₁ hDiff₂ hVel₂ hDiff₁ hVel₁
    (by linarith only [hTpos]) (by linarith only [hTpos])
    (S₂ (-T)) (S₂ T) (S₁ (-T)) (S₁ T) (hUpper₂ _) (hUpper₂ _) (hUpper₁ _) (hUpper₁ _) e f
    (hPePath e) (hQfPath f) Kold (hPhysicalOld e f)
  have hIntegralEq (e f : Bool) :
      (if e then Cnew.first.upper.conjugate else Cnew.first.upper).integral (fun z =>
        (if f then Cnew.second.upper.conjugate else Cnew.second.upper).integral (Knew z))=
      (if e then Γ.upper.conjugate else Γ.upper).integral (fun z =>
        (if f then Δ.upper.conjugate else Δ.upper).integral (Kold z)) := by
    rw [(hNew e f).2,(hOldNine e f).2]
    apply Finset.sum_congr rfl
    intro i hi
    exact ((Pe e i.1).2.2.integral_integral_congr_of_eq_on_paths (Qf f i.2).2.2
      Kold Knew (hPhysicalEq e f i.1 i.2)).symm
  refine ⟨fun e f => (hNew e f).1,?_⟩
  have hKnew : ∀ z w,Knew (conj z) (conj w)=conj (Knew z w) :=
    dysonNormalizedFullResidueKernel_conj x GA GB hEvenA hEvenB t a b cR cL
  have hNewReal := Cnew.first.integral_integral_eq_two_real_sectors_of_upper_product_integrable
    (Cnew.first_splits.1.trans (Cnew.first_splits.2.1.trans Cnew.first_splits.2.2)).le
    (Cnew.second_splits.1.trans (Cnew.second_splits.2.1.trans Cnew.second_splits.2.2)).le
    Cnew.second Cnew.first_reflection Cnew.second_reflection Knew hKnew (hNew false false).1 (hNew false true).1
  have hOldReal := Γ.integral_integral_eq_two_real_sectors_of_upper_product_integrable
    (hAc.trans (hcd.trans hdB)).le (hAC.trans (hCD.trans hDB)).le Δ hΓ hΔ Kold hKold hUU hUL
  have hWhole : Cnew.first.integral (fun z => Cnew.second.integral (Knew z))=
      Γ.integral (fun z => Δ.integral (Kold z)) := by
    rw [hNewReal,hOldReal,Cnew.second_reflection,hΔ]
    have h00 := hIntegralEq false false
    have h01 := hIntegralEq false true
    simp only [Bool.false_eq_true,if_false,if_true] at h00 h01
    rw [h00,h01]
  rw [hWhole]
  exact hBound

theorem eventually_dyson_capped_combined_covariance_original_residue_bound {m : ℕ}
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
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    ∀ᶠ T : ℝ in atTop,∀ cL cR : ℝ,
      ∀ C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T S₂ S₁ hDiff₂ hVel₂ hDiff₁ hVel₁,
      (∀ e f : Bool,Integrable
        (dysonNativeProductKernel (if e then C.first.upper.conjugate else C.first.upper)
          (if f then C.second.upper.conjugate else C.second.upper)
          (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL))
        ((volume.restrict (Ioc (S₂ (-T)).re (S₂ T).re)).prod
          (volume.restrict (Ioc (S₁ (-T)).re (S₁ T).re)))) ∧
      |(C.first.integral (fun z => C.second.integral
        (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z))).re| ≤
          ‖((2*Real.pi*I:ℂ)^2*(t:ℂ)^2)‖*(1000000000000000000*(Real.log P)^4) := by
  intro a b
  have hSrc := eventually_dyson_capped_combined_covariance_residue_bound x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₂
    hPhase₁ hPhase₂ GA GB hBA hBB hGA hGB hRight₁ hLeft₁ hZero₁ hGASaddle hGBSaddle hOwnCut₁ hOwnCut₂
    hCenters hVel₁ hOrder hVel₂ hRight₂ hLeft₂ hEvenA hEvenB
  filter_upwards [hSrc] with T hData cL cR C
  obtain ⟨hI,hB⟩ := hData cL cR C
  refine ⟨C.original_residue_products_integrable_of_normalized hI,?_⟩
  rw [C.original_residue_integral_eq_normalized]
  let c : ℂ := (2*Real.pi*I:ℂ)^2*(t:ℂ)^2
  have hc : c.im=0 := by simp [c,Complex.mul_im,Complex.mul_re,pow_two]
  change |(c*C.first.integral (fun z => C.second.integral
    (dysonNormalizedFullResidueKernel x GA GB t a b cR cL z))).re| ≤ _
  rw [Complex.mul_re,hc,zero_mul,sub_zero,abs_mul]
  exact mul_le_mul (Complex.abs_re_le_norm c) hB (abs_nonneg _) (norm_nonneg c)

end
end AggarwalHuang
