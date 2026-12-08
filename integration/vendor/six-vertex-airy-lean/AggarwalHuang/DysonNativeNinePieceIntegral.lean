import AggarwalHuang.ThreePieceRectangleIntegral
import AggarwalHuang.DysonNativeIntegrablePieces

/-! # Exact nine-piece native contour products from the genuine joint piece integrals -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

def dysonNativeProductKernel {a b A B : ℝ} (U : DysonContourArc a b) (V : DysonContourArc A B)
    (F : ℂ → ℂ → ℂ) (p : ℝ×ℝ) : ℂ := U.velocity p.1*V.velocity p.2*F (U.path p.1) (V.path p.2)

theorem DysonContourArc.double_integral_eq_product {a b A B : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc A B) (hab : a ≤ b) (hAB : A ≤ B)
    (F : ℂ → ℂ → ℂ) (hI : Integrable (dysonNativeProductKernel U V F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc A B)))) :
    U.integral (fun z => V.integral (F z))=
      ∫ p,dysonNativeProductKernel U V F p ∂(volume.restrict (Ioc a b)).prod (volume.restrict (Ioc A B)) := by
  simp only [DysonContourArc.integral,intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hAB]
  rw [integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards [] with r
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with s
  dsimp only [dysonNativeProductKernel]
  ring

theorem DysonContourArc.ae_path_velocity_eq_of_piece {a b l u : ℝ}
    (U : DysonContourArc a b) (P : DysonContourArc l u)
    (hal : a ≤ l) (hlu : l ≤ u) (hub : u ≤ b)
    (hP : EqOn P.path U.path (Icc l u)) :
    ∀ᵐ q ∂(volume : Measure ℝ).restrict (Ioc l u),
      U.path q=P.path q ∧ U.velocity q=P.velocity q := by
  have hNo : ∀ᵐ q : ℝ ∂volume,q ≠ u := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hNo] with q hq hNe
  have hD := (U.subarc hal hlu hub).velocity_eq_of_path_eqOn P hP ⟨hq.1,lt_of_le_of_ne hq.2 hNe⟩
  exact ⟨(hP ⟨hq.1.le,hq.2⟩).symm,hD.symm⟩

theorem threePieceInterval_bounds {a c d b : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (i : Fin 3) : a ≤ threePieceIntervalLower a c d i ∧
      threePieceIntervalLower a c d i ≤ threePieceIntervalUpper c d b i ∧
      threePieceIntervalUpper c d b i ≤ b := by
  fin_cases i
  · exact ⟨le_rfl,hac,hcd.trans hdb⟩
  · exact ⟨hac,hcd,hdb⟩
  · exact ⟨hac.trans hcd,hdb,le_rfl⟩

theorem DysonContourArc.product_integrable_integral_eq_nine_pieces {a c d b A C D B : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc A B)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hAC : A ≤ C) (hCD : C ≤ D) (hDB : D ≤ B)
    (P : ∀ i : Fin 3,DysonContourArc (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i))
    (Q : ∀ i : Fin 3,DysonContourArc (threePieceIntervalLower A C D i) (threePieceIntervalUpper C D B i))
    (hP : ∀ i,EqOn (P i).path U.path (Icc (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i)))
    (hQ : ∀ i,EqOn (Q i).path V.path (Icc (threePieceIntervalLower A C D i) (threePieceIntervalUpper C D B i)))
    (F : ℂ → ℂ → ℂ)
    (hI : ∀ i j,Integrable (dysonNativeProductKernel (P i) (Q j) F)
      ((threePieceIntervalMeasure a c d b i).prod (threePieceIntervalMeasure A C D B j))) :
    Integrable (dysonNativeProductKernel U V F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc A B))) ∧
      U.integral (fun z => V.integral (F z))=
        ∑ i : Fin 3×Fin 3,(P i.1).integral (fun z => (Q i.2).integral (F z)) ∧
      (∫ p,‖dysonNativeProductKernel U V F p‖ ∂(volume.restrict (Ioc a b)).prod (volume.restrict (Ioc A B)))=
        ∑ i : Fin 3×Fin 3,∫ p,‖dysonNativeProductKernel (P i.1) (Q i.2) F p‖
          ∂(threePieceIntervalMeasure a c d b i.1).prod (threePieceIntervalMeasure A C D B i.2) := by
  have hPair (i : Fin 3×Fin 3) : dysonNativeProductKernel U V F =ᵐ[
      (threePieceIntervalMeasure a c d b i.1).prod (threePieceIntervalMeasure A C D B i.2)]
      dysonNativeProductKernel (P i.1) (Q i.2) F := by
    have hPi := threePieceInterval_bounds hac hcd hdb i.1
    have hQi := threePieceInterval_bounds hAC hCD hDB i.2
    have hAE₁ := U.ae_path_velocity_eq_of_piece (P i.1) hPi.1 hPi.2.1 hPi.2.2 (hP i.1)
    have hAE₂ := V.ae_path_velocity_eq_of_piece (Q i.2) hQi.1 hQi.2.1 hQi.2.2 (hQ i.2)
    have hAE₁' : ∀ᵐ p : ℝ×ℝ ∂(threePieceIntervalMeasure a c d b i.1).prod (threePieceIntervalMeasure A C D B i.2),
        U.path p.1=(P i.1).path p.1 ∧ U.velocity p.1=(P i.1).velocity p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hAE₁
    have hAE₂' : ∀ᵐ p : ℝ×ℝ ∂(threePieceIntervalMeasure a c d b i.1).prod (threePieceIntervalMeasure A C D B i.2),
        V.path p.2=(Q i.2).path p.2 ∧ V.velocity p.2=(Q i.2).velocity p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hAE₂
    filter_upwards [hAE₁',hAE₂'] with p hp hq
    simp only [dysonNativeProductKernel,hp.1,hp.2,hq.1,hq.2]
  obtain ⟨hTotal,hIntegral,hNorm⟩ := integrable_integral_eq_nine_interval_pieces hac hcd hdb hAC hCD hDB
    (dysonNativeProductKernel U V F) (fun i => dysonNativeProductKernel (P i.1) (Q i.2) F)
    (fun i => hI i.1 i.2) hPair
  refine ⟨hTotal,?_,hNorm⟩
  rw [U.double_integral_eq_product V (hac.trans (hcd.trans hdb)) (hAC.trans (hCD.trans hDB)) F hTotal,hIntegral]
  apply Finset.sum_congr rfl
  intro i _
  exact ((P i.1).double_integral_eq_product (Q i.2)
    (threePieceInterval_bounds hac hcd hdb i.1).2.1 (threePieceInterval_bounds hAC hCD hDB i.2).2.1 F (hI i.1 i.2)).symm

end
end AggarwalHuang
