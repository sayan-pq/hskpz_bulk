import AggarwalHuang.DysonBandDescentGraphPhaseData
import AggarwalHuang.DysonDescentColoredDoublePolePhaseTransfer
import AggarwalHuang.DysonSignedGraphResidueAnalyticPointKernel

/-! # Arbitrary genuinely integrable weights on all four true descent sheets -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

def dysonWeightedDescentPhaseIntegrand {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (F : ℂ → ℂ) (low e : Bool) (q : ℝ) : ℂ :=
  let w := positiveCurveExtension (D.sheet low) (stieltjesSpectralPoint u v) q
  dysonConjugateIf e (-(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹)*
    F (dysonConjugateIf e w)

theorem DysonDescentGraphPhaseData.weighted_descent_phase_transfer
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (F : ℂ → ℂ)
    (hI : Integrable (fun y => D.graph.velocity y*F (D.graph.path y))) :
    (∀ low e : Bool,IntegrableOn (dysonWeightedDescentPhaseIntegrand D F low e) (Ioi (0:ℝ))) ∧
    (∫ y,D.graph.velocity y*F (D.graph.path y))=
      (∫ q in Ioi (0:ℝ),dysonWeightedDescentPhaseIntegrand D F false false q)-
      (∫ q in Ioi (0:ℝ),dysonWeightedDescentPhaseIntegrand D F true false q)-
      (∫ q in Ioi (0:ℝ),dysonWeightedDescentPhaseIntegrand D F false true q)+
      (∫ q in Ioi (0:ℝ),dysonWeightedDescentPhaseIntegrand D F true true q) := by
  let s := stieltjesSpectralPoint u v
  let E := dysonGraphEdge t x u v
  let DH := dyson_high_descent_height_data x ht hv hMass D.high D.high_upper D.high_phase D.high_endpoint D.high_height
  let DL := dyson_low_descent_height_data x ht hv hMass D.low D.low_upper D.low_phase D.low_endpoint D.low_mass
  let K := fun (f : ℂ → ℂ) y => D.graph.velocity y*f (D.graph.path y)
  have hPositive (f : ℂ → ℂ) (hf : IntegrableOn (K f) (Ioi (0:ℝ))) :
      IntegrableOn (dysonWeightedDescentPhaseIntegrand D f false false) (Ioi (0:ℝ)) ∧
      IntegrableOn (dysonWeightedDescentPhaseIntegrand D f true false) (Ioi (0:ℝ)) ∧
      (∫ y in Ioi (0:ℝ),K f y)=
        (∫ q in Ioi (0:ℝ),dysonWeightedDescentPhaseIntegrand D f false false q)-
        (∫ q in Ioi (0:ℝ),dysonWeightedDescentPhaseIntegrand D f true false q) := by
    have hHigh := D.graph.integrable_and_integral_positiveHeight_phase D.high DH.1 DH.2.1 D.high_height s
      (fun q => -(deriv (finiteDysonPhase t E x) (positiveCurveExtension D.high s q))⁻¹)
      DH.2.2.2.1 DH.2.2.2.2 D.high_path f
      (hf.mono_set (fun y hy => hv.trans hy))
    have hLow := D.graph.integrable_and_integral_lowerHeight_phase D.low DL.1 DL.2.1 D.low_height s
      (fun q => -(deriv (finiteDysonPhase t E x) (positiveCurveExtension D.low s q))⁻¹)
      DL.2.2.2.1 DL.2.2.2.2 D.low_path f (hf.mono_set (fun _ hy => hy.1))
    refine ⟨hHigh.1,hLow.1,?_⟩
    have hUnion : Ioc (0:ℝ) v ∪ Ioi v=Ioi 0 := by
      ext y
      constructor
      · rintro (hy|hy)
        · exact hy.1
        · exact hv.trans hy
      · intro hy
        by_cases hyv : y ≤ v
        · exact Or.inl ⟨hy,hyv⟩
        · exact Or.inr (lt_of_not_ge hyv)
    have hDisj : Disjoint (Ioc (0:ℝ) v) (Ioi v) :=
      disjoint_left.mpr fun _ h₁ h₂ => h₂.not_ge h₁.2
    have hSplit : (∫ y in Ioi (0:ℝ),K f y)=
        (∫ y in Ioo 0 v,K f y)+(∫ y in Ioi v,K f y) := by
      rw [←hUnion,setIntegral_union hDisj measurableSet_Ioi
        (hf.mono_set (fun _ hy => hy.1)) (hf.mono_set (fun _ hy => hv.trans hy)),integral_Ioc_eq_integral_Ioo]
    rw [hLow.2,hHigh.2] at hSplit
    exact hSplit.trans (by
      simp only [dysonWeightedDescentPhaseIntegrand,DysonDescentGraphPhaseData.sheet,dysonDescentPhaseSheet,
        dysonConjugateIf,Bool.false_eq_true,if_false,if_true,E,s]
      ring)
  let Fstar := fun w : ℂ => conj (F (conj w))
  have hStar : IntegrableOn (K Fstar) (Ioi (0:ℝ)) := by
    have hCI := Complex.conjCLE.toContinuousLinearMap.integrable_comp hI.comp_neg
    apply hCI.neg.integrableOn.congr_fun _ measurableSet_Ioi
    intro y hy
    change -conj (D.graph.velocity (-y)*F (D.graph.path (-y)))=
      D.graph.velocity y*conj (F (conj (D.graph.path y)))
    rw [D.velocity_reflection y hy,D.reflection]
    simp only [map_mul,map_neg,Complex.conj_conj,neg_mul,neg_neg]
  have hPos := hPositive F hI.integrableOn
  have hPosStar := hPositive Fstar hStar
  have hConj (low : Bool) : (fun q => conj (dysonWeightedDescentPhaseIntegrand D Fstar low false q))=
      dysonWeightedDescentPhaseIntegrand D F low true := by
    funext q
    simp only [dysonWeightedDescentPhaseIntegrand,dysonConjugateIf,Bool.false_eq_true,if_false,if_true,
      Fstar,map_mul,Complex.conj_conj]
  have hNeg : (∫ y in Iic (0:ℝ),K F y)= -conj (∫ y in Ioi (0:ℝ),K Fstar y) := by
    calc
      _ = ∫ y in Ioi (0:ℝ),K F (-y) := by
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0 (K F)).symm
      _ = ∫ y in Ioi (0:ℝ),-conj (K Fstar y) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        dsimp only [K,Fstar]
        rw [D.velocity_reflection y hy,D.reflection]
        simp only [map_mul,Complex.conj_conj]
        ring
      _ = _ := by rw [integral_neg,integral_conj]
  refine ⟨?_,?_⟩
  · intro low e
    cases low <;> cases e
    · exact hPos.1
    · rw [←hConj false];exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hPosStar.1
    · exact hPos.2.1
    · rw [←hConj true];exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hPosStar.2.1
  · have hSplit := (integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hI).symm
    rw [compl_Ioi,hNeg,hPos.2.2,hPosStar.2.2] at hSplit
    rw [map_sub,←integral_conj,←integral_conj] at hSplit
    have hCF := congrArg (fun f : ℝ → ℂ => ∫ q in Ioi (0:ℝ),f q) (hConj false)
    have hCT := congrArg (fun f : ℝ → ℂ => ∫ q in Ioi (0:ℝ),f q) (hConj true)
    rw [hCF,hCT] at hSplit
    exact hSplit.trans (by ring)

end
end AggarwalHuang
