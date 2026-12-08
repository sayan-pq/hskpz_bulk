import AggarwalHuang.DysonDescentTwoPolePhaseTransfer
import AggarwalHuang.GaussianGraphRemainderSplit
import AggarwalHuang.DysonGraphCutLogDerivative
import AggarwalHuang.DysonGraphCountSinglePoleDividedDifference
import AggarwalHuang.DysonSteepPhaseCycle

/-! # The actual derivative single-pole graph integral in four normalized phase pieces -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

def dysonDescentDerivativeSinglePolePhaseIntegrand {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ)
    (W : C(Ioi (0:ℝ),ℂ)) (z : ℂ) (q : ℝ) : ℂ :=
  let w := positiveCurveExtension W (stieltjesSpectralPoint u v) q;
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v);
  -(F w)/(F z*(w-z))

theorem measurable_dysonDescentDerivativeSinglePolePhaseIntegrand {n : ℕ}
    (x : Fin n → ℝ) (t u v : ℝ) (W : C(Ioi (0:ℝ),ℂ)) (z : ℂ) :
    Measurable (dysonDescentDerivativeSinglePolePhaseIntegrand x t u v W z) := by
  have hW := measurable_positiveComplexCurveExtension W (stieltjesSpectralPoint u v)
  have hF := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t
    (dysonGraphEdge t x u v)).continuous.measurable
  unfold dysonDescentDerivativeSinglePolePhaseIntegrand
  fun_prop

theorem dyson_descent_derivative_singlePole_phase_cancellation {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ))
    (hU : ∀ q,0 < (W q).im)
    (hP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (z : ℂ) {q : ℝ} (hq : 0 < q) :
    let E := dysonGraphEdge t x u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    let w := positiveCurveExtension W (stieltjesSpectralPoint u v) q
    (-(deriv (finiteDysonPhase t E x) w)⁻¹)*(deriv F w/(F z*(w-z)))=
      dysonDescentDerivativeSinglePolePhaseIntegrand x t u v W z q := by
  intro E F w
  have hAt : w=W ⟨q,hq⟩ := positiveCurveExtension_of_pos W _ hq
  have hCancel := dyson_phase_velocity_deriv_gaussian_count_cancellation x ht hv hMass
    (by norm_num : (-1:ℝ) ≠ 0) hq (hU ⟨q,hq⟩)
    (by simpa only [neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hP ⟨q,hq⟩)
  have hCancel' : (-(deriv (finiteDysonPhase t E x) w)⁻¹)*deriv F w= -F w := by
    rw [hAt]
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] using hCancel
  change (-(deriv (finiteDysonPhase t E x) w)⁻¹)*(deriv F w/(F z*(w-z)))= -(F w)/(F z*(w-z))
  rw [←hCancel']
  ring

theorem dyson_descent_derivative_singlePole_phase_transfer {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (WH WL : C(Ioi (0:ℝ),ℂ))
    (hHU : ∀ q, 0 < (WH q).im)
    (hHP : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (WH q) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hHE : Tendsto WH (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hHHeight : Tendsto (fun q => (WH q).im) atTop atTop)
    (hLU : ∀ q, 0 < (WL q).im)
    (hLP : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (WL q) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hLE : Tendsto WL (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hLJ : ∀ q, t⁻¹ < dysonHeightMass x (WL q).re (WL q).im)
    (hLHeight : Tendsto (fun q => (WL q).im) atTop (𝓝 0))
    (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y, |(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y, ‖G.velocity y‖ ≤ M)
    (hReflect : ∀ y, G.path (-y) = conj (G.path y))
    (hVelReflect : ∀ y, 0 < y → G.velocity (-y) = -conj (G.velocity y))
    (z : ℂ) (hAvoid : (G.path z.im).re ≠ z.re) :
    let DH := dyson_high_descent_height_data x ht hv hMass WH hHU hHP hHE hHHeight
    let DL := dyson_low_descent_height_data x ht hv hMass WL hLU hLP hLE hLJ
    let s := stieltjesSpectralPoint u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    EqOn G.path (positiveHeightCurvePath WH DH.1 DH.2.1 hHHeight s) (Ioi v) →
    EqOn G.path (lowerHeightCurvePath WL DL.1 DL.2.1 hLHeight s) (Ioo 0 v) →
    Integrable (fun y => G.velocity y*(deriv F (G.path y)/(G.path y-z))) ∧
    IntegrableOn (dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WH z) (Ioi (0:ℝ)) ∧
    IntegrableOn (dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WL z) (Ioi (0:ℝ)) ∧
    IntegrableOn (dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WH (conj z)) (Ioi (0:ℝ)) ∧
    IntegrableOn (dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WL (conj z)) (Ioi (0:ℝ)) ∧
    (F z)⁻¹*(∫ y,G.velocity y*(deriv F (G.path y)/(G.path y-z)))=
      ((∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WH z q)-
        (∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WL z q))-
      conj ((∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WH (conj z) q)-
        (∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WL (conj z) q)) := by
  intro DH DL s F hHighPath hLowPath
  let E := dysonGraphEdge t x u v
  let K (p : ℂ) (y : ℝ) := G.velocity y*(deriv F (G.path y)/(F p*(G.path y-p)))
  have hTransfer (p : ℂ) (hI : Integrable (K p)) :
      IntegrableOn (dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WH p) (Ioi (0:ℝ)) ∧
      IntegrableOn (dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WL p) (Ioi (0:ℝ)) ∧
      (∫ y in Ioi (0:ℝ),K p y)=
        (∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WH p q)-
          (∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WL p q) := by
    let f := fun w : ℂ => deriv F w/(F p*(w-p))
    have hHigh := G.integrable_and_integral_positiveHeight_phase WH DH.1 DH.2.1 hHHeight s
      (fun q => -(deriv (finiteDysonPhase t E x) (positiveCurveExtension WH s q))⁻¹)
      DH.2.2.2.1 DH.2.2.2.2 hHighPath f hI.integrableOn
    have hLow := G.integrable_and_integral_lowerHeight_phase WL DL.1 DL.2.1 hLHeight s
      (fun q => -(deriv (finiteDysonPhase t E x) (positiveCurveExtension WL s q))⁻¹)
      DL.2.2.2.1 DL.2.2.2.2 hLowPath f hI.integrableOn
    have hEqH : (fun q => (-(deriv (finiteDysonPhase t E x) (positiveCurveExtension WH s q))⁻¹)*
        f (positiveCurveExtension WH s q))=ᵐ[volume.restrict (Ioi (0:ℝ))]
          dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WH p :=
      (ae_restrict_mem measurableSet_Ioi).mono fun q hq =>
        dyson_descent_derivative_singlePole_phase_cancellation x ht hv hMass WH hHU hHP p hq
    have hEqL : (fun q => (-(deriv (finiteDysonPhase t E x) (positiveCurveExtension WL s q))⁻¹)*
        f (positiveCurveExtension WL s q))=ᵐ[volume.restrict (Ioi (0:ℝ))]
          dysonDescentDerivativeSinglePolePhaseIntegrand x t u v WL p :=
      (ae_restrict_mem measurableSet_Ioi).mono fun q hq =>
        dyson_descent_derivative_singlePole_phase_cancellation x ht hv hMass WL hLU hLP p hq
    have hHighEq := hHigh.2.trans (integral_congr_ae hEqH)
    have hLowEq := hLow.2.trans (congrArg Neg.neg (integral_congr_ae hEqL))
    refine ⟨hHigh.1.congr hEqH,hLow.1.congr hEqL,?_⟩
    have hSplit := integral_Ioi_zero_eq_low_add_high hv hI
    change (∫ y in Ioi (0:ℝ),K p y)=_ at hSplit
    rw [hLowEq,hHighEq] at hSplit
    exact hSplit.trans (by ring)
  have hIraw (p : ℂ) (hp : (G.path p.im).re ≠ p.re) :
      Integrable (fun y => G.velocity y*(deriv F (G.path y)/(G.path y-p))) :=
    G.integrable_gaussian_deriv_singlePole hBound hVel hM (dysonStartingPolynomial x) ht E p hp
  have hIK (p : ℂ) (hp : (G.path p.im).re ≠ p.re) : Integrable (K p) := by
    have h := (hIraw p hp).const_mul (F p)⁻¹
    convert h using 1
    funext y
    dsimp only [K]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hAvoidStar : (G.path (conj z).im).re ≠ (conj z).re := by
    simpa only [Complex.conj_im,Complex.conj_re,hReflect] using hAvoid
  have hI := hIK z hAvoid
  have hIStar := hIK (conj z) hAvoidStar
  have hPos := hTransfer z hI
  have hPosStar := hTransfer (conj z) hIStar
  have hNeg : (∫ y in Iic (0:ℝ),K z y)= -conj (∫ y in Ioi (0:ℝ),K (conj z) y) := by
    calc
      _ = ∫ y in Ioi (0:ℝ),K z (-y) := by
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0 (K z)).symm
      _ = ∫ y in Ioi (0:ℝ),-conj (K (conj z) y) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        dsimp only [K]
        rw [hVelReflect y hy,hReflect,show deriv F (conj (G.path y))=conj (deriv F (G.path y)) from
          deriv_gaussianInverseHeatIntegrand_dyson_conj_all x t E (G.path y)]
        have hFConj : F (conj z)=conj (F z) := gaussianInverseHeatIntegrand_dyson_conj x t E z
        rw [hFConj]
        simp only [map_mul,map_div₀,map_sub,Complex.conj_conj]
        ring
      _ = _ := by rw [integral_neg,integral_conj]
  have hNormalized : (F z)⁻¹*(∫ y,G.velocity y*(deriv F (G.path y)/(G.path y-z)))=∫ y,K z y := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by dsimp only [K];simp only [div_eq_mul_inv,mul_inv_rev];ring
  refine ⟨hIraw z hAvoid,hPos.1,hPos.2.1,hPosStar.1,hPosStar.2.1,?_⟩
  rw [hNormalized]
  have hSplit := (integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hI).symm
  rw [compl_Ioi,hNeg,hPos.2.2,hPosStar.2.2] at hSplit
  exact hSplit.trans (by ring)

end
end AggarwalHuang
