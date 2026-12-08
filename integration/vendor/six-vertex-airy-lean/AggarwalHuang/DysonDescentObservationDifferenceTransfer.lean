import AggarwalHuang.DysonBandDescentGraphPhaseData
import AggarwalHuang.DysonGraphCountObservationDifference
import AggarwalHuang.DysonDescentColoredDoublePolePhaseTransfer

/-! # Observation changes on one fixed actual descent graph -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

def dysonDescentObservationDifferencePhaseIntegrand {n : ℕ} (x : Fin n → ℝ)
    (t b a : ℝ) (W : C(Ioi (0:ℝ),ℂ)) (s z : ℂ) (q : ℝ) : ℂ :=
  let w := positiveCurveExtension W s q;
  -(deriv (finiteDysonPhase t b x) w)⁻¹ *
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w /
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z -
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b w /
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z)/(w-z)^2

theorem dysonDescentObservationDifferencePhaseIntegrand_eq_shift {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (b a : ℝ)
    (W : C(Ioi (0:ℝ),ℂ)) (s z : ℂ) (q : ℝ) (hNodes : ∀ i,z ≠ (x i:ℂ)) :
    let w := positiveCurveExtension W s q
    dysonDescentObservationDifferencePhaseIntegrand x t b a W s z q =
      (-(deriv (finiteDysonPhase t b x) w)⁻¹)*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b w /
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z)*
      (Complex.exp (-(((a-b)/t:ℝ):ℂ)*(w-z))-1)/(w-z)^2 := by
  intro w
  dsimp only [dysonDescentObservationDifferencePhaseIntegrand]
  change -(deriv (finiteDysonPhase t b x) w)⁻¹ *
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w /
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z -
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b w /
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z)/(w-z)^2 = _
  rw [gaussian_ratio_observation_shift x ht a b w z hNodes]
  ring

theorem DysonDescentGraphPhaseData.observation_difference_phase_transfer {m : ℕ}
    {x : Fin (m+1) → ℝ} {t u v : ℝ} {ht : 0 < t} {hv : 0 < v}
    {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (a : ℝ) (z : ℂ)
    (hAvoid : (D.graph.path z.im).re ≠ z.re) :
    let I := fun W z => dysonDescentObservationDifferencePhaseIntegrand x t
      (dysonGraphEdge t x u v) a W (stieltjesSpectralPoint u v) z
    IntegrableOn (I D.high z) (Ioi (0:ℝ)) ∧
      IntegrableOn (I D.low z) (Ioi (0:ℝ)) ∧
      IntegrableOn (I D.high (conj z)) (Ioi (0:ℝ)) ∧
      IntegrableOn (I D.low (conj z)) (Ioi (0:ℝ)) ∧
      dysonGraphCountIntegrand x t a D.graph z-
          dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph z =
        ((∫ q in Ioi (0:ℝ),I D.high z q)-(∫ q in Ioi (0:ℝ),I D.low z q))-
          conj ((∫ q in Ioi (0:ℝ),I D.high (conj z) q)-(∫ q in Ioi (0:ℝ),I D.low (conj z) q)) := by
  intro I
  let b := dysonGraphEdge t x u v
  let F (E : ℝ) := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  let f (p : ℂ) (w : ℂ) := (F a w/F a p-F b w/F b p)/(w-p)^2
  let K (p : ℂ) (y : ℝ) := D.graph.velocity y*f p (D.graph.path y)
  have hAvoidStar : (D.graph.path (conj z).im).re ≠ (conj z).re := by
    simpa only [Complex.conj_im,Complex.conj_re,D.reflection] using hAvoid
  have hK (p : ℂ) (hp : (D.graph.path p.im).re ≠ p.re) : Integrable (K p) := by
    have hJ (E : ℝ) := (D.graph.integrable_gaussian_div_pole D.bounded_re D.velocity_measurable
      D.velocity_bound (dysonStartingPolynomial x) ht E p hp 2).div_const (F E p)
    apply ((hJ a).sub (hJ b)).congr
    exact ae_of_all _ fun y => by dsimp only [Pi.sub_apply,K,f,F];ring
  have hTransfer (p : ℂ) (hp : (D.graph.path p.im).re ≠ p.re) :
      IntegrableOn (I D.high p) (Ioi (0:ℝ)) ∧
      IntegrableOn (I D.low p) (Ioi (0:ℝ)) ∧
      (∫ y in Ioi (0:ℝ),K p y) =
        (∫ q in Ioi (0:ℝ),I D.high p q)-(∫ q in Ioi (0:ℝ),I D.low p q) := by
    let DH := dyson_high_descent_height_data x ht hv hMass D.high D.high_upper D.high_phase D.high_endpoint D.high_height
    let DL := dyson_low_descent_height_data x ht hv hMass D.low D.low_upper D.low_phase D.low_endpoint D.low_mass
    let s := stieltjesSpectralPoint u v
    have hHigh := D.graph.integrable_and_integral_positiveHeight_phase D.high DH.1 DH.2.1 D.high_height s
      (fun q => -(deriv (finiteDysonPhase t b x) (positiveCurveExtension D.high s q))⁻¹)
      DH.2.2.2.1 DH.2.2.2.2 D.high_path (f p) (hK p hp).integrableOn
    have hLow := D.graph.integrable_and_integral_lowerHeight_phase D.low DL.1 DL.2.1 D.low_height s
      (fun q => -(deriv (finiteDysonPhase t b x) (positiveCurveExtension D.low s q))⁻¹)
      DL.2.2.2.1 DL.2.2.2.2 D.low_path (f p) (hK p hp).integrableOn
    have hPoint (W : C(Ioi (0:ℝ),ℂ)) (q : ℝ) :
        -(deriv (finiteDysonPhase t b x) (positiveCurveExtension W s q))⁻¹*f p (positiveCurveExtension W s q)=I W p q := by
      dsimp only [f,F,I,dysonDescentObservationDifferencePhaseIntegrand,b,s]
      ring
    simp only [hPoint] at hHigh hLow
    refine ⟨hHigh.1,hLow.1,?_⟩
    have hSplit := integral_Ioi_zero_eq_low_add_high hv (hK p hp)
    change (∫ y in Ioi (0:ℝ),K p y)=_ at hSplit
    rw [hLow.2,hHigh.2] at hSplit
    exact hSplit.trans (by ring)
  have hPos := hTransfer z hAvoid
  have hStar := hTransfer (conj z) hAvoidStar
  have hNeg : (∫ y in Iic (0:ℝ),K z y) = -conj (∫ y in Ioi (0:ℝ),K (conj z) y) := by
    calc
      _ = ∫ y in Ioi (0:ℝ),K z (-y) := by
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0 (K z)).symm
      _ = ∫ y in Ioi (0:ℝ),-conj (K (conj z) y) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        dsimp only [K,f]
        rw [D.velocity_reflection y hy,D.reflection]
        simp only [F,gaussianInverseHeatIntegrand_dyson_conj,map_mul,map_div₀,map_sub,map_pow,Complex.conj_conj]
        ring
      _ = _ := by rw [integral_neg,integral_conj]
  refine ⟨hPos.1,hPos.2.1,hStar.1,hStar.2.1,?_⟩
  rw [dysonGraphCountIntegrand_eq_integral_gaussian_ratio x ht a D.graph D.bounded_re D.velocity_measurable D.velocity_bound hAvoid,
    dysonGraphCountIntegrand_eq_integral_gaussian_ratio x ht b D.graph D.bounded_re D.velocity_measurable D.velocity_bound hAvoid]
  have hEq : (∫ y,D.graph.velocity y*(F a (D.graph.path y)/F a z)/(D.graph.path y-z)^2)-
      (∫ y,D.graph.velocity y*(F b (D.graph.path y)/F b z)/(D.graph.path y-z)^2) = ∫ y,K z y := by
    have hJ (E : ℝ) : Integrable (fun y => D.graph.velocity y*(F E (D.graph.path y)/F E z)/(D.graph.path y-z)^2) := by
      apply ((D.graph.integrable_gaussian_div_pole D.bounded_re D.velocity_measurable D.velocity_bound
        (dysonStartingPolynomial x) ht E z hAvoid 2).div_const (F E z)).congr
      exact ae_of_all _ fun y => by dsimp only [F];ring
    rw [←integral_sub (hJ a) (hJ b)]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by dsimp only [K,f];ring
  rw [hEq]
  have hSplit := (integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi (hK z hAvoid)).symm
  rw [compl_Ioi,hNeg,hPos.2.2,hStar.2.2] at hSplit
  exact hSplit.trans (by ring)

end
end AggarwalHuang
