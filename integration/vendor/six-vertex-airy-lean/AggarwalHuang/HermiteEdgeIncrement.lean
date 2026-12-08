import AggarwalHuang.AiryTopRankConvergence
import AggarwalHuang.GaussianRotationIncrement
import AggarwalHuang.HermitianStandardizedPair
import AggarwalHuang.HermitianDyadicModulus

/-!
# Uniform eighth moments at the Hermite edge

The ordered eigenvalue is a 1-Lipschitz function of isotropic
Hermitian coordinates. The edge spatial and time scales cancel in
the Gaussian rotation increment estimate.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped NNReal Matrix.Norms.L2Operator

noncomputable section

private def hermitianEigenvalueCoordinate {n : ℕ} (i : Fin n)
    (z : EuclideanSpace ℝ (HermitianCoordinate n)) : ℝ :=
  finiteIncreasingEigenvalues (hermitianOfCoordinates (WithLp.ofLp z)) i

private theorem hermitianEigenvalueCoordinate_lipschitz {n : ℕ} (i : Fin n) :
    LipschitzWith 1 (hermitianEigenvalueCoordinate i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let A := hermitianOfCoordinates (WithLp.ofLp x)
  let B := hermitianOfCoordinates (WithLp.ofLp y)
  have hsub : A.val-B.val = (hermitianOfCoordinates (WithLp.ofLp (x-y))).val := by
    apply sub_eq_of_eq_add
    rw [← hermitianOfCoordinates_add]
    have h : WithLp.ofLp (x-y) + WithLp.ofLp y = WithLp.ofLp x := by
      funext j
      exact sub_add_cancel (x j) (y j)
    rw [h]
  rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]
  change |sortedEigenvalues A ((finCongr (Fintype.card_fin n)).symm i).rev -
      sortedEigenvalues B ((finCongr (Fintype.card_fin n)).symm i).rev| ≤ ‖x-y‖
  refine (sortedEigenvalues_abs_sub_le_opNorm A B _).trans ?_
  rw [hsub,EuclideanSpace.norm_eq]
  simpa only [Real.norm_eq_abs,sq_abs] using hermitianOfCoordinates_opNorm_le (WithLp.ofLp (x-y))

private theorem hermitianBridge_sample_standardized {n : ℕ} (t : UnitTime)
    (f : HermitianBridgeDrivers n) (i : Fin n) :
    observeStationaryDysonBridge t (hermitianBridgeFamilySample f) i =
      hermitianEigenvalueCoordinate i (standardizedHermitianCoordinates t f) := by
  change (bridgeStationaryScale t)⁻¹*observeBridgeFamily t (hermitianBridgeFamilySample f) i =
    finiteIncreasingEigenvalues (hermitianOfCoordinates
      ((bridgeStationaryScale t)⁻¹ • hermitianBridgeCoordinateAt f t)) i
  have h : 0 ≤ (bridgeStationaryScale t)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [observeBridgeFamily_hermitianBridgeFamilySample,hermitianBridgeAt_eq_hermitianOfCoordinates,
    finiteIncreasingEigenvalues_hermitianOfCoordinates_smul h]
  rfl

private theorem hermiteEdgeUnspace_inv_sq_mul_step {n : ℕ} (hn : 0 < n) :
    ((n:ℝ)^(-(1/6:ℝ)))⁻¹^2 * hermiteEdgeStep n = 1 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Real.rpow_neg h.le,inv_inv,← Real.rpow_mul_natCast h.le]
  unfold hermiteEdgeStep
  rw [← Real.rpow_add h]
  norm_num

def hermiteEdgeEighthMomentConstant : ℝ :=
  (Real.pi^2/2)^4 * standardGaussianMoment 8

theorem hermiteEdgeEighthMomentConstant_nonneg : 0 ≤ hermiteEdgeEighthMomentConstant :=
  mul_nonneg (by positivity) (standardGaussianMoment_nonneg _)

private theorem integral_softEdgeTopRank_sub_eighth_le_of_le (n k : ℕ) (j : Fin k)
    {s t : ℝ} (hst : s ≤ t) :
    Integrable (fun x : BridgeFamily n => (softEdgeTopRankObservation n t k x j -
      softEdgeTopRankObservation n s k x j)^8) (hermitianBridgeFamilyMeasure n) ∧
    (∫ x : BridgeFamily n, (softEdgeTopRankObservation n t k x j -
      softEdgeTopRankObservation n s k x j)^8 ∂hermitianBridgeFamilyMeasure n) ≤
      hermiteEdgeEighthMomentConstant*(t-s)^4 := by
  by_cases hj : j.val < n
  swap
  · simp only [softEdgeTopRankObservation,dif_neg hj,sub_self,zero_pow (by decide : (8:ℕ) ≠ 0),
      integral_zero]
    exact ⟨integrable_zero _ _ _,mul_nonneg hermiteEdgeEighthMomentConstant_nonneg (by positivity)⟩
  let i : Fin n := Fin.rev ⟨j.val,hj⟩
  have hn : 0 < n := (Nat.zero_le j.val).trans_lt hj
  let m := hermiteEdgeStep n
  let a := bridgeUnitTimeOfStationary (s*m)
  let b := bridgeUnitTimeOfStationary (t*m)
  let θ := Real.arccos (Real.exp (-((t-s)*m)))
  let D := hermitianEigenvalueCoordinate i
  let α := ((n:ℝ)^(-(1/6:ℝ)))⁻¹
  let γ := standardGaussianEuclidean (HermitianCoordinate n)
  let O (f : HermitianBridgeDrivers n) :=
    (standardizedHermitianCoordinates a f,standardizedHermitianCoordinates b f)
  let G (z : EuclideanSpace ℝ (HermitianCoordinate n) × EuclideanSpace ℝ (HermitianCoordinate n)) :=
    (D z.2-D z.1)^8
  have hm : 0 < m := hermiteEdgeStep_pos hn
  have ha := bridgeUnitTimeOfStationary_interior (s*m)
  have hb := bridgeUnitTimeOfStationary_interior (t*m)
  have hAB : a ≤ b := strictMono_bridgeUnitTimeOfStationary.monotone
    (mul_le_mul_of_nonneg_right hst hm.le)
  have hρ : bridgeStationaryCorrelation a b = Real.exp (-((t-s)*m)) := by
    rw [bridgeStationaryCorrelation_eq_exp ha hb]
    simp only [bridgeStationaryTime_bridgeUnitTimeOfStationary,sub_mul]
  have hCos : Real.cos θ = bridgeStationaryCorrelation a b := by
    rw [hρ]
    apply Real.cos_arccos
    · linarith only [Real.exp_pos (-((t-s)*m))]
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hst) hm.le))
  have hSin : Real.sin θ = Real.sqrt (1-(bridgeStationaryCorrelation a b)^2) := by
    rw [← hCos]
    exact Real.sin_eq_sqrt_one_sub_cos_sq (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hPair := hermitianBridge_map_standardized_pair (n := n) hAB ha hb hCos hSin
  have hO : Measurable O :=
    ((continuous_standardizedHermitianCoordinates a).prodMk
      (continuous_standardizedHermitianCoordinates b)).measurable
  have hD : Continuous D := (hermitianEigenvalueCoordinate_lipschitz i).continuous
  have hG : Continuous G := ((hD.comp continuous_snd).sub (hD.comp continuous_fst)).pow _
  have hR : Measurable (fun z : EuclideanSpace ℝ (HermitianCoordinate n) ×
      EuclideanSpace ℝ (HermitianCoordinate n) => (z.1,(gaussianPairRotation θ z).1)) :=
    (continuous_fst.prodMk (continuous_fst.comp (continuous_gaussianPairRotation θ))).measurable
  have hEq : (∫ z, G (O z) ∂hermitianBridgeDriverMeasure n) =
      ∫ z, (D (gaussianPairRotation θ z).1-D z.1)^8 ∂γ.prod γ := by
    rw [← integral_map hO.aemeasurable hG.aestronglyMeasurable]
    change (hermitianBridgeDriverMeasure n).map O = _ at hPair
    rw [hPair,integral_map hR.aemeasurable hG.aestronglyMeasurable]
  have hZ : ∀ f : HermitianBridgeDrivers n, (softEdgeTopRankObservation n t k (hermitianBridgeFamilySample f) j -
      softEdgeTopRankObservation n s k (hermitianBridgeFamilySample f) j)^8 =
        α^8*G (O f) := by
    intro f
    simp only [softEdgeTopRankObservation,dif_pos hj]
    change (hermiteEdgeUnspace n (observeStationaryDysonBridge b (hermitianBridgeFamilySample f) i) -
      hermiteEdgeUnspace n (observeStationaryDysonBridge a (hermitianBridgeFamilySample f) i))^8 = _
    rw [hermitianBridge_sample_standardized,hermitianBridge_sample_standardized]
    change (α*(D (O f).2-2*Real.sqrt n)-α*(D (O f).1-2*Real.sqrt n))^8 = α^8*(D (O f).2-D (O f).1)^8
    rw [← mul_sub,sub_sub_sub_cancel_right,mul_pow]
  have hObs (u : ℝ) : Measurable (fun x => softEdgeTopRankObservation n u k x j) :=
    (measurable_pi_apply j).comp (measurable_softEdgeTopRankObservation n u k)
  have hIO : Integrable (fun z => G (O z)) (hermitianBridgeDriverMeasure n) := by
    apply (integrable_map_measure hG.aestronglyMeasurable hO.aemeasurable).mp
    change (hermitianBridgeDriverMeasure n).map O = _ at hPair
    rw [hPair]
    exact (integrable_map_measure hG.aestronglyMeasurable hR.aemeasurable).mpr
      (integrable_gaussianRotation_sub_pow (hermitianEigenvalueCoordinate_lipschitz i) 8 θ)
  refine ⟨?_,?_⟩
  · rw [hermitianBridgeFamilyMeasure]
    apply (integrable_map_measure (((hObs t).sub (hObs s)).pow_const 8).aestronglyMeasurable
      continuous_hermitianBridgeFamilySample.measurable.aemeasurable).mpr
    exact (hIO.const_mul (α^8)).congr (ae_of_all _ fun z => (hZ z).symm)
  have hF : Measurable (fun p => (softEdgeTopRankObservation n t k p j -
      softEdgeTopRankObservation n s k p j)^8) := ((hObs t).sub (hObs s)).pow_const 8
  rw [hermitianBridgeFamilyMeasure,
    integral_map continuous_hermitianBridgeFamilySample.measurable.aemeasurable hF.aestronglyMeasurable]
  simp_rw [hZ]
  rw [integral_const_mul,hEq]
  have hTh : θ^2 ≤ (Real.pi^2/2)*((t-s)*m) :=
    arccos_exp_neg_sq_le (mul_nonneg (sub_nonneg.mpr hst) hm.le)
  have hSc : α^2*m = 1 := hermiteEdgeUnspace_inv_sq_mul_step hn
  have hM := integral_gaussianRotation_sub_pow_le (hermitianEigenvalueCoordinate_lipschitz i)
    (show Even (8:ℕ) by decide) θ
  calc
    _ ≤ α^8*(θ^8*standardGaussianMoment 8) := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = (α^2)^4*(θ^2)^4*standardGaussianMoment 8 := by ring
    _ ≤ (α^2)^4*((Real.pi^2/2)*((t-s)*m))^4*standardGaussianMoment 8 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hTh 4) (by positivity))
        (standardGaussianMoment_nonneg 8)
    _ = (α^2*m)^4*((Real.pi^2/2)^4*standardGaussianMoment 8)*(t-s)^4 := by ring
    _ = _ := by simp [hSc,hermiteEdgeEighthMomentConstant]

/-- Uniform in matrix size, rank and times after the soft-edge scaling. -/
theorem integral_softEdgeTopRank_sub_eighth (n k : ℕ) (j : Fin k) (s t : ℝ) :
    Integrable (fun x : BridgeFamily n => (softEdgeTopRankObservation n t k x j -
      softEdgeTopRankObservation n s k x j)^8) (hermitianBridgeFamilyMeasure n) ∧
    (∫ x : BridgeFamily n, (softEdgeTopRankObservation n t k x j -
      softEdgeTopRankObservation n s k x j)^8 ∂hermitianBridgeFamilyMeasure n) ≤
      hermiteEdgeEighthMomentConstant*|t-s|^4 := by
  rcases le_or_gt s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact integral_softEdgeTopRank_sub_eighth_le_of_le n k j h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h.le)]
    have hh (x : BridgeFamily n) : (softEdgeTopRankObservation n t k x j -
        softEdgeTopRankObservation n s k x j)^8 =
        (softEdgeTopRankObservation n s k x j-softEdgeTopRankObservation n t k x j)^8 := by ring
    simp_rw [hh]
    exact integral_softEdgeTopRank_sub_eighth_le_of_le n k j h.le

theorem integral_softEdgeTopRank_sub_eighth_le (n k : ℕ) (j : Fin k) (s t : ℝ) :
    (∫ x : BridgeFamily n, (softEdgeTopRankObservation n t k x j -
      softEdgeTopRankObservation n s k x j)^8 ∂hermitianBridgeFamilyMeasure n) ≤
      hermiteEdgeEighthMomentConstant*|t-s|^4 :=
  (integral_softEdgeTopRank_sub_eighth n k j s t).2

end

end AggarwalHuang
