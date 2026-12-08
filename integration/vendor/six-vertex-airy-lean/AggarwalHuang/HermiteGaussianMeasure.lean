import AggarwalHuang.DysonFiniteDimensionalLaw

/-!
# Gaussian reference measure for the finite Dyson law

Moving the stationary scalar weights into the reference measure
leaves precisely the extended Hermite determinant as the ordered
configuration density.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal NNReal

noncomputable section

theorem measure_pi_withRealDensity {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {f : X → ℝ} (hF : Integrable f μ)
    (hf : ∀ x, 0 ≤ f x) :
    Measure.pi (fun _ : ι => μ.withDensity (fun x => ENNReal.ofReal (f x))) =
      (Measure.pi (fun _ : ι => μ)).withDensity (fun x => ENNReal.ofReal (∏ i, f (x i))) := by
  haveI : IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (f x))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ hf)]
    exact ENNReal.ofReal_lt_top
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod (fun i => hF.restrict (s := s i)))
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => hf (x i)),
    integral_fintype_prod_eq_prod]
  have hI (i : ι) : 0 ≤ ∫ x in s i, f x ∂μ := integral_nonneg hf
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => hI i]
  apply Finset.prod_congr rfl
  intro i _
  rw [withDensity_apply _ (hs i),ofReal_integral_eq_lintegral_ofReal (hF.restrict (s := s i))
    (ae_of_all _ hf)]

private theorem heatDensity_one_nonneg (z : ℝ) : 0 ≤ heatDensity 1 z := by
  unfold heatDensity
  positivity

private theorem integrable_heatDensity_one : Integrable (heatDensity 1) volume := by
  have h : heatDensity 1 = gaussianPDFReal 0 1 := by
    funext x
    rw [heatDensity_eq_gaussianPDFReal (by norm_num : (0:ℝ) ≤ 1),Real.toNNReal_one]
  rw [h]
  exact integrable_gaussianPDFReal _ _

private theorem gaussianReal_zero_one_eq_withDensity_heat :
    gaussianReal 0 1 = (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (heatDensity 1 x)) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  simp_rw [gaussianPDF_def,heatDensity_eq_gaussianPDFReal (by norm_num : (0:ℝ) ≤ 1),Real.toNNReal_one]

/-- The Gaussian reference measure restricted to the increasing chamber. -/
def chamberGaussian (n : ℕ) : Measure (Fin n → ℝ) :=
  (Measure.pi fun _ : Fin n => gaussianReal 0 1).restrict (strictChamber n)

instance chamberGaussian_isFiniteMeasure (n : ℕ) : IsFiniteMeasure (chamberGaussian n) := by
  unfold chamberGaussian
  infer_instance

theorem chamberGaussian_eq_weighted_volume (n : ℕ) :
    chamberGaussian n =
      (chamberVolume n).withDensity (fun x => ENNReal.ofReal (∏ j, heatDensity 1 (x j))) := by
  unfold chamberGaussian chamberVolume
  simp_rw [gaussianReal_zero_one_eq_withDensity_heat]
  rw [measure_pi_withRealDensity volume integrable_heatDensity_one heatDensity_one_nonneg,
    restrict_withDensity (isOpen_strictChamber n).measurableSet]
  rfl

/-- The actual stationary Dyson finite-dimensional law, expressed
directly relative to the product of chamber Gaussian measures. -/
theorem map_hermitianBridge_eq_extendedHermiteGaussian {m n : ℕ} {t : Fin (m+1) → ℝ}
    (ht : StrictMono t) :
    (hermitianBridgeFamilyMeasure n).map (observeStationaryDysonBridgeList t) =
      (Measure.pi fun _ : Fin (m+1) => chamberGaussian n).withDensity
        (fun x => ENNReal.ofReal (multiSliceHermiteMatrix t x).det) := by
  let F (x : Fin n → ℝ) := ∏ j, heatDensity 1 (x j)
  have hI : Integrable F (chamberVolume n) :=
    (Integrable.fintype_prod fun _ : Fin n => integrable_heatDensity_one).restrict
  have hNN (x : Fin n → ℝ) : 0 ≤ F x :=
    Finset.prod_nonneg fun _ _ => heatDensity_one_nonneg _
  rw [map_hermitianBridge_eq_extendedHermiteDensity ht]
  simp_rw [chamberGaussian_eq_weighted_volume]
  rw [measure_pi_withRealDensity (ι := Fin (m+1)) (chamberVolume n) hI hNN]
  have hMeasF : Measurable (fun x : Fin (m+1) → Fin n → ℝ => ENNReal.ofReal (∏ i, F (x i))) := by
    apply ENNReal.measurable_ofReal.comp
    unfold F heatDensity
    fun_prop
  have hMeasD : Measurable (fun x : Fin (m+1) → Fin n → ℝ =>
      ENNReal.ofReal (multiSliceHermiteMatrix t x).det) := by
    apply ENNReal.measurable_ofReal.comp
    unfold multiSliceHermiteMatrix
    simp only [Matrix.det_apply',Matrix.of_apply]
    have h (i j : Fin (m+1) × Fin n) : Measurable (fun x : Fin (m+1) → Fin n → ℝ =>
        extendedHermiteKernel n (t i.1) (x i.1 i.2) (t j.1) (x j.1 j.2)) := by
      unfold extendedHermiteKernel hermiteTimeProjection gaussianHermite mehlerKernel heatDensity
      split <;> fun_prop
    fun_prop
  rw [← withDensity_mul _ hMeasF hMeasD]
  congr 1
  funext x
  exact ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hNN (x i))

end

end AggarwalHuang
