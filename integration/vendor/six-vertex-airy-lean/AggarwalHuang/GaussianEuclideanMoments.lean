import AHPortCompat
import AggarwalHuang.GaussianCoordinateRotation
import SixVertexJams.GaussianHeatDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Standard Gaussian moments in Euclidean spaces

A scalar continuous linear functional of the standard Euclidean
Gaussian is a centered real Gaussian with its squared operator norm
as variance.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped NNReal ENNReal InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι]

private def euclideanMeasurableEquiv (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ ι ≃ᵐ (ι → ℝ) where
  toEquiv := WithLp.equiv 2 (ι → ℝ)
  measurable_toFun := (PiLp.continuous_ofLp 2 (fun _ : ι => ℝ)).measurable
  measurable_invFun := (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable

def standardGaussianEuclidean (ι : Type*) [Fintype ι] : Measure (EuclideanSpace ℝ ι) :=
  (Measure.pi fun _ : ι => gaussianReal 0 1).map (WithLp.toLp 2)

instance : IsProbabilityMeasure (standardGaussianEuclidean ι) :=
  Measure.isProbabilityMeasure_map (euclideanMeasurableEquiv ι).symm.measurable.aemeasurable

theorem standardGaussianEuclidean_absolutelyContinuous :
    standardGaussianEuclidean ι ≪ (volume : Measure (EuclideanSpace ℝ ι)) := by
  have hD := gaussianProduct_eq_withDensity_heat (fun _ : ι => (0:ℝ)) zero_lt_one
  simp only [Real.toNNReal_one] at hD
  have hC : (Measure.pi fun _ : ι => gaussianReal 0 1) ≪ (volume : Measure (ι → ℝ)) := by
    rw [hD]
    exact withDensity_absolutelyContinuous _ _
  have h := hC.map (PiLp.volume_preserving_toLp (ι := ι)).measurable
  rw [(PiLp.volume_preserving_toLp (ι := ι)).map_eq] at h
  exact h

theorem measurePreserving_gaussianEuclideanRotation (θ : ℝ) :
    MeasurePreserving (gaussianPairRotation (E := EuclideanSpace ℝ ι) θ)
      ((standardGaussianEuclidean ι).prod (standardGaussianEuclidean ι))
      ((standardGaussianEuclidean ι).prod (standardGaussianEuclidean ι)) := by
  let μ := (Measure.pi fun _ : ι => gaussianReal 0 1)
  let f : (ι → ℝ) → EuclideanSpace ℝ ι := WithLp.toLp 2
  have hf : Measurable f := (euclideanMeasurableEquiv ι).symm.measurable
  let R := gaussianPairRotation (E := EuclideanSpace ℝ ι) θ
  let S := gaussianPairRotation (E := ι → ℝ) θ
  have hR : Measurable R := (continuous_gaussianPairRotation θ).measurable
  have hS : MeasurePreserving S (μ.prod μ) (μ.prod μ) :=
    measurePreserving_gaussianPairRotation θ
  refine ⟨hR,?_⟩
  change ((μ.map f).prod (μ.map f)).map R = (μ.map f).prod (μ.map f)
  rw [Measure.map_prod_map μ μ hf hf,Measure.map_map hR (hf.prodMap hf)]
  have hComp : R ∘ Prod.map f f = Prod.map f f ∘ S := rfl
  rw [hComp,← Measure.map_map (hf.prodMap hf) hS.measurable,hS.map_eq]

private theorem map_standardGaussianEuclidean_coord (i : ι) :
    (standardGaussianEuclidean ι).map (fun x => x i) = gaussianReal 0 1 := by
  have hM : Measurable (fun x : EuclideanSpace ℝ ι => x i) :=
    (measurable_pi_apply i).comp (euclideanMeasurableEquiv ι).measurable
  have hP : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (euclideanMeasurableEquiv ι).symm.measurable
  unfold standardGaussianEuclidean
  rw [Measure.map_map hM hP]
  exact (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).map_eq

theorem memLp_id_standardGaussianEuclidean (p : ℝ≥0) :
    MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) p (standardGaussianEuclidean ι) := by
  let μ := standardGaussianEuclidean ι
  classical
  let b := EuclideanSpace.basisFun ι ℝ
  have hC (i : ι) : MemLp (fun x : EuclideanSpace ℝ ι => ‖x i‖) p μ := by
    have hP : MeasurePreserving (fun x : EuclideanSpace ℝ ι => x i) μ (gaussianReal 0 1) :=
      ⟨(measurable_pi_apply i).comp (euclideanMeasurableEquiv ι).measurable,
        map_standardGaussianEuclidean_coord i⟩
    exact ((memLp_id_gaussianReal p).comp_measurePreserving hP).norm
  apply (memLp_finsetSum' Finset.univ fun i _ => hC i).mono'
    continuous_id.aestronglyMeasurable
  filter_upwards with x
  simp only [id_eq,Finset.sum_apply]
  nth_rw 1 [← b.sum_repr x]
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_smul,b.norm_eq_one,mul_one]
  rfl

private theorem linearTest_eq_coordinateSum (L : EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ ι) :
    L x = ∑ i, L (EuclideanSpace.basisFun ι ℝ i)*x i := by
  nth_rw 1 [← (EuclideanSpace.basisFun ι ℝ).sum_repr x]
  simp only [map_sum,map_smul,EuclideanSpace.basisFun_repr,smul_eq_mul,mul_comm]

private theorem sqrt_sum_sq_linearTest (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    Real.sqrt (∑ i, L (EuclideanSpace.basisFun ι ℝ i)^2) = ‖L‖ := by
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => L (EuclideanSpace.basisFun ι ℝ i))
  have hN : ‖y‖ = Real.sqrt (∑ i, L (EuclideanSpace.basisFun ι ℝ i)^2) := by
    rw [EuclideanSpace.norm_eq]
    simp only [y,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
  have hLy : L y = ‖y‖^2 := by
    rw [linearTest_eq_coordinateSum,EuclideanSpace.norm_sq_eq]
    simp only [y,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
    simp only [pow_two]
  rw [← hN]
  apply le_antisymm
  · obtain h | h := eq_or_lt_of_le (norm_nonneg y)
    · rw [← h]
      exact norm_nonneg _
    · have hb := L.le_opNorm y
      rw [hLy,Real.norm_of_nonneg (sq_nonneg _),pow_two] at hb
      exact le_of_mul_le_mul_right hb h
  · refine L.opNorm_le_bound (norm_nonneg y) fun x => ?_
    have hE : ⟪y,x⟫_ℝ = L x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct,linearTest_eq_coordinateSum]
      simp [y,dotProduct,mul_comm]
    rw [← hE]
    exact norm_inner_le_norm _ _

theorem map_standardGaussianEuclidean_linearTest (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    (standardGaussianEuclidean ι).map L = gaussianReal 0 (‖L‖₊^2) := by
  let a (i : ι) := L (EuclideanSpace.basisFun ι ℝ i)
  have hP : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (euclideanMeasurableEquiv ι).symm.measurable
  unfold standardGaussianEuclidean
  rw [Measure.map_map L.continuous.measurable hP]
  have h : (L : EuclideanSpace ℝ ι → ℝ) ∘ WithLp.toLp 2 =
      (fun x : ι → ℝ => ∑ i, a i*x i) :=
    funext fun x => linearTest_eq_coordinateSum L (WithLp.toLp 2 x)
  rw [h,map_gaussianPi_linearTest]
  congr 1
  apply NNReal.eq
  simp only [mul_one,NNReal.coe_sum,Real.coe_toNNReal _ (sq_nonneg _),NNReal.coe_pow,coe_nnnorm]
  rw [← sqrt_sum_sq_linearTest L,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

def standardGaussianMoment (p : ℕ) : ℝ := ∫ x, ‖x‖^p ∂gaussianReal 0 1

theorem standardGaussianMoment_nonneg (p : ℕ) : 0 ≤ standardGaussianMoment p :=
  integral_nonneg fun _ => by positivity

theorem integral_standardGaussianEuclidean_linearTest_norm_pow
    (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) (p : ℕ) :
    (∫ x, ‖L x‖^p ∂standardGaussianEuclidean ι) = ‖L‖^p*standardGaussianMoment p := by
  have hPow : Continuous (fun x : ℝ => ‖x‖ ^ p) := by fun_prop
  rw [← integral_map (f := fun x : ℝ => ‖x‖ ^ p) L.continuous.measurable.aemeasurable
    hPow.aestronglyMeasurable, map_standardGaussianEuclidean_linearTest]
  have hS := gaussianReal_map_const_mul (μ := (0:ℝ)) (v := (1:ℝ≥0)) ‖L‖
  rw [mul_zero,mul_one] at hS
  change (gaussianReal 0 1).map (fun x => ‖L‖*x) = gaussianReal 0 (‖L‖₊^2) at hS
  have hM : Measurable (fun x : ℝ => ‖L‖*x) := by fun_prop
  rw [← hS, integral_map (f := fun x : ℝ => ‖x‖ ^ p) hM.aemeasurable
    hPow.aestronglyMeasurable]
  simp only [norm_mul,Real.norm_of_nonneg (norm_nonneg L),mul_pow,integral_const_mul,
    standardGaussianMoment]

end

end AggarwalHuang
