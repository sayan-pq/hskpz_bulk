import AHPortCompat
import SixVertexJams.HermitianGaussianCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rotation of a pair of standard Gaussian coordinate vectors

A two-dimensional rotation acts identically on every coordinate.
Gaussianity and the sum of squares of each projected coefficient
give invariance of the pair.
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson

noncomputable section

def gaussianPairRotation {E : Type*} [Add E] [SMul ℝ E] (θ : ℝ) (p : E × E) : E × E :=
  (Real.cos θ • p.1 + Real.sin θ • p.2, (-Real.sin θ) • p.1 + Real.cos θ • p.2)

theorem continuous_gaussianPairRotation {E : Type*} [TopologicalSpace E] [Add E]
    [SMul ℝ E] [ContinuousAdd E] [ContinuousConstSMul ℝ E] (θ : ℝ) :
    Continuous (gaussianPairRotation (E := E) θ) :=
  ((continuous_fst.const_smul _).add (continuous_snd.const_smul _)).prodMk
    ((continuous_fst.const_smul _).add (continuous_snd.const_smul _))

@[simp]
theorem gaussianPairRotation_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (p : E × E) :
    gaussianPairRotation 0 p = p := by
  simp [gaussianPairRotation]

theorem gaussianPairRotation_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s t : ℝ) (p : E × E) :
    gaussianPairRotation (s+t) p = gaussianPairRotation t (gaussianPairRotation s p) := by
  apply Prod.ext
  · simp only [gaussianPairRotation,Real.cos_add,Real.sin_add,smul_add,smul_smul,add_smul,sub_smul]
    module
  · simp only [gaussianPairRotation,Real.cos_add,Real.sin_add,smul_add,smul_smul,add_smul,sub_smul,neg_smul]
    module

private def gaussianCoordinates (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

private theorem gaussianCoordinates_sum_rotation {ι : Type*} [Fintype ι] (θ : ℝ) :
    let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)
    (gaussianCoordinates (ι ⊕ ι)).map (e.symm ∘ gaussianPairRotation θ ∘ e) =
      gaussianCoordinates (ι ⊕ ι) := by
  classical
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)
  let μ := gaussianCoordinates (ι ⊕ ι)
  let R := e.symm ∘ gaussianPairRotation θ ∘ e
  have hR : Measurable R :=
    e.symm.measurable.comp ((continuous_gaussianPairRotation θ).measurable.comp e.measurable)
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ι ⊕ ι => gaussianReal 0 1))
  letI : IsProbabilityMeasure (μ.map R) := Measure.isProbabilityMeasure_map hR.aemeasurable
  change μ.map R = μ
  apply finiteRealMeasure_ext_of_linear_combinations
  intro a
  let c := Real.cos θ
  let s := Real.sin θ
  let b : ι ⊕ ι → ℝ := Sum.elim
    (fun i => c*a (.inl i)-s*a (.inr i)) (fun i => s*a (.inl i)+c*a (.inr i))
  let L (w : ι ⊕ ι → ℝ) (x : ι ⊕ ι → ℝ) := ∑ i, w i*x i
  have hL : Measurable (L a) := Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.mul (measurable_pi_apply i)
  have hRot : L a ∘ R = L b := by
    funext x
    unfold L
    rw [Function.comp_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change a (.inl i)*(c*x (.inl i)+s*x (.inr i)) +
        a (.inr i)*(-s*x (.inl i)+c*x (.inr i)) =
      (c*a (.inl i)-s*a (.inr i))*x (.inl i)+(s*a (.inl i)+c*a (.inr i))*x (.inr i)
    ring
  have hVar : (∑ i, (b i^2).toNNReal * 1) = ∑ i, (a i^2).toNNReal * 1 := by
    apply NNReal.eq
    simp only [mul_one,NNReal.coe_sum,Real.coe_toNNReal _ (sq_nonneg _)]
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (c*a (.inl i)-s*a (.inr i))^2+(s*a (.inl i)+c*a (.inr i))^2 =
      a (.inl i)^2+a (.inr i)^2
    have hUnit : c^2+s^2 = 1 := by
      simpa only [add_comm] using Real.sin_sq_add_cos_sq θ
    linear_combination (a (.inl i)^2+a (.inr i)^2)*hUnit
  change (μ.map R).map (L a) = μ.map (L a)
  rw [Measure.map_map hL hR,hRot,show μ.map (L b) = _ from map_gaussianPi_linearTest 1 b,
    show μ.map (L a) = _ from map_gaussianPi_linearTest 1 a,hVar]

theorem measurePreserving_gaussianPairRotation {ι : Type*} [Fintype ι] (θ : ℝ) :
    MeasurePreserving (gaussianPairRotation (E := ι → ℝ) θ)
      ((gaussianCoordinates ι).prod (gaussianCoordinates ι))
      ((gaussianCoordinates ι).prod (gaussianCoordinates ι)) := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)
  let R := gaussianPairRotation (E := ι → ℝ) θ
  let μ := (gaussianCoordinates ι).prod (gaussianCoordinates ι)
  let ν := gaussianCoordinates (ι ⊕ ι)
  have hR : Measurable R := (continuous_gaussianPairRotation θ).measurable
  refine ⟨hR,?_⟩
  have hP : MeasurePreserving e ν μ := measurePreserving_sumPiEquivProdPi
    (fun _ : ι ⊕ ι => gaussianReal 0 1)
  change μ.map R = μ
  have h := congrArg (fun η : Measure (ι ⊕ ι → ℝ) => η.map e)
    (gaussianCoordinates_sum_rotation (ι := ι) θ)
  change (ν.map (e.symm ∘ R ∘ e)).map e = ν.map e at h
  rw [Measure.map_map e.measurable (e.symm.measurable.comp (hR.comp e.measurable))] at h
  have hComp : e ∘ (e.symm ∘ R ∘ e) = R ∘ e := by funext x; simp
  rw [hComp,← Measure.map_map hR e.measurable,hP.map_eq] at h
  exact h

end

end AggarwalHuang
