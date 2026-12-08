import AHPortCompat
import SixVertexJams.BrownianBridgeEndpoint

/-!
# Gaussian regression at an intermediate time

For two independent Gaussian increments, the total increment and the
centered deviation from the chord are independent. The result is
coordinatewise and hence applies to the real Hermitian coordinates.
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian
open scoped NNReal

noncomputable section

def gaussianEndpointRegression (s t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((t/(s+t))*p.1-(s/(s+t))*p.2,p.1+p.2)

theorem continuous_gaussianEndpointRegression (s t : ℝ) :
    Continuous (gaussianEndpointRegression s t) := by
  unfold gaussianEndpointRegression
  fun_prop

theorem gaussianReal_map_endpointRegression {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ((gaussianReal 0 s.toNNReal).prod (gaussianReal 0 t.toNNReal)).map
      (gaussianEndpointRegression s t) =
    (gaussianReal 0 (s*t/(s+t)).toNNReal).prod (gaussianReal 0 (s+t).toNNReal) := by
  let μ := (gaussianReal 0 s.toNNReal).prod (gaussianReal 0 t.toNNReal)
  let ν := (gaussianReal 0 (s*t/(s+t)).toNNReal).prod (gaussianReal 0 (s+t).toNNReal)
  let G := gaussianEndpointRegression s t
  have hG : Measurable G := (continuous_gaussianEndpointRegression s t).measurable
  haveI : IsProbabilityMeasure (μ.map G) := Measure.isProbabilityMeasure_map hG.aemeasurable
  haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  change μ.map G = ν
  apply Measure.ext_of_charFunDual
  funext L
  let a := L (1,0)
  let b := L (0,1)
  let d := t/(s+t)
  let e := s/(s+t)
  have hL : (L : ℝ × ℝ → ℝ) = fun x => a*x.1+b*x.2 := by
    funext x
    have hx : x = x.1 • ((1,0):ℝ × ℝ)+x.2 • ((0,1):ℝ × ℝ) := by
      apply Prod.ext <;> simp
    calc
      L x = L (x.1 • ((1,0):ℝ × ℝ)+x.2 • ((0,1):ℝ × ℝ)) := congrArg L hx
      _ = _ := by simp only [map_add,map_smul,smul_eq_mul,a,b]; ring
  have hComp : (fun x : ℝ × ℝ => a*x.1+b*x.2) ∘ G =
      fun x => (a*d+b)*x.1+(-a*e+b)*x.2 := by
    funext x
    dsimp only [Function.comp_apply,G,gaussianEndpointRegression,d,e]
    ring
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,hL]
  have hLin : Measurable (fun x : ℝ × ℝ => a*x.1+b*x.2) := by fun_prop
  rw [Measure.map_map hLin hG,hComp]
  dsimp only [μ,ν]
  rw [gaussianReal_prod_map_linear,gaussianReal_prod_map_linear]
  simp only [mul_zero,add_zero]
  congr 1
  apply congrArg (gaussianReal 0)
  apply NNReal.eq
  push_cast
  rw [Real.coe_toNNReal _ (sq_nonneg _),Real.coe_toNNReal _ (sq_nonneg _),
    Real.coe_toNNReal _ (sq_nonneg _),Real.coe_toNNReal _ (sq_nonneg _),
    Real.coe_toNNReal _ hs.le,Real.coe_toNNReal _ ht.le,Real.coe_toNNReal _ (add_pos hs ht).le,
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg hs.le ht.le) (add_pos hs ht).le)]
  dsimp only [d,e]
  field_simp [(add_pos hs ht).ne']
  ring

def gaussianCoordinateMeasure (ι : Type*) [Fintype ι] (s : ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 s.toNNReal

instance {ι : Type*} [Fintype ι] (s : ℝ) :
    IsProbabilityMeasure (gaussianCoordinateMeasure ι s) := by
  unfold gaussianCoordinateMeasure
  infer_instance

def gaussianCoordinateRegression {ι : Type*} (s t : ℝ) (p : (ι → ℝ) × (ι → ℝ)) :
    (ι → ℝ) × (ι → ℝ) :=
  ((t/(s+t)) • p.1-(s/(s+t)) • p.2,p.1+p.2)

theorem continuous_gaussianCoordinateRegression {ι : Type*} (s t : ℝ) :
    Continuous (gaussianCoordinateRegression (ι := ι) s t) := by
  unfold gaussianCoordinateRegression
  fun_prop

theorem gaussianCoordinateMeasure_map_endpointRegression (ι : Type*) [Fintype ι]
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ((gaussianCoordinateMeasure ι s).prod (gaussianCoordinateMeasure ι t)).map
      (gaussianCoordinateRegression s t) =
    (gaussianCoordinateMeasure ι (s*t/(s+t))).prod (gaussianCoordinateMeasure ι (s+t)) := by
  let G := gaussianCoordinateRegression (ι := ι) s t
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
  let H (p : ι → ℝ × ℝ) (i : ι) := gaussianEndpointRegression s t (p i)
  have hH : Measurable H := Measurable.of_eval fun i =>
    (continuous_gaussianEndpointRegression s t).measurable.comp (measurable_pi_apply i)
  have hG : G = ((e : _ → _) ∘ H) ∘ e.symm := by
    funext p
    apply Prod.ext <;> rfl
  have hIn := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun _ => gaussianReal 0 s.toNNReal) (fun _ => gaussianReal 0 t.toNNReal)).symm.map_eq
  have hOut := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun _ => gaussianReal 0 (s*t/(s+t)).toNNReal)
    (fun _ => gaussianReal 0 (s+t).toNNReal)).map_eq
  change ((gaussianCoordinateMeasure ι s).prod (gaussianCoordinateMeasure ι t)).map G = _
  rw [hG,← Measure.map_map (e.measurable.comp hH) e.symm.measurable]
  change (((Measure.pi fun _ : ι => gaussianReal 0 s.toNNReal).prod
    (Measure.pi fun _ : ι => gaussianReal 0 t.toNNReal)).map e.symm).map (e ∘ H) = _
  rw [hIn,← Measure.map_map e.measurable hH]
  change ((Measure.pi fun _ : ι => (gaussianReal 0 s.toNNReal).prod
    (gaussianReal 0 t.toNNReal)).map (fun p i => gaussianEndpointRegression s t (p i))).map e = _
  rw [Measure.pi_map_pi (f := fun _ => gaussianEndpointRegression s t) (fun _ =>
    (continuous_gaussianEndpointRegression s t).measurable.aemeasurable)]
  simp_rw [gaussianReal_map_endpointRegression hs ht]
  exact hOut

end

end AggarwalHuang
