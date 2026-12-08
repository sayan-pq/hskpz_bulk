import SixVertexJams.HermitianGaussianCoordinates
import SixVertexJams.BrownianBridgeEndpoint

/-! # Replacing one unit direction of an isotropic Gaussian -/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson SixVertexJams.Brownian
open scoped NNReal

noncomputable section

variable {ι : Type*} [Fintype ι]

def gaussianUnitDirectionRefresh (d : ι → ℝ) (p : (ι → ℝ) × ℝ) : ι → ℝ :=
  fun i => p.1 i - (∑ j, d j * p.1 j) * d i + p.2 * d i

theorem continuous_gaussianUnitDirectionRefresh (d : ι → ℝ) :
    Continuous (gaussianUnitDirectionRefresh d) := by
  unfold gaussianUnitDirectionRefresh
  fun_prop

theorem sum_sq_sub_projection (a d : ι → ℝ) (hd : ∑ i, d i ^ 2 = 1) :
    (∑ i, (a i - (∑ j, a j * d j) * d i)^2) + (∑ j, a j * d j)^2 =
      ∑ i, a i ^ 2 := by
  classical
  let c := ∑ j, a j * d j
  have h (i : ι) : (a i-c*d i)^2 = a i^2-2*c*(a i*d i)+c^2*d i^2 := by ring
  simp_rw [show (∑ j, a j*d j) = c from rfl, h]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,hd]
  change ((∑ i, a i^2)-2*c*c+c^2*1)+c^2 = _
  ring

theorem gaussianPi_prod_map_unitDirectionRefresh (d : ι → ℝ)
    (hd : ∑ i, d i ^ 2 = 1) (v : ℝ≥0) :
    ((Measure.pi fun _ : ι => gaussianReal 0 v).prod (gaussianReal 0 v)).map
      (gaussianUnitDirectionRefresh d) = Measure.pi (fun _ : ι => gaussianReal 0 v) := by
  classical
  let μ := Measure.pi fun _ : ι => gaussianReal 0 v
  let T := gaussianUnitDirectionRefresh d
  have hT : Measurable T := (continuous_gaussianUnitDirectionRefresh d).measurable
  apply finiteRealMeasure_ext_of_linear_combinations
  intro a
  let c := ∑ i, a i*d i
  let b : ι → ℝ := fun i => a i-c*d i
  let L (w z : ι → ℝ) := ∑ i, w i*z i
  have hL (w : ι → ℝ) : Measurable (L w) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have hComp : L a ∘ T = (fun q : ℝ×ℝ => q.1+c*q.2) ∘ Prod.map (L b) id := by
    funext p
    change (∑ i,a i*(p.1 i-(∑ j,d j*p.1 j)*d i+p.2*d i)) =
      (∑ i,(a i-c*d i)*p.1 i)+c*p.2
    simp_rw [mul_add,mul_sub]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ i,a i*((∑ j,d j*p.1 j)*d i)) = (∑ j,d j*p.1 j)*c := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have h2 : (∑ i,a i*(p.2*d i)) = p.2*c := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have h3 : (∑ i,c*d i*p.1 i) = c*(∑ j,d j*p.1 j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1,h2,h3]
    ring
  change ((μ.prod (gaussianReal 0 v)).map T).map (L a) = μ.map (L a)
  rw [Measure.map_map (hL a) hT,hComp,
    ← Measure.map_map (by fun_prop : Measurable (fun q : ℝ×ℝ => q.1+c*q.2))
      ((hL b).prodMap measurable_id),
    ← Measure.map_prod_map μ (gaussianReal 0 v) (hL b) measurable_id]
  rw [Measure.map_id,show μ.map (L b) = _ from map_gaussianPi_linearTest v b,
    show μ.map (L a) = _ from map_gaussianPi_linearTest v a]
  have hLin := gaussianReal_prod_map_linear 0 0 (∑ i,(b i^2).toNNReal*v) v 1 c
  simp only [one_mul] at hLin
  rw [hLin]
  simp only [mul_zero,add_zero]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_sum,Real.coe_toNNReal _ (sq_nonneg _)]
  rw [← Finset.sum_mul,← Finset.sum_mul]
  have hSq := sum_sq_sub_projection a d hd
  change (∑ i,b i^2)+c^2 = ∑ i,a i^2 at hSq
  norm_num only [one_pow,one_mul]
  rw [← add_mul,hSq]

end
end AggarwalHuang
