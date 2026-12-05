module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # The common mean of finitely many Gaussian coordinates -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace HalfSpaceKPZ

/-- The empirical mean of a nonempty finite Gaussian vector. -/
@[expose] def gaussianVectorMean (m : ℕ) (x : Fin (m+1) → ℝ) : ℝ :=
  (∑ i, x i)/((m:ℝ)+1)

theorem continuous_gaussianVectorMean (m : ℕ) : Continuous (gaussianVectorMean m) := by
  unfold gaussianVectorMean
  fun_prop

theorem gaussianVectorMean_centered (m : ℕ) (x : Fin (m+1) → ℝ) :
    gaussianVectorMean m (fun i ↦ x i-gaussianVectorMean m x) = 0 := by
  unfold gaussianVectorMean
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

/-- Centering each coordinate by the common mean makes the residual vector
independent of the mean. The mean has the variance of one coordinate divided
by the number of coordinates. -/
theorem map_gaussianReal_pi_centered_mean (m : ℕ) (v : ℝ≥0) :
    let μ := Measure.pi (fun _ : Fin (m+1) ↦ gaussianReal 0 v)
    let D (x : Fin (m+1) → ℝ) := fun i ↦ x i-gaussianVectorMean m x
    μ.map (fun x ↦ (D x,gaussianVectorMean m x)) =
      (μ.map D).prod (gaussianReal 0 (v/((m:ℝ≥0)+1))) := by
  classical
  intro μ D
  let ι := Fin (m+1)
  let U := ι → ℝ
  let N := (m:ℝ)+1
  let X (i : ι) (x : U) := x i
  let S := gaussianVectorMean m
  have hN : 0 < N := by dsimp [N]; positivity
  have hX (i : ι) : HasLaw (X i) (gaussianReal 0 v) μ :=
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 v) i).hasLaw
  have hI : iIndepFun X μ := iIndepFun_pi (X := fun _ : ι ↦ id) (fun _ ↦ aemeasurable_id)
  have hG : HasGaussianLaw (id : U → U) μ := hI.hasGaussianLaw fun i ↦ (hX i).hasGaussianLaw
  let L : U →L[ℝ] ℝ := N⁻¹ • ∑ i : ι, ContinuousLinearMap.proj (R := ℝ) i
  have hL (x : U) : L x = S x := by
    simp [L,S,gaussianVectorMean,N,div_eq_mul_inv]
    change ((m:ℝ)+1)⁻¹ * (∑ i : ι, x i) = _
    exact mul_comm _ _
  let K : U →L[ℝ] U := ContinuousLinearMap.pi fun i : ι ↦ ContinuousLinearMap.proj (R := ℝ) i-L
  have hK (x : U) : K x = D x := by
    funext i
    change x i-L x = x i-S x
    rw [hL]
  have hS : HasGaussianLaw S μ := by simpa only [Function.comp_def,id_eq,hL] using hG.map L
  have mS : Measurable S := funext hL ▸ L.continuous.measurable
  have mD : Measurable D := funext hK ▸ K.continuous.measurable
  have hLp (i : ι) := (hX i).hasGaussianLaw.memLp_two
  have hCovX (i j : ι) : covariance (X i) (X j) μ = if i = j then (v:ℝ) else 0 := by
    by_cases hij : i = j
    · subst j
      rw [covariance_self (hX i).aemeasurable,← variance_id_map (hX i).aemeasurable,(hX i).map_eq,
        variance_id_gaussianReal]
      simp
    · rw [ite_eq_right hij]
      exact (hI.indepFun hij).covariance_eq_zero (hLp i) (hLp j)
  have hSdef (x : U) : S x = N⁻¹ * ∑ i : ι, X i x := by
    unfold S gaussianVectorMean N
    rw [div_eq_mul_inv,mul_comm]
  have hCovSX (i : ι) : covariance S (X i) μ = (v:ℝ)/N := by
    simp_rw [show S = (fun x ↦ N⁻¹ * ∑ j : ι, X j x) from funext hSdef]
    rw [covariance_const_mul_left,covariance_fun_sum_left hLp (hLp i)]
    simp only [hCovX,Finset.sum_ite_eq',Finset.mem_univ,ite_true,div_eq_mul_inv,mul_comm]
  have hCovS : covariance S S μ = (v:ℝ)/N := by
    conv_lhs => arg 2; rw [show S = (fun x ↦ N⁻¹ * ∑ j : ι, X j x) from funext hSdef]
    rw [covariance_const_mul_right,covariance_fun_sum_right hLp hS.memLp_two]
    have hCard : (Fintype.card ι:ℝ) = N := by simp [ι,N]
    simp only [hCovSX,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hCard]
    rw [← mul_assoc,inv_mul_cancel₀ hN.ne',one_mul]
  have hMean : ∫ x, S x ∂μ = 0 := by
    simp_rw [hSdef]
    rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ (hX i).hasGaussianLaw.integrable)]
    have hMeanX (i : ι) : ∫ x, X i x ∂μ = 0 := by
      calc
        _ = ∫ x : ℝ, x ∂μ.map (X i) :=
          (integral_map (hX i).aemeasurable aestronglyMeasurable_id).symm
        _ = 0 := by rw [(hX i).map_eq,integral_id_gaussianReal]
    rw [show (∑ i : ι, ∫ x, X i x ∂μ) = 0 by simp only [hMeanX,Finset.sum_const_zero],mul_zero]
  have hMeanLaw : μ.map S = gaussianReal 0 (v/((m:ℝ≥0)+1)) := by
    rw [hS.map_eq_gaussianReal,hMean,← covariance_self mS.aemeasurable,hCovS]
    congr 1
    apply NNReal.eq
    calc
      _ = (v:ℝ)/N := Real.coe_toNNReal _ (div_nonneg v.property hN.le)
      _ = _ := by simp [N]
  let S' (x : U) (_ : Unit) := S x
  let L' : U →L[ℝ] (Unit → ℝ) := ContinuousLinearMap.pi (fun _ ↦ L)
  have hJoint : HasGaussianLaw (fun x ↦ (D x,S' x)) μ := by
    have hL' (x : U) : L' x = S' x := funext fun _ ↦ hL x
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.prod_apply,hK,hL'] using hG.map (K.prod L')
  have hDS : IndepFun D S μ := by
    have hI' : IndepFun D S' μ := hJoint.indepFun_of_covariance_eval (fun i _ ↦ by
      rw [covariance_comm]
      change covariance S (fun x ↦ X i x-S x) μ = 0
      rw [covariance_fun_sub_right hS.memLp_two (hLp i) hS.memLp_two,hCovSX,hCovS,sub_self])
    exact hI'.comp measurable_id (measurable_pi_apply ())
  exact (hDS.map_prod_eq_prod_map_map mD.aemeasurable mS.aemeasurable).trans
    (congrArg ((μ.map D).prod) hMeanLaw)

end HalfSpaceKPZ
