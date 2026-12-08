import SixVertexJams.BrownianBridge
import SixVertexJams.DyadicBrownianJointLaw

/-!
# Independence of bridge linear tests and the endpoint

A finite linear test of the centered bridge has zero covariance with
the Brownian endpoint. The joint Gaussian law is computed using the
extra endpoint as one further coordinate.
-/

namespace SixVertexJams.Brownian

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

noncomputable section

theorem gaussianReal_prod_map_linear (p q : ℝ) (v w : ℝ≥0) (c d : ℝ) :
    ((gaussianReal p v).prod (gaussianReal q w)).map (fun x : ℝ × ℝ => c * x.1 + d * x.2) =
      gaussianReal (c * p + d * q) ((c ^ 2).toNNReal * v + (d ^ 2).toNNReal * w) := by
  let X : ℝ × ℝ → ℝ := fun x => c * x.1
  let Y : ℝ × ℝ → ℝ := fun x => d * x.2
  let μ := (gaussianReal p v).prod (gaussianReal q w)
  have hI : IndepFun Prod.fst Prod.snd μ := by
    apply (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable).2
    simp [μ]
  have hM (a : ℝ) : Measurable (fun x : ℝ => a * x) := measurable_const.mul measurable_id
  have hind : IndepFun X Y μ := hI.comp (hM c) (hM d)
  have hx : μ.map X = gaussianReal (c * p) ((c ^ 2).toNNReal * v) := by
    change μ.map ((fun z => c * z) ∘ Prod.fst) = _
    dsimp only [μ]
    rw [← Measure.map_map (hM c) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      gaussianReal_map_const_mul]
    apply congrArg (gaussianReal _)
    apply congrArg (fun z : ℝ≥0 => z * _)
    apply NNReal.eq
    exact (Real.coe_toNNReal _ (sq_nonneg _)).symm
  have hy : μ.map Y = gaussianReal (d * q) ((d ^ 2).toNNReal * w) := by
    change μ.map ((fun z => d * z) ∘ Prod.snd) = _
    dsimp only [μ]
    rw [← Measure.map_map (hM d) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      gaussianReal_map_const_mul]
    apply congrArg (gaussianReal _)
    apply congrArg (fun z : ℝ≥0 => z * _)
    apply NNReal.eq
    exact (Real.coe_toNNReal _ (sq_nonneg _)).symm
  exact gaussianReal_add_gaussianReal_of_indepFun hind
    ⟨((hM c).comp measurable_fst).aemeasurable, hx⟩
    ⟨((hM d).comp measurable_snd).aemeasurable, hy⟩

private theorem prodRealMeasure_ext_of_linear {μ ν : Measure (ℝ × ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ c d : ℝ, μ.map (fun x => c * x.1 + d * x.2) = ν.map (fun x => c * x.1 + d * x.2)) :
    μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  have hL : (L : ℝ × ℝ → ℝ) = fun x => L (1, 0) * x.1 + L (0, 1) * x.2 := by
    funext x
    have he : x = x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) := by
      apply Prod.ext <;> simp
    calc
      L x = L (x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ)) := congrArg L he
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]; ring
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, hL, h]

def bridgeTestVariance {ι : Type*} [Fintype ι] (t : ι → UnitTime) (a : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (a i * a j) * (min (t i : ℝ) (t j : ℝ) - (t i : ℝ) * (t j : ℝ))

theorem bridgeTestVariance_nonneg {ι : Type*} [Fintype ι] (t : ι → UnitTime) (a : ι → ℝ) :
    0 ≤ bridgeTestVariance t a := by
  unfold bridgeTestVariance
  rw [← bridge_covariance_eq_extended]
  exact brownianCovariance_nonneg _ _

def linearBridgeTest {ι : Type*} [Fintype ι] (t : ι → UnitTime) (a : ι → ℝ) (f : UnitPath) : ℝ :=
  ∑ i, a i * bridgeFromBrownian f (t i)

theorem continuous_linearBridgeTest {ι : Type*} [Fintype ι]
    (t : ι → UnitTime) (a : ι → ℝ) : Continuous (linearBridgeTest t a) := by
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    ((continuous_eval_const (x := t i)).comp continuous_bridgeFromBrownian)

private theorem covariance_append_endpoint {ι : Type*} [Fintype ι]
    (t : ι → UnitTime) (a : ι → ℝ) (c : ℝ) :
    (∑ i : Option ι, ∑ j : Option ι,
      (i.elim c a * j.elim c a) * min (bridgeEvalTimes t i : ℝ) (bridgeEvalTimes t j : ℝ)) =
      c ^ 2 + 2 * c * (∑ i, a i * (t i : ℝ)) +
        ∑ i, ∑ j, (a i * a j) * min (t i : ℝ) (t j : ℝ) := by
  let S : ℝ := ∑ j, a j * (t j : ℝ)
  let K := fun i j => (a i * a j) * min (t i : ℝ) (t j : ℝ)
  simp only [Fintype.sum_option, bridgeEvalTimes, Option.elim_none, Option.elim_some,
    unitTimeOne, min_self, mul_one, min_eq_right (t _).property.2, min_eq_left (t _).property.2]
  change c * c + (∑ j, (c * a j) * (t j : ℝ)) +
      (∑ i, ((a i * c) * (t i : ℝ) + ∑ j, K i j)) =
    c ^ 2 + 2 * c * S + ∑ i, ∑ j, K i j
  have h₁ : (∑ j, (c * a j) * (t j : ℝ)) = c * S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h₂ : (∑ j, (a j * c) * (t j : ℝ)) = c * S := by
    rw [← h₁]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [Finset.sum_add_distrib, h₁, h₂]
  ring

theorem bridge_variance_sub_time_square {ι : Type*} [Fintype ι]
    (t : ι → UnitTime) (a : ι → ℝ) :
    bridgeTestVariance t a = (∑ i, ∑ j, (a i * a j) * min (t i : ℝ) (t j : ℝ)) -
      (∑ i, a i * (t i : ℝ)) ^ 2 := by
  unfold bridgeTestVariance
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- A centered bridge linear test and the Brownian endpoint are jointly
independent Gaussians. -/
theorem brownianBridgeTest_endpoint_joint_law {ι : Type*} [Fintype ι]
    (t : ι → UnitTime) (a : ι → ℝ) :
    brownianUnitMeasure.map (fun f => (linearBridgeTest t a f, f unitTimeOne)) =
      (gaussianReal 0 (bridgeTestVariance t a).toNNReal).prod (gaussianReal 0 1) := by
  let H : UnitPath → ℝ × ℝ := fun f => (linearBridgeTest t a f, f unitTimeOne)
  have hmH : Measurable H := (continuous_linearBridgeTest t a).measurable.prodMk
    (continuous_eval_const (x := unitTimeOne)).measurable
  haveI : IsProbabilityMeasure (brownianUnitMeasure.map H) :=
    Measure.isProbabilityMeasure_map hmH.aemeasurable
  change brownianUnitMeasure.map H = _
  apply prodRealMeasure_ext_of_linear
  intro c d
  let S : ℝ := ∑ i, a i * (t i : ℝ)
  let A : ι → ℝ := fun i => c * a i
  let z := d - c * S
  have hLin : (fun x : ℝ × ℝ => c * x.1 + d * x.2) ∘ H = fun f =>
      ∑ i : Option ι, i.elim z A * f (bridgeEvalTimes t i) := by
    funext f
    dsimp only [Function.comp_apply, H, linearBridgeTest]
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, bridgeEvalTimes, bridgeFromBrownian_apply]
    have ht : (∑ i, a i * ((t i : ℝ) * f unitTimeOne)) = S * f unitTimeOne := by
      dsimp only [S]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have ha : (∑ i, A i * f (t i)) = c * ∑ i, a i * f (t i) := by
      dsimp only [A]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    simp_rw [mul_sub, Finset.sum_sub_distrib, ht, ha, z]
    ring
  have hM : Measurable (fun x : ℝ × ℝ => c * x.1 + d * x.2) := by fun_prop
  rw [Measure.map_map hM hmH, hLin, brownianUnitMeasure_linearCombination_gaussian,
    covariance_append_endpoint, gaussianReal_prod_map_linear, mul_zero, mul_zero, add_zero]
  have hA : (∑ j, A j * (t j : ℝ)) = c * S := by
    dsimp only [A, S]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hCov : (∑ i, ∑ j, (A i * A j) * min (t i : ℝ) (t j : ℝ)) =
      c ^ 2 * ∑ i, ∑ j, (a i * a j) * min (t i : ℝ) (t j : ℝ) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [A]
    ring
  rw [hA, hCov]
  congr 1
  apply NNReal.eq
  have hcoe : z ^ 2 + 2 * z * (c * S) +
      c ^ 2 * ∑ i, ∑ j, (a i * a j) * min (t i : ℝ) (t j : ℝ) =
    c ^ 2 * bridgeTestVariance t a + d ^ 2 := by
    rw [bridge_variance_sub_time_square]
    dsimp only [z, S]
    ring
  rw [hcoe]
  simp only [mul_one, Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_add, NNReal.coe_mul,
    Real.coe_toNNReal _ (bridgeTestVariance_nonneg t a),
    Real.coe_toNNReal _ (add_nonneg (mul_nonneg (sq_nonneg c) (bridgeTestVariance_nonneg t a)) (sq_nonneg d))]

end

end SixVertexJams.Brownian
