module

public import HalfSpaceKPZ.Polymer.OUCoordinateObservable
public import HalfSpaceKPZ.Probability.GaussianMoment

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # The infinitesimal absolute moments under the positive Gaussian majorant -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped Topology ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Independent standard Gaussian coordinates on a finite labelled configuration. -/
@[expose] def ouStandardGaussianConfig (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)

instance (n : ℕ) : IsProbabilityMeasure (ouStandardGaussianConfig n) := by
  unfold ouStandardGaussianConfig
  infer_instance

@[expose] def ouVandermondeDet {n : ℕ} (x : Fin n → ℝ) : ℝ := (Matrix.vandermonde x).det

local notation "V" => ouVandermondeDet

private theorem continuous_det_vandermonde (n : ℕ) : Continuous (V : (Fin n → ℝ) → ℝ) := by
  unfold ouVandermondeDet
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun x : Fin n → ℝ ↦ (x i)^j.val)
  fun_prop

private def pairEnvelope {n : ℕ} (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  1+∑ i, (|p.1 i|+|p.2 i|)

private theorem pairEnvelope_one_le {n : ℕ} (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    1 ≤ pairEnvelope p := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)

private theorem pairEnvelope_bound {n : ℕ} (p : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    |p.1 i|+|p.2 i| ≤ pairEnvelope p := by
  exact (Finset.single_le_sum (f := fun j ↦ |p.1 j|+|p.2 j|) (fun _ _ ↦ by positivity)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

private theorem memLp_pairEnvelope (n : ℕ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (pairEnvelope : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) p
      ((ouStandardGaussianConfig n).prod (ouStandardGaussianConfig n)) := by
  let γ := ouStandardGaussianConfig n
  have hG : MemLp (id : ℝ → ℝ) p (gaussianReal 0 1) := IsGaussian.memLp_id _ _ hp
  have hf (i : Fin n) : MemLp (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ |x.1 i|+|x.2 i|) p (γ.prod γ) := by
    have hi : MeasurePreserving (Function.eval i) γ (gaussianReal 0 1) := measurePreserving_eval _ i
    exact (hG.comp_measurePreserving (hi.comp measurePreserving_fst)).norm.add
      (hG.comp_measurePreserving (hi.comp measurePreserving_snd)).norm
  change MemLp (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦
    1+∑ i, (|x.1 i|+|x.2 i|)) p (γ.prod γ)
  refine (memLp_const (1:ℝ)).add ?_
  have hs (s : Finset (Fin n)) :
      MemLp (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i ∈ s, (|x.1 i|+|x.2 i|)) p (γ.prod γ) := by
    classical
    induction s using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using (MemLp.zero' : MemLp (fun _ : (Fin n → ℝ) × (Fin n → ℝ) ↦ (0:ℝ)) p (γ.prod γ))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i).add ih
  exact hs Finset.univ

private def vandermondeDegree (n : ℕ) : ℕ := ∑ i : Fin n, (Finset.Ioi i).card

private theorem abs_det_vandermonde_le_pow {n : ℕ} (x : Fin n → ℝ)
    (B : ℝ) (_hB : 0 ≤ B) (h : ∀ i, |x i| ≤ B) :
    |(Matrix.vandermonde x).det| ≤ (2*B)^vandermondeDegree n := by
  rw [Matrix.det_vandermonde, Finset.abs_prod, vandermondeDegree, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    exact abs_nonneg _
  · intro i _
    rw [Finset.abs_prod, ← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · intro j _
      exact abs_nonneg _
    · intro j _
      exact (abs_sub (x j) (x i)).trans (by linarith only [h i,h j])

/-- The positive weighted absolute normalized jump power after independent OU Gaussian interpolation. -/
@[expose] def ouGaussianWeightedObservableAbsJumpPower {n : ℕ} (F : OUCoordinateObservable n) (q : ℕ) (d : ℝ)
    (p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) : ℝ :=
  |V p.1 * V (ouIncrementConfiguration d p.1 p.2)| * |ouNormalizedObservableIncrement F.observe d p.1 p.2|^q

private noncomputable def localAbsJumpPowerLimit {n : ℕ} (F : OUCoordinateObservable n) (q : ℕ)
    (p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) : ℝ := by
  classical
  exact (V p.1)^2 * ∑ i : Fin (n+1), if F.observe p.1 = p.1 i then |p.2 i|^q else 0

private theorem absJumpPowerLimit_eq_at_selectedCoordinate {n : ℕ} (F : OUCoordinateObservable n) (q : ℕ)
    (x z : Fin (n+1) → ℝ) (hx : Function.Injective x) (i : Fin (n+1)) (hi : F.observe x = x i) :
    localAbsJumpPowerLimit F q (x,z) = (V x)^2*|z i|^q := by
  classical
  unfold localAbsJumpPowerLimit
  congr 1
  rw [Finset.sum_eq_single i]
  · exact ite_eq_left hi
  · intro j _ hj
    exact ite_eq_right (fun h ↦ hj (hx (h.symm.trans hi)))
  · simp

private theorem tendsto_ouGaussianWeightedObservableAbsJumpPower_pointwise {n : ℕ} (F : OUCoordinateObservable n) (q : ℕ)
    (p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) :
    Tendsto (fun d ↦ ouGaussianWeightedObservableAbsJumpPower F q d p) (𝓝[>] (0:ℝ)) (𝓝 (localAbsJumpPowerLimit F q p)) := by
  by_cases h : Function.Injective p.1
  · obtain ⟨i,hi⟩ := F.isCoordinate p.1
    rw [absJumpPowerLimit_eq_at_selectedCoordinate F q p.1 p.2 h i hi]
    have hc : Continuous (fun d ↦ ouIncrementConfiguration d p.1 p.2) := by
      apply continuous_pi
      intro j
      unfold ouIncrementConfiguration ouIncrementScale
      have hs : Continuous (fun d : ℝ ↦ (2*d)/(1+d^2)) :=
        (continuous_const.mul continuous_id).div
          (continuous_const.add (continuous_id.pow 2)) (fun d ↦ (show (0:ℝ) < 1+d^2 by positivity).ne')
      exact continuous_const.add (hs.mul (continuous_const.sub (continuous_id.mul continuous_const)))
    have ht := ((continuous_det_vandermonde (n+1)).comp hc).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    have hz : ouIncrementConfiguration 0 p.1 p.2 = p.1 := by
      funext j
      simp [ouIncrementConfiguration,ouIncrementScale]
    simp only [Function.comp_apply,hz] at ht
    have hm := F.tendsto_normalizedIncrement p.1 p.2 i h hi
    have hW := (tendsto_const_nhds.mul ht : Tendsto
      (fun d ↦ V p.1 * V (ouIncrementConfiguration d p.1 p.2)) (𝓝[>] (0:ℝ)) (𝓝 (V p.1 * V p.1))).abs
    simpa only [ouGaussianWeightedObservableAbsJumpPower, ← pow_two, abs_of_nonneg (sq_nonneg (V p.1))] using hW.mul (hm.abs.pow q)
  · have hV : V p.1 = 0 := not_ne_iff.mp (mt Matrix.det_vandermonde_ne_zero_iff.mp h)
    simp only [ouGaussianWeightedObservableAbsJumpPower,localAbsJumpPowerLimit,hV,zero_mul,abs_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact tendsto_const_nhds

private theorem ouGaussianWeightedObservableAbsJumpPower_bound {n : ℕ} (F : OUCoordinateObservable n) (q : ℕ) {d : ℝ} (hd : 0 < d) (hD : d ≤ 1)
    (p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) :
    ‖ouGaussianWeightedObservableAbsJumpPower F q d p‖ ≤ (4:ℝ)^(2*vandermondeDegree (n+1))*
      (pairEnvelope p)^(2*vandermondeDegree (n+1)+q) := by
  let M := pairEnvelope p
  have hM : 0 ≤ M := (show (0:ℝ) ≤ 1 by norm_num).trans (pairEnvelope_one_le p)
  have hC (i : Fin (n+1)) := pairEnvelope_bound p i
  have hx (i : Fin (n+1)) : |p.1 i| ≤ M := by linarith only [hC i,abs_nonneg (p.2 i)]
  have hv : ouIncrementScale d ≤ 1 := by
    unfold ouIncrementScale
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (d-1)]
  have hY (i : Fin (n+1)) : |ouIncrementConfiguration d p.1 p.2 i| ≤ 2*M := by
    have hZ : |p.2 i-d*p.1 i| ≤ M := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hd]
      have ht := mul_le_of_le_one_left (abs_nonneg (p.1 i)) hD
      linarith only [hC i,ht]
    unfold ouIncrementConfiguration
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (ouIncrementScale_pos hd)]
    exact (add_le_add (hx i) ((mul_le_of_le_one_left (abs_nonneg _) hv).trans hZ)).trans_eq (by ring)
  have hX (i : Fin (n+1)) : |p.1 i| ≤ 2*M := (hx i).trans (by linarith)
  have hDx : |V p.1| ≤ (2*(2*M))^vandermondeDegree (n+1) :=
    abs_det_vandermonde_le_pow p.1 (2*M) (by positivity) hX
  have hDy : |V (ouIncrementConfiguration d p.1 p.2)| ≤ (2*(2*M))^vandermondeDegree (n+1) :=
    abs_det_vandermonde_le_pow (ouIncrementConfiguration d p.1 p.2) (2*M) (by positivity) hY
  have hMax : |ouNormalizedObservableIncrement F.observe d p.1 p.2| ≤ M :=
    (abs_ouNormalizedObservableIncrement_le F hd hD p.1 p.2).trans (le_add_of_nonneg_left zero_le_one)
  unfold ouGaussianWeightedObservableAbsJumpPower
  rw [Real.norm_of_nonneg (by positivity),abs_mul]
  calc
    _ ≤ (4*M)^vandermondeDegree (n+1)*(4*M)^vandermondeDegree (n+1)*M^q := by
      rw [← show 2*(2*M) = 4*M by ring]
      have hMq : |ouNormalizedObservableIncrement F.observe d p.1 p.2|^q ≤ M^q :=
        pow_le_pow_left₀ (abs_nonneg _) hMax _
      gcongr
    _ = _ := by rw [← pow_add, mul_pow, ← two_mul, pow_add]; ring

private theorem measurable_ouGaussianWeightedObservableAbsJumpPower {n : ℕ} (F : OUCoordinateObservable n) (q : ℕ) (d : ℝ) :
    Measurable (ouGaussianWeightedObservableAbsJumpPower F q d) := by
  have mC : Measurable (fun p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) ↦
      ouIncrementConfiguration d p.1 p.2) := by
    apply Measurable.of_eval
    intro i
    have mx : Measurable (fun p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) ↦ p.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have mz : Measurable (fun p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) ↦ p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact mx.add ((mz.sub (mx.const_mul d)).const_mul (ouIncrementScale d))
  have mX : Measurable (fun p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) ↦ F.observe p.1) :=
    F.measurable.comp measurable_fst
  have mY := F.measurable.comp mC
  have mV := (continuous_det_vandermonde (n+1)).measurable
  have hW : Measurable (fun p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) ↦
      |V p.1*V (ouIncrementConfiguration d p.1 p.2)|) := by
    change Measurable (fun p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) ↦
      ‖V p.1*V (ouIncrementConfiguration d p.1 p.2)‖)
    exact ((mV.comp measurable_fst).mul (mV.comp mC)).norm
  unfold ouGaussianWeightedObservableAbsJumpPower ouNormalizedObservableIncrement
  exact hW.mul (((mY.sub mX).div_const (ouIncrementScale d)).norm.pow_const q)

/-- The positive Gaussian majorant has a finite absolute moment for each small step. -/
theorem integrable_ouGaussianWeightedObservableAbsJumpPower {n : ℕ}
    (F : OUCoordinateObservable n) {q : ℕ} (hq : q ≠ 0) {d : ℝ} (hd : 0 < d) (hD : d ≤ 1) :
    Integrable (ouGaussianWeightedObservableAbsJumpPower F q d)
      ((ouStandardGaussianConfig (n+1)).prod (ouStandardGaussianConfig (n+1))) := by
  let K := 2*vandermondeDegree (n+1)+q
  have hK : K ≠ 0 := by dsimp [K]; omega
  have hM := (memLp_pairEnvelope (n+1) (K:ℝ≥0∞) (by simp)).integrable_norm_pow hK
  refine (hM.const_mul ((4:ℝ)^(2*vandermondeDegree (n+1)))).mono'
    (measurable_ouGaussianWeightedObservableAbsJumpPower F q d).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  change ‖ouGaussianWeightedObservableAbsJumpPower F q d p‖ ≤ (4:ℝ)^(2*vandermondeDegree (n+1))*‖pairEnvelope p‖^K
  rw [Real.norm_of_nonneg ((show (0:ℝ) ≤ 1 by norm_num).trans (pairEnvelope_one_le p))]
  exact ouGaussianWeightedObservableAbsJumpPower_bound F q hd hD p

private theorem measurable_localAbsJumpPowerLimit {n : ℕ} (F : OUCoordinateObservable n) (q : ℕ) :
    Measurable (localAbsJumpPowerLimit F q) := by
  classical
  unfold localAbsJumpPowerLimit
  apply Measurable.mul (((continuous_det_vandermonde (n+1)).measurable.comp measurable_fst).pow_const _)
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have h : MeasurableSet {p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | F.observe p.1 = p.1 i} :=
    measurableSet_eq_fun (F.measurable.comp measurable_fst) ((measurable_pi_apply i).comp measurable_fst)
  exact Measurable.ite h (((measurable_pi_apply i).comp measurable_snd).norm.pow_const q) measurable_const

/-- The Gaussian determinant majorant has the standard one-dimensional
absolute moment in the small-step limit. The only rank-dependent factor is the
normalization integral of the squared Vandermonde. -/
theorem tendsto_integral_ouGaussianWeightedObservableAbsJumpPower {n : ℕ}
    (F : OUCoordinateObservable n) {q : ℕ} (hq : q ≠ 0) :
    Tendsto (fun d ↦ ∫ p, ouGaussianWeightedObservableAbsJumpPower F q d p
        ∂((ouStandardGaussianConfig (n+1)).prod (ouStandardGaussianConfig (n+1))))
      (𝓝[>] (0:ℝ))
      (𝓝 ((∫ x, (V x)^2 ∂ouStandardGaussianConfig (n+1)) *
        (∫ z : ℝ, |z|^q ∂gaussianReal 0 1))) := by
  let γ := ouStandardGaussianConfig (n+1)
  let P := γ.prod γ
  let K := 2*vandermondeDegree (n+1)+q
  let E (p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) :=
    (4:ℝ)^(2*vandermondeDegree (n+1))*(pairEnvelope p)^K
  have hE : Integrable E P := by
    have hK : K ≠ 0 := by dsimp [K]; omega
    have hM := (memLp_pairEnvelope (n+1) (K:ℝ≥0∞) (by simp)).integrable_norm_pow hK
    refine (hM.const_mul ((4:ℝ)^(2*vandermondeDegree (n+1)))).congr ?_
    exact Eventually.of_forall fun p ↦ by
      change (4:ℝ)^(2*vandermondeDegree (n+1))*‖pairEnvelope p‖^K = E p
      rw [Real.norm_of_nonneg ((show (0:ℝ) ≤ 1 by norm_num).trans (pairEnvelope_one_le p))]
  have hD : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ d ≤ 1 := by
    have hp : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
    have ht : ∀ᶠ d in 𝓝 (0:ℝ), d < 1 := Iio_mem_nhds (by norm_num)
    exact hp.and ((ht.filter_mono nhdsWithin_le_nhds).mono fun d h ↦ h.le)
  have hB : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᵐ p ∂P, ‖ouGaussianWeightedObservableAbsJumpPower F q d p‖ ≤ E p :=
    hD.mono fun d hd ↦ Eventually.of_forall fun p ↦ ouGaussianWeightedObservableAbsJumpPower_bound F q hd.1 hd.2 p
  have hL : Integrable (localAbsJumpPowerLimit F q) P := by
    refine hE.mono' (measurable_localAbsJumpPowerLimit F q).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    exact le_of_tendsto (tendsto_ouGaussianWeightedObservableAbsJumpPower_pointwise F q p).norm
      (hD.mono fun d hd ↦ ouGaussianWeightedObservableAbsJumpPower_bound F q hd.1 hd.2 p)
  have hLim := tendsto_integral_filter_of_dominated_convergence E
    (Eventually.of_forall fun d ↦ (measurable_ouGaussianWeightedObservableAbsJumpPower F q d).aestronglyMeasurable)
    hB hE (Eventually.of_forall (tendsto_ouGaussianWeightedObservableAbsJumpPower_pointwise F q))
  have hInner (x : Fin (n+1) → ℝ) :
      (∫ z, localAbsJumpPowerLimit F q (x,z) ∂γ) = (V x)^2*(∫ z : ℝ, |z|^q ∂gaussianReal 0 1) := by
    by_cases hx : Function.Injective x
    · obtain ⟨i,hi⟩ := F.isCoordinate x
      simp_rw [absJumpPowerLimit_eq_at_selectedCoordinate F q x _ hx i hi, integral_const_mul]
      congr 1
      have hϕ : MeasurePreserving (Function.eval i) γ (gaussianReal 0 1) := measurePreserving_eval _ i
      have hMap := (integral_map hϕ.measurable.aemeasurable
        (show AEStronglyMeasurable (fun z : ℝ ↦ |z|^q) (γ.map (Function.eval i)) from by fun_prop)).symm
      rw [hϕ.map_eq] at hMap
      exact hMap
    · have hV : V x = 0 := not_ne_iff.mp (mt Matrix.det_vandermonde_ne_zero_iff.mp hx)
      simp only [localAbsJumpPowerLimit,hV,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,integral_zero]
  have he : (∫ p, localAbsJumpPowerLimit F q p ∂P) =
      (∫ x, (V x)^2 ∂γ)*(∫ z : ℝ, |z|^q ∂gaussianReal 0 1) := by
    rw [integral_prod _ hL]
    simp_rw [hInner,integral_mul_const]
  rwa [he] at hLim

theorem integrable_ouVandermondeDet_sq_mul_abs_observable_pow {n : ℕ}
    (F : OUCoordinateObservable n) {q : ℕ} (hq : q ≠ 0) :
    Integrable (fun x ↦ (V x)^2 * |F.observe x|^q)
      (ouStandardGaussianConfig (n+1)) := by
  let X := Fin (n+1) → ℝ
  let γ := ouStandardGaussianConfig (n+1)
  let K := 2*vandermondeDegree (n+1)+q
  let E (p : X × X) := (2:ℝ)^(2*vandermondeDegree (n+1))*‖pairEnvelope p‖^K
  have hK : K ≠ 0 := by dsimp [K]; omega
  have hM := (memLp_pairEnvelope (n+1) (K:ℝ≥0∞) (by simp)).integrable_norm_pow hK
  have hE : Integrable E (γ.prod γ) := hM.const_mul _
  have mF : Measurable (fun p : X × X ↦ (V p.1)^2 * |F.observe p.1|^q) :=
    (((continuous_det_vandermonde (n+1)).measurable.comp measurable_fst).pow_const (2:ℕ)).mul
      ((F.measurable.comp measurable_fst).norm.pow_const q)
  apply Integrable.of_comp_fst (ν := γ) _ (IsProbabilityMeasure.ne_zero γ)
  refine hE.mono' mF.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  let M := pairEnvelope p
  have hM₀ : 0 ≤ M := (show (0:ℝ) ≤ 1 by norm_num).trans (pairEnvelope_one_le p)
  have hX (i : Fin (n+1)) : |p.1 i| ≤ M :=
    (le_add_of_nonneg_right (abs_nonneg (p.2 i))).trans (pairEnvelope_bound p i)
  have hV : |V p.1| ≤ (2*M)^vandermondeDegree (n+1) :=
    abs_det_vandermonde_le_pow p.1 M hM₀ hX
  have hMax : |F.observe p.1| ≤ M := by
    obtain ⟨i,hi⟩ := F.isCoordinate p.1
    rw [hi]
    exact hX i
  change ‖(V p.1)^2 * |F.observe p.1|^q‖ ≤
    (2:ℝ)^(2*vandermondeDegree (n+1))*‖M‖^K
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg hM₀]
  calc
    _ = |V p.1|^2 * |F.observe p.1|^q := by rw [sq_abs]
    _ ≤ ((2*M)^vandermondeDegree (n+1))^2 * M^q :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hV _) (pow_le_pow_left₀ (abs_nonneg _) hMax _)
        (by positivity) (by positivity)
    _ = _ := by
      unfold K
      rw [← pow_mul, Nat.mul_comm _ 2, mul_pow, pow_add]
      ring

/-- The weighted fourth power for a coordinate observable. -/
@[expose] def ouGaussianWeightedObservableFourthJump {n : ℕ} (F : OUCoordinateObservable n) (d : ℝ)
    (p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) : ℝ :=
  |V p.1 * V (ouIncrementConfiguration d p.1 p.2)| * ouNormalizedObservableIncrement F.observe d p.1 p.2^4

/-- The weighted normalized fourth jump for the maximum is the specialization
of the coordinate-observable majorant to rank one. -/
@[expose] def ouGaussianWeightedFourthJump {n : ℕ} (d : ℝ)
    (p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) : ℝ :=
  ouGaussianWeightedObservableFourthJump (ouMaximumObservable n) d p

end HalfSpaceKPZ.Polymer
