import AggarwalHuang.ProductAssociation
import SixVertexJams.BrownianBridge
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Positive association of a single Brownian bridge

Subtracting the endpoint chord from the dyadic Brownian approximations
leaves independent Gaussian coefficients multiplying nonnegative tents.
-/

namespace AggarwalHuang

open Set MeasureTheory Filter ProbabilityTheory SixVertexJams.Brownian
open scoped Topology

noncomputable section

private def centeredApprox (n : ℕ) (ω : NoiseSpace) :=
  bridgeFromBrownian (brownianApprox n ω)

private theorem centeredApprox_zero (ω : NoiseSpace) :
    centeredApprox 0 ω = 0 := by
  ext t
  have he (u : UnitTime) : brownianApprox 0 ω u = (u : ℝ) * ω none := by
    rw [brownianApprox_apply]
    simp [incrementCombination, dyadicIncrement, interpolationWeight,
      clipUnit_of_unit u.property.1 u.property.2]
  rw [centeredApprox, bridgeFromBrownian_apply, he, he]
  simp [unitTimeOne]

private theorem centeredApprox_succ (n : ℕ) (ω : NoiseSpace) (t : UnitTime) :
    centeredApprox (n+1) ω t = centeredApprox n ω t +
      ∑ j : Fin (2^n), splitAmplitude n / 2 *
        dyadicTent ((2 : ℝ)^n * (t : ℝ) - (j : ℕ)) * ω (freshIndex n j) := by
  have hOne : brownianApprox (n+1) ω unitTimeOne = brownianApprox n ω unitTimeOne := by
    apply sub_eq_zero.mp
    rw [brownianApprox_succ_sub]
    apply Finset.sum_eq_zero
    intro j _
    have hj : 1 ≤ (2 : ℝ)^n - (j : ℕ) := by
      have h := j.isLt
      have : j.val + 1 ≤ 2^n := h
      have hc : (j.val : ℝ) + 1 ≤ (2 : ℝ)^n := by exact_mod_cast this
      linarith only [hc]
    have hTent : dyadicTent ((2 : ℝ)^n - (j : ℕ)) = 0 := by
      unfold dyadicTent
      rw [clipUnit_of_one_le (by linarith only [hj]),
        clipUnit_of_one_le (by linarith only [hj])]
      norm_num
    simp [unitTimeOne, hTent]
  have h := brownianApprox_succ_sub n ω t
  simp only [centeredApprox, bridgeFromBrownian_apply, hOne]
  linarith only [h]

private theorem centeredApprox_le (n : ℕ) {ω ω' : NoiseSpace}
    (h : ∀ i ∈ noiseHistory n, ω i ≤ ω' i) :
    centeredApprox n ω ≤ centeredApprox n ω' := by
  induction n with
  | zero => rw [centeredApprox_zero, centeredApprox_zero]
  | succ n ih =>
    intro t
    change centeredApprox (n+1) ω t ≤ centeredApprox (n+1) ω' t
    rw [centeredApprox_succ, centeredApprox_succ]
    apply add_le_add
    · exact ih (fun i hi => h i (Finset.mem_union_left _ hi)) t
    · apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left (h _ (Finset.mem_union_right _ (freshIndex_mem_layer n j)))
      exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) (dyadicTent_nonneg _)

private theorem isAssociated_pi_real {ι : Type*} [Fintype ι] (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] : IsAssociated (Measure.pi ν) := by
  let e := Fintype.equivFin ι
  have hp := measurePreserving_piCongrLeft (fun i => ν (e.symm i)) e
  have hmap : (Measure.pi (fun i => ν (e.symm i))).map (fun f (i : ι) => f (e i)) = Measure.pi ν := by
    have h := hp.symm.map_eq
    simpa [e] using! h
  rw [← hmap]
  exact (isAssociated_fin_real _).map
    (Measurable.of_eval fun i => measurable_pi_apply (e i)) (fun _ _ h i => h (e i))

private theorem isAssociated_centeredApprox (n : ℕ) :
    IsAssociated (normalProduct.map (centeredApprox n)) := by
  classical
  let I := {i // i ∈ noiseHistory n}
  let p (ω : NoiseSpace) (i : I) := ω i
  let q (v : I → ℝ) (i : NoiseIndex) := if h : i ∈ noiseHistory n then v ⟨i,h⟩ else 0
  have hp : Measurable p := Measurable.of_eval fun i => measurable_noise_coordinate i
  have hq : Measurable q := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i ∈ noiseHistory n
    · simpa [q, h] using (measurable_pi_apply (⟨i,h⟩ : I))
    · simp [q, h, measurable_const]
  have hA : Measurable (centeredApprox n) :=
    continuous_bridgeFromBrownian.measurable.comp (measurable_brownianApprox n)
  have hq' : Monotone (centeredApprox n ∘ q) :=
    fun _ _ h => centeredApprox_le n (fun i hi => by simpa [q, hi] using h ⟨i,hi⟩)
  have hpLaw : normalProduct.map p = Measure.pi (fun _ : I => gaussianReal 0 1) := by
    have hi := independent_noise_coordinates.precomp (Subtype.val_injective (p := (· ∈ noiseHistory n)))
    have hlaw := (iIndepFun_iff_map_fun_eq_pi_map (μ := normalProduct)
      (f := fun (i : I) ω => ω i.val)
      (fun i => (measurable_noise_coordinate i.val).aemeasurable)).mp hi
    simpa [p, noise_coordinate_law] using hlaw
  have hrepr : centeredApprox n = (centeredApprox n ∘ q) ∘ p := by
    funext ω
    apply le_antisymm <;> apply centeredApprox_le <;> intro i hi <;> simp [p,q,hi]
  rw [hrepr, ← Measure.map_map (hA.comp hq) hp, hpLaw]
  exact (isAssociated_pi_real _).map (hA.comp hq) hq'

/-- Positive association for bounded continuous increasing tests of one bridge. -/
theorem bridge_association_continuous (f g : UnitPath → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfm : Monotone f) (hgm : Monotone g)
    (hfI : ∀ x, f x ∈ Icc 0 1) (hgI : ∀ x, g x ∈ Icc 0 1) :
    (∫ x, f x ∂brownianUnitBridgeMeasure) * (∫ x, g x ∂brownianUnitBridgeMeasure) ≤
      ∫ x, f x * g x ∂brownianUnitBridgeMeasure := by
  let p := bridgeFromBrownian ∘ brownianUnitSample
  have hp : AEMeasurable p normalProduct :=
    continuous_bridgeFromBrownian.measurable.comp_aemeasurable aemeasurable_brownianUnitSample
  have hlim : ∀ᵐ ω ∂normalProduct, Tendsto (fun n => centeredApprox n ω) atTop (𝓝 (p ω)) := by
    filter_upwards [ae_tendsto_brownianUnitSample] with ω hω
    exact (continuous_bridgeFromBrownian.tendsto _).comp hω
  have hA (n : ℕ) : Measurable (centeredApprox n) :=
    continuous_bridgeFromBrownian.measurable.comp (measurable_brownianApprox n)
  have hT (F : UnitPath → ℝ) (hF : Continuous F) (hFI : ∀ x, F x ∈ Icc 0 1) :
      Tendsto (fun n => ∫ ω, F (centeredApprox n ω) ∂normalProduct) atTop
        (𝓝 (∫ ω, F (p ω) ∂normalProduct)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hF.measurable.comp (hA n)).aestronglyMeasurable) (integrable_const _)
    · intro n
      exact Eventually.of_forall fun ω => by
        change ‖F (centeredApprox n ω)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (hFI _).1]
        exact (hFI _).2
    · filter_upwards [hlim] with ω hω
      exact (hF.tendsto _).comp hω
  have hprodI (x : UnitPath) : f x * g x ∈ Icc 0 1 :=
    ⟨mul_nonneg (hfI x).1 (hgI x).1,
      by simpa using mul_le_mul (hfI x).2 (hgI x).2 (hgI x).1 (by norm_num : (0 : ℝ) ≤ 1)⟩
  have hn (n : ℕ) :
      (∫ ω, f (centeredApprox n ω) ∂normalProduct) *
        (∫ ω, g (centeredApprox n ω) ∂normalProduct) ≤
        ∫ ω, f (centeredApprox n ω) * g (centeredApprox n ω) ∂normalProduct := by
    have h := isAssociated_centeredApprox n f g hf.measurable hg.measurable hfm hgm hfI hgI
    rwa [integral_map (hA n).aemeasurable hf.measurable.aestronglyMeasurable,
      integral_map (hA n).aemeasurable hg.measurable.aestronglyMeasurable,
      integral_map (f := fun x => f x * g x) (hA n).aemeasurable (hf.mul hg).measurable.aestronglyMeasurable] at h
  have h := le_of_tendsto_of_tendsto ((hT f hf hfI).mul (hT g hg hgI))
    (hT _ (hf.mul hg) hprodI) (Eventually.of_forall hn)
  have hmap : brownianUnitBridgeMeasure = normalProduct.map p := by
    unfold brownianUnitBridgeMeasure brownianUnitMeasure
    exact AEMeasurable.map_map_of_aemeasurable
      continuous_bridgeFromBrownian.measurable.aemeasurable aemeasurable_brownianUnitSample
  rw [hmap, integral_map hp hf.measurable.aestronglyMeasurable,
    integral_map hp hg.measurable.aestronglyMeasurable,
    integral_map (f := fun x => f x * g x) hp (hf.mul hg).measurable.aestronglyMeasurable]
  exact h

/-- The minimum of a path on a compact set of times. -/
def pathMinimum (K : Set UnitTime) (p : UnitPath) : ℝ :=
  sInf (p '' K)

theorem pathMinimum_le_eval {K : Set UnitTime} (hK : IsCompact K) (p : UnitPath)
    {t : UnitTime} (ht : t ∈ K) : pathMinimum K p ≤ p t :=
  csInf_le (hK.image p.continuous).bddBelow (mem_image_of_mem p ht)

theorem le_pathMinimum {K : Set UnitTime} (hK : K.Nonempty) {p : UnitPath} {r : ℝ}
    (h : ∀ t ∈ K, r ≤ p t) : r ≤ pathMinimum K p :=
  le_csInf (hK.image p) (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)

theorem exists_pathMinimum_eq {K : Set UnitTime} (hK : IsCompact K) (hK' : K.Nonempty)
    (p : UnitPath) : ∃ t ∈ K, pathMinimum K p = p t := by
  obtain ⟨t, ht, hmin⟩ := hK.exists_isMinOn hK' p.continuous.continuousOn
  exact ⟨t, ht, le_antisymm (pathMinimum_le_eval hK p ht) (le_pathMinimum hK' hmin)⟩

theorem monotone_pathMinimum {K : Set UnitTime} (hK : IsCompact K) (hK' : K.Nonempty) :
    Monotone (pathMinimum K) := by
  intro p q hpq
  apply le_pathMinimum hK'
  exact fun t ht => (pathMinimum_le_eval hK p ht).trans (hpq t)

theorem continuous_pathMinimum {K : Set UnitTime} (hK : IsCompact K) (hK' : K.Nonempty) :
    Continuous (pathMinimum K) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  apply abs_le.mpr
  have h (p q : UnitPath) : pathMinimum K p ≤ pathMinimum K q + dist p q := by
    obtain ⟨t, ht, ht'⟩ := exists_pathMinimum_eq hK hK' q
    have hdist := ContinuousMap.dist_apply_le_dist (f := p) (g := q) t
    rw [Real.dist_eq] at hdist
    exact (pathMinimum_le_eval hK p ht).trans (by linarith only [(abs_le.mp hdist).2, ht'])
  have h₁ := h p q
  have h₂ := h q p
  rw [dist_comm q p] at h₂
  constructor <;> linarith

private def strictRamp (n : ℕ) (x : ℝ) : ℝ :=
  clipUnit ((n : ℝ) * x)

/-- A bounded continuous approximation to the indicator of a closed half-line. -/
def closedRamp (n : ℕ) (x : ℝ) : ℝ :=
  clipUnit (1 + (n : ℝ) * x)

private theorem tendsto_strictRamp (x : ℝ) :
    Tendsto (fun n => strictRamp n x) atTop (𝓝 (if 0 < x then 1 else 0)) := by
  by_cases h : 0 < x
  · rw [if_pos h]
    have hm : Tendsto (fun n : ℕ => (n : ℝ) * x) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const h
    exact tendsto_const_nhds.congr' <| (hm.eventually_ge_atTop 1).mono fun n hn =>
      (clipUnit_of_one_le hn).symm
  · rw [if_neg h]
    exact tendsto_const_nhds.congr fun n =>
      (clipUnit_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt h))).symm

theorem tendsto_closedRamp (x : ℝ) :
    Tendsto (fun n => closedRamp n x) atTop (𝓝 (if 0 ≤ x then 1 else 0)) := by
  by_cases h : 0 ≤ x
  · rw [if_pos h]
    exact tendsto_const_nhds.congr fun n => (clipUnit_of_one_le (show 1 ≤ 1 + (n : ℝ)*x from
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h))).symm
  · rw [if_neg h]
    have hm : Tendsto (fun n : ℕ => (n : ℝ) * x) atTop atBot :=
      tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (lt_of_not_ge h)
    exact tendsto_const_nhds.congr' <| (hm.eventually_le_atBot (-1)).mono fun n hn =>
      (clipUnit_of_nonpos (by linarith only [hn])).symm

/-- A strict increasing score and a closed increasing score are positively
associated under the bridge law. -/
theorem bridge_measure_mul_le_inter (f g : UnitPath → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfm : Monotone f) (hgm : Monotone g) :
    brownianUnitBridgeMeasure {p | 0 < f p} * brownianUnitBridgeMeasure {p | 0 ≤ g p} ≤
      brownianUnitBridgeMeasure ({p | 0 < f p} ∩ {p | 0 ≤ g p}) := by
  classical
  let μ := brownianUnitBridgeMeasure
  let E : Set UnitPath := {p | 0 < f p}
  let F : Set UnitPath := {p | 0 ≤ g p}
  have hE : MeasurableSet E := (isOpen_lt continuous_const hf).measurableSet
  have hF : MeasurableSet F := (isClosed_le continuous_const hg).measurableSet
  let A (n : ℕ) (p : UnitPath) := strictRamp n (f p)
  let B (n : ℕ) (p : UnitPath) := closedRamp n (g p)
  have ha (n : ℕ) : Continuous (A n) :=
    continuous_const.min (continuous_const.max (continuous_const.mul hf))
  have hb (n : ℕ) : Continuous (B n) :=
    continuous_const.min (continuous_const.max (continuous_const.add (continuous_const.mul hg)))
  have hA (n : ℕ) (p : UnitPath) : A n p ∈ Icc 0 1 :=
    ⟨clipUnit_nonneg _, clipUnit_le_one _⟩
  have hB (n : ℕ) (p : UnitPath) : B n p ∈ Icc 0 1 :=
    ⟨clipUnit_nonneg _, clipUnit_le_one _⟩
  have hAlim (p : UnitPath) : Tendsto (fun n => A n p) atTop (𝓝 (E.indicator 1 p)) := by
    simpa [E, Set.indicator_apply] using tendsto_strictRamp (f p)
  have hBlim (p : UnitPath) : Tendsto (fun n => B n p) atTop (𝓝 (F.indicator 1 p)) := by
    simpa [F, Set.indicator_apply] using tendsto_closedRamp (g p)
  have hDCT (J : Set UnitPath) (G : ℕ → UnitPath → ℝ) (hG : ∀ n, Continuous (G n))
      (hGI : ∀ n p, G n p ∈ Icc 0 1) (hJ : MeasurableSet J)
      (hL : ∀ p, Tendsto (fun n => G n p) atTop (𝓝 (J.indicator 1 p))) :
      Tendsto (fun n => ∫ p, G n p ∂μ) atTop (𝓝 (μ.real J)) := by
    rw [← integral_indicator_one hJ]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hG n).measurable.aestronglyMeasurable) (integrable_const _) ?_
      (Eventually.of_forall hL)
    exact fun n => Eventually.of_forall fun p => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hGI n p).1] using (hGI n p).2
  have hC (p : UnitPath) : Tendsto (fun n => A n p * B n p) atTop (𝓝 ((E ∩ F).indicator 1 p)) := by
    have h := (hAlim p).mul (hBlim p)
    convert h using 1
    by_cases he : p ∈ E <;> by_cases hf : p ∈ F <;> simp [he, hf]
  have hn (n : ℕ) :=
    bridge_association_continuous (A n) (B n) (ha n) (hb n)
      (fun _ _ h => clipUnit_mono (mul_le_mul_of_nonneg_left (hfm h) (Nat.cast_nonneg _)))
      (fun _ _ h => clipUnit_mono (add_le_add_right
        (mul_le_mul_of_nonneg_left (hgm h) (Nat.cast_nonneg _)) 1))
      (hA n) (hB n)
  have hreal := le_of_tendsto_of_tendsto
    ((hDCT E A ha hA hE hAlim).mul (hDCT F B hb hB hF hBlim))
    (hDCT (E ∩ F) (fun n p => A n p * B n p) (fun n => (ha n).mul (hb n))
      (fun n p => ⟨mul_nonneg (hA n p).1 (hB n p).1, by
        simpa using mul_le_mul (hA n p).2 (hB n p).2 (hB n p).1 (zero_le_one' ℝ)⟩)
      (hE.inter hF) hC) (Eventually.of_forall hn)
  change μ E * μ F ≤ μ (E ∩ F)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simpa only [ENNReal.toReal_mul, measureReal_def] using hreal

end

end AggarwalHuang
