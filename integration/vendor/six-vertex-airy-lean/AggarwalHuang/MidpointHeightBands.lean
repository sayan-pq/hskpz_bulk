import AHPortCompat
import AggarwalHuang.GaussianMidpointDensity
import AggarwalHuang.IntegralFourFunctions
import AggarwalHuang.MidpointLowerWallCoupling

/-!
# The Gaussian midpoint height bands

The Gaussian product densities obey the lattice exchange inequality.
Applying the integral four-functions inequality to the hard-wall region
gives the stochastic order of bottom ordinates. A common translation
gives the second inequality of (5.9).
-/

namespace AggarwalHuang

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

noncomputable section

private theorem gaussianPDFReal_lattice {m m' x y : ℝ} (hm : m ≤ m')
    {variance : NNReal} (hv : variance ≠ 0) :
    gaussianPDFReal m variance x * gaussianPDFReal m' variance y ≤
      gaussianPDFReal m variance (min x y) * gaussianPDFReal m' variance (max x y) := by
  rcases le_total x y with hxy | hyx
  · simp [min_eq_left hxy, max_eq_right hxy]
  · rw [min_eq_right hyx, max_eq_left hyx]
    have hv' : 0 < (variance : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    let c := (Real.sqrt (2 * Real.pi * (variance : ℝ)))⁻¹
    have hArg : -(x-m)^2 / (2*(variance : ℝ)) + -(y-m')^2 / (2*(variance : ℝ)) ≤
        -(y-m)^2 / (2*(variance : ℝ)) + -(x-m')^2 / (2*(variance : ℝ)) := by
      rw [← add_div, ← add_div]
      apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2*(variance : ℝ))).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr hm)]
    change (c * Real.exp _) * (c * Real.exp _) ≤ (c * Real.exp _) * (c * Real.exp _)
    calc
      (c * Real.exp _) * (c * Real.exp _) = c^2 * Real.exp
        (-(x-m)^2 / (2*(variance : ℝ)) + -(y-m')^2 / (2*(variance : ℝ))) := by
          rw [Real.exp_add]; ring
      _ ≤ c^2 * Real.exp
        (-(y-m)^2 / (2*(variance : ℝ)) + -(x-m')^2 / (2*(variance : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hArg) (sq_nonneg _)
      _ = _ := by rw [Real.exp_add]; ring

private theorem midpointDensity_lattice {n : ℕ} {m m' : Fin n → ℝ} (hm : m ≤ m')
    {variance : NNReal} (hv : variance ≠ 0) (x y : Fin n → ℝ) :
    midpointDensity m variance x * midpointDensity m' variance y ≤
      midpointDensity m variance (x ⊓ y) * midpointDensity m' variance (x ⊔ y) := by
  unfold midpointDensity
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀
    (fun _ _ => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
    (fun j _ => gaussianPDFReal_lattice (hm j) hv)

private theorem midpointDensity_le {n : ℕ} (m : Fin n → ℝ)
    {variance : NNReal} (hv : variance ≠ 0) (x : Fin n → ℝ) :
    midpointDensity m variance x ≤ (Real.sqrt (2 * Real.pi * (variance : ℝ)))⁻¹ ^ n := by
  have hv' : 0 < (variance : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
  unfold midpointDensity
  calc
    _ ≤ ∏ _ : Fin n, (Real.sqrt (2 * Real.pi * (variance : ℝ)))⁻¹ := by
      apply Finset.prod_le_prod₀ (fun _ _ => gaussianPDFReal_nonneg _ _ _)
      intro i _
      rw [gaussianPDFReal_def]
      apply mul_le_of_le_one_right (by positivity)
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    _ = _ := by simp

private theorem integrable_midpointDensity {n : ℕ} (m : Fin n → ℝ)
    {variance : NNReal} (hv : variance ≠ 0) : Integrable (midpointDensity m variance) := by
  refine ⟨(measurable_midpointDensity _ _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (midpointDensity_nonneg m variance)),
    ← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ,
    ← independentMidpointLaw_eq_withDensity m hv]
  simp

private theorem independentMidpointLaw_real_apply {n : ℕ} (means : Fin n → ℝ)
    {variance : NNReal} (hVar : variance ≠ 0) {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    (independentMidpointLaw means variance).real s = ∫ x in s, midpointDensity means variance x := by
  rw [measureReal_def, independentMidpointLaw_eq_withDensity means hVar, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_midpointDensity means hVar).restrict
      (ae_of_all _ (midpointDensity_nonneg means variance)),
    ENNReal.toReal_ofReal (integral_nonneg (midpointDensity_nonneg means variance))]

private theorem orderedMidpointRegion_inf_sup {n : ℕ} {l u l' u' : ℝ}
    (hl : l ≤ l') (hu : u ≤ u') {x y : Fin n → ℝ}
    (hx : x ∈ orderedMidpointRegion l u) (hy : y ∈ orderedMidpointRegion l' u') :
    x ⊓ y ∈ orderedMidpointRegion l u ∧ x ⊔ y ∈ orderedMidpointRegion l' u' := by
  refine ⟨⟨fun _ _ h => min_lt_min (hx.1 h) (hy.1 h), fun j => ?_⟩,
    ⟨fun _ _ h => max_lt_max (hx.1 h) (hy.1 h), fun j => ?_⟩⟩
  · exact ⟨lt_min (hx.2 j).1 (hl.trans_lt (hy.2 j).1), (min_le_left _ _).trans_lt (hx.2 j).2⟩
  · exact ⟨(hy.2 j).1.trans_le (le_max_right _ _),
      max_lt ((hx.2 j).2.trans_le hu) (hy.2 j).2⟩

private theorem orderedMidpointLaw_real_apply {n : ℕ} (means : Fin n → ℝ)
    {variance : NNReal} (hv : variance ≠ 0) (lower upper : ℝ)
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    (orderedMidpointLaw means variance lower upper).real s =
      (∫ x in orderedMidpointRegion lower upper ∩ s, midpointDensity means variance x) /
        (∫ x in orderedMidpointRegion lower upper, midpointDensity means variance x) := by
  have hW := measurableSet_orderedMidpointRegion (n := n) lower upper
  rw [measureReal_def, orderedMidpointLaw, cond_apply' hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, independentMidpointLaw_real_apply means hv (hW.inter hs),
    independentMidpointLaw_real_apply means hv hW, div_eq_inv_mul]

/-- Every midpoint height is stochastically increasing in the Gaussian means
and in either wall. -/
theorem orderedMidpointRank_cdf_mono {n : ℕ} {m m' : Fin n → ℝ}
    (hm : m ≤ m') {variance : NNReal} (hv : variance ≠ 0) {l u l' u' : ℝ}
    (hl : l ≤ l') (hu : u ≤ u') (hW : l < u) (hW' : l' < u') (rank : Fin n) (r : ℝ) :
    cdf ((orderedMidpointLaw m' variance l' u').map (fun x => x rank)) r ≤
      cdf ((orderedMidpointLaw m variance l u).map (fun x => x rank)) r := by
  classical
  let W := orderedMidpointRegion (n := n) l u
  let W' := orderedMidpointRegion (n := n) l' u'
  let S : Set (Fin n → ℝ) := (fun x => x rank) ⁻¹' Ioi r
  let p := midpointDensity m variance
  let q := midpointDensity m' variance
  let M := (Real.sqrt (2 * Real.pi * (variance : ℝ)))⁻¹ ^ n
  have hWM : MeasurableSet W := measurableSet_orderedMidpointRegion l u
  have hW'M : MeasurableSet W' := measurableSet_orderedMidpointRegion l' u'
  have hSM : MeasurableSet S := measurable_pi_apply _ measurableSet_Ioi
  have hp := measurable_midpointDensity m variance
  have hq := measurable_midpointDensity m' variance
  have hpI := integrable_midpointDensity m hv
  have hqI := integrable_midpointDensity m' hv
  have hBound (means : Fin n → ℝ) (E : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
      E.indicator (midpointDensity means variance) x ∈ Icc 0 M := by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      exact ⟨midpointDensity_nonneg _ _ _, midpointDensity_le _ hv _⟩
    · rw [indicator_of_notMem hx]
      exact ⟨le_rfl, by unfold M; positivity⟩
  have hMain := integral_four_functions_volume
    ((W ∩ S).indicator p) (W'.indicator q) (W.indicator p) ((W' ∩ S).indicator q)
    (hp.indicator (hWM.inter hSM)) (hq.indicator hW'M)
    (hp.indicator hWM) (hq.indicator (hW'M.inter hSM))
    (hpI.indicator (hWM.inter hSM)) (hqI.indicator hW'M)
    (hpI.indicator hWM) (hqI.indicator (hW'M.inter hSM))
    (hBound m (W ∩ S)) (hBound m' W') (hBound m W) (hBound m' (W' ∩ S))
  have hLattice : ∀ x y, (W ∩ S).indicator p x * W'.indicator q y ≤
      W.indicator p (x ⊓ y) * (W' ∩ S).indicator q (x ⊔ y) := by
    intro x y
    by_cases hx : x ∈ W ∩ S
    · by_cases hy : y ∈ W'
      · obtain ⟨hmin, hmax⟩ := orderedMidpointRegion_inf_sup hl hu hx.1 hy
        have hMaxS : x ⊔ y ∈ W' ∩ S :=
          ⟨hmax, (show r < x rank from hx.2).trans_le (le_max_left _ _)⟩
        have hMinW : x ⊓ y ∈ W := hmin
        simpa only [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hMinW,
          indicator_of_mem hMaxS] using midpointDensity_lattice hm hv x y
      · rw [indicator_of_notMem hy, mul_zero]
        exact mul_nonneg (hBound m W _).1 (hBound m' (W' ∩ S) _).1
    · rw [indicator_of_notMem hx, zero_mul]
      exact mul_nonneg (hBound m W _).1 (hBound m' (W' ∩ S) _).1
  have hInt := hMain hLattice
  rw [integral_indicator (hWM.inter hSM), integral_indicator hW'M,
    integral_indicator hWM, integral_indicator (hW'M.inter hSM)] at hInt
  have hMass (means : Fin n → ℝ) {a b : ℝ} (hab : a < b) :
      0 < ∫ x in orderedMidpointRegion a b, midpointDensity means variance x := by
    rw [← independentMidpointLaw_real_apply means hv (measurableSet_orderedMidpointRegion _ _),
      measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨(independentMidpointLaw_orderedMidpointRegion_pos means hv hab),
      measure_lt_top _ _⟩
  have hTail : (orderedMidpointLaw m variance l u).real S ≤
      (orderedMidpointLaw m' variance l' u').real S := by
    rw [orderedMidpointLaw_real_apply m hv _ _ hSM, orderedMidpointLaw_real_apply m' hv _ _ hSM]
    exact (div_le_div_iff₀ (hMass m hW) (hMass m' hW')).mpr
      (by simpa only [p, q, W, W', mul_comm] using hInt)
  have hmEval : Measurable (fun x : Fin n → ℝ => x rank) := measurable_pi_apply _
  let μ := (orderedMidpointLaw m variance l u).map (fun x => x rank)
  let ν := (orderedMidpointLaw m' variance l' u').map (fun x => x rank)
  letI : IsProbabilityMeasure μ := by
    letI := orderedMidpointLaw_isProbability m hv hW
    exact Measure.isProbabilityMeasure_map hmEval.aemeasurable
  letI : IsProbabilityMeasure ν := by
    letI := orderedMidpointLaw_isProbability m' hv hW'
    exact Measure.isProbabilityMeasure_map hmEval.aemeasurable
  have hMapTail : μ.real (Ioi r) ≤ ν.real (Ioi r) := by
    simpa only [μ, ν, measureReal_def, Measure.map_apply hmEval measurableSet_Ioi, S] using hTail
  have hμ := measureReal_add_measureReal_compl (μ := μ) (measurableSet_Iic (a := r))
  have hν := measureReal_add_measureReal_compl (μ := ν) (measurableSet_Iic (a := r))
  simp only [compl_Iic, measureReal_def, measure_univ, ENNReal.toReal_one] at hμ hν
  change cdf ν r ≤ cdf μ r
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def]
  linarith only [hμ, hν, show (μ (Ioi r)).toReal ≤ (ν (Ioi r)).toReal from hMapTail]

/-- Specialize height monotonicity to the bottom rank. -/
theorem orderedMidpointBottom_cdf_mono {n : ℕ} {m m' : Fin (n+1) → ℝ}
    (hm : m ≤ m') {variance : NNReal} (hv : variance ≠ 0) {l u l' u' : ℝ}
    (hl : l ≤ l') (hu : u ≤ u') (hW : l < u) (hW' : l' < u') (r : ℝ) :
    cdf ((orderedMidpointLaw m' variance l' u').map (fun x => x (Fin.last n))) r ≤
      cdf ((orderedMidpointLaw m variance l u).map (fun x => x (Fin.last n))) r :=
  orderedMidpointRank_cdf_mono hm hv hl hu hW hW' (Fin.last n) r

/-- If both walls and every mean increase by at most the same amount,
quantile coupling of a fixed rank yields that same upper bound on the
height increase. -/
theorem exists_orderedMidpointRank_heightBand {n : ℕ} (rank : Fin n)
    {m m' : Fin n → ℝ} {variance : NNReal} (hv : variance ≠ 0)
    {l u l' u' d : ℝ} (hm : m ≤ m') (hm' : ∀ i, m' i ≤ m i+d)
    (hl : l ≤ l') (hl' : l' ≤ l+d) (hu : u ≤ u') (hu' : u' ≤ u+d)
    (hW : l < u) (hW' : l' < u') :
    ∃ ξ : Measure (ℝ × ℝ),
      ξ.fst = (orderedMidpointLaw m variance l u).map (fun x => x rank) ∧
      ξ.snd = (orderedMidpointLaw m' variance l' u').map (fun x => x rank) ∧
      (∀ᵐ p ∂ξ, p.1 ≤ p.2 ∧ p.2 ≤ p.1+d) := by
  let μ := (orderedMidpointLaw m variance l u).map (fun x => x rank)
  let ν := (orderedMidpointLaw m' variance l' u').map (fun x => x rank)
  letI : IsProbabilityMeasure μ := by
    letI := orderedMidpointLaw_isProbability m hv hW
    exact Measure.isProbabilityMeasure_map (measurable_pi_apply rank).aemeasurable
  letI : IsProbabilityMeasure ν := by
    letI := orderedMidpointLaw_isProbability m' hv hW'
    exact Measure.isProbabilityMeasure_map (measurable_pi_apply rank).aemeasurable
  have hOrder (r : ℝ) : cdf ν r ≤ cdf μ r :=
    orderedMidpointRank_cdf_mono hm hv hl hu hW hW' rank r
  have hShift (r : ℝ) : cdf μ r ≤ cdf ν (r+d) := by
    have h := orderedMidpointRank_cdf_mono (m' := fun i => m i+d) hm' hv hl' hu'
      hW' (add_lt_add_left hW d) rank (r+d)
    have hmShift : Measurable (fun (x : Fin n → ℝ) i => x i + d) :=
      Measurable.of_eval fun i =>
        (show Measurable (fun x : Fin n → ℝ => x i) from measurable_pi_apply i).add_const d
    have he : Measurable (fun x : Fin n → ℝ => x rank) := measurable_pi_apply _
    have hAdd : Measurable (fun x : ℝ => x + d) := measurable_id.add_const d
    rw [← orderedMidpointLaw_map_add_const m variance l u d,
      Measure.map_map he hmShift] at h
    change cdf ((orderedMidpointLaw m variance l u).map
      ((fun x : ℝ => x + d) ∘ (fun x : Fin n → ℝ => x rank))) (r+d) ≤ cdf ν (r+d) at h
    rw [← Measure.map_map hAdd he] at h
    change cdf (μ.map _) (r+d) ≤ _ at h
    rwa [cdf_map_add_const] at h
  let P := quantileCouplingKernel (Kernel.const Unit μ) (Kernel.const Unit ν) ()
  refine ⟨P, ?_, ?_, ?_⟩
  · exact quantileCouplingKernel_fst _ _ _
  · exact quantileCouplingKernel_snd _ _ _
  · exact ae_quantileCouplingKernel_mem_band _ _ _ hOrder hShift

/-- The Gaussian laws satisfy both scalar CDF inequalities required by
the measurable midpoint gap induction. -/
theorem hasBottomMidpointHeightBands : HasBottomMidpointHeightBands := by
  intro n means _ variance hv l l' upper hl hW
  let B := variableLowerWallBottomHeightKernel means variance upper
  have hW' : l' < upper := hl.trans_lt hW
  have hB (a : ℝ) (ha : a < upper) : B a =
      (orderedMidpointLaw means variance a upper).map (fun x => x (Fin.last n)) := by
    rw [variableLowerWallBottomHeightKernel_apply means hv ha, Measure.fst,
      Measure.map_map measurable_fst (bottomMidpointSplit n).measurable]
    rfl
  constructor
  · intro r
    rw [hB l hW, hB l' hW']
    exact orderedMidpointBottom_cdf_mono le_rfl hv hl le_rfl hW' hW r
  · intro r
    let d := l - l'
    have hd : 0 ≤ d := sub_nonneg.mpr hl
    have hcmp := orderedMidpointBottom_cdf_mono (m := means) (m' := fun i => means i + d)
      (fun j => le_add_of_nonneg_right hd) hv
      (show l ≤ l' + d by dsimp [d]; linarith) (show upper ≤ upper + d by linarith)
      hW (add_lt_add_left hW' d) (r + d)
    have hm : Measurable (fun (x : Fin (n+1) → ℝ) i => x i + d) :=
      Measurable.of_eval fun i =>
        (show Measurable (fun x : Fin (n+1) → ℝ => x i) from measurable_pi_apply i).add_const d
    have he : Measurable (fun x : Fin (n+1) → ℝ => x (Fin.last n)) := measurable_pi_apply _
    have hAdd : Measurable (fun x : ℝ => x + d) := measurable_id.add_const d
    rw [← orderedMidpointLaw_map_add_const means variance l' upper d,
      Measure.map_map he hm] at hcmp
    change cdf ((orderedMidpointLaw means variance l' upper).map
      ((fun x : ℝ => x + d) ∘ (fun x : Fin (n+1) → ℝ => x (Fin.last n)))) (r+d) ≤ _ at hcmp
    rw [← Measure.map_map hAdd he, ← hB l' hW', cdf_map_add_const] at hcmp
    rw [hB l hW]
    exact hcmp

/-- Equal upper walls have the ordered midpoint gap coupling of Lemma
5.12. -/
theorem exists_midpointLowerWallCoupling {n : ℕ} (means : Fin (n + 1) → ℝ)
    (hMeans : StrictAnti means) {variance : NNReal} (hv : variance ≠ 0)
    {lower lower' upper : ℝ} (hOrder : lower' ≤ lower) (hWalls : lower < upper) :
    ∃ ξ : Measure ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)),
      ξ.fst = orderedMidpointLaw means variance lower upper ∧
      ξ.snd = orderedMidpointLaw means variance lower' upper ∧
      ∀ᵐ p ∂ξ, MidpointGapOrder lower upper lower' upper p.1 p.2 := by
  obtain ⟨κ, _, hκ⟩ :=
    exists_midpointLowerWallCouplingKernel hasBottomMidpointHeightBands means hMeans hv upper
  exact ⟨κ (lower, lower'), hκ hOrder hWalls⟩

end

end AggarwalHuang
